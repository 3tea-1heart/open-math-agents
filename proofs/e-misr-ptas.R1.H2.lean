import OMAReductions.R_e_misr_ptas_R1
/- 
Adapted from Sándor Kisfaludi-Bak, RectangleIndependentSet (5efe457),
Lax-610153, formalized by GPT-6.3 Astra and GPT-6.2 Sol, Apache-2.0.
Includes weighted independent set definitions from Édouard Bonnet, Lax-263307.
Changes: dependency pruning, namespace disambiguation, compatibility with
the full Mathlib import and specialization to the OMA rectangle problem.
-/


-- Lax610153.BitTree
namespace Lax610153.BitTree
inductive T where
  | z
  | p (a b : T)
  deriving DecidableEq, Repr
def bits : T → List Bool
  | .z => [false]
  | .p a b => true :: (bits a ++ bits b)
def size : T → ℕ
  | .z => 1
  | .p a b => 1 + size a + size b
def flag (b : Bool) : T := if b then .p .z .z else .z
inductive Prog where
  | skip
  | zero
  | fst
  | snd
  | comp (f g : Prog)
  | pair (f g : Prog)
  | test (c y n : Prog)
  | loop (body : Prog)
  deriving Repr
inductive Eval : Prog → T → T → ℕ → Prop where
  | skip (x) : Eval .skip x x (size x + 1)
  | zero (x) : Eval .zero x .z (size x + 1)
  | fst (a b) : Eval .fst (.p a b) a (size a + size b + 2)
  | snd (a b) : Eval .snd (.p a b) b (size a + size b + 2)
  | comp {f g x y out i j} : Eval f x y i → Eval g y out j → Eval (.comp f g) x out (i+j+1)
  | pair {f g x a b i j} : Eval f x a i → Eval g x b j →
      Eval (.pair f g) x (.p a b) (i+j+size x+size a+size b+1)
  | yes {c y n x a b out i j} : Eval c x (.p a b) i → Eval y x out j →
      Eval (.test c y n) x out (i+j+size x+size (.p a b)+1)
  | no {c y n x out i j} : Eval c x .z i → Eval n x out j →
      Eval (.test c y n) x out (i+j+size x+size .z+1)
  | stop {f x out i} : Eval f x (.p .z out) i → Eval (.loop f) x out (i+1)
  | more {f x y out i j} : Eval f x (.p (.p .z .z) y) i → Eval (.loop f) y out j →
      Eval (.loop f) x out (i+j+1)
  | weaken {f x y i j} : Eval f x y i → i ≤ j → Eval f x y j
end Lax610153.BitTree

-- Lax610153.BitStacks
namespace Lax610153.BitStacks
open Lax610153.BitTree
inductive Stack where
  | main
  | left
  | right
  | count
  deriving DecidableEq, Repr
abbrev Config := Stack → List Bool
def mkStackConfig (main left right count : List Bool) : Config
  | .main => main
  | .left => left
  | .right => right
  | .count => count
def initial (x : List Bool) : Config := mkStackConfig x [] [] []
def Config.set (s : Config) (r : Stack) (x : List Bool) : Config :=
  fun q => if q = r then x else s q
inductive Test where
  | nonempty
  | topTrue
  deriving DecidableEq, Repr
def Test.check (test : Test) : List Bool → Bool
  | [] => false
  | b :: _ => match test with
    | .nonempty => true
    | .topTrue => b
inductive Code where
  | skip
  | push (r : Stack) (b : Bool)
  | pop (r : Stack)
  | seq (first next : Code)
  | branch (r : Stack) (test : Test) (yes no : Code)
  | iterate (body : Code) (r : Stack) (test : Test) (next : Code)
  deriving Repr
inductive Runs : Code → Config → Config → ℕ → Prop where
  | skip (s : Config) : Runs .skip s s 0
  | push (s : Config) (r : Stack) (b : Bool) :
      Runs (.push r b) s (s.set r (b :: s r)) 1
  | pop {s : Config} {r : Stack} {b : Bool} {rest : List Bool} (h : s r = b :: rest) :
      Runs (.pop r) s (s.set r rest) 1
  | seq {first next : Code} {s mid out : Config} {i j : ℕ} :
      Runs first s mid i → Runs next mid out j → Runs (.seq first next) s out (i+j)
  | yes {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = true → Runs yes s out i → Runs (.branch r test yes no) s out (i+1)
  | no {r : Stack} {test : Test} {yes no : Code} {s out : Config} {i : ℕ} :
      test.check (s r) = false → Runs no s out i → Runs (.branch r test yes no) s out (i+1)
  | stop {body next : Code} {r : Stack} {test : Test} {s out : Config} {i : ℕ} :
      Runs body s out i → test.check (out r) = false → Runs (.iterate body r test next) s out (i+1)
  | more {body next : Code} {r : Stack} {test : Test} {s mid step out : Config} {i j k : ℕ} :
      Runs body s mid i → test.check (mid r) = true → Runs next mid step j →
      Runs (.iterate body r test next) step out k → Runs (.iterate body r test next) s out (i+j+k+1)
def moveBit (src dest : Stack) (b : Bool) : Code :=
  .seq (.pop src) (.push dest b)
def flipStack (src dest : Stack) : Code :=
  .iterate .skip src .nonempty (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))
def clear (r : Stack) : Code :=
  .iterate .skip r .nonempty (.pop r)
def scanStep (dest : Stack) : Code :=
  .seq (.pop .count) (.branch .main .topTrue
    (.seq (moveBit .main dest true) (.seq (.push .count true) (.push .count true)))
    (moveBit .main dest false))
def scan (dest : Stack) : Code :=
  .seq (.push .count true) (.iterate .skip .count .nonempty (scanStep dest))
def dropTree : Code := .seq (scan .left) (clear .left)
def swapTrees : Code :=
  .seq (scan .left) (.seq (scan .right) (.seq (flipStack .left .main) (flipStack .right .main)))
def dupBit (b : Bool) : Code :=
  .seq (.pop .left) (.seq (.push .main b) (.push .right b))
def dupReverse : Code :=
  .iterate .skip .left .nonempty (.branch .left .topTrue (dupBit true) (dupBit false))
def copyTree : Code :=
  .seq (scan .left) (.seq dupReverse (.seq (flipStack .right .left) (flipStack .left .main)))
def loopBody (body : Code) : Code := .seq body (.pop .main)
def trueFlag : Code := .seq (.pop .main) (.seq (.pop .main) (.pop .main))
def loopScan (body : Code) : Code := .iterate (loopBody body) .main .topTrue trueFlag
def compile : Prog → Code
  | .skip => .skip
  | .zero => .seq dropTree (.push .main false)
  | .fst => .seq (.pop .main) (.seq swapTrees dropTree)
  | .snd => .seq (.pop .main) dropTree
  | .comp f g => .seq (compile f) (compile g)
  | .pair f g =>
    .seq copyTree (.seq (compile f) (.seq swapTrees (.seq (compile g) (.seq swapTrees (.push .main true)))))
  | .test c y n =>
    .seq copyTree (.seq (compile c)
      (.branch .main .topTrue (.seq dropTree (compile y)) (.seq dropTree (compile n))))
  | .loop body => .seq (loopScan (compile body)) (.pop .main)
end Lax610153.BitStacks
namespace Lax610153.BitStacks
def executeIteration (body next : ℕ → Config → Option (Config × ℕ))
    (r : Stack) (test : Test) (fuel : ℕ) (s : Config) : Option (Config × ℕ) :=
  match fuel with
  | 0 => none
  | remaining+1 => do
    let (mid, i) ← body remaining s
    if test.check (mid r) then
      let (step, j) ← next (remaining-i) mid
      let (out, k) ← executeIteration body next r test (remaining-i-j) step
      return (out, i+j+k+1)
    else
      return (mid, i+1)
termination_by fuel
decreasing_by omega
def execute (fuel : ℕ) (p : Code) (s : Config) : Option (Config × ℕ) :=
  match p with
  | .skip => some (s,0)
  | .push r b =>
    match fuel with
    | 0 => none
    | _+1 => some (s.set r (b :: s r),1)
  | .pop r =>
    match fuel, s r with
    | _+1, _ :: tail => some (s.set r tail,1)
    | _, _ => none
  | .seq first next => do
    let (mid, i) ← execute fuel first s
    let (out, j) ← execute (fuel-i) next mid
    return (out, i+j)
  | .branch r test yes no =>
    match fuel with
    | 0 => none
    | remaining+1 => do
      let (out, i) ← if test.check (s r) then execute remaining yes s else execute remaining no s
      return (out, i+1)
  | .iterate body r test next =>
    executeIteration (fun budget => execute budget body) (fun budget => execute budget next) r test fuel s
termination_by structural p
end Lax610153.BitStacks

-- Lax263307.WeightedIndependentSet
namespace Lax263307.WeightedIndependentSet
structure Instance where
  order : ℕ
  graph : SimpleGraph (Fin order)
  weights : Fin order → ℚ
abbrev Solution := (n : ℕ) × Finset (Fin n)
def weight {n : ℕ} (w : Fin n → ℚ) (I : Finset (Fin n)) : ℚ :=
  ∑ v ∈ I, w v
def IsApproximation {n : ℕ} (G : SimpleGraph (Fin n)) (w : Fin n → ℚ)
    (ε : ℚ) (I : Finset (Fin n)) : Prop :=
  G.IsIndepSet (I : Set (Fin n)) ∧
    ∀ J : Finset (Fin n), G.IsIndepSet (J : Set (Fin n)) →
      (1 - ε) * weight w J ≤ weight w I
end Lax263307.WeightedIndependentSet

-- Lax610153.Ranking
namespace Lax610153.Ranking
abbrev Key := ℚ ×ₗ (ℕ ×ₗ ℕ)
def startKey (allowTouch : Bool) (x : ℚ) (id : ℕ) : Key :=
  toLex (x, toLex ((if allowTouch then 1 else 0), id))
def endKey (allowTouch : Bool) (x : ℚ) (id : ℕ) : Key :=
  toLex (x, toLex ((if allowTouch then 0 else 1), id))
def separates (allowTouch : Bool) (hi lo : ℚ) : Prop :=
  if allowTouch then hi ≤ lo else hi < lo
def rank {α : Type*} [LinearOrder α] (s : Finset α) (a : α) : ℕ :=
  (s.filter (fun x => x < a)).card
structure AxisInterval (α : Type*) where
  lo : α
  hi : α
structure Box (α : Type*) where
  x : AxisInterval α
  y : AxisInterval α
def axisKeys {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ) : Finset Key :=
  (Finset.univ.image fun i : Fin n => startKey a (p i).lo i.val) ∪
  (Finset.univ.image fun i : Fin n => endKey a (p i).hi i.val)
def rankAxis {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ) (i : Fin n) : AxisInterval ℕ :=
  ⟨rank (axisKeys a p) (startKey a (p i).lo i.val),
   rank (axisKeys a p) (endKey a (p i).hi i.val)⟩
def rankBox {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) (i : Fin n) : Box ℕ :=
  ⟨rankAxis a (fun j => (R j).x) i, rankAxis a (fun j => (R j).y) i⟩
def separatedBy {α : Type*} (before : α → α → Prop) (A B : Box α) : Prop :=
  before A.x.hi B.x.lo ∨ before B.x.hi A.x.lo ∨
  before A.y.hi B.y.lo ∨ before B.y.hi A.y.lo
def endpoint {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ) (u : Fin n × Bool) : ℕ :=
  if u.2 then (rankAxis a p u.1).hi else (rankAxis a p u.1).lo
end Lax610153.Ranking

-- Lax610153.Definitions
namespace Lax610153.Definitions
open Lax610153.Ranking
abbrev Family (n : ℕ) := Finset (Fin n)
abbrev Point := ℝ × ℝ
abbrev Region := Set Point
def proper {α : Type} [LT α] (B : Box α) : Prop :=
  B.x.lo < B.x.hi ∧ B.y.lo < B.y.hi
def validBox {α : Type} [LT α] [LE α] (touch : Bool) (B : Box α) : Prop :=
  if touch then proper B else B.x.lo ≤ B.x.hi ∧ B.y.lo ≤ B.y.hi
def occupied (touch : Bool) (B : Box ℚ) : Region :=
  if touch then Set.Ioo (B.x.lo : ℝ) B.x.hi ×ˢ Set.Ioo (B.y.lo : ℝ) B.y.hi
  else Set.Icc (B.x.lo : ℝ) B.x.hi ×ˢ Set.Icc (B.y.lo : ℝ) B.y.hi
def closed (B : Box ℕ) : Region :=
  Set.Icc (B.x.lo : ℝ) B.x.hi ×ˢ Set.Icc (B.y.lo : ℝ) B.y.hi
variable {n : ℕ}
def Independent (touch : Bool) (R : Fin n → Box ℚ) (S : Family n) : Prop :=
  (S : Set (Fin n)).PairwiseDisjoint (fun i => occupied touch (R i))
def graph (B : Fin n → Box ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ ¬ separatedBy (· < ·) (B i) (B j)
  symm := ⟨by
    intro i j h
    refine ⟨h.1.symm, fun h' => h.2 ?_⟩
    rcases h' with h' | h' | h' | h'
    · exact Or.inr (Or.inl h')
    · exact Or.inl h'
    · exact Or.inr (Or.inr (Or.inr h'))
    · exact Or.inr (Or.inr (Or.inl h'))⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
instance (B : Fin n → Box ℕ) : DecidableRel (graph B).Adj := by
  intro i j
  change Decidable (i ≠ j ∧ ¬ separatedBy (· < ·) (B i) (B j))
  unfold separatedBy
  infer_instance
end Lax610153.Definitions

-- Lax610153.Spines
namespace Lax610153.Spines
open Lax610153.Definitions Lax610153.Ranking
structure Segment where
  vertical : Bool
  lo : ℝ
  hi : ℝ
  level : ℝ
  length_pos : lo < hi
def turn (s : Segment) : Segment := { s with vertical := !s.vertical }
def trace (a b c : ℝ) : Region := Set.Icc a b ×ˢ {c}
def points (s : Segment) : Region :=
  if s.vertical then {s.level} ×ˢ Set.Icc s.lo s.hi else trace s.lo s.hi s.level
def heights (s : Segment) : Set ℝ :=
  if s.vertical then {s.lo, s.hi} else {s.level}
def openBox (B : Box ℝ) : Region :=
  Set.Ioo B.x.lo B.x.hi ×ˢ Set.Ioo B.y.lo B.y.hi
def Clear (O : Region) (a b c : ℝ) : Prop :=
  ∀ x ∈ Set.Ioo a b, (x, c) ∉ O
def Meets (s : Segment) (a b c : ℝ) : Prop :=
  ∃ x ∈ Set.Icc a b, (x, c) ∈ points s
def Crosses (s : Segment) (a b c : ℝ) : Prop :=
  s.vertical = true ∧ s.level ∈ Set.Ioo a b ∧ c ∈ Set.Ioo s.lo s.hi
variable {ι : Type}
noncomputable def hits (S : ι → Segment) (A : Finset ι) (a b c : ℝ) : Finset ι := by
  classical
  exact A.filter fun i => Meets (S i) a b c
noncomputable def crossings (S : ι → Segment) (A : Finset ι) (a b c : ℝ) : Finset ι := by
  classical
  exact A.filter fun i => Crosses (S i) a b c
def levels (S : ι → Segment) (A : Finset ι) : Set ℝ := ⋃ i ∈ A, heights (S i)
structure Free (S : ι → Segment) (A : Finset ι) (B : Box ℝ) : Prop where
  inside : ∀ i ∈ A, points (S i) ⊆ openBox B
  separate : (A : Set ι).PairwiseDisjoint fun i => points (S i)
  distinctY : (A : Set ι).PairwiseDisjoint fun i => heights (S i)
  distinctX : (A : Set ι).PairwiseDisjoint fun i => heights (turn (S i))
def Away (S : ι → Segment) (A : Finset ι) (O : Region) : Prop :=
  ∀ i ∈ A, Disjoint (points (S i)) O
structure Choice where
  xs : Finset ℝ
  ys : Finset ℝ
  tol : ℝ
  pos : 0 < tol
structure Admissible (S : ι → Segment) (A : Finset ι) (B : Box ℝ) (O : Region)
    (G : Choice) (l r y : ℝ) : Prop where
  length_pos : l < r
  inside : trace l r y ⊆ openBox B
  avoids : Disjoint (trace l r y) O
  support : y ∉ (G.ys : Set ℝ) ∪ levels S A
  left : l ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A
  right : r ∉ (G.xs : Set ℝ) ∪ levels (turn ∘ S) A
  transverse : hits S A l r y = crossings S A l r y
  nearLeft : ∃ i ∈ crossings S A l r y, (S i).level < l + G.tol
  nearRight : ∃ i ∈ crossings S A l r y, r < (S i).level + G.tol
def Saturated (S : ι → Segment) (A : Finset ι) (B : Box ℝ) (O : Region)
    (G : Choice) (d : ℕ) : Prop :=
  ∀ l r y, Admissible S A B O G l r y → (crossings S A l r y).card < d
def AtMostComponents (Z : Region) (k : ℕ) : Prop :=
  ∃ C : Finset Region, C.card ≤ k ∧ ∀ p ∈ Z, connectedComponentIn Z p ∈ C
def addComb (S : ι → Segment) (H : Finset ι) (O : Region) (l r y : ℝ) : Region :=
  O ∪ trace l r y ∪ ⋃ i ∈ H, points (S i)
end Lax610153.Spines

-- Lax610153.Combs
namespace Lax610153.Combs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
variable {ι : Type}
structure State (ι : Type) where
  free : Finset ι
  combs : Region
def flipBox (B : Box ℝ) : Box ℝ := ⟨B.y, B.x⟩
def flipState (q : State ι) : State ι := ⟨q.free, Prod.swap ⁻¹' q.combs⟩
structure Valid (S : ι → Segment) (B : Box ℝ) (q : State ι) : Prop where
  input : Free S q.free B
  closed : IsClosed q.combs
  away : Away S q.free q.combs
def middle (s : Segment) : Region :=
  if s.vertical then {s.level} ×ˢ Set.Ioo s.lo s.hi else Set.Ioo s.lo s.hi ×ˢ {s.level}
noncomputable def contacts (S : ι → Segment) (A : Finset ι) (s : Segment) : Finset ι := by
  classical
  exact A.filter fun i => ∃ p ∈ points s, p ∈ points (S i)
variable [DecidableEq ι]
noncomputable def insertComb (S : ι → Segment) (q : State ι) (l r y : ℝ) : State ι :=
  let H := crossings S q.free l r y
  ⟨q.free \ H, addComb S H q.combs l r y⟩
def Draw (S : ι → Segment) (B : Box ℝ) (G : Choice) (d : ℕ) (q q' : State ι) : Prop :=
  ∃ l r y, Admissible S q.free B q.combs G l r y ∧
    d ≤ (crossings S q.free l r y).card ∧ q' = insertComb S q l r y
abbrev Rules (ι : Type) := State ι → Bool → Choice
def Step (S : ι → Segment) (B : Box ℝ) (g : Rules ι) (d : ℕ) (q q' : State ι) : Prop :=
  Draw S B (g q false) d q q' ∨
    Draw (turn ∘ S) (flipBox B) (g q true) d (flipState q) (flipState q')
def Stopped (S : ι → Segment) (B : Box ℝ) (g : Rules ι) (d : ℕ) (q : State ι) : Prop :=
  ∀ q', ¬Step S B g d q q'
end Lax610153.Combs

-- Lax610153.Regions
namespace Lax610153.Regions
open Lax610153.Ranking Lax610153.Definitions
def boxSet (A : Box ℝ) : Region :=
  Set.Icc A.x.lo A.x.hi ×ˢ Set.Icc A.y.lo A.y.hi
def IsRegion (P : Region) : Prop :=
  ∃ (k : ℕ) (A : Fin k → Box ℝ), (∀ i, proper (A i)) ∧ P = ⋃ i, boxSet (A i)
def IsDisk (P : Region) : Prop :=
  IsRegion P ∧ ∃ γ : ℝ → Point, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = γ 1 ∧
    Set.InjOn γ (Set.Ico 0 1) ∧ γ '' Set.Icc 0 1 = frontier P
def offset (p t : ℝ) (positive : Bool) : ℝ := if positive then p + t else p - t
def quadrant (P : Region) (p : Point) (right up : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
    (offset p.1 x right, offset p.2 y up) ∈ P
def corners (P : Region) : Set (Point × Bool) :=
  {z | let q := quadrant P z.1
       let a := q true true ↔ q false false
       let b := q false true ↔ q true false
       (z.2 = false ∧ ¬ (a ↔ b)) ∨ (a ∧ b ∧ ¬ (q true true ↔ q false true))}
noncomputable def sides (P : Region) : ℕ := (corners P).ncard
def IsFrame {n : ℕ} (B : Fin n → Box ℕ) (F : Region) : Prop :=
  (∃ A : Box ℝ, proper A ∧ F = boxSet A) ∧ ∀ i, closed (B i) ⊆ interior F
def frame (n : ℕ) : Region :=
  Set.Icc (-1 : ℝ) (2 * n) ×ˢ Set.Icc (-1 : ℝ) (2 * n)
end Lax610153.Regions

-- Lax610153.Extensions
namespace Lax610153.Extensions
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Combs Lax610153.Regions
structure Rod where
  label : ℕ
  bar : Segment
def drawing (D : Set Rod) : Region := ⋃ i ∈ D, points i.bar
def Separate (s t : Segment) : Prop :=
  Disjoint (heights s) (heights t) ∧ Disjoint (heights (turn s)) (heights (turn t))
structure Diagram (B : Box ℝ) (D : Set Rod) : Prop where
  finite : D.Finite
  inside : ∀ i ∈ D, points i.bar ⊆ openBox B
  generic : ∀ i ∈ D, ∀ j ∈ D, i ≠ j → Separate i.bar j.bar
  apart : ∀ i ∈ D, ∀ j ∈ D, i.label ≠ j.label → Disjoint (points i.bar) (points j.bar)
  base : ∀ i ∈ D, ∀ j ∈ D, i.label = j.label → i.bar.vertical ≠ j.bar.vertical →
    j.bar.level ∈ Set.Ioo i.bar.lo i.bar.hi
def Fresh (D : Set Rod) (G : Choice) : Prop :=
  ∀ i ∈ D, heights i.bar ⊆ (G.ys : Set ℝ) ∧ heights (turn i.bar) ⊆ (G.xs : Set ℝ)
structure Recorded {ι : Type} (S : ι → Segment) (B : Box ℝ) (q : State ι)
    (D : Set Rod) : Prop where
  valid : Valid S B q
  diagram : Diagram B D
  exactUnion : drawing D = q.combs
  reserved : ∀ i ∈ D, ∀ t ∈ q.free, Separate i.bar (S t)
structure Tip where
  rod : Rod
  high : Bool
def tips (D : Set Rod) : Set Tip := {e | e.rod ∈ D}
def along (s : Segment) (x : ℝ) : Point :=
  if s.vertical then (s.level, x) else (x, s.level)
noncomputable def position (e : Tip) (t : ℝ) : ℝ :=
  if e.high then e.rod.bar.hi + t else e.rod.bar.lo - t
noncomputable def ray (e : Tip) (t : ℝ) : Point := along e.rod.bar (position e t)
def rim (B : Box ℝ) : Region := boxSet B \ openBox B
structure Stroke where
  tip : Tip
  len : ℝ
  pos : 0 < len
def ink (w : Stroke) : Region := ray w.tip '' Set.Icc 0 w.len
def walls (B : Box ℝ) (D : Set Rod) (E : Set Stroke) : Region :=
  rim B ∪ drawing D ∪ ⋃ w ∈ E, ink w
def target (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (e : Tip) : Region :=
  rim B ∪ drawing {j ∈ D | j.label ≠ e.rod.label} ∪ ⋃ w ∈ E, ink w
def First (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (w : Stroke) : Prop :=
  ray w.tip w.len ∈ target B D E w.tip ∧
  ∀ t ∈ Set.Ico 0 w.len, ray w.tip t ∉ target B D E w.tip
inductive Drawn (B : Box ℝ) (D : Set Rod) : Set Stroke → Prop where
  | start : Drawn B D ∅
  | next {E : Set Stroke} {w : Stroke} : Drawn B D E → w.tip ∈ tips D → w.tip ∉ Stroke.tip '' E →
      First B D E w → Drawn B D (insert w E)
def Complete (B : Box ℝ) (D : Set Rod) (E : Set Stroke) : Prop :=
  Drawn B D E ∧ Stroke.tip '' E = tips D
end Lax610153.Extensions

-- Lax610153.Tiling
namespace Lax610153.Tiling
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions
def Through (W : Region) (p : Point) : Prop :=
  (∃ l r : ℝ, l < p.1 ∧ p.1 < r ∧ ∀ x ∈ Set.Ioo l r, (x, p.2) ∈ W) ∨
  (∃ l r : ℝ, l < p.2 ∧ p.2 < r ∧ ∀ y ∈ Set.Ioo l r, (p.1, y) ∈ W)
def NoEnds (B : Box ℝ) (W : Region) : Prop :=
  ∀ p ∈ openBox B, p ∈ W → Through W p
def shadow (W : Region) (a b : ℝ) : Set ℝ :=
  {y | ∃ x ∈ Set.Ioo a b, (x,y) ∈ W}
structure Tile (B : Box ℝ) (W : Region) (R : Box ℝ) : Prop where
  size : proper R
  inside : boxSet R ⊆ boxSet B
  empty : Disjoint (openBox R) W
  sides : rim R ⊆ W
structure Tiled (B : Box ℝ) (W : Region) : Prop where
  finite : {R | Tile B W R}.Finite
  disjoint : {R | Tile B W R}.PairwiseDisjoint openBox
  cover : ∀ p ∈ boxSet B, ∃ R, Tile B W R ∧ p ∈ boxSet R
end Lax610153.Tiling

-- Lax610153.Lines
namespace Lax610153.Lines
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
def axis (s : Segment) (p : Point) : ℝ := if s.vertical then p.2 else p.1
def normal (s : Segment) (p : Point) : ℝ := if s.vertical then p.1 else p.2
def onLine (s t : Segment) : Prop := t.vertical = s.vertical ∧ t.level = s.level
def extended (i : Rod) (E : Set Stroke) : Region :=
  points i.bar ∪ ⋃ w ∈ {w ∈ E | w.tip.rod = i}, ink w
def stops (i : Rod) (E : Set Stroke) : Region :=
  (fun w => ray w.tip w.len) '' {w ∈ E | w.tip.rod = i}
def endpoints (E : Set Stroke) : Region := (fun w => ray w.tip w.len) '' E
end Lax610153.Lines

-- Lax610153.Mixed
namespace Lax610153.Mixed
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Extensions Lax610153.Lines
def carries (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (s : Segment) : Option ℕ → Prop
  | none => points s ⊆ rim B
  | some n => (∃ p ∈ points s, p ∈ openBox B) ∧
      ∃ i ∈ D, i.label = n ∧ onLine s i.bar ∧ points s ⊆ extended i E
structure Labels where
  south : Option ℕ
  east : Option ℕ
  north : Option ℕ
  west : Option ℕ
def labelled (B : Box ℝ) (D : Set Rod) (E : Set Stroke)
    (R : Box ℝ) (h : proper R) (a : Labels) : Prop :=
  carries B D E ⟨false,R.x.lo,R.x.hi,R.y.lo,h.1⟩ a.south ∧
  carries B D E ⟨true,R.y.lo,R.y.hi,R.x.hi,h.2⟩ a.east ∧
  carries B D E ⟨false,R.x.lo,R.x.hi,R.y.hi,h.1⟩ a.north ∧
  carries B D E ⟨true,R.y.lo,R.y.hi,R.x.lo,h.2⟩ a.west
def changeAt (a b : Option ℕ) : ℕ := if a = b then 0 else 1
def mixed (a : Labels) : ℕ :=
  changeAt a.south a.east + changeAt a.east a.north +
    changeAt a.north a.west + changeAt a.west a.south
end Lax610153.Mixed

-- Lax610153.Rotate
namespace Lax610153.Rotate
open Lax610153.Extensions Lax610153.Spines Lax610153.Combs
def flipRod (i : Rod) : Rod := ⟨i.label, turn i.bar⟩
def spine (l r y : ℝ) (h : l < r) : Segment := ⟨false, l, r, y, h⟩
def batch {ι : Type} (S : ι → Segment) (H : Finset ι) (n : ℕ) (s : Segment) : Set Rod :=
  insert ⟨n, s⟩ ((fun i => Rod.mk n (S i)) '' (H : Set ι))
structure SpinesOf (D M : Set Rod) : Prop where
  sub : M ⊆ D
  labels : Set.InjOn Rod.label M
  tooth : ∀ i ∈ D, ∃ j ∈ M, i.label = j.label ∧
    (i = j ∨ i.bar.vertical ≠ j.bar.vertical)
def Keeps (D F : Set Rod) : Prop :=
  ∀ M, SpinesOf D M → ∃ N, M ⊆ N ∧ SpinesOf F N
end Lax610153.Rotate

-- Lax610153.Sectors
namespace Lax610153.Sectors
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Mixed
abbrev Dir := Bool × Bool
def edge (I : AxisInterval ℝ) (a : Bool) := if a then I.lo else I.hi
def corner (R : Box ℝ) (d : Dir) : Point := (edge R.x d.1, edge R.y d.2)
def horizontal (L : Labels) (d : Dir) := if d.2 then L.south else L.north
def vertical (L : Labels) (d : Dir) := if d.1 then L.west else L.east
def MixedAt (L : Labels) (d : Dir) := horizontal L d ≠ vertical L d
noncomputable def shift (p : Point) (v a : Bool) (s : ℝ) : Point :=
  if v then (p.1, offset p.2 s a) else (offset p.1 s a, p.2)
def Branch (W : Region) (p : Point) (v a : Bool) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.Icc 0 t, shift p v a s ∈ W
def Sector (W : Region) (p : Point) (d : Dir) : Prop :=
  Branch W p false d.1 ∧ Branch W p true d.2
def Carrier (B : Box ℝ) (D : Set Rod) (E : Set Stroke) (p : Point)
    (v : Bool) : Option ℕ → Prop
  | none => if v then p.1 = B.x.lo ∨ p.1 = B.x.hi else p.2 = B.y.lo ∨ p.2 = B.y.hi
  | some n => ∃ i ∈ D, i.bar.vertical = v ∧ i.label = n ∧ p ∈ extended i E
noncomputable def stopAt (w : Stroke) := ray w.tip w.len
def atStop (w : Stroke) (a : Bool) : Dir :=
  if w.tip.rod.bar.vertical then (a, !w.tip.high) else (!w.tip.high, a)
def Base (M : Set Rod) (i : Rod) (p : Point) : Prop :=
  p ∈ points i.bar ∧ ∃ k ∈ M, i.label = k.label ∧ p ∈ points k.bar
def atCrossing (M : Set Rod) (p : Point) (D : Set Rod) : Prop :=
  ∃ i ∈ D \ M, Base M i p
end Lax610153.Sectors

-- Lax610153.Groups
namespace Lax610153.Groups
open Lax610153.Definitions Lax610153.Ranking Lax610153.Extensions
open Lax610153.Sectors Lax610153.Mixed
abbrev Cell := Box ℝ
abbrev Incidence := Cell × Dir
def chain {α : Type} (G : Set α) (A : α → α → Prop) (R : α) : Set α :=
  {Q | Q ∈ G ∧ Relation.ReflTransGen (fun x y => x ∈ G ∧ y ∈ G ∧ A x y) R Q}
def chains {α : Type} (G : Set α) (A : α → α → Prop) : Set (Set α) :=
  chain G A '' G
def Join (L : Cell → Labels) (R Q : Cell) : Prop :=
  R ≠ Q ∧ ∃ d e, MixedAt (L R) d ∧ MixedAt (L Q) e ∧ corner R d = corner Q e
def atSpine (M : Set Rod) (E : Set Stroke) (p : Point) : Prop :=
  ∃ w ∈ E, w.tip.rod ∈ M ∧ stopAt w = p
def Exceptional (B : Cell) (M : Set Rod) (E : Set Stroke) (L : Cell → Labels)
    (R : Cell) : Prop :=
  2 < mixed (L R) ∨ (∃ d a, corner R d = corner B a) ∨
    ∃ d, atSpine M E (corner R d)
def good (B : Cell) (M : Set Rod) (E : Set Stroke) (L : Cell → Labels)
    (F : Finset Cell) : Set Cell :=
  {R | R ∈ F ∧ ¬Exceptional B M E L R}
end Lax610153.Groups

-- Lax610153.Patterns
namespace Lax610153.Patterns
open Lax610153.Definitions Lax610153.Ranking Lax610153.Extensions Lax610153.Sectors
open Lax610153.Groups Lax610153.Mixed
def coord (p : Point) (v : Bool) := if v then p.1 else p.2
def sign (d : Dir) (v : Bool) := if v then d.1 else d.2
def nameAt (L : Labels) (d : Dir) (v : Bool) :=
  if v then vertical L d else horizontal L d
def pairAt (L : Labels) (d : Dir) : Set (Option ℕ) := {horizontal L d, vertical L d}
def spineAt (M : Set Rod) (a : Option ℕ) (v : Bool) (x : ℝ) : Prop :=
  ∃ i ∈ M, some i.label = a ∧ i.bar.vertical = v ∧ i.bar.level = x
def axisOf (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) (x : ℝ) : Prop :=
  ∃ a ∈ A, spineAt M a v x
def onSpine (M : Set Rod) (R : Cell) (L : Labels) (d : Dir) (v : Bool) : Prop :=
  spineAt M (nameAt L d v) v (coord (corner R d) v)
def LocalRule (M : Set Rod) (R : Cell) (L : Labels) : Prop :=
  ∀ d : Dir, (¬ MixedAt L d → onSpine M R L d false ∨ onSpine M R L d true) ∧
    (MixedAt L d → ¬ (onSpine M R L d false ∧ onSpine M R L d true))
def away (x c : ℝ) (b : Bool) : Prop := if b then c ≤ x else x ≤ c
def farther (x y : ℝ) (b : Bool) : Prop := if b then x < y else y < x
end Lax610153.Patterns

-- Lax610153.Atlas
namespace Lax610153.Atlas
open Lax610153.Definitions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Rotate Lax610153.Mixed Lax610153.Groups Lax610153.Sectors
structure Plan (B : Cell) (D M : Set Rod) (E : Set Stroke)
    (F : Finset Cell) (L : Cell → Labels) : Prop where
  size : proper B
  diagram : Diagram B D
  spines : SpinesOf D M
  done : Complete B D E
  tiles : ∀ R, R ∈ F ↔ Tile B (walls B D E) R
  labels : ∀ R (t : Tile B (walls B D E) R), labelled B D E R t.size (L R)
abbrev SectorKey := Point × Dir
def tileKey (z : Incidence) : SectorKey := (corner z.1 z.2, z.2)
def frameKey (B : Cell) (d : Dir) : SectorKey := (corner B d, d)
noncomputable def stopKey (z : Stroke × Bool) : SectorKey := (stopAt z.1, atStop z.1 z.2)
def baseKey (f : Rod → Point) (z : Rod × Dir) : SectorKey := (f z.1, z.2)
def allCorners (F : Finset Cell) : Set Incidence := (F : Set Cell) ×ˢ Set.univ
def changes (F : Finset Cell) (L : Cell → Labels) : Set Incidence :=
  {z | z.1 ∈ F ∧ MixedAt (L z.1) z.2}
end Lax610153.Atlas

-- Lax610153.Orders
namespace Lax610153.Orders
open Lax610153.Definitions Lax610153.Extensions Lax610153.Patterns
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed
open scoped Classical
def HasAxis (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) := ∃ x, axisOf M A v x
noncomputable def center (M : Set Rod) (A : Set (Option ℕ)) (v : Bool) : ℝ :=
  if h : HasAxis M A v then Exists.choose h else 0
noncomputable def measureAt (M : Set Rod) (A : Set (Option ℕ)) (p : Point) : ℝ :=
  if HasAxis M A true ∧ HasAxis M A false
  then |p.1 - center M A true| + |p.2 - center M A false|
  else if HasAxis M A false then p.1 else p.2
noncomputable def direction (M : Set Rod) (A : Set (Option ℕ)) (p : Point) (v : Bool) : Bool :=
  if HasAxis M A v then decide (center M A v ≤ coord p v) else true
def labelsOf (L : Labels) : Set (Option ℕ) :=
  {n | ∃ d, n = horizontal L d ∨ n = vertical L d}
def ends (C : Set Cell) (L : Cell → Labels) : Set Incidence :=
  {z | z.1 ∈ C ∧ MixedAt (L z.1) z.2}
end Lax610153.Orders

-- Lax610153.Panels
namespace Lax610153.Panels
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Sectors Lax610153.Mixed
def blocks (F : Finset Cell) (L : Cell → Labels) (G : Set Cell) : Set (Set Cell) :=
  chains G (Join L) ∪ (fun R => {R}) '' ((F : Set Cell) \ G)
def area (C : Set Cell) : Region := ⋃ R ∈ C, boxSet R
structure Grouping (B : Cell) (W : Region) (F : Finset Cell)
    (U : Set (Set Cell)) : Prop where
  finite : U.Finite
  nonempty : ∀ C ∈ U, C.Nonempty
  partition : ⋃₀ U = (F : Set Cell)
  distinct : U.PairwiseDisjoint id
  region : ∀ C ∈ U, IsRegion (area C)
  inside : ∀ C ∈ U, area C ⊆ boxSet B
  cover : ∀ p ∈ boxSet B, ∃ C ∈ U, p ∈ area C
  disjoint : U.PairwiseDisjoint (fun C => interior (area C))
  boundary : ∀ C ∈ U, frontier (area C) ⊆ W
  connected : ∀ C ∈ U, IsConnected (area C)
end Lax610153.Panels

-- Lax610153.Banks
namespace Lax610153.Banks
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions
open Lax610153.Groups Lax610153.Patterns
def positive (i : Rod) (R : Cell) : Prop :=
  ∀ p ∈ boxSet R, i.bar.level ≤ coord p i.bar.vertical
def negative (i : Rod) (R : Cell) : Prop :=
  ∀ p ∈ boxSet R, coord p i.bar.vertical ≤ i.bar.level
def splitSide (i : Rod) (R : Cell) : Prop := positive i R ∨ negative i R
end Lax610153.Banks

-- Lax610153.Arms
namespace Lax610153.Arms
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Groups Lax610153.Patterns Lax610153.Sectors
def normalAxis (R : Cell) (v : Bool) : AxisInterval ℝ := if v then R.x else R.y
def BankTile (R : Cell) (p : Point) (v a : Bool) : Prop :=
  p ∈ boxSet R ∧ edge (normalAxis R v) a = coord p v
def Faces (R : Cell) (i : Rod) : Prop :=
  ∃ a, edge (normalAxis R i.bar.vertical) a = i.bar.level
def affected (D M : Set Rod) (K : Set Cell) : Set Rod :=
  {i ∈ D \ M | ∃ R ∈ K, Faces R i}
def PathTo (x y : ℝ) (a : Bool) : Set ℝ :=
  if a then Set.Ioc x y else Set.Ico y x
def tipCoord (e : Tip) := if e.high then e.rod.bar.hi else e.rod.bar.lo
def arm (e : Tip) (x : ℝ) : Region :=
  along e.rod.bar '' PathTo x (tipCoord e) e.high
noncomputable def route (w : Stroke) (x : ℝ) : Set ℝ :=
  PathTo x (position w.tip w.len) w.tip.high
def AtBase (M : Set Rod) (i : Rod) (x : ℝ) : Prop := Base M i (along i.bar x)
def supported (e : Tip) (x : ℝ) (P : Region) : Prop :=
  arm e x ⊆ interior P ∧ ∀ a : Bool, Branch (frontier P) (along e.rod.bar x) (!e.rod.bar.vertical) a
end Lax610153.Arms

-- Lax610153.Fragments
namespace Lax610153.Fragments
open Lax610153.Extensions Lax610153.Sectors Lax610153.Mixed Lax610153.Groups
open Lax610153.Orders Lax610153.Arms Lax610153.Panels
def exits (C : Set Cell) (L : Cell → Labels) : Set Incidence :=
  {z ∈ ends C L | ¬ ∃ Q ∈ C, z.1 ≠ Q ∧ ∃ a, corner z.1 z.2 = corner Q a}
def missed (M : Set Rod) (E : Set Stroke) (U : Set (Set Cell)) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ¬ ∃ x, AtBase M w.tip.rod x ∧
    ∃ C ∈ U, supported w.tip x (area C)}
def protrusions (M : Set Rod) (E : Set Stroke) (C : Set Cell) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ∃ x, AtBase M w.tip.rod x ∧
    (arm w.tip x ∩ interior (area C)).Nonempty ∧ ¬supported w.tip x (area C)}
end Lax610153.Fragments

-- Lax610153.Ports
namespace Lax610153.Ports
open Lax610153.Extensions Lax610153.Groups Lax610153.Arms Lax610153.Mixed
open Lax610153.Sectors Lax610153.Orders Lax610153.Patterns
def spanOf (R : Cell) (v : Bool) : Set ℝ :=
  Set.Icc (normalAxis R (!v)).lo (normalAxis R (!v)).hi
def port (C : Set Cell) (i : Rod) : Set ℝ :=
  {t | ∃ R ∈ C, Faces R i ∧ t ∈ spanOf R i.bar.vertical}
def ports (C : Set Cell) (M : Set Rod) : Set Rod :=
  {i ∈ M | (port C i).Nonempty}
def atPort (C : Set Cell) (M : Set Rod) (w : Stroke) (x : ℝ) : Prop :=
  ∃ i ∈ ports C M, i.label = w.tip.rod.label ∧
    w.tip.rod.bar.level ∈ interior (port C i) ∧
    along w.tip.rod.bar x = along i.bar w.tip.rod.bar.level
def jump (R : Cell) (l : Labels) (v : Bool) : Set ℝ :=
  {t | ∃ d e, MixedAt l d ∧ MixedAt l e ∧
     t ∈ Set.Icc (coord (corner R d) (!v)) (coord (corner R e) (!v))}
end Lax610153.Ports

-- Lax610153.PanelLemma
namespace Lax610153.PanelLemma
open Lax610153.Definitions Lax610153.Extensions Lax610153.Regions Lax610153.Lines
open Lax610153.Groups Lax610153.Panels Lax610153.Arms Lax610153.Fragments
open Lax610153.Ports Lax610153.Banks
def sameBank (C K : Set Cell) (i : Rod) : Prop :=
  ((∀ R ∈ C, positive i R) ∧ (∀ Q ∈ K, positive i Q)) ∨
  ((∀ R ∈ C, negative i R) ∧ (∀ Q ∈ K, negative i Q))
structure PanelTiling (B : Cell) (D M : Set Rod) (E : Set Stroke)
    (F : Finset Cell) (U : Set (Set Cell)) (P : Set Cell → Set Rod) : Prop where
  tiling : Grouping B (walls B D E) F U
  count : U.ncard ≤ 40 * M.ncard
  clear : ∀ C ∈ U, Disjoint (interior (area C)) (drawing M)
  portCount : ∀ C ∈ U, (P C).Finite ∧ (P C).ncard ≤ 2
  portData : ∀ C ∈ U, ∀ i ∈ P C, i ∈ M ∧
    (∃ l r, l < r ∧ port C i = Set.Icc l r) ∧
    ((∀ R ∈ C, positive i R) ∨ (∀ R ∈ C, negative i R)) ∧
    (∀ t ∈ port C i, along i.bar t ∈ frontier (area C) ∧ along i.bar t ∈ extended i E)
  separate : ∀ C ∈ U, ∀ K ∈ U, C ≠ K → ∀ i ∈ P C, i ∈ P K → sameBank C K i →
    Disjoint (interior (port C i)) (interior (port K i))
  bases : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    ∀ C ∈ U, supported w.tip x (area C) →
      ∃ i ∈ P C, i.label = w.tip.rod.label ∧ w.tip.rod.bar.level ∈ interior (port C i) ∧
        along w.tip.rod.bar x = along i.bar w.tip.rod.bar.level
  losses : (missed M E U).ncard ≤ 64 * M.ncard
  extra : ∀ C ∈ U, (protrusions M E C).ncard ≤ 2
end Lax610153.PanelLemma

-- Lax610153.Shapes
namespace Lax610153.Shapes
open Lax610153.Definitions Lax610153.Groups Lax610153.Sectors Lax610153.Patterns
open Lax610153.Mixed Lax610153.Regions
def rel (o : ℝ) (a : Bool) (x : ℝ) : ℝ := if a then x - o else o - x
def chart (o : Point) (a : Dir) (p : Point) : Point :=
  (rel o.1 a.1 p.1, rel o.2 a.2 p.2)
def band (l r : Point) : Region :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 ≤ r.1 ∧ p.2 ≤ r.2 ∧
    ((l.1 < r.1 ∧ l.1 ≤ p.1) ∨ (l.2 < r.2 ∧ l.2 ≤ p.2))}
def anchored (r : Point) : Region := Set.Icc 0 r.1 ×ˢ Set.Icc 0 r.2
def slab (v : Bool) (l r b t : ℝ) : Region :=
  {p | coord p v ∈ Set.Icc l r ∧ coord p (!v) ∈ Set.Icc b t}
def contactsOf (C : Set Cell) (L : Cell → Labels) : Set Point :=
  {p | ∃ R ∈ C, ∃ d, MixedAt (L R) d ∧ p = corner R d}
def insideDir (a d : Dir) : Prop :=
  (d.1 = a.1 ∧ d.2 ≠ a.2) ∨ (d.1 ≠ a.1 ∧ d.2 = a.2)
def strip (o : Point) (a : Dir) (R : Cell) (p q : Point) : Prop :=
  (0 ≤ p.1 ∧ 0 ≤ p.2) ∧ p < q ∧
  (p.1 = q.1 ∨ p.2 = q.2) ∧ 0 < q.1 ∧ 0 < q.2 ∧
  ∀ z, z ∈ boxSet R ↔ chart o a z ∈ band p q
end Lax610153.Shapes

-- Lax610153.ChainShapes
namespace Lax610153.ChainShapes
open Lax610153.Definitions Lax610153.Groups Lax610153.Sectors Lax610153.Patterns
open Lax610153.Mixed Lax610153.Regions Lax610153.Shapes Lax610153.Panels
open Lax610153.Extensions Lax610153.Orders Lax610153.Arms
def CrossSection (C : Set Cell) (v : Bool) (l r : ℝ) : Prop :=
  ∀ R ∈ C, (normalAxis R v).lo = l ∧ (normalAxis R v).hi = r
structure Straight (C : Set Cell) (L : Cell → Labels) (v : Bool) (l r b t : ℝ) : Prop where
  width : l < r
  height : b < t
  section_eq : CrossSection C v l r
  ends : IsLeast ((fun z => coord z (!v)) '' contactsOf C L) b ∧ IsGreatest ((fun z => coord z (!v)) '' contactsOf C L) t
  region : area C = slab v l r b t
structure Bent (C : Set Cell) (L : Cell → Labels) (o : Point) (a : Dir)
    (l r : Point) : Prop where
  positive : 0 ≤ l.1 ∧ 0 ≤ l.2
  outer : 0 < r.1 ∧ 0 < r.2
  proper : l < r
  least : IsLeast (chart o a '' contactsOf C L) l
  greatest : IsGreatest (chart o a '' contactsOf C L) r
  ordered : ∀ x ∈ contactsOf C L, ∀ y ∈ contactsOf C L,
    chart o a x ≤ chart o a y ∨ chart o a y ≤ chart o a x
  region : ∀ z, z ∈ area C ↔ chart o a z ∈ band l r
  exact_image : chart o a '' area C = closure (anchored r \ anchored l)
end Lax610153.ChainShapes

-- Lax610153.Sweeps
namespace Lax610153.Sweeps
open Lax610153.Definitions Lax610153.Shapes Lax610153.Patterns
open Lax610153.Extensions Lax610153.Arms Lax610153.Panels Lax610153.Groups
def pair (v : Bool) (x y : ℝ) : Point := if v then (x,y) else (y,x)
def stick (v : Bool) (x h : ℝ) : Region := pair v x '' Set.Ioc 0 h
def clip (l r x : ℝ) := max l (min x r)
def window (l r : Point) (f : ℝ ≃o ℝ) (t : ℝ) : Point :=
  (clip l.1 r.1 t, clip l.2 r.2 (f t))
def face (q : Point) (v : Bool) : Region :=
  {z | coord z v = coord q v ∧ coord z (!v) ∈ Set.Icc 0 (coord q (!v))}
def cut (l r q : Point) : Region :=
  interior (band l r) ∩ (face q true ∪ face q false)
def event (f : ℝ ≃o ℝ) (v : Bool) (x : ℝ) : ℝ := if v then x else f.symm x
def passes (f : ℝ ≃o ℝ) (v : Bool) (x h : ℝ) : Prop :=
  if v then h < f x else f h < x
def sideOf (w : Stroke) := w.tip.rod.bar.vertical
def carried (M : Set Rod) (E : Set Stroke) (C : Set Cell) : Set Stroke :=
  {w ∈ E | w.tip.rod ∉ M ∧ ∃ x, AtBase M w.tip.rod x ∧ supported w.tip x (area C)}
end Lax610153.Sweeps

-- Lax610153.Transfer
namespace Lax610153.Transfer
open Lax610153.Extensions Lax610153.Ports Lax610153.Groups Lax610153.Banks
open scoped Classical
abbrev Entry := Set Cell × Rod
def entries (U : Set (Set Cell)) (P : Set Cell → Set Rod) : Set Entry :=
  {z | z.1 ∈ U ∧ z.2 ∈ P z.1}
noncomputable def physical (z : Entry) : Rod × Bool :=
  (z.2, decide (∀ R ∈ z.1, positive z.2 R))
def overlaps (U : Set (Set Cell)) (P : Set Cell → Set Rod)
    (V : Set (Set Cell)) (Q : Set Cell → Set Rod) : Set (Entry × Entry) :=
  {z | z.1 ∈ entries U P ∧ z.2 ∈ entries V Q ∧ physical z.1 = physical z.2 ∧
    (interior (port z.1.1 z.1.2) ∩ interior (port z.2.1 z.2.2)).Nonempty}
open Lax610153.Panels Lax610153.Arms
def common (z : Entry × Entry) : Set ℝ :=
  interior (port z.1.1 z.1.2) ∩ interior (port z.2.1 z.2.2)
def sites (M : Set Rod) (E : Set Stroke) (z : Entry × Entry) : Set ℝ :=
  {t ∈ common z | ∃ w ∈ E, w.tip.rod ∉ M ∧ w.tip.rod.bar.level = t ∧
    z.1.2.label = w.tip.rod.label ∧ physical z.1 = (z.1.2, w.tip.high) ∧
    ∃ x, AtBase M w.tip.rod x ∧ supported w.tip x (area z.1.1) ∧
      supported w.tip x (area z.2.1)}
def Hull (S H : Set ℝ) : Prop :=
  S ⊆ H ∧ (H = ∅ ∨ ∃ l ∈ S, ∃ r ∈ S, l ≤ r ∧ H = Set.Icc l r)
end Lax610153.Transfer

-- Lax610153.Schedules
namespace Lax610153.Schedules
open Lax610153.Definitions Lax610153.Shapes Lax610153.Groups Lax610153.Sectors
open Lax610153.Extensions Lax610153.Sweeps Lax610153.Patterns Lax610153.Panels
open Lax610153.Arms Lax610153.Ports Lax610153.Transfer
def baseCoord (o : Point) (a : Dir) (w : Stroke) :=
  rel (coord o (sideOf w)) (sign a (sideOf w)) w.tip.rod.bar.level
def tipHeight (o : Point) (a : Dir) (w : Stroke) :=
  rel (coord o (!sideOf w)) (sign a (!sideOf w)) (tipCoord w.tip)
def clock (o : Point) (a : Dir) (f : ℝ ≃o ℝ) (i : Rod) (x : ℝ) :=
  let v := !i.bar.vertical
  event f v (rel (coord o v) (sign a v) x)
def formulas (f : ℝ → ℝ) : Prop :=
  ∃ S : Finset (ℝ × ℝ), ∀ t, ∃ p ∈ S, p.1 ≠ 0 ∧ f t = p.1 * t + p.2
def piecewise (f : ℝ → ℝ) : Prop :=
  ∃ K : Finset ℝ, ∀ l r : ℝ, l < r → (∀ t ∈ Set.Ioo l r, t ∉ K) →
    ∃ m b : ℝ, m ≠ 0 ∧ ∀ x ∈ Set.Icc l r, f x = m * x + b
structure Clock (f : ℝ → ℝ) : Prop where
  bij : Function.Bijective f
  mono : StrictMono f ∨ StrictAnti f
  cont : Continuous f
  affine : formulas f
structure Schedule (M : Set Rod) (E : Set Stroke) (C : Set Cell) (P : Set Rod)
    (time : Stroke → ℝ) (read : Rod → ℝ → ℝ) (cuts : ℝ → Region) : Prop where
  clocks : ∀ i ∈ P, Clock (read i)
  distinct : Set.InjOn time (carried M E C)
  interior : ∀ t, cuts t ⊆ interior (area C)
  at_event : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    supported w.tip x (area C) → ∀ t,
      arm w.tip x ∩ cuts t = if t = time w then arm w.tip x else ∅
  reads : ∀ w ∈ carried M E C, ∀ i ∈ P, i.label = w.tip.rod.label →
    read i w.tip.rod.bar.level = time w
end Lax610153.Schedules

-- Lax610153.DynamicProgram
namespace Lax610153.DynamicProgram
open Lax610153.Definitions Lax263307.WeightedIndependentSet
abbrev Descriptions (n : ℕ) := Finset (Family n × ℕ)
variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)
def states : Finset (Family n) := (D.image Prod.fst).filter (· ≠ ∅)
def costs (X : Family n) : Finset ℕ := (D.filter (fun p => p.1 = X)).image Prod.snd
def cost (X : Family n) : ℕ :=
  if h : (costs D X).Nonempty then (costs D X).min' h else 0
def Compatible (X Y : Family n) : Prop :=
  Disjoint X Y ∧ ∀ i ∈ X, ∀ j ∈ Y, ¬ G.Adj i j
instance : DecidableRel (Compatible G) := by
  intro X Y
  unfold Compatible
  infer_instance
def Admissible (X : Family n) (C : Finset (Family n)) : Prop :=
  C.Nonempty ∧ (∀ Y ∈ C, Y ⊂ X) ∧ (C : Set (Family n)).Pairwise (Compatible G) ∧
  (∑ Y ∈ C, cost D Y) ≤ W
instance (X : Family n) : DecidablePred (Admissible D W G X) := by
  intro C
  unfold Admissible
  infer_instance
def transitions (X : Family n) : Finset (Finset (Family n)) :=
  (states D).powerset.filter (Admissible D W G X)
def key (S : Family n) : ℚ ×ₗ List (Fin n) := toLex (weight w S, S.sort (· ≤ ·))
def best (F : Finset (Family n)) : Family n :=
  if h : F.Nonempty then (ofLex ((F.image (key w)).max' (h.image _))).2.toFinset else ∅
def choices (X : Family n) (previous : Family n → Family n) : Finset (Family n) :=
  X.image (fun i => {i}) ∪ (transitions D W G X).image (fun C => C.biUnion previous)
def solve : Family n → Family n :=
  Finset.strongInduction (p := fun _ => Family n) fun X recAns =>
    best w (choices D W G X (fun Y => if h : Y ⊂ X then recAns Y h else ∅))
def exhaustive : Family n :=
  best w (Finset.univ.powerset.filter fun S : Family n => G.IsIndepSet S)
def answer : Family n :=
  if n < W then exhaustive G w else solve D W G w Finset.univ
end Lax610153.DynamicProgram

-- Lax610153.Dissection
namespace Lax610153.Dissection
open Lax610153.Ranking Lax610153.Definitions Lax610153.Regions
open Lax610153.DynamicProgram Lax263307.WeightedIndependentSet
variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ)
noncomputable def inside (P : Region) : Family n := by
  classical
  exact Finset.univ.filter (fun i => closed (B i) ⊆ interior P)
inductive Isolates : Region → Family n → Prop
  | leaf (P : Region) (S : Family n) (disk : IsDisk P) (budget : sides P ≤ W)
      (small : S.card ≤ 1) (within : S ⊆ inside B P) : Isolates P S
  | split (P : Region) (children : Finset Region) (T : Region → Family n)
      (disk : IsDisk P) (nonempty : children.Nonempty)
      (sub : ∀ Q ∈ children, Q ⊆ P)
      (cover : ∀ p ∈ P, ∃ Q ∈ children, p ∈ Q)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ W)
      (next : ∀ Q ∈ children, Isolates Q (T Q)) :
      Isolates P (children.biUnion T)
def Enumerates (F : Region) (D : Descriptions n) : Prop :=
  ∀ X j, (X, j) ∈ D ↔ X ≠ ∅ ∧ j ≤ W ∧
    ∃ P : Region, IsRegion P ∧ P ⊆ F ∧ sides P = j ∧ inside B P = X
def Structural (F : Region) (w : Fin n → ℚ) (ε : ℚ) : Prop :=
  ∀ S : Family n, (graph B).IsIndepSet S →
    ∃ T ⊆ S, (1 - ε) * weight w S ≤ weight w T ∧ Isolates B W F T
def GridDissectionBound (ε : ℚ) (bound : ℕ) : Prop :=
  ∀ {n : ℕ} (R : Fin n → Box ℕ), (∀ i, proper (R i)) →
    ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) →
    ∀ F, IsFrame R F → Structural R bound F w ε
def DissectionBound (ε : ℚ) (bound : ℕ) : Prop :=
  ∀ {m : ℕ} (a : Bool) (R : Fin m → Box ℚ), (∀ i, proper (R i)) →
    ∀ w : Fin m → ℚ, (∀ i, 0 ≤ w i) →
    ∀ F, IsFrame (rankBox a R) F → Structural (rankBox a R) bound F w ε
def width (k : ℕ) : ℕ :=
  let m := 16 * (64 * k)
  let s := 40 * (64 * k)
  let K := (20 * s^3)^m
  let C := (m * s * K)^128
  let a := 8 * C^2 * (64 * k)
  2^(130 * a)
def DissectionTheorem : Prop :=
  ∃ k₀ : ℕ, 0 < k₀ ∧ ∀ k ≥ k₀, DissectionBound (1 / (k : ℚ)) (width k)
end Lax610153.Dissection

-- Lax610153.CellGrid
namespace Lax610153.CellGrid
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
abbrev Site := ℤ × ℤ
def east (p : Site) : Site := (p.1+1,p.2)
def north (p : Site) : Site := (p.1,p.2+1)
def neighbor (p q : Site) := east p = q ∨ north p = q ∨ east q = p ∨ north q = p
def linked (W : Finset Site) :=
  ∀ T : Finset Site, T ⊆ W → T.Nonempty → T ≠ W →
    ∃ p ∈ T, ∃ q ∈ W, q ∉ T ∧ neighbor p q
def across (W : Finset Site) := W.filter fun p => east p ∈ W
def upwards (W : Finset Site) := W.filter fun p => north p ∈ W
def filled (W : Finset Site) :=
  W.filter fun p => east p ∈ W ∧ north p ∈ W ∧ east (north p) ∈ W
def incident (p : Site) (right up : Bool) : Site :=
  (if right then p.1 else p.1-1, if up then p.2 else p.2-1)
def node (f g : ℤ → ℝ) (p : Site) : Point := (f p.1, g p.2)
def square (f g : ℤ → ℝ) (p : Site) : Box ℝ :=
  ⟨⟨f p.1, f (p.1+1)⟩, ⟨g p.2, g (p.2+1)⟩⟩
def mosaic (f g : ℤ → ℝ) (W : Finset Site) : Region :=
  ⋃ i ∈ W, boxSet (square f g i)
def component (P : Region) (x : Point) := closure (connectedComponentIn (interior P) x)
end Lax610153.CellGrid

-- Lax610153.GridIndex
noncomputable section
namespace Lax610153.GridIndex
open Lax610153.CellGrid
open scoped Classical
abbrev Color := Fin 4
def near (x y : Color) := x = y ∨ x + 1 = y ∨ y + 1 = x
def jump (x y : Color) : ℤ :=
  if x = 0 ∧ y = 1 then 1 else if x = 1 ∧ y = 0 then -1 else 0
def hor (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)
def ver (W : Finset Site) (p : Site) := ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)
def edge (W : Finset Site) (u v : Site) :=
  (hor W u ∧ v = east u) ∨ (hor W v ∧ u = east v) ∨
  (ver W u ∧ v = north u) ∨ (ver W v ∧ u = north v)
def circulation (W : Finset Site) (c : Site → Color) : ℤ :=
  let h := fun p => jump (c p) (c (east p))
  let v := fun p => jump (c p) (c (north p))
  ∑ p ∈ W, (h p + v (east p) - h (north p) - v p)
variable {α : Type} (G : α → α → Prop) (fixed : α → Prop) (label c : α → Color)
def compatible := (∀ x, fixed x → c x = label x) ∧
  ∀ x y, G x y → near (c x) (c y) ∧ (¬fixed x → ¬fixed y → c x = c y)
def freeSteps (u v : α) :=
  Relation.ReflTransGen (fun x y => G x y ∧ ¬fixed x ∧ ¬fixed y) u v
def contact (x p : α) :=
  fixed p ∧ ∃ y, freeSteps G fixed x y ∧ G y p
def joined (p q : α) :=
  (fixed p ∧ fixed q ∧ G p q) ∨
    ∃ x, ¬fixed x ∧ contact G fixed x p ∧ contact G fixed x q
end Lax610153.GridIndex

-- Lax610153.PlaneNet
noncomputable section
namespace Lax610153.PlaneNet
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions
open scoped Classical
abbrev Net := Site → Site → Prop
def west (p : Site) : Site := (p.1-1,p.2)
def south (p : Site) : Site := (p.1,p.2-1)
def support (H : Net) : Set Site := {p | ∃ q, H p q}
structure Drawing (H : Net) : Prop where
  sym : ∀ {p q}, H p q → H q p
  unit : ∀ {p q}, H p q → neighbor p q
  fin : (support H).Finite
def evenAt (H : Net) (p : Site) : Prop :=
  (H p (east p) ↔ H p (west p)) ↔ (H p (north p) ↔ H p (south p))
def twoAt (H : Net) (p : Site) : Prop :=
  ∃ a b, a ≠ b ∧ ∀ u, H p u ↔ u = a ∨ u = b
def connected (H : Net) : Prop :=
  ∀ p ∈ support H, ∀ q ∈ support H, Relation.ReflTransGen H p q
def robust (H : Net) : Prop :=
  ∀ v, ∀ p ∈ support H, ∀ q ∈ support H, p ≠ v → q ≠ v →
    Relation.ReflTransGen (fun x y => H x y ∧ x ≠ v ∧ y ≠ v) p q
def cycle (H : Net) : Prop :=
  Drawing H ∧ (support H).Nonempty ∧ connected H ∧ ∀ p ∈ support H, twoAt H p
def lines (f g : ℤ → ℝ) (H : Net) : Region :=
  {z | ∃ p q, H p q ∧ z ∈ Set.uIcc (node f g p) (node f g q)}
def traceNet (f g : ℤ → ℝ) (K : Region) : Net :=
  fun p q => neighbor p q ∧ Set.uIcc (node f g p) (node f g q) ⊆ K
def cross (H : Net) (x y : Site) : Prop :=
  (east x = y ∧ H y (north y)) ∨ (north x = y ∧ H y (east y)) ∨
  (east y = x ∧ H x (north x)) ∨ (north y = x ∧ H x (east x))
def uncut (H : Net) (x y : Site) : Prop := neighbor x y ∧ ¬ cross H x y
def chamber (H : Net) (C : Finset Site) : Prop :=
  C.Nonempty ∧ (∀ p ∈ C, ∀ q ∈ C, Relation.ReflTransGen (uncut H) p q) ∧
  ∀ p ∈ C, ∀ q, uncut H p q → q ∈ C
end Lax610153.PlaneNet

-- Lax610153.GridDescriptions
namespace Lax610153.GridDescriptions
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.PlaneNet Lax610153.DynamicProgram
def scale (n : ℕ) : ℤ := (n:ℤ)+1
def lower (n : ℕ) : ℤ := -(scale n)
def upper (n : ℕ) : ℤ := (2*n:ℤ)*scale n
noncomputable def coord (n : ℕ) (i : ℤ) : ℝ := (i:ℝ) / (scale n:ℝ)
def block (a b : ℤ) : Finset ℤ :=
  (Finset.range (b+1-a).toNat).image fun j : ℕ => a+(j:ℤ)
def cells (n : ℕ) : Finset Site :=
  (block (lower n) (upper n-1)).product (block (lower n) (upper n-1))
def nodes (n : ℕ) : Finset Site :=
  (block (lower n) (upper n)).product (block (lower n) (upper n))
def bit (U : Finset Site) (p : Site) : ℤ := if p ∈ U then 1 else 0
def change (U : Finset Site) (p : Site) : ℤ :=
  (bit U p - bit U (west p)) - (bit U (south p) - bit U (west (south p)))
def count (n : ℕ) (U : Finset Site) : ℕ :=
  ∑ p ∈ nodes n, (change U p).natAbs
def halo (n : ℕ) (R : Box ℕ) : Finset Site :=
  (block ((R.x.lo:ℤ)*scale n-1) ((R.x.hi:ℤ)*scale n)).product
    (block ((R.y.lo:ℤ)*scale n-1) ((R.y.hi:ℤ)*scale n))
def contained {n : ℕ} (R : Fin n → Box ℕ) (U : Finset Site) : Family n :=
  Finset.univ.filter fun i => halo n (R i) ⊆ U
abbrev Code := Finset (Site × ℤ)
def alphabet (n : ℕ) : Code := (nodes n).product (block (-2:ℤ) 2)
def encode (n : ℕ) (U : Finset Site) : Code :=
  ((nodes n).filter fun p => change U p ≠ 0).image fun p => (p,change U p)
def decode (n : ℕ) (D : Code) : Finset Site :=
  (cells n).filter fun p => (∑ e ∈ D, if e.1 ≤ p then e.2 else 0) = 1
def codes (n : ℕ) : ℕ → Finset Code
  | 0 => {∅}
  | j+1 => insert ∅ ((alphabet n).biUnion fun e => (codes n j).image (insert e))
def describe {n : ℕ} (R : Fin n → Box ℕ) (D : Code) : Family n × ℕ :=
  let U := decode n D
  (contained R U, count n U)
def atCost {n : ℕ} (R : Fin n → Box ℕ) (j : ℕ) : Descriptions n :=
  ((codes n j).image (describe R)).filter fun e => e.1 ≠ ∅ ∧ e.2 = j
def enumerate {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ) : Descriptions n :=
  (Finset.range (W+1)).biUnion (atCost R)
end Lax610153.GridDescriptions

-- Lax610153.Computing
namespace Lax610153.Computing
open Lax610153.BitTree
def Bdd {I : Type} (b m : I → ℕ) : Prop := ∃ k : ℕ, ∀ i, m i ≤ (b i)^k
structure Ctx (I : Type) where
  base : I → ℕ
  tape : I → T
  two : ∀ i, 2 ≤ base i
  fits : Bdd base (fun i => size (tape i))
class Data (A : Type) where
  Rep : A → T → Prop
export Data (Rep)
instance : Data T := ⟨Eq⟩
instance : Data Bool := ⟨fun b t => flag b = t⟩
def unary : ℕ → T
  | 0 => .z
  | n+1 => .p .z (unary n)
instance : Data ℕ := ⟨fun n t => unary n = t⟩
instance (n : ℕ) : Data (Fin n) := ⟨fun i t => unary i.val = t⟩
structure Bin where
  val : ℕ
  deriving DecidableEq, Repr
def binary (n : ℕ) : T :=
  if h : n = 0 then .z
  else .p (flag (decide (n%2=1))) (binary (n/2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)
instance : Data Bin := ⟨fun n t => binary n.val = t⟩
instance {A B : Type} [Data A] [Data B] : Data (A × B) :=
  ⟨fun u t => ∃ a b, Rep u.1 a ∧ Rep u.2 b ∧ t = .p a b⟩
def seqCode {A : Type} [Data A] : List A → T → Prop
  | [], t => t = .z
  | a::l, t => ∃ x y, Rep a x ∧ seqCode l y ∧ t = .p x y
instance {A : Type} [Data A] : Data (List A) := ⟨seqCode⟩
instance {A : Type} [Data A] : Data (Finset A) :=
  ⟨fun S t => ∃ l : List A, l.Nodup ∧ (∀ a, a ∈ l ↔ a ∈ S) ∧ seqCode l t⟩
variable {I J : Type} {A : I → Type} [∀ i, Data (A i)]
def Poly (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (c.base i ^ k)
def Small (c : Ctx I) (v : ∀ i, A i) : Prop :=
  ∃ k : ℕ, ∀ i y, Rep (v i) y → size y ≤ c.base i ^ k
structure Ext (c : Ctx I) (d : Ctx J) (r : J → I) : Prop where
  same : ∀ j, d.base j = c.base (r j)
  prev : Poly d (fun j => c.tape (r j))
end Lax610153.Computing
namespace Lax610153.Computing
open Lax610153.BitTree
def Scaled {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (c : Ctx I) (factor : I → ℕ) (v : ∀ i, A i) : Prop :=
  ∃ (p : Prog) (k : ℕ), ∀ i, ∃ y, Rep (v i) y ∧ Eval p (c.tape i) y (factor i * c.base i ^ k)
end Lax610153.Computing
namespace Lax610153.Computing
def TestsEq {I : Type} (c : Ctx I) (A : I → Type)
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x y : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d y → Poly d (fun j => decide (x j = y j))
def Access {I : Type} (c : Ctx I) {A B : I → Type} [∀ i, Data (A i)]
    [∀ i, Data (B i)] (f : ∀ i, A i → B i) : Prop :=
  ∀ {J : Type} {d : Ctx J} {r : J → I} {x : ∀ j, A (r j)},
    Ext c d r → Poly d x → Poly d (fun j => f (r j) (x j))
end Lax610153.Computing

-- Lax610153.CodeLength
namespace Lax610153.CodeLength
open Lax610153.BitTree Lax610153.Computing
class Width (A : Type) where
  len : A → ℕ
export Width (len)
class Sized (A : Type) [Data A] [Width A] : Prop where
  exact_size : ∀ (a : A) (t : T), Rep a t → size t = len a
instance : Width T := ⟨size⟩
instance : Width Bool := ⟨fun b => size (flag b)⟩
instance : Width ℕ := ⟨fun n => 2*n+1⟩
instance (n : ℕ) : Width (Fin n) := ⟨fun i => 2*i.val+1⟩
instance : Width Bin := ⟨fun b => size (binary b.val)⟩
instance {A B : Type} [Width A] [Width B] : Width (A × B) :=
  ⟨fun u => 1 + len u.1 + len u.2⟩
instance {A : Type} [Width A] : Width (List A) :=
  ⟨fun l => 1 + (l.map fun a => 1 + len a).sum⟩
instance {A : Type} [Width A] : Width (Finset A) :=
  ⟨fun S => 1 + ∑ a ∈ S, (1 + len a)⟩
end Lax610153.CodeLength

-- Lax610153.Tabulation
namespace Lax610153.Tabulation
open Finset Lax610153.Definitions Lax610153.DynamicProgram
abbrev Table (n : ℕ) := Finset (Family n × Family n)
variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)
def compress : Descriptions n := (states D).image fun X => (X, cost D X)
def generate : ℕ → ℕ → Finset (Finset (Family n))
  | 0, _ => {∅}
  | k+1, B => insert ∅ (((states D).filter (fun Y => cost D Y ≤ B)).biUnion fun Y =>
      (generate k (B - cost D Y)).image (fun C => insert Y C))
def lookup (T : Table n) (Y : Family n) : Family n :=
  (T.filter (fun p => p.1 = Y)).biUnion Prod.snd
def entry (T : Table n) (X : Family n) : Family n :=
  let children := (generate D (states D).card W).filter (Admissible D W G X)
  best w (X.image (fun i => {i}) ∪ children.image (fun C => C.biUnion (lookup T)))
def table : ℕ → Table n
  | 0 => ∅
  | k+1 =>
    let T := table k
    T ∪ ((states D).filter (fun X => X.card = k+1)).image
      (fun X => (X, entry D W G w T X))
def run : Family n :=
  if n < W then exhaustive G w else entry D W G w (table D W G w (n-1)) univ
end Lax610153.Tabulation

-- Lax610153.Records
namespace Lax610153.Records
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Ranking
def ratFields (x : ℚ) := (decide (x.num < 0), Bin.mk x.num.natAbs, Bin.mk x.den)
instance : Data ℚ := ⟨fun q => Rep (ratFields q)⟩
instance : Width ℚ := ⟨fun q => len (ratFields q)⟩
def boxFields {A : Type} (R : Box A) := (R.x.lo, R.x.hi, R.y.lo, R.y.hi)
instance {A : Type} [Data A] : Data (Box A) := ⟨fun R => Rep (boxFields R)⟩
instance {A : Type} [Width A] : Width (Box A) := ⟨fun R => len (boxFields R)⟩
end Lax610153.Records
namespace Lax610153.Records
open Lax610153.Computing Lax610153.CodeLength Lax610153.Ranking
def keyFields (k : Key) := ((ofLex k).1,ofLex (ofLex k).2)
instance : Data Key := ⟨fun k => Rep (keyFields k)⟩
instance : Width Key := ⟨fun k => len (keyFields k)⟩
end Lax610153.Records

-- Lax610153.Signed
namespace Lax610153.Signed
open Lax610153.Computing Lax610153.CodeLength
def signed (v : ℤ) : Bool × ℕ :=
  (decide (v < 0), v.natAbs)
instance : Data ℤ := ⟨fun v t => Rep (signed v) t⟩
instance : Width ℤ := ⟨fun v => len (signed v)⟩
end Lax610153.Signed

-- Lax610153.CappedWidth
namespace Lax610153.CappedWidth
def cappedMul (cap a b : ℕ) : ℕ :=
  min cap (min cap a * min cap b)
def cappedPow (cap base exponent : ℕ) : ℕ :=
  if zero : exponent = 0 then min cap 1
  else
    let half := cappedPow cap base (exponent / 2)
    let square := cappedMul cap half half
    if exponent % 2 = 0 then square else cappedMul cap square base
termination_by exponent
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)
def cappedWidth (n k : ℕ) : ℕ :=
  let cap := n+1
  let denominator := 64*k
  let m := 16*denominator
  let s := cappedMul cap 40 denominator
  let K := cappedPow cap (cappedMul cap 20 (cappedMul cap (cappedMul cap s s) s)) m
  let C := cappedPow cap (cappedMul cap (cappedMul cap m s) K) 128
  let a := cappedMul cap (cappedMul cap 8 (cappedMul cap C C)) denominator
  cappedPow cap 2 (cappedMul cap 130 a)
end Lax610153.CappedWidth

-- Lax610153.Algorithm
namespace Lax610153.Algorithm
open Lax610153.Definitions Lax610153.Ranking Lax610153.GridDescriptions
open Lax610153.CappedWidth Lax610153.DynamicProgram Lax610153.Tabulation
def rectangles {n : ℕ} (k : ℕ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  let R := rankBox touch B
  let W := cappedWidth n k
  if n < W then exhaustive (graph R) v else run (enumerate R W) W (graph R) v
def approximate {n : ℕ} (ε : ℚ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  rectangles (max 1 ⌈1 / ε⌉₊) touch B v
end Lax610153.Algorithm

-- Lax610153.BoundaryTime
noncomputable section
namespace Lax610153.BoundaryTime
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Definitions
structure Gates where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ab : a < b
  bc : b < c
  cd : c < d
def band (g : Gates) (x : ℝ) : Color :=
  if x < g.a then 3 else if x < g.b then 0 else if x < g.c then 1 else if x < g.d then 2 else 3
def times (W : Finset Site) (τ : Site → ℝ) (t : ℝ) :=
  ∃ x, (∃ y, edge W x y) ∧ τ x = t
def gap (U : ℝ → Prop) (x y : ℝ) :=
  (∀ u, U u → ¬ (x < u ∧ u < y)) ∨ (∀ v, U v → ¬ (v < x ∨ y < v))
def betweenCount (D : Finset ℝ) (x y : ℝ) :=
  (D.filter fun t => min x y < t ∧ t < max x y).card
def outsideCount (D : Finset ℝ) (x y : ℝ) :=
  (D.filter fun t => t < min x y ∨ max x y < t).card
end Lax610153.BoundaryTime

-- Lax610153.SegmentTrees
namespace Lax610153.SegmentTrees
open Lax610153.Definitions Lax610153.Regions Lax610153.Spines Lax610153.Ranking
inductive RegionTree (W : ℕ) : Region → Set Region → Prop
  | leaf (P : Region) (reg : IsRegion P) (budget : sides P ≤ W) : RegionTree W P {P}
  | split (P : Region) (children : Finset Region) (V : Region → Set Region)
      (reg : IsRegion P) (ne : children.Nonempty)
      (cover : (⋃ Q ∈ children, Q) = P)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ W)
      (below : ∀ Q ∈ children, RegionTree W Q (V Q)) :
      RegionTree W P (⋃ Q ∈ children, V Q)
def isolates {ι : Type} (S : ι → Segment) (T : Finset ι) (P : Region) (W : ℕ) :=
  ∃ (V : Set Region) (leaf : ι → Region), RegionTree W P V ∧ Set.InjOn leaf (T : Set ι) ∧
    ∀ i ∈ T, leaf i ∈ V ∧ points (S i) ⊆ interior (leaf i)
def SegmentBound (ι : Type) (B : Box ℝ) (ρ : ℚ) (W : ℕ) :=
  ∀ (S : ι → Segment) (V : Finset ι), Free S V B →
    ∃ T ⊆ V, (1 - ρ) * (V.card : ℚ) ≤ (T.card : ℚ) ∧ isolates S T (boxSet B) W
end Lax610153.SegmentTrees

-- Lax610153.IndexTree
noncomputable section
namespace Lax610153.IndexTree
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.GridIndex
inductive GridTree (f g : ℤ → ℝ) (U : Region → Finset Site)
    (k : ℕ) : Region → Set Region → Prop
  | leaf (P : Region) (reg : IsRegion P) (budget : sides P ≤ k)
      (grid : mosaic f g (U P) = P) : GridTree f g U k P {P}
  | split (P : Region) (children : Finset Region) (V : Region → Set Region)
      (reg : IsRegion P) (ne : children.Nonempty)
      (cover : (⋃ Q ∈ children, Q) = P)
      (apart : (children : Set Region).PairwiseDisjoint interior)
      (budget : sides P + (∑ Q ∈ children, sides Q) ≤ k)
      (grid : mosaic f g (U P) = P)
      (below : ∀ Q ∈ children, GridTree f g U k Q (V Q)) :
      GridTree f g U k P (⋃ Q ∈ children, V Q)
def skeleton {ι : Type} (J : Finset ι) (Y : ι → Finset Site) (p q : Site) :=
  ∃ i ∈ J, edge (Y i) p q
def allShort (G : Site → Site → Prop) (fixed : Site → Prop) (label : Site → Color) :=
  ∀ p q, joined G fixed p q → near (label p) (label q)
end Lax610153.IndexTree

-- Lax610153.LinkChains
noncomputable section
namespace Lax610153.LinkChains
open Lax610153.Definitions
def aligned (a b : Point) := a.1 = b.1 ∨ a.2 = b.2
def axisChain (P : Region) (n : ℕ) (x : ℕ → Point) :=
  ∀ i < n, aligned (x i) (x (i+1)) ∧ Set.uIcc (x i) (x (i+1)) ⊆ P
def simpleChain (n : ℕ) (x : ℕ → Point) :=
  (∀ i < n, x i ≠ x (i+1)) ∧
  ∀ i j, i < j → j < n → ∀ p ∈ Set.uIcc (x i) (x (i+1)),
    p ∈ Set.uIcc (x j) (x (j+1)) → j = i+1 ∧ p = x j
def trace (n : ℕ) (x : ℕ → Point) : Region :=
  {p | ∃ i < n, p ∈ Set.uIcc (x i) (x (i+1))}
def reaches (P : Region) (m : ℕ) (a b : Point) :=
  ∃ n ≤ m, ∃ x, axisChain P n x ∧ x 0 = a ∧ x n = b
end Lax610153.LinkChains

-- Lax610153.Shells
namespace Lax610153.Shells
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.Spines
def coordinates (I : AxisInterval ℝ) : Set ℝ := {I.lo,I.hi,(I.lo+I.hi)/2}
structure ShellFamily {n : ℕ} (R : Fin n → Box ℕ) (S : Family n)
    (F : Region) (Q : Fin n → Box ℝ) : Prop where
  size : ∀ i, proper (Q i)
  encloses : ∀ i, closed (R i) ⊆ interior (boxSet (Q i))
  inside : ∀ i, boxSet (Q i) ⊆ interior F
  separate : (S : Set (Fin n)).PairwiseDisjoint (fun i => boxSet (Q i))
  x : (S : Set (Fin n)).PairwiseDisjoint (fun i => coordinates (Q i).x)
  y : (S : Set (Fin n)).PairwiseDisjoint (fun i => coordinates (Q i).y)
noncomputable def central (Q : Box ℝ) (ok : proper Q) (vertical : Bool) : Segment :=
  if vertical then ⟨true,Q.y.lo,Q.y.hi,(Q.x.lo+Q.x.hi)/2,ok.2⟩
  else ⟨false,Q.x.lo,Q.x.hi,(Q.y.lo+Q.y.hi)/2,ok.1⟩
end Lax610153.Shells

-- Lax610153.AxisWindows
noncomputable section
namespace Lax610153.AxisWindows
open Lax610153.Definitions
variable {n : ℕ}
def consecutive (A : Family n) (key : Fin n → ℝ) (W : Family n) : Prop :=
  W ⊆ A ∧ ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ A, key i ≤ key k → key k ≤ key j → k ∈ W
def straddles (key : Fin n → ℝ) (W : Family n) (k : Fin n) : Prop :=
  ∃ i ∈ W, ∃ j ∈ W, key i ≤ key k ∧ key k ≤ key j
def earlier (key : Fin n → ℝ) (W : Family n) (k : Fin n) : ℕ :=
  (W.filter fun i => key i < key k).card
def active (V : Family n) (lo hi : Fin n → ℝ) (x : ℝ) (after : Bool) : Family n :=
  V.filter fun i => lo i ≤ x ∧ if after then x < hi i else x ≤ hi i
def window (V : Family n) (key lo hi : Fin n → ℝ) (t : ℕ) (W : Family n) :=
  W.card = t ∧ ∃ x, consecutive (active V lo hi x false) key W
def windows (V : Family n) (key lo hi : Fin n → ℝ) (t : ℕ) : Finset (Family n) :=
  open scoped Classical in
  V.powerset.filter (window V key lo hi t)
end Lax610153.AxisWindows

-- Lax610153.ShellWindows
noncomputable section
namespace Lax610153.ShellWindows
open Lax610153.Definitions Lax610153.Ranking Lax610153.AxisWindows
open scoped Classical
variable {n : ℕ}
def perAxis (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ) (v : Bool) : Finset (Family n) :=
  if v then windows V (fun i => (Q i).x.lo) (fun i => (Q i).y.lo) (fun i => (Q i).y.hi) t
  else windows V (fun i => (Q i).y.lo) (fun i => (Q i).x.lo) (fun i => (Q i).x.hi) t
def bad (v : Bool) (b : Fin n → Bool) (W : Family n) :=
  4 * (W.filter fun i => b i = v).card < W.card
def affected (A : Finset (Family n)) (v : Bool) (b : Fin n → Bool) : Family n :=
  (A.filter (bad v b)).biUnion id
def exceptional (Q : Fin n → Box ℝ) (V : Family n) (t : ℕ)
    (k : Fin n → ℤ) (b : Fin n → Bool) : Family n :=
  (V.image k).biUnion fun j =>
    Finset.univ.biUnion fun v =>
      affected (perAxis Q (V.filter fun i => k i = j) t v) v b
end Lax610153.ShellWindows

-- Lax610153.PreparedShells
noncomputable section
namespace Lax610153.PreparedShells
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees Lax610153.ShellWindows
open scoped Classical
variable {n : ℕ}
structure Prepared {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
    (h : ShellFamily R V F Q) (w : Fin n → ℚ) (ρ : ℚ) (budget t : ℕ)
    (k : Fin n → ℤ) (b : Fin n → Bool) (T E : Family n) : Prop where
  dyadic : ∀ i ∈ V, (2 : ℚ) ^ k i ≤ w i ∧ w i < (2 : ℚ) ^ (k i + 1)
  length : 8 ≤ t
  chosen : T ⊆ V
  tree : isolates (fun i => central (Q i) (h.size i) (b i)) T F budget
  kept : (1 - ρ) * (∑ i ∈ V, w i) ≤ ∑ i ∈ T, w i
  errors : E = (V \ T) ∪ exceptional Q V t k b
  sub : E ⊆ V
  loss : (∑ i ∈ E, w i) ≤ 2 * ρ * (∑ i ∈ V, w i)
structure Passage {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
    (h : ShellFamily R V F Q) (b : Fin n → Bool) (T U : Family n) (s : Segment) : Prop where
  sub : U ⊆ V
  meet : ∀ i ∈ V, i ∈ U ↔ (points s ∩ boxSet (Q i)).Nonempty
  span : ∀ i ∈ U, if s.vertical then s.lo ≤ (Q i).y.lo ∧ (Q i).y.hi ≤ s.hi
    else s.lo ≤ (Q i).x.lo ∧ (Q i).x.hi ≤ s.hi
  hits : (T.filter fun i => (points s ∩ points (central (Q i) (h.size i) (b i))).Nonempty).card ≤ 1
end Lax610153.PreparedShells

-- Lax610153.DiskCuts
noncomputable section
namespace Lax610153.DiskCuts
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Spines Lax610153.Shells Lax610153.SegmentTrees
open Lax610153.PreparedShells Lax610153.Dissection
open scoped Classical
variable {n : ℕ} {R : Fin n → Box ℕ} {V : Family n} {F : Region} {Q : Fin n → Box ℝ}
def fresh (V : Family n) (Q : Fin n → Box ℝ) (P : Region) : Family n :=
  V.filter fun i => boxSet (Q i) ⊆ interior P
structure Partition (R : Fin n → Box ℕ) (Q : Fin n → Box ℝ)
    (W cap : ℕ) (P : Region) (X U D : Family n)
    (children : Finset Region) (Y : Region → Family n) : Prop where
  ne : children.Nonempty
  sub : ∀ K ∈ children, K ⊆ P
  cover : ∀ p ∈ P, ∃ K ∈ children, p ∈ K
  apart : (children : Set Region).PairwiseDisjoint interior
  disks : ∀ K ∈ children, IsDisk K
  cost : sides P + (∑ K ∈ children, sides K) ≤ W
  survive : X \ (U \ D) ⊆ children.biUnion Y
  touch : ∀ i ∈ U, ∃ p ∈ boxSet (Q i), ∀ K ∈ children, p ∉ interior K
  current : ∀ K ∈ children, Y K ⊆ X
  next : ∀ K ∈ children,
    ((Y K).card ≤ 1 ∧ Y K ⊆ inside R K) ∨
    ((∀ i ∈ Y K, boxSet (Q i) ⊆ K) ∧ sides K ≤ cap ∧
      (Y K ≠ X ∨ sides K < sides P))
def LocalCuts (h : ShellFamily R V F Q) (b : Fin n → Bool) (T : Family n)
    (B q W : ℕ) : Prop :=
  ∃ cap : ℕ, 8 ≤ cap ∧ cap ≤ W ∧
    ∀ (P : Region) (X : Family n), IsDisk P → P ⊆ F → sides P ≤ cap →
      X ⊆ V → (∀ i ∈ X, boxSet (Q i) ⊆ P) → fresh V Q P ⊆ X →
      2 ≤ X.card →
      ∃ (runs : Finset (Family n)) (U : Family n),
        (runs : Set (Family n)).PairwiseDisjoint id ∧ runs.biUnion id = U ∧
        runs.card ≤ 3*B ∧ U ⊆ fresh V Q P ∧
        (∀ A ∈ runs, ∃ s, Passage h b T A s) ∧
        ∀ D ⊆ U, D.card ≤ q →
          ∃ children Y, Partition R Q W cap P X U D children Y
def DiskCutBound : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ {m : ℕ} {A : Fin m → Box ℕ} {S : Family m}
    {P : Region} {Z : Fin m → Box ℝ}, (∀ i, proper (A i)) → IsFrame A P →
    ∀ (h : ShellFamily A S P Z) (b : Fin m → Bool) (T : Family m), T ⊆ S →
      ∀ (k q : ℕ), 0 < k → isolates (fun i => central (Z i) (h.size i) (b i)) T P k →
        let B := c*k^4
        LocalCuts h b T B q (c*(B+q)^2)
end Lax610153.DiskCuts

-- Lax610153.Guides
noncomputable section
namespace Lax610153.Guides
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.DiskCuts Lax610153.LinkChains Lax610153.GridIndex
open scoped Classical
variable {n : ℕ}
def freePart (P : Region) (X : Family n) (Q : Fin n → Box ℝ) : Region :=
  P \ ⋃ i ∈ X, interior (boxSet (Q i))
def marked (P : Region) (V : Family n) (Q : Fin n → Box ℝ) : Region :=
  frontier P ∪ ⋃ i ∈ V \ fresh V Q P, boxSet (Q i)
structure Guide (P : Region) (V X : Family n) (Q : Fin n → Box ℝ) (y : Point → Point) : Prop where
  onBoundary : ∀ p ∈ frontier P, y p = p
  target : ∀ p ∈ P ∩ marked P V Q, y p ∈ frontier P
  approach : ∀ p ∈ freePart P X Q ∩ marked P V Q, reaches (freePart P X Q) 4 p (y p)
  shell : ∀ i ∈ X, ∀ p ∈ boxSet (Q i) ∩ marked P V Q, y p ∈ boxSet (Q i)
def shortRoutes (P : Region) (X : Family n) (Q : Fin n → Box ℝ) (c : Point → Color) : Prop :=
  ∀ p ∈ frontier P, ∀ q ∈ frontier P, reaches (freePart P X Q) 10 p q → near (c p) (c q)
end Lax610153.Guides

-- Lax610153.GridNetwork
noncomputable section
namespace Lax610153.GridNetwork
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.Spines Lax610153.LinkChains
open scoped Classical
def usesAxes (X Y : Finset ℤ) (u v : Site) :=
  (u.1 = v.1 ∧ u.1 ∈ X) ∨ (u.2 = v.2 ∧ u.2 ∈ Y)
def sparse {ι : Type} (S : ι → Segment) (T : Finset ι) (A : Region) :=
  (T.filter fun i => (A ∩ points (S i)).Nonempty).card ≤ 1
structure Network {ι : Type} (f g : ℤ → ℝ) (W : Finset Site)
    (S : ι → Segment) (T : Finset ι) (k : ℕ)
    (G : Site → Site → Prop) : Prop where
  sym : ∀ x y, G x y → G y x
  cells : ∀ x y, G x y → ∃ A ⊆ W, edge A x y
  support : ∃ (X Y : Finset ℤ) (Z : Region), X.card ≤ k+3 ∧ Y.card ≤ k+3 ∧ sparse S T Z ∧
    ∀ x y, G x y → ¬edge W x y → usesAxes X Y x y ∧ Set.uIcc (node f g x) (node f g y) ⊆ Z
def cellClose (W : Finset Site) (fixed : Site → Prop) (label : Site → Color) :=
  ∀ p ∈ W, fixed p → fixed (east p) → fixed (east (north p)) → fixed (north p) →
    near (label p) (label (east (north p))) ∨ near (label (east p)) (label (north p))
def boundedWalk {ι : Type} (S : ι → Segment) (T : Finset ι) (P A : Region)
    (n : ℕ) (x : ℕ → Point) :=
  axisChain P n x ∧
  (∀ i < n, sparse S T (Set.uIcc (x i) (x (i+1))) ∧
    Disjoint (Set.uIcc (x i) (x (i+1)) \ {x i,x (i+1)}) A) ∧
  ∀ i, 0 < i → i < n → x i ∉ A
end Lax610153.GridNetwork

-- Lax610153.Pieces
namespace Lax610153.Pieces
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Patterns Lax610153.Sweeps Lax610153.Shapes Lax610153.Sectors
def Covers (K : Region) (A : Finset Segment) : Prop :=
  (∀ z ∈ K, ∃ s ∈ A, z ∈ points s) ∧
  ∀ s ∈ A, ∀ t ∈ Set.Ioo s.lo s.hi, along s t ∈ K
def small (K : Region) : Prop := ∃ A : Finset Segment, A.card ≤ 2 ∧ Covers K A
def crossCut (v : Bool) (l r b t s : ℝ) : Region :=
  {z | coord z v ∈ Set.Ioo l r ∧ coord z (!v) = s ∧ s ∈ Set.Ioo b t}
def moving (o : Point) (a : Dir) (l r : Point) (f : ℝ ≃o ℝ) (t : ℝ) : Region :=
  chart o a ⁻¹' cut l r (window l r f t)
end Lax610153.Pieces

-- Lax610153.Copies
namespace Lax610153.Copies
open Lax610153.Transfer Lax610153.Schedules Lax610153.Groups
open Lax610153.Extensions Lax610153.Definitions Lax610153.Pieces
abbrev Copy := Entry × ℝ
def graphOf (Z : Set (Entry × Entry)) (H : Entry × Entry → Set ℝ)
    (old new : Entry → ℝ → ℝ) (x y : Copy) : Prop :=
  (x.1,y.1) ∈ Z ∧ ∃ t ∈ H (x.1,y.1), old x.1 t = x.2 ∧ new y.1 t = y.2
def PartialMatching {α : Type} (R : α → α → Prop) : Prop :=
  (∀ x y z, R x y → R x z → y = z) ∧ (∀ x y z, R y x → R z x → y = z)
def position (x : Copy) : Set Cell × ℝ := (x.1.1,x.2)
def Coherent (R : Copy → Copy → Prop) : Prop :=
  ∀ x y z w, R x y → R z w → position y = position w → position x = position z
structure Timed (M : Set Rod) (E : Set Stroke) (U : Set (Set Cell)) (P : Set Cell → Set Rod)
    (times : Set Cell → Stroke → ℝ) (read : Entry → ℝ → ℝ)
    (cuts : Set Cell → ℝ → Region) : Prop where
  schedule : ∀ C ∈ U, Schedule M E C (P C) (times C) (fun i => read (C,i)) (cuts C)
  pieces : ∀ C ∈ U, ∀ t, small (cuts C t)
end Lax610153.Copies

-- Lax610153.Provisional
namespace Lax610153.Provisional
open Lax610153.Definitions Lax610153.Groups Lax610153.Panels Lax610153.Sectors
open Lax610153.Shapes Lax610153.ChainShapes Lax610153.Spines Lax610153.Extensions
open Lax610153.Schedules Lax610153.Sweeps Lax610153.Pieces Lax610153.Mixed
open Lax610153.Combs Lax610153.Copies Lax610153.Transfer Lax610153.PanelLemma
open Lax610153.Orders Lax610153.Patterns Lax610153.Atlas Lax610153.Regions
def Realizes (M : Set Rod) (E : Set Stroke) (C : Set Cell) (L : Cell → Labels)
    (time : Stroke → ℝ) (read : Rod → ℝ → ℝ) (cuts : ℝ → Region) : Prop :=
  (∃ R, C = {R} ∧ carried M E C = ∅ ∧ cuts = crossCut true R.x.lo R.x.hi R.y.lo R.y.hi) ∨
  (∃ v l r b t, Straight C L v l r b t ∧ time = (fun w => w.tip.rod.bar.level) ∧
    read = (fun _ => id) ∧ cuts = crossCut v l r b t) ∨
  (∃ o a l r, ∃ f : ℝ ≃o ℝ, Bent C L o a l r ∧ 0 < l.1 ∧ 0 < l.2 ∧
    (∀ R ∈ C, ∀ v x, axisOf M (labelsOf (L R)) v x → x = coord o v) ∧
    formulas f ∧ piecewise f ∧ (∀ w ∈ carried M E C,
      passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)) ∧
    time = (fun w => event f (sideOf w) (baseCoord o a w)) ∧
    read = clock o a f ∧ cuts = moving o a l r f)
def CutBound {ι : Type} (S : ι → Segment) (A : Finset ι) (d : ℕ) (K : Region) : Prop :=
  ∃ G : Finset Segment, G.card ≤ 2 ∧ Covers K G ∧
    ∑ s ∈ G, (contacts S A s).card ≤ 12 * (d + 2)
structure Stage {ι : Type} (S : ι → Segment) (d : ℕ) (q : State ι) (B : Cell)
    (D M : Set Rod) (E : Set Stroke) (F : Finset Cell) (L : Cell → Labels)
    (U : Set (Set Cell)) (P : Set Cell → Set Rod) (times : Set Cell → Stroke → ℝ)
    (read : Entry → ℝ → ℝ) (cuts : Set Cell → ℝ → Region) : Prop where
  plan : Plan B D M E F L
  panels : PanelTiling B D M E F U P
  timed : Timed M E U P times read cuts
  shapes : ∀ C ∈ U, Realizes M E C L (times C) (fun i => read (C,i)) (cuts C)
  boundary : ∀ C ∈ U, ∀ s : Segment, points s ⊆ frontier (area C) →
    (contacts S q.free s).card ≤ 4 * (d + 2)
  across : ∀ C ∈ U, ∀ t, CutBound S q.free d (cuts C t)
end Lax610153.Provisional

-- Lax610153.Transport
namespace Lax610153.Transport
open Lax610153.Transfer Lax610153.Schedules Lax610153.Copies
open Lax610153.Sweeps Lax610153.Extensions Lax610153.Groups
open Lax610153.Panels Lax610153.Arms
def Live (Z : Set (Entry × Entry)) (H : Entry × Entry → Set ℝ) : Set (Entry × Entry) :=
  {z ∈ Z | (H z).Nonempty}
def Correspondence (f g : ℝ → ℝ) (H : Set ℝ) : Prop :=
  ∃ k : ℝ → ℝ, Clock k ∧ piecewise k ∧ (∀ t, k (f t) = g t) ∧
    Set.BijOn k (f '' H) (g '' H) ∧
    (H = ∅ ∨ ∃ a b c d : ℝ, a ≤ b ∧ c ≤ d ∧ f '' H = Set.Icc a b ∧ g '' H = Set.Icc c d)
structure CopyTransfer (M : Set Rod) (E E' : Set Stroke) (U V : Set (Set Cell))
    (P P' : Set Cell → Set Rod) (times times' : Set Cell → Stroke → ℝ)
    (read read' : Entry → ℝ → ℝ) (H : Entry × Entry → Set ℝ) : Prop where
  finite : (overlaps U P V P').Finite
  count : (overlaps U P V P').ncard ≤ 2 * U.ncard + 2 * V.ncard
  hull : ∀ z ∈ overlaps U P V P', Hull (sites M E z) (H z) ∧ H z ⊆ common z
  disjoint : ∀ z ∈ overlaps U P V P', ∀ y ∈ overlaps U P V P',
    physical z.1 = physical y.1 → z ≠ y → Disjoint (H z) (H y)
  maps : ∀ z ∈ overlaps U P V P', Correspondence (read z.1) (read' z.2) (H z)
  matching : PartialMatching (graphOf (overlaps U P V P') H read read')
  actual : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    ∀ C ∈ U, ∀ K ∈ V, supported w.tip x (area C) → supported w.tip x (area K) →
    ∃ v ∈ E', v.tip = w.tip ∧ ∃ i ∈ P C, i ∈ P' K ∧ i.label = w.tip.rod.label ∧
      graphOf (overlaps U P V P') H read read' ((C,i),times C w) ((K,i),times' K v)
end Lax610153.Transport

-- Lax610153.Slices
namespace Lax610153.Slices
open Lax610153.Definitions Lax610153.Extensions Lax610153.Sectors
open Lax610153.Arms Lax610153.Shapes Lax610153.Patterns Lax610153.Sweeps
open Lax610153.Schedules Lax610153.Pieces
inductive Motion
| flat (v : Bool) (l r b t : ℝ)
| bent (o : Point) (a : Dir) (l r : Point) (f : ℝ ≃o ℝ)
namespace Motion
def valid : Motion → Prop
| flat _ l r b t => l < r ∧ b ≤ t
| bent _ _ l r f => l ≤ r ∧ 0 < l.1 ∧ 0 < l.2 ∧ formulas f
noncomputable def region : Motion → Region
| flat v l r b t => if b < t then slab v l r b t else ∅
| bent o a l r _ => chart o a ⁻¹' band l r
noncomputable def part : Motion → ℝ → ℝ → Motion
| flat v l r b t, s, u => flat v l r (clip b t s) (clip b t u)
| bent o a l r f, s, u => bent o a (window l r f s) (window l r f u) f
noncomputable def time : Motion → Stroke → ℝ
| flat _ _ _ _ _, w => w.tip.rod.bar.level
| bent o a _ _ f, w => event f (sideOf w) (baseCoord o a w)
noncomputable def readPort : Motion → Rod → ℝ → ℝ
| flat _ _ _ _ _ => fun _ => id
| bent o a _ _ f => clock o a f
noncomputable def cutAt : Motion → ℝ → Region
| flat v l r b t => crossCut v l r b t
| bent o a l r f => moving o a l r f
def fits : Motion → Stroke → ℝ → Prop
| flat v l r b t, w, x => sideOf w = !v ∧ b < t ∧ arm w.tip x ⊆ interior (slab v l r b t)
| bent o a l r f, w, x =>
  x = coord o (!sideOf w) ∧ w.tip.high = sign a (!sideOf w) ∧
  baseCoord o a w ∈ Set.Ioo (coord l (sideOf w)) (coord r (sideOf w)) ∧
  0 < tipHeight o a w ∧ tipHeight o a w < coord r (!sideOf w) ∧
  chart o a '' arm w.tip x = stick (sideOf w) (baseCoord o a w) (tipHeight o a w) ∧
  passes f (sideOf w) (baseCoord o a w) (tipHeight o a w)
end Motion
end Lax610153.Slices

-- Lax610153.Predecessor
namespace Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
structure Source (B : Cell) where
  D : Set Rod
  M : Set Rod
  E : Set Stroke
  F : Finset Cell
  L : Cell → Labels
  U : Set (Set Cell)
  P : Set Cell → Set Rod
  m : Set Cell → Motion
  plan : Plan B D M E F L
  finite : U.Finite
  inside : ∀ C ∈ U, area C ⊆ boxSet B
  cover : ∀ p ∈ boxSet B, ∃ C ∈ U, p ∈ area C
  apart : U.PairwiseDisjoint (fun C => interior (area C))
  clear : ∀ C ∈ U, Disjoint (interior (area C)) (drawing M)
  portCount : ∀ C ∈ U, (P C).Finite ∧ (P C).ncard ≤ 2
  portData : ∀ C ∈ U, ∀ i ∈ P C, i ∈ M ∧ ∃ l r, l < r ∧ port C i = Set.Icc l r
  separate : ∀ z y, z ∈ entries U P → y ∈ entries U P → physical z = physical y →
    z ≠ y → Disjoint (interior (port z.1 z.2)) (interior (port y.1 y.2))
  bases : ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    ∀ C ∈ U, supported w.tip x (area C) →
      ∃ i ∈ P C, i.label = w.tip.rod.label ∧ w.tip.rod.bar.level ∈ interior (port C i) ∧
        physical (C,i) = (i,w.tip.high)
  timed : Timed M E U P (fun C => (m C).time) (fun z => (m z.1).readPort z.2)
    (fun C => (m C).cutAt)
  valid : ∀ C ∈ U, (m C).valid
  region : ∀ C ∈ U, (m C).region = area C
  fits : ∀ C ∈ U, ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    supported w.tip x (area C) → (m C).fits w x
noncomputable def priorReading {B : Cell} (A : Source B) (z : Entry) :=
  (A.m z.1).readPort z.2
noncomputable def previousSize {B : Cell} (A : Source B) :=
  A.U.ncard + (missed A.M A.E A.U).ncard
end Lax610153.Predecessor

-- Lax610153.Subdivision
namespace Lax610153.Subdivision
open Lax610153.Predecessor
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines
open Lax610153.Shapes Lax610153.ChainShapes
open Lax610153.Tiling Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Groups Lax610153.Patterns Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks Lax610153.Arms Lax610153.Fragments Lax610153.Ports Lax610153.PanelLemma Lax610153.Combs
open Lax610153.Sweeps Lax610153.Schedules Lax610153.Transfer
open Lax610153.Pieces
open Lax610153.Copies Lax610153.Provisional
open Lax610153.Transport
open Lax610153.Slices
structure Layout (B : Cell) where
  D : Set Rod
  M : Set Rod
  E : Set Stroke
  F : Finset Cell
  L : Cell → Labels
  U : Set (Set Cell)
  P : Set Cell → Set Rod
  m : Set Cell → Motion
  plan : Plan B D M E F L
  til : PanelTiling B D M E F U P
  timed : Timed M E U P (fun C => (m C).time) (fun z => (m z.1).readPort z.2)
    (fun C => (m C).cutAt)
  valid : ∀ C ∈ U, (m C).valid
  region : ∀ C ∈ U, (m C).region = area C
  fits : ∀ C ∈ U, ∀ w ∈ E, w.tip.rod ∉ M → ∀ x, AtBase M w.tip.rod x →
    supported w.tip x (area C) → (m C).fits w x
  realizes : ∀ C ∈ U, Realizes M E C L (m C).time (m C).readPort (m C).cutAt
variable {B : Cell}
abbrev Slot := ℝ × ℝ
noncomputable def reading (A : Layout B) (z : Entry) := (A.m z.1).readPort z.2
def holds (N : Layout B) (K : Set Cell) (s : Slot) : Set Stroke :=
  {w ∈ carried N.M N.E K | (N.m K).time w ∈ Set.Ioo s.1 s.2}
noncomputable def slice (N : Layout B) (K : Set Cell) (s : Slot) :=
  (N.m K).part s.1 s.2
def past (A : Source B) (C : Set Cell) (w : Stroke) : Prop :=
  ∃ u ∈ carried A.M A.E C, u.tip = w.tip
def fromPort (A : Source B) (N : Layout B) (K : Set Cell) (s : Slot) (i : Rod) (C : Set Cell) : Prop :=
  i ∈ N.P K ∧ C ∈ A.U ∧ ∃ w ∈ holds N K s, i.label = w.tip.rod.label ∧ past A C w
def oldMiss (A : Source B) (N : Layout B) (w : Stroke) : Prop :=
  w ∈ N.E ∧ ∃ u ∈ missed A.M A.E A.U, u.tip = w.tip
structure Partition (A : Source B) (N : Layout B) (K : Set Cell) (I : Set Slot) : Prop where
  finite : I.Finite
  ordered : ∀ s ∈ I, s.1 < s.2
  separate : ∀ s ∈ I, ∀ t ∈ I, s ≠ t → s.2 ≤ t.1 ∨ t.2 ≤ s.1
  cover : (⋃ s ∈ I, (slice N K s).region) = area K
  events : ∀ w ∈ carried N.M N.E K, ∃ s ∈ I, w ∈ holds N K s
  single : ∀ s ∈ I, ∀ i C Q, fromPort A N K s i C → fromPort A N K s i Q → C = Q
  isolate : ∀ s ∈ I, ∀ w ∈ holds N K s, oldMiss A N w → ∀ v ∈ holds N K s, w = v
structure Overlay (A : Source B) (N : Layout B) (H : Entry × Entry → Set ℝ) : Prop where
  finite : (overlaps A.U A.P N.U N.P).Finite
  count : (overlaps A.U A.P N.U N.P).ncard ≤ 2 * A.U.ncard + 2 * N.U.ncard
  hull : ∀ z ∈ overlaps A.U A.P N.U N.P, Hull (sites A.M A.E z) (H z) ∧ H z ⊆ common z
  disjoint : ∀ z ∈ overlaps A.U A.P N.U N.P, ∀ y ∈ overlaps A.U A.P N.U N.P,
    physical z.1 = physical y.1 → z ≠ y → Disjoint (H z) (H y)
  maps : ∀ z ∈ overlaps A.U A.P N.U N.P, Correspondence (priorReading A z.1) (reading N z.2) (H z)
end Lax610153.Subdivision

-- Lax610153.SearchCounts
namespace Lax610153.SearchCounts
open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.GridDescriptions Lax610153.Tabulation Lax610153.CappedWidth
def codeTree (n : ℕ) : ℕ → Finset Code × ℕ
  | 0 => ({∅},1)
  | j+1 =>
    let prior := codeTree n j
    (insert ∅ ((alphabet n).biUnion fun e => prior.1.image (insert e)),
      1 + (alphabet n).card * prior.2)
variable {n : ℕ} (R : Fin n → Box ℕ) (D : Descriptions n) (W : ℕ)
  (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n → ℚ)
def tests (j : ℕ) : Descriptions n × ℕ :=
  let c := codeTree n j
  (((c.1.image (describe R)).filter fun e => e.1 ≠ ∅ ∧ e.2 = j),c.2+c.1.card)
def listing : Descriptions n × ℕ :=
  ((Finset.range (W+1)).biUnion (fun j => (tests R j).1),
    ∑ j ∈ Finset.range (W+1), (tests R j).2)
def childTree : ℕ → ℕ → Finset (Finset (Family n)) × ℕ
  | 0, _ => ({∅},1)
  | k+1, B =>
    let S := (states D).filter (fun Y => cost D Y ≤ B)
    let next := fun Y => childTree k (B-cost D Y)
    (insert ∅ (S.biUnion fun Y => (next Y).1.image (insert Y)),
      1 + ∑ Y ∈ S, (next Y).2)
def fill (T : Table n) (X : Family n) : Family n × ℕ :=
  let candidates := childTree D (states D).card W
  let children := candidates.1.filter (Admissible D W G X)
  (best v (X.image (fun i => {i}) ∪ children.image (fun C => C.biUnion (lookup T))),
    candidates.2)
def layers : ℕ → Table n × ℕ
  | 0 => (∅,0)
  | k+1 =>
    let prev := layers k
    let S := (states D).filter (fun X => X.card = k+1)
    let row := fill D W G v prev.1
    (prev.1 ∪ S.image (fun X => (X,(row X).1)),prev.2 + ∑ X ∈ S, (row X).2)
def search (k : ℕ) (touch : Bool) (B : Fin n → Box ℚ) : Family n × ℕ :=
  let boxes := rankBox touch B
  let budget := cappedWidth n k
  let H := graph boxes
  if n < budget then (exhaustive H v, (Finset.univ : Family n).powerset.card)
  else
    let listed := listing boxes budget
    let rows := layers listed.1 budget H v (n-1)
    let root := fill listed.1 budget H v rows.1 Finset.univ
    (root.1,listed.2 + rows.2 + root.2)
end Lax610153.SearchCounts

-- Lax610153.Mask
namespace Lax610153.Mask
open Lax610153.Definitions
def subset (n m : ℕ) : Family n :=
  Finset.univ.filter fun i => m.testBit i.val
end Lax610153.Mask

-- Lax610153.WeightedAlgorithm
namespace Lax610153.WeightedAlgorithm
open Lax610153.Definitions Lax610153.Ranking Lax610153.Algorithm
def commonDen {n : ℕ} (v : Fin n → ℚ) : ℕ := ∏ i, (v i).den
def integral {n : ℕ} (v : Fin n → ℚ) : Vector ℤ n :=
  let M : ℚ := commonDen v
  Vector.ofFn fun i => (M * v i).num
def cleared {n : ℕ} (v : Fin n → ℚ) : Fin n → ℚ :=
  let u := integral v
  fun i => (u.get i : ℚ)
def independentSet {n : ℕ} (ε : ℚ) (touch : Bool) (B : Fin n → Box ℚ)
    (v : Fin n → ℚ) : Family n :=
  approximate ε touch B (cleared v)
end Lax610153.WeightedAlgorithm

-- Lax610153.BinaryTime
namespace Lax610153.BinaryTime
open Lax610153.BitTree Lax610153.Computing Lax610153.Ranking
def encodeRat (x : ℚ) : T :=
  .p (flag (decide (x.num < 0))) (.p (binary x.num.natAbs) (binary x.den))
def encodeBox (b : Box ℚ) : T :=
  .p (encodeRat b.x.lo) (.p (encodeRat b.x.hi) (.p (encodeRat b.y.lo) (encodeRat b.y.hi)))
def encodeRows : List (Box ℚ × ℚ) → T
  | [] => .z
  | (b,x)::rest => .p (.p (encodeBox b) (encodeRat x)) (encodeRows rest)
def ratBits (x : ℚ) := 1 + (Nat.log 2 x.num.natAbs + 1) + (Nat.log 2 x.den + 1)
def rowBits (p : Box ℚ × ℚ) :=
  ratBits p.1.x.lo + ratBits p.1.x.hi + ratBits p.1.y.lo + ratBits p.1.y.hi + ratBits p.2
variable {n : ℕ}
def input (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ) : T :=
  .p (unary n) (.p (flag a) (.p (encodeRat ε) (encodeRows (List.ofFn fun i => (B i,v i)))))
def inputLength (ε : ℚ) (B : Fin n → Box ℚ) (v : Fin n → ℚ) : ℕ :=
  1 + n + ratBits ε + ((List.ofFn fun i => (B i,v i)).map rowBits).sum
end Lax610153.BinaryTime
namespace Lax610153.BinaryTime
open Lax610153.BitTree Lax610153.BitStacks Lax610153.Computing
open Lax610153.Definitions Lax610153.Dissection Lax610153.WeightedAlgorithm
open Lax610153.Ranking Lax263307.WeightedIndependentSet
def accuracy (ε : ℚ) := max 1 ⌈1 / ε⌉₊
def allowance (d n W N : ℕ) :=
  (if n < W then 2 ^ n else n ^ (d * W)) * (N+2)^d
def BinaryTimeTheorem : Prop :=
  ∃ (p : Code) (d : ℕ), 0 < d ∧
    ∀ {n : ℕ} (ε : ℚ) (a : Bool) (B : Fin n → Box ℚ) (v : Fin n → ℚ),
    0 < ε → (∀ i, proper (B i)) → (∀ i, 0 ≤ v i) →
    let S := independentSet ε a B v
    let W := width (accuracy ε)
    let N := inputLength ε B v
    ∃ (out : T) (t : ℕ), Rep S out ∧
      Runs p (initial (bits (input ε a B v))) (initial (bits out)) t ∧
      t ≤ allowance d n W N ∧
      (2 ≤ n → t ≤ n ^ (d * W) * (N+2)^d) ∧
      Independent a B S ∧
      ∀ U : Family n, Independent a B U → (1-ε)*weight v U ≤ weight v S
end Lax610153.BinaryTime
namespace Lax610153.BinaryTime
open Lax610153.Ranking Lax610153.Definitions Lax610153.Dissection
def scans (n W : ℕ) := if n < W then 2 ^ n else 1
def base (n W N : ℕ) := (if n < W then 1 else n ^ W) * (N+2)
structure Instance where
  n : ℕ
  error : ℚ
  touch : Bool
  boxes : Fin n → Box ℚ
  weights : Fin n → ℚ
  positive : 0 < error
  valid : ∀ i, proper (boxes i)
  nonnegative : ∀ i, 0 ≤ weights i
def Instance.budget (i : Instance) := width (accuracy i.error)
def Instance.length (i : Instance) := inputLength i.error i.boxes i.weights
def Instance.tape (i : Instance) := input i.error i.touch i.boxes i.weights
end Lax610153.BinaryTime

-- Lax610153Proofs.StackScan
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
private def direction (right : Bool) : Stack :=
  if right then .right else .left
private def shelf (right : Bool) (main output other count : List Bool) : Config :=
  if right then mkStackConfig main other output count else mkStackConfig main output other count
@[local simp] private theorem shelf_main (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .main = m := by
  cases right <;> rfl
@[local simp] private theorem shelf_dest (right : Bool) (m o a c : List Bool) :
    shelf right m o a c (direction right) = o := by
  cases right <;> rfl
@[local simp] private theorem shelf_count (right : Bool) (m o a c : List Bool) :
    shelf right m o a c .count = c := by
  cases right <;> rfl
@[local simp] private theorem shelf_set_main (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .main v = shelf right v o a c := by
  funext q
  cases right <;> cases q <;> rfl
@[local simp] private theorem shelf_set_dest (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set (direction right) v = shelf right m v a c := by
  funext q
  cases right <;> cases q <;> rfl
@[local simp] private theorem shelf_set_count (right : Bool) (m o a c v : List Bool) :
    (shelf right m o a c).set .count v = shelf right m o a v := by
  funext q
  cases right <;> cases q <;> rfl

private theorem push_count (right : Bool) (m o a c : List Bool) :
    Runs (.push .count true) (shelf right m o a c) (shelf right m o a (true :: c)) 1 := by
  simpa using Runs.push (shelf right m o a c) .count true
private theorem move_main (right b : Bool) (m o a c : List Bool) :
    Runs (moveBit .main (direction right) b) (shelf right (b :: m) o a c)
      (shelf right m (b :: o) a c) 2 := by
  have pop : Runs (.pop .main) (shelf right (b :: m) o a c) (shelf right m o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a c) (r := .main)
      (b := b) (rest := m) (shelf_main ..))
  have push : Runs (.push (direction right) b) (shelf right m o a c)
      (shelf right m (b :: o) a c) 1 := by
    simpa using Runs.push (shelf right m o a c) (direction right) b
  exact Runs.seq pop push
private theorem scan_step (right b : Bool) (m o a c : List Bool) :
    Runs (scanStep (direction right)) (shelf right (b :: m) o a (true :: c))
      (shelf right m (b :: o) a (if b then true :: true :: c else c))
      (if b then 6 else 4) := by
  have pop : Runs (.pop .count) (shelf right (b :: m) o a (true :: c))
      (shelf right (b :: m) o a c) 1 := by
    simpa using (Runs.pop (s := shelf right (b :: m) o a (true :: c)) (r := .count)
      (b := true) (rest := c) (shelf_count ..))
  have test : Test.check .topTrue (shelf right (b :: m) o a c .main) = b := by
    simp [Test.check]
  have move := move_main right b m o a c
  cases b with
  | false => exact Runs.seq pop (Runs.no test move)
  | true =>
    exact Runs.seq pop (Runs.yes test
      (Runs.seq move (Runs.seq (push_count right m (true :: o) a c)
        (push_count right m (true :: o) a (true :: c)))))
private def pendingSize : List T → ℕ
  | [] => 0
  | x :: xs => size x + pendingSize xs
private theorem scan_pending (right : Bool) (pending : List T) (m o a : List Bool) :
    ∃ t ≤ 7 * pendingSize pending + 1,
      Runs (.iterate .skip .count .nonempty (scanStep (direction right)))
        (shelf right (pending.flatMap bits ++ m) o a (List.replicate pending.length true))
        (shelf right m ((pending.flatMap bits).reverse ++ o) a []) t := by
  cases pending with
  | nil =>
    refine ⟨1, by simp [pendingSize], Runs.stop (Runs.skip _) ?_⟩
    simp [Test.check]
  | cons x xs =>
    have test : Test.check .nonempty
        (shelf right ((x :: xs).flatMap bits ++ m) o a
          (List.replicate (x :: xs).length true) .count) = true := by
      simp [List.replicate_succ, Test.check]
    cases x with
    | z =>
      obtain ⟨t, bound, run⟩ := scan_pending right xs m (false :: o) a
      have step := scan_step right false (xs.flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨4 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size]
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.append_assoc]
        using Runs.more (Runs.skip _) test step run
    | p x y =>
      obtain ⟨t, bound, run⟩ := scan_pending right (x :: y :: xs) m (true :: o) a
      have step := scan_step right true ((x :: y :: xs).flatMap bits ++ m) o a
        (List.replicate xs.length true)
      refine ⟨6 + t + 1, ?_, ?_⟩
      · simp only [pendingSize, size] at bound ⊢
        omega
      simpa [bits, List.replicate_succ, List.reverse_cons, List.reverse_append, List.append_assoc]
        using Runs.more (Runs.skip _) test
          (by simpa [bits, List.replicate_succ, List.append_assoc] using step) run
termination_by pendingSize pending
decreasing_by all_goals (simp only [pendingSize, size]; omega)
private theorem scan_one (right : Bool) (x : T) (tail output other : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan (direction right)) (shelf right (bits x ++ tail) output other [])
        (shelf right tail ((bits x).reverse ++ output) other []) t := by
  obtain ⟨t, bound, run⟩ := scan_pending right [x] tail output other
  refine ⟨1+t, ?_, ?_⟩
  · simp [pendingSize] at bound
    omega
  exact Runs.seq (push_count right (bits x ++ tail) output other []) (by simpa using run)
theorem stack_scan_left (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .left) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail ((bits x).reverse ++ l) r []) t :=
  scan_one false x tail l r
theorem stack_scan_right (x : T) (tail l r : List Bool) :
    ∃ t ≤ 7 * size x + 2,
      Runs (scan .right) (mkStackConfig (bits x ++ tail) l r [])
        (mkStackConfig tail l ((bits x).reverse ++ r) []) t :=
  scan_one true x tail r l
end Lax610153Proofs

-- Lax610153Proofs.StackAccess
namespace Lax610153Proofs
open Lax610153.BitStacks
@[simp] theorem stack_set_same (s : Config) (r : Stack) (x : List Bool) : s.set r x r = x := by
  simp [Config.set]
@[simp] theorem stack_set_other (s : Config) (r q : Stack) (x : List Bool) (ne : q ≠ r) :
    s.set r x q = s q := by
  simp [Config.set, ne]
end Lax610153Proofs

-- Lax610153Proofs.StackTransfers
namespace Lax610153Proofs
open Lax610153.BitStacks
private theorem stack_set_empty (s : Config) {r : Stack} (empty : s r = []) :
    s.set r [] = s := by
  funext q
  by_cases eq : q = r
  · subst q
    simpa using empty.symm
  · simp [eq]
private theorem stack_set_twice (s : Config) (r : Stack) (x y : List Bool) :
    (s.set r x).set r y = s.set r y := by
  funext q
  by_cases eq : q = r <;> simp [Config.set, eq]
@[simp] theorem stack_set_main (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .main x = mkStackConfig x l r c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_left (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .left x = mkStackConfig m x r c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_right (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .right x = mkStackConfig m l x c := by
  funext q
  cases q <;> rfl
@[simp] theorem stack_set_count (m l r c x : List Bool) :
    (mkStackConfig m l r c).set .count x = mkStackConfig m l r x := by
  funext q
  cases q <;> rfl
theorem stack_clear (r : Stack) (a : List Bool) (s : Config) (value : s r = a) :
    Runs (clear r) s (s.set r []) (2*a.length+1) := by
  induction a generalizing s with
  | nil =>
    rw [stack_set_empty s value]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    have next := ih (s.set r rest) (stack_set_same _ _ _)
    rw [stack_set_twice] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) (.pop value) next
    have time : 2*(b :: rest).length+1 = 0+1+(2*rest.length+1)+1 := by simp; omega
    simpa only [clear, time] using run
private theorem stack_move (src dest : Stack) (s : Config) (rest : List Bool)
    (b : Bool) (value : s src = b :: rest) :
    Runs (moveBit src dest b) s ((s.set src rest).set dest (b :: (s.set src rest) dest)) 2 :=
  .seq (.pop value) (.push _ _ _)
theorem stack_flip (src dest : Stack) (ne : src ≠ dest) (a : List Bool)
    (s : Config) (value : s src = a) :
    Runs (flipStack src dest) s ((s.set src []).set dest (a.reverse ++ s dest)) (4*a.length+1) := by
  induction a generalizing s with
  | nil =>
    simp only [List.reverse_nil, List.nil_append, stack_set_empty s value, List.length_nil,
      Nat.mul_zero, Nat.zero_add]
    have same : s.set dest (s dest) = s := by
      funext q
      by_cases eq : q = dest
      · subst q
        simp
      · simp [eq]
    rw [same]
    exact .stop (.skip s) (by simp [Test.check, value])
  | cons b rest ih =>
    let step := (s.set src rest).set dest (b :: s dest)
    have move : Runs (moveBit src dest b) s step 2 := by
      simpa only [step, stack_set_other _ _ _ _ ne.symm] using stack_move src dest s rest b value
    have decision : Runs (.branch src .topTrue (moveBit src dest true) (moveBit src dest false))
        s step 3 := by
      cases b
      · exact .no (by simp [Test.check, value]) move
      · exact .yes (by simp [Test.check, value]) move
    have next := ih step (by simp [step, ne])
    have end_state : (step.set src []).set dest (rest.reverse ++ step dest) =
        (s.set src []).set dest ((b :: rest).reverse ++ s dest) := by
      funext q
      by_cases hsrc : q = src
      · subst q
        simp [ne]
      · by_cases hdest : q = dest
        · subst q
          simp [step, List.reverse_cons, List.append_assoc]
        · simp [Config.set, hsrc, hdest, step]
    rw [end_state] at next
    have run := Runs.more (.skip s) (test := .nonempty)
      (by simp [Test.check, value]) decision next
    have time : 4*(b :: rest).length+1 = 0+3+(4*rest.length+1)+1 := by simp; omega
    simpa only [flipStack, time] using run
private theorem stack_dup_bit (b : Bool) (m l r c : List Bool) :
    Runs (dupBit b) (mkStackConfig m (b :: l) r c) (mkStackConfig (b :: m) l (b :: r) c) 3 := by
  have pop : Runs (.pop .left) (mkStackConfig m (b :: l) r c) (mkStackConfig m l r c) 1 := by
    simpa using (Runs.pop (r := .left) (s := mkStackConfig m (b :: l) r c) (b := b) (rest := l) rfl)
  have pushMain : Runs (.push .main b) (mkStackConfig m l r c) (mkStackConfig (b :: m) l r c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig m l r c) .main b)
  have pushRight : Runs (.push .right b) (mkStackConfig (b :: m) l r c)
      (mkStackConfig (b :: m) l (b :: r) c) 1 := by
    simpa [mkStackConfig] using (Runs.push (mkStackConfig (b :: m) l r c) .right b)
  exact .seq pop (.seq pushMain pushRight)
theorem stack_dup_reverse (a m r c : List Bool) :
    Runs dupReverse (mkStackConfig m a r c) (mkStackConfig (a.reverse ++ m) [] (a.reverse ++ r) c)
      (5*a.length+1) := by
  induction a generalizing m r with
  | nil => exact .stop (.skip _) rfl
  | cons b a ih =>
    have decision : Runs (.branch .left .topTrue (dupBit true) (dupBit false))
        (mkStackConfig m (b :: a) r c) (mkStackConfig (b :: m) a (b :: r) c) 4 := by
      cases b
      · exact .no rfl (stack_dup_bit false m a r c)
      · exact .yes rfl (stack_dup_bit true m a r c)
    have run := Runs.more (.skip _) (test := .nonempty) rfl decision (ih (b :: m) (b :: r))
    simpa only [dupReverse, List.reverse_cons, List.append_assoc, List.singleton_append,
      show 5*(b :: a).length+1 = 0+4+(5*a.length+1)+1 by simp; omega] using run
end Lax610153Proofs

-- Lax610153Proofs.StackTrees
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
theorem stack_bits_length (x : T) : (bits x).length = size x := by
  induction x with
  | z => rfl
  | p a b ihA ihB =>
    simp only [bits, size, List.length_cons, List.length_append, ihA, ihB]
    omega
theorem stack_drop (x : T) (tail : List Bool) :
    ∃ u ≤ 9*size x+3, Runs dropTree (initial (bits x ++ tail)) (initial tail) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have finish : Runs (clear .left) (mkStackConfig tail (bits x).reverse [] []) (initial tail)
      (2*size x+1) := by
    simpa [initial, stack_bits_length] using
      (stack_clear .left (bits x).reverse (mkStackConfig tail (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run finish⟩
theorem stack_swap (x y : T) (tail : List Bool) :
    ∃ u ≤ 11*(size x+size y)+6,
      Runs swapTrees (initial (bits x ++ (bits y ++ tail))) (initial (bits y ++ (bits x ++ tail))) u := by
  obtain ⟨costX, boundX, runX⟩ := stack_scan_left x (bits y ++ tail) [] []
  obtain ⟨costY, boundY, runY⟩ := stack_scan_right y tail (bits x).reverse []
  simp only [List.append_nil] at runX runY
  have backX : Runs (flipStack .left .main) (mkStackConfig tail (bits x).reverse (bits y).reverse [])
      (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig tail (bits x).reverse (bits y).reverse []) rfl)
  have backY : Runs (flipStack .right .main) (mkStackConfig (bits x ++ tail) [] (bits y).reverse [])
      (initial (bits y ++ (bits x ++ tail))) (4*size y+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .right .main (by decide) (bits y).reverse
        (mkStackConfig (bits x ++ tail) [] (bits y).reverse []) rfl)
  exact ⟨_, by omega, .seq runX (.seq runY (.seq backX backY))⟩
theorem stack_copy (x : T) (tail : List Bool) :
    ∃ u ≤ 20*size x+5,
      Runs copyTree (initial (bits x ++ tail)) (initial (bits x ++ (bits x ++ tail))) u := by
  obtain ⟨cost, bound, run⟩ := stack_scan_left x tail [] []
  simp only [List.append_nil] at run
  have dup : Runs dupReverse (mkStackConfig tail (bits x).reverse [] [])
      (mkStackConfig (bits x ++ tail) [] (bits x) []) (5*size x+1) := by
    simpa [stack_bits_length] using stack_dup_reverse (bits x).reverse tail [] []
  have reverseCopy : Runs (flipStack .right .left) (mkStackConfig (bits x ++ tail) [] (bits x) [])
      (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) (4*size x+1) := by
    simpa [mkStackConfig, stack_bits_length] using
      (stack_flip .right .left (by decide) (bits x) (mkStackConfig (bits x ++ tail) [] (bits x) []) rfl)
  have addCopy : Runs (flipStack .left .main) (mkStackConfig (bits x ++ tail) (bits x).reverse [] [])
      (initial (bits x ++ (bits x ++ tail))) (4*size x+1) := by
    simpa [mkStackConfig, initial, stack_bits_length] using
      (stack_flip .left .main (by decide) (bits x).reverse
        (mkStackConfig (bits x ++ tail) (bits x).reverse [] []) rfl)
  exact ⟨_, by omega, .seq run (.seq dup (.seq reverseCopy addCopy))⟩
end Lax610153Proofs

-- Lax610153Proofs.Interpolate
namespace Lax610153Proofs
theorem interpolate_events (P : Finset (ℝ × ℝ))
    (ordered : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2)) :
    ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧
      (∀ p ∈ P, f p.1 = p.2) ∧
      ∃ S : Finset (ℝ × ℝ), ∀ x : ℝ, ∃ p ∈ S, 0 < p.1 ∧ f x = p.1 * x + p.2 := by
  classical
  have translate (Q : Finset (ℝ × ℝ)) (d : ℝ) (fit : ∀ p ∈ Q, p.1 + d = p.2) :
      ∃ f : ℝ → ℝ, StrictMono f ∧ Function.Surjective f ∧
        (∀ p ∈ Q, f p.1 = p.2) ∧
        ∃ S : Finset (ℝ × ℝ), ∀ x : ℝ, ∃ p ∈ S, 0 < p.1 ∧ f x = p.1 * x + p.2 := by
    refine ⟨fun x => x + d, fun _ _ h => add_lt_add_left h d, ?_, fit, {(1, d)}, ?_⟩
    · intro y
      exact ⟨y - d, sub_add_cancel y d⟩
    · intro x
      exact ⟨(1, d), Finset.mem_singleton_self _, zero_lt_one, by simp⟩
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases nonempty : P.Nonempty
    · obtain ⟨p, hp, maximal⟩ := P.exists_max_image Prod.fst nonempty
      let A := P.erase p
      have sub : A ⊆ P := Finset.erase_subset _ _
      by_cases previous : A.Nonempty
      · obtain ⟨q, hq, previousMax⟩ := A.exists_max_image Prod.fst previous
        have hqp : q.1 < p.1 ∧ q.2 < p.2 := by
          have ne := (Finset.mem_erase.mp hq).1
          exact (ordered q (sub hq) p hp ne).resolve_right
            (fun wrong => (not_lt_of_ge (maximal q (sub hq))) wrong.1)
        obtain ⟨g, hg, onto, old, S, pieces⟩ :=
          ih A (Finset.erase_ssubset hp) (fun u hu v hv hne => ordered u (sub hu) v (sub hv) hne)
        let m := (p.2 - q.2) / (p.1 - q.1)
        let b := q.2 - m * q.1
        have mpos : 0 < m := div_pos (sub_pos.mpr hqp.2) (sub_pos.mpr hqp.1)
        have atQ : m * q.1 + b = q.2 := by dsimp [b]; ring
        have atP : m * p.1 + b = p.2 := by
          calc
            m * p.1 + b = m * (p.1 - q.1) + q.2 := by dsimp [b]; ring
            _ = p.2 := by
              dsimp [m]
              rw [div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr hqp.1)), sub_add_cancel]
        let f (x : ℝ) := if x ≤ q.1 then g x else m * x + b
        have affineMono : StrictMono (fun x : ℝ => m * x + b) :=
          fun _ _ hxy => add_lt_add_left (mul_lt_mul_of_pos_left hxy mpos) b
        refine ⟨f, ?_, ?_, ?_, insert (m, b) S, ?_⟩
        · intro x y hxy
          by_cases hy : y ≤ q.1
          · simpa only [f, if_pos hy, if_pos (hxy.le.trans hy)] using hg hxy
          · by_cases hx : x ≤ q.1
            · simp only [f, if_pos hx, if_neg hy]
              calc
                g x ≤ g q.1 := hg.monotone hx
                _ = m * q.1 + b := (old q hq).trans atQ.symm
                _ < m * y + b := affineMono (lt_of_not_ge hy)
            · simpa only [f, if_neg hx, if_neg hy] using affineMono hxy
        · intro y
          by_cases hy : y ≤ q.2
          · obtain ⟨x, rfl⟩ := onto y
            have hx : x ≤ q.1 := by
              apply hg.le_iff_le.mp
              rwa [old q hq]
            exact ⟨x, by simp only [f, if_pos hx]⟩
          · let x := (y - b) / m
            have value : m * x + b = y := by
              simp only [x]
              rw [mul_comm m, div_mul_cancel₀ _ (ne_of_gt mpos), sub_add_cancel]
            have hx : q.1 < x := by
              apply affineMono.lt_iff_lt.mp
              rw [atQ, value]
              exact lt_of_not_ge hy
            exact ⟨x, by simpa only [f, if_neg (not_le_of_gt hx)] using value⟩
        · intro r hr
          by_cases heq : r = p
          · subst r
            simpa only [f, if_neg (not_le_of_gt hqp.1)] using atP
          · have hr' : r ∈ A := Finset.mem_erase.mpr ⟨heq, hr⟩
            simpa only [f, if_pos (previousMax r hr')] using old r hr'
        · intro x
          by_cases hx : x ≤ q.1
          · obtain ⟨r, hr, pos, value⟩ := pieces x
            exact ⟨r, Finset.mem_insert_of_mem hr, pos, by simpa only [f, if_pos hx] using value⟩
          · exact ⟨(m, b), Finset.mem_insert_self _ _, mpos, by simp only [f, if_neg hx]⟩
      · apply translate P (p.2 - p.1)
        intro r hr
        have eq : r = p := by
          by_contra ne
          exact previous ⟨r, Finset.mem_erase.mpr ⟨ne, hr⟩⟩
        subst r
        exact add_sub_cancel p.1 p.2
    · exact translate P 0 (fun p hp => (nonempty ⟨p, hp⟩).elim)
end Lax610153Proofs

-- Lax610153Proofs.LinearPieces
namespace Lax610153Proofs
open Lax610153.Schedules
theorem affine_pieces {f : ℝ → ℝ} (cont : Continuous f) (fin : formulas f) : piecewise f := by
  classical
  obtain ⟨S, active⟩ := fin
  let value (p : ℝ × ℝ) (x : ℝ) := p.1 * x + p.2
  have value_cont (p : ℝ × ℝ) : Continuous (value p) :=
    (continuous_const.mul continuous_id).add continuous_const
  let crossing (pq : (ℝ × ℝ) × (ℝ × ℝ)) :=
    (pq.1.2 - pq.2.2) / (pq.2.1 - pq.1.1)
  let K := (S ×ˢ S).image crossing
  refine ⟨K, ?_⟩
  intro l r lr noCross
  have unique {x : ℝ} (hx : x ∈ Set.Ioo l r) {p q : ℝ × ℝ}
      (hp : p ∈ S) (hq : q ∈ S) (eq : value p x = value q x) : p = q := by
    by_cases slope : p.1 = q.1
    · apply Prod.ext slope
      dsimp [value] at eq
      rw [slope] at eq
      linarith
    · exfalso
      apply noCross x hx
      refine Finset.mem_image.mpr ⟨(p, q), Finset.mem_product.mpr ⟨hp, hq⟩, ?_⟩
      change (p.2 - q.2) / (q.1 - p.1) = x
      apply (div_eq_iff (sub_ne_zero.mpr (Ne.symm slope))).mpr
      dsimp [value] at eq
      nlinarith
  obtain ⟨x, hx⟩ := Set.nonempty_Ioo.mpr lr
  obtain ⟨p, hp, slope, hxp⟩ := active x
  let U := {y | f y = value p y}
  let V := ⋃ q ∈ S.erase p, {y | f y = value q y}
  have closedU : IsClosed U := isClosed_eq cont (value_cont p)
  have closedV : IsClosed V := isClosed_biUnion_finset (fun q _ => isClosed_eq cont (value_cont q))
  have cover : Set.Ioo l r ⊆ U ∪ V := by
    intro y _
    obtain ⟨q, hq, _, eq⟩ := active y
    by_cases same : q = p
    · subst q
      exact Or.inl eq
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨q, Finset.mem_erase.mpr ⟨same, hq⟩, eq⟩)
  have fixed : Set.EqOn f (value p) (Set.Ioo l r) := by
    intro y hy
    by_contra h
    have hyV : y ∈ V := (cover hy).resolve_left h
    obtain ⟨z, hz, hzU, hzV⟩ := isPreconnected_closed_iff.mp isPreconnected_Ioo
      U V closedU closedV cover ⟨x, hx, hxp⟩ ⟨y, hy, hyV⟩
    obtain ⟨q, hq, eq⟩ := Set.mem_iUnion₂.mp hzV
    obtain ⟨different, member⟩ := Finset.mem_erase.mp hq
    exact different (unique hz hp member (hzU.symm.trans eq)).symm
  have endpoint := fixed.closure cont (value_cont p)
  rw [closure_Ioo lr.ne] at endpoint
  exact ⟨p.1, p.2, slope, endpoint⟩
end Lax610153Proofs

-- Lax610153Proofs.AxisMove
namespace Lax610153Proofs
open Lax610153.Schedules
private theorem translation_tails (g : ℝ ≃o ℝ) (aff : formulas g) {a b : ℝ}
    (ab : a ≤ b) :
    ∃ h : ℝ ≃o ℝ, formulas h ∧ (∀ x ∈ Set.Icc a b, h x = g x) ∧
      (∀ x ≤ a, h x = x + (g a - a)) ∧ (∀ x ≥ b, h x = x + (g b - b)) := by
  classical
  let h (x : ℝ) := if x < a then x + (g a - a) else if b < x then x + (g b - b) else g x
  have mid (x : ℝ) (hx : x ∈ Set.Icc a b) : h x = g x := by
    simp only [h, if_neg hx.1.not_gt, if_neg hx.2.not_gt]
  have left (x : ℝ) (hx : x ≤ a) : h x = x + (g a - a) := by
    rcases hx.lt_or_eq with lt | eq
    · simp only [h, if_pos lt]
    · subst x
      rw [mid a ⟨le_rfl, ab⟩, add_sub_cancel a (g a)]
  have right (x : ℝ) (hx : b ≤ x) : h x = x + (g b - b) := by
    rcases hx.lt_or_eq with lt | rfl
    · simp only [h, if_neg (ab.trans lt.le).not_gt, if_pos lt]
    · rw [mid b ⟨ab, le_rfl⟩, add_sub_cancel b (g b)]
  have leftMono : StrictMonoOn h (Set.Iic a) := by
    intro x hx y hy xy
    rw [left x hx, left y hy]
    linarith
  have midMono : StrictMonoOn h (Set.Icc a b) := by
    intro x hx y hy xy
    rw [mid x hx, mid y hy]
    exact g.strictMono xy
  have rightMono : StrictMonoOn h (Set.Ici b) := by
    intro x hx y hy xy
    rw [right x hx, right y hy]
    linarith
  have join : Set.Iic a ∪ Set.Icc a b = Set.Iic b := by
    ext x
    change (x ≤ a ∨ a ≤ x ∧ x ≤ b) ↔ x ≤ b
    exact ⟨fun h => h.elim (fun xa => xa.trans ab) And.right,
      fun xb => (le_total x a).imp_right fun ax => ⟨ax, xb⟩⟩
  have mono : StrictMono h := by
    have lower := leftMono.union midMono isGreatest_Iic (isLeast_Icc ab)
    rw [join] at lower
    exact lower.Iic_union_Ici rightMono
  have onto : Function.Surjective h := by
    intro y
    by_cases early : y < g a
    · refine ⟨y - (g a - a), (left _ (by linarith)).trans (sub_add_cancel _ _)⟩
    by_cases late : g b < y
    · refine ⟨y - (g b - b), (right _ (by linarith)).trans (sub_add_cancel _ _)⟩
    obtain ⟨x, rfl⟩ := g.surjective y
    exact ⟨x, mid x ⟨g.le_iff_le.mp (le_of_not_gt early), g.le_iff_le.mp (le_of_not_gt late)⟩⟩
  let o := StrictMono.orderIsoOfSurjective h mono onto
  refine ⟨o, ?_, mid, left, right⟩
  obtain ⟨R, each⟩ := aff
  refine ⟨insert (1, g a - a) (insert (1, g b - b) R), ?_⟩
  intro t
  rcases lt_or_ge t a with early | al
  · exact ⟨(1, g a - a), Finset.mem_insert_self _ _, one_ne_zero,
      by change h t = 1 * t + (g a - a); rw [one_mul]; exact left t early.le⟩
  rcases lt_or_ge b t with late | ub
  · exact ⟨(1, g b - b), Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), one_ne_zero,
      by change h t = 1 * t + (g b - b); rw [one_mul]; exact right t late.le⟩
  obtain ⟨p, hp, nonzero, eq⟩ := each t
  exact ⟨p, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp), nonzero,
    (mid t ⟨al, ub⟩).trans eq⟩
theorem finite_axis_interpolation (X : Finset ℝ) (f : ℝ → ℝ)
    (ordered : StrictMonoOn f (X : Set ℝ)) :
    ∃ g : ℝ ≃o ℝ, (∀ x ∈ X, g x = f x) ∧ formulas g ∧
      ∃ c d : ℝ, (∀ x, (∀ y ∈ X, x ≤ y) → g x = x + c) ∧
        ∀ x, (∀ y ∈ X, y ≤ x) → g x = x + d := by
  classical
  let P := X.image (fun x => (x, f x))
  have sorted : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2) := by
    intro p hp q hq diff
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    have ne : x ≠ y := fun e => diff (e ▸ rfl)
    exact (lt_or_gt_of_ne ne).imp (fun xy => ⟨xy, ordered hx hy xy⟩)
      (fun yx => ⟨yx, ordered hy hx yx⟩)
  obtain ⟨j, mono, onto, fit, R, each⟩ := interpolate_events P sorted
  let g := StrictMono.orderIsoOfSurjective j mono onto
  have atSamples (x : ℝ) (hx : x ∈ X) : g x = f x :=
    fit (x, f x) (Finset.mem_image_of_mem _ hx)
  have aff : formulas g := by
    refine ⟨R, ?_⟩
    intro x
    exact (each x).imp fun p hp => ⟨hp.1, hp.2.1.ne', hp.2.2⟩
  by_cases some : X.Nonempty
  · obtain ⟨a, ha, smallest⟩ := X.exists_min_image id some
    obtain ⟨b, hb, largest⟩ := X.exists_max_image id some
    obtain ⟨h, affh, same, left, right⟩ := translation_tails g aff (smallest b hb)
    refine ⟨h, fun x hx => (same x ⟨smallest x hx, largest x hx⟩).trans (atSamples x hx),
      affh, g a - a, g b - b, ?_, ?_⟩
    · exact fun x lower => left x (lower a ha)
    · exact fun x upper => right x (upper b hb)
  · refine ⟨OrderIso.refl ℝ, fun x hx => (some ⟨x, hx⟩).elim, ?_, 0, 0, ?_, ?_⟩
    · exact ⟨{(1, 0)}, fun t => ⟨(1, 0), Finset.mem_singleton_self _, one_ne_zero, by simp⟩⟩
    · simp
    · simp
private theorem finite_brackets {a b η : ℝ} (a_b : a ≤ b) (pos : 0 < η) :
    ∃ X : Finset ℝ, (∀ x ∈ X, x ∈ Set.Icc a b) ∧
      ∀ x ∈ Set.Icc a b, ∃ u ∈ X, ∃ v ∈ X, u ≤ x ∧ x ≤ v ∧
        x - u < 2 * η ∧ v - x < 2 * η := by
  classical
  let N (t : Set.Icc a b) := Set.Ioo (t.val - η) (t.val + η)
  obtain ⟨K, cov⟩ := isCompact_Icc.elim_finite_subcover N (fun _ => isOpen_Ioo) (by
    intro x hx
    exact Set.mem_iUnion.mpr ⟨⟨x, hx⟩, by change x - η < x ∧ x < x + η; constructor <;> linarith⟩)
  let u (t : Set.Icc a b) := max a (t.val - η)
  let v (t : Set.Icc a b) := min b (t.val + η)
  refine ⟨K.image u ∪ K.image v, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨le_max_left _ _, max_le a_b ((sub_le_self _ pos.le).trans t.property.2)⟩
    · obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact ⟨le_min a_b (t.property.1.trans (le_add_of_nonneg_right pos.le)), min_le_left _ _⟩
  · intro x hx
    obtain ⟨t, ht, near⟩ := Set.mem_iUnion₂.mp (cov hx)
    change t.val - η < x ∧ x < t.val + η at near
    refine ⟨u t, Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht),
      v t, Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht),
      max_le hx.1 near.1.le, le_min hx.2 near.2.le, ?_, ?_⟩
    · dsimp [u]
      linarith [le_max_right a (t.val - η), near.2]
    · dsimp [v]
      linarith [min_le_right b (t.val + η), near.1]
private theorem finite_axis_separation (X : Finset ℝ) {a b : ℝ}
    (ha : a ∈ X) (hb : b ∈ X) (ab : a < b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ X, ∀ y ∈ X, x < y → δ ≤ y - x := by
  classical
  let P := (X.product X).filter (fun p => p.1 < p.2)
  have some : P.Nonempty := ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, ab⟩⟩
  obtain ⟨p, hp, minGap⟩ := P.exists_min_image (fun z => z.2 - z.1) some
  refine ⟨p.2 - p.1, sub_pos.mpr (Finset.mem_filter.mp hp).2, ?_⟩
  intro x hx y hy xy
  exact minGap (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, xy⟩)
private theorem choose_nearby_outside {E : Set ℝ} (count : E.Countable) {η : ℝ}
    (pos : 0 < η) (x : ℝ) : ∃ y : ℝ, |y - x| < η ∧ y ∉ E := by
  have ne := Set.nonempty_Ioo.mpr (show x - η < x + η by linarith)
  obtain ⟨y, near, avoids⟩ := dense_iff_inter_open.mp (count.dense_compl ℝ) _ isOpen_Ioo ne
  exact ⟨y, abs_lt.mpr ⟨by linarith [near.1], by linarith [near.2]⟩, avoids⟩
theorem axis_perturbation {l r ε : ℝ} (lr : l < r) (positive : 0 < ε)
    (U : Finset ℝ) (inside : ∀ x ∈ U, x ∈ Set.Ioo l r) (E : Set ℝ) (count : E.Countable) :
    ∃ g : ℝ ≃o ℝ, formulas g ∧ piecewise g ∧ (∀ x ∉ Set.Ioo l r, g x = x) ∧
      (∀ x, |g x - x| < ε) ∧ ∀ x ∈ U, g x ∉ E := by
  classical
  let η := ε / 4
  have pos : 0 < η := by dsimp [η]; positivity
  obtain ⟨Y, yInside, brackets⟩ := finite_brackets lr.le pos
  let X := insert l (insert r (U ∪ Y))
  have hasL : l ∈ X := Finset.mem_insert_self _ _
  have hasR : r ∈ X := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hasU (x : ℝ) (hx : x ∈ U) : x ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hx))
  have hasY (x : ℝ) (hx : x ∈ Y) : x ∈ X :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx))
  have bounds (x : ℝ) (hx : x ∈ X) : x ∈ Set.Icc l r := by
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨le_rfl, lr.le⟩
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ⟨lr.le, le_rfl⟩
    rcases Finset.mem_union.mp hx with hu | hy
    · exact Set.Ioo_subset_Icc_self (inside x hu)
    · exact yInside x hy
  obtain ⟨δ, dpos, separate⟩ := finite_axis_separation X hasL hasR lr
  let τ := min η (δ / 3)
  have tpos : 0 < τ := lt_min pos (by positivity)
  choose z near avoid using choose_nearby_outside count tpos
  let f (x : ℝ) := if x ∈ U then z x else x
  have move (x : ℝ) : |f x - x| < τ := by
    by_cases hx : x ∈ U
    · simpa only [f, if_pos hx] using near x
    · simpa only [f, if_neg hx, sub_self, abs_zero] using tpos
  have mono : StrictMonoOn f (X : Set ℝ) := by
    intro x hx y hy xy
    have bound := separate x hx y hy xy
    have lx := (abs_lt.mp (move x)).2
    have ry := (abs_lt.mp (move y)).1
    have small : τ ≤ δ / 3 := min_le_right _ _
    linarith
  obtain ⟨g, fit, affine, left, right, early, late⟩ := finite_axis_interpolation X f mono
  have leftNot : l ∉ U := fun hl => (inside l hl).1.false
  have rightNot : r ∉ U := fun hr => (inside r hr).2.false
  have leftFixed : g l = l := by simpa only [f, if_neg leftNot] using fit l hasL
  have rightFixed : g r = r := by simpa only [f, if_neg rightNot] using fit r hasR
  have leftZero : left = 0 := by
    have eq := early l (fun x hx => (bounds x hx).1)
    linarith
  have rightZero : right = 0 := by
    have eq := late r (fun x hx => (bounds x hx).2)
    linarith
  have fixed (x : ℝ) (hx : x ∉ Set.Ioo l r) : g x = x := by
    by_cases xl : x ≤ l
    · rw [early x (fun y hy => xl.trans (bounds y hy).1), leftZero, add_zero]
    · have rx : r ≤ x := le_of_not_gt fun xr => hx ⟨lt_of_not_ge xl, xr⟩
      rw [late x (fun y hy => (bounds y hy).2.trans rx), rightZero, add_zero]
  refine ⟨g, affine, affine_pieces g.continuous affine, fixed, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Set.Ioo l r
    · obtain ⟨u, hu, v, hv, ux, xv, uNear, vNear⟩ :=
        brackets x (Set.Ioo_subset_Icc_self hx)
      have uImage := g.monotone ux
      have vImage := g.monotone xv
      rw [fit u (hasY u hu)] at uImage
      rw [fit v (hasY v hv)] at vImage
      have uMove := (abs_lt.mp (move u)).1
      have vMove := (abs_lt.mp (move v)).2
      have small : τ ≤ η := min_le_left _ _
      dsimp [η] at small uNear vNear
      exact abs_lt.mpr ⟨by linarith, by linarith⟩
    · simpa only [fixed x hx, sub_self, abs_zero] using positive
  · intro x hx
    rw [fit x (hasU x hx)]
    simpa only [f, if_pos hx] using avoid x
end Lax610153Proofs

-- Lax610153Proofs.AxisRegions
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Schedules
open Lax610153.Ranking
noncomputable def axisMap (g h : ℝ ≃o ℝ) : Point ≃ₜ Point :=
  g.toHomeomorph.prodCongr h.toHomeomorph
@[simp] theorem axisMap_apply (g h : ℝ ≃o ℝ) (z : Point) :
    axisMap g h z = (g z.1, h z.2) :=
  rfl
@[simp] theorem axisMap_symm_apply (g h : ℝ ≃o ℝ) (z : Point) :
    (axisMap g h).symm z = (g.symm z.1, h.symm z.2) :=
  rfl
private theorem axis_image_undo (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g.symm h.symm '' (axisMap g h '' P) = P := by
  rw [Set.image_image]
  simp
theorem axis_image_interior (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' interior P = interior (axisMap g h '' P) :=
  (axisMap g h).image_interior P
theorem axis_image_closure (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' closure P = closure (axisMap g h '' P) :=
  (axisMap g h).image_closure P
theorem axis_image_frontier (g h : ℝ ≃o ℝ) (P : Region) :
    axisMap g h '' frontier P = frontier (axisMap g h '' P) :=
  (axisMap g h).image_frontier P
theorem axis_box_image (g h : ℝ ≃o ℝ) (A : Box ℝ) :
    axisMap g h '' boxSet A =
      boxSet ⟨⟨g A.x.lo, g A.x.hi⟩, ⟨h A.y.lo, h A.y.hi⟩⟩ := by
  ext p
  constructor
  · rintro ⟨z, ⟨hx, hy⟩, rfl⟩
    exact ⟨⟨g.monotone hx.1, g.monotone hx.2⟩, ⟨h.monotone hy.1, h.monotone hy.2⟩⟩
  · rintro ⟨hx, hy⟩
    refine ⟨(axisMap g h).symm p, ?_, (axisMap g h).apply_symm_apply p⟩
    exact ⟨⟨g.le_iff_le.mp (by simpa using hx.1), g.le_iff_le.mp (by simpa using hx.2)⟩,
      ⟨h.le_iff_le.mp (by simpa using hy.1), h.le_iff_le.mp (by simpa using hy.2)⟩⟩
private theorem axis_region_forward (g h : ℝ ≃o ℝ) {P : Region} (reg : IsRegion P) :
    IsRegion (axisMap g h '' P) := by
  obtain ⟨k, A, properA, rfl⟩ := reg
  refine ⟨k, fun i => ⟨⟨g (A i).x.lo, g (A i).x.hi⟩, ⟨h (A i).y.lo, h (A i).y.hi⟩⟩,
    fun i => ⟨g.strictMono (properA i).1, h.strictMono (properA i).2⟩, ?_⟩
  rw [Set.image_iUnion]
  exact Set.iUnion_congr fun i => axis_box_image g h (A i)
theorem axis_region_iff (g h : ℝ ≃o ℝ) (P : Region) :
    IsRegion (axisMap g h '' P) ↔ IsRegion P := by
  constructor
  · intro reg
    simpa only [axis_image_undo] using axis_region_forward g.symm h.symm reg
  · exact axis_region_forward g h
private theorem offset_pullback (g : ℝ ≃o ℝ) (p : ℝ) (d : Bool)
    {δ : ℝ} (pos : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ ∀ t ∈ Set.Ioo 0 η, ∃ u ∈ Set.Ioo 0 δ,
      g (offset p u d) = offset (g p) t d := by
  cases d
  · refine ⟨g p - g (p - δ), sub_pos.mpr (g.strictMono (sub_lt_self _ pos)), ?_⟩
    intro t ht
    let x := g.symm (g p - t)
    have value : g x = g p - t := g.apply_symm_apply _
    have lt : x < p := g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
    have gt : p - δ < x := g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
    refine ⟨p - x, ⟨sub_pos.mpr lt, by linarith⟩, ?_⟩
    simpa only [offset, Bool.false_eq_true, if_false, sub_sub_cancel] using value
  · refine ⟨g (p + δ) - g p, sub_pos.mpr (g.strictMono (lt_add_of_pos_right _ pos)), ?_⟩
    intro t ht
    let x := g.symm (g p + t)
    have value : g x = g p + t := g.apply_symm_apply _
    have lt : x < p + δ := g.lt_iff_lt.mp (by rw [value]; linarith [ht.2])
    have gt : p < x := g.lt_iff_lt.mp (by rw [value]; linarith [ht.1])
    refine ⟨x - p, ⟨sub_pos.mpr gt, by linarith⟩, ?_⟩
    simpa only [offset, if_true, add_sub_cancel] using value
private theorem axis_quadrant_forward (g h : ℝ ≃o ℝ) {P : Region} {p : Point}
    {right up : Bool} (q : quadrant P p right up) :
    quadrant (axisMap g h '' P) (axisMap g h p) right up := by
  obtain ⟨δ, pos, grab⟩ := q
  obtain ⟨η, ηpos, xpull⟩ := offset_pullback g p.1 right pos
  obtain ⟨θ, θpos, ypull⟩ := offset_pullback h p.2 up pos
  refine ⟨min η θ, lt_min ηpos θpos, ?_⟩
  intro x hx y hy
  obtain ⟨u, hu, eqx⟩ := xpull x ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
  obtain ⟨v, hv, eqy⟩ := ypull y ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩
  exact ⟨_, grab u hu v hv, Prod.ext eqx eqy⟩
theorem axis_quadrant_iff (g h : ℝ ≃o ℝ) (P : Region) (p : Point) (right up : Bool) :
    quadrant (axisMap g h '' P) (axisMap g h p) right up ↔ quadrant P p right up := by
  constructor
  · intro q
    have back := axis_quadrant_forward g.symm h.symm q
    rw [axis_image_undo] at back
    simpa using back
  · exact axis_quadrant_forward g h
theorem axis_corners (g h : ℝ ≃o ℝ) (P : Region) :
    corners (axisMap g h '' P) = (fun z : Point × Bool => (axisMap g h z.1, z.2)) '' corners P := by
  have pointwise (z : Point × Bool) :
      (axisMap g h z.1, z.2) ∈ corners (axisMap g h '' P) ↔ z ∈ corners P := by
    simp only [corners, Set.mem_ofPred_eq, axis_quadrant_iff]
  ext z
  constructor
  · intro hz
    let y : Point × Bool := ((axisMap g h).symm z.1, z.2)
    have eq : (axisMap g h y.1, y.2) = z := Prod.ext ((axisMap g h).apply_symm_apply z.1) rfl
    exact ⟨y, (pointwise y).mp (eq.symm ▸ hz), eq⟩
  · rintro ⟨y, hy, rfl⟩
    exact (pointwise y).mpr hy
theorem axis_sides (g h : ℝ ≃o ℝ) (P : Region) :
    sides (axisMap g h '' P) = sides P := by
  rw [sides, sides, axis_corners, Set.ncard_image_of_injective]
  intro z w eq
  have same : (axisMap g h z.1, z.2) = (axisMap g h w.1, w.2) := eq
  have second := congrArg (fun p : Point × Bool => p.2) same
  exact Prod.ext ((axisMap g h).injective (congrArg Prod.fst same)) second
theorem axis_disk_iff (g h : ℝ ≃o ℝ) (P : Region) :
    IsDisk (axisMap g h '' P) ↔ IsDisk P := by
  have forward (u v : ℝ ≃o ℝ) (Q : Region) (disk : IsDisk Q) :
      IsDisk (axisMap u v '' Q) := by
    obtain ⟨reg, γ, cont, close, inj, exactFrontier⟩ := disk
    refine ⟨(axis_region_iff u v Q).mpr reg, axisMap u v ∘ γ,
      (axisMap u v).continuous.comp_continuousOn cont, congrArg (axisMap u v) close, ?_, ?_⟩
    · exact fun _ hx _ hy eq => inj hx hy ((axisMap u v).injective eq)
    · calc
        (axisMap u v ∘ γ) '' Set.Icc 0 1 = axisMap u v '' (γ '' Set.Icc 0 1) :=
          (Set.image_image (axisMap u v) γ (Set.Icc (0 : ℝ) 1)).symm
        _ = frontier (axisMap u v '' Q) := by rw [exactFrontier, axis_image_frontier]
  exact ⟨fun disk => by simpa only [axis_image_undo] using forward g.symm h.symm _ disk,
    forward g h P⟩
theorem compact_containment_after_motion {ι : Type} (F : Finset ι) (K P : ι → Region)
    (compact : ∀ i ∈ F, IsCompact (K i)) (inside : ∀ i ∈ F, K i ⊆ interior (P i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ f : Point ≃ₜ Point, (∀ p, dist (f p) p < ε) →
      ∀ i ∈ F, K i ⊆ interior (f '' P i) := by
  classical
  have room (i : ι) (hi : i ∈ F) := (compact i hi).exists_thickening_subset_open isOpen_interior (inside i hi)
  choose! ρ positive protect using room
  by_cases ne : F.Nonempty
  · obtain ⟨i, hi, minRadius⟩ := F.exists_min_image ρ ne
    refine ⟨ρ i, positive i hi, ?_⟩
    intro f small j hj p hp
    have near : f.symm p ∈ Metric.ball p (ρ j) := by
      rw [Metric.mem_ball, dist_comm]
      have bound := small (f.symm p)
      rw [f.apply_symm_apply] at bound
      exact bound.trans_le (minRadius j hj)
    have hin := protect j hj (Metric.ball_subset_thickening hp _ near)
    rw [← f.image_interior]
    exact ⟨f.symm p, hin, f.apply_symm_apply p⟩
  · exact ⟨1, zero_lt_one, fun _ _ i hi => (ne ⟨i, hi⟩).elim⟩
theorem axis_move_inside_frame {ι : Type} {B : Box ℝ} (size : proper B)
    (X Y : Finset ℝ) (hx : ∀ x ∈ X, x ∈ Set.Ioo B.x.lo B.x.hi)
    (hy : ∀ y ∈ Y, y ∈ Set.Ioo B.y.lo B.y.hi)
    {E G : Set ℝ} (ex : E.Countable) (ey : G.Countable)
    (F : Finset ι) (K P : ι → Region) (compact : ∀ i ∈ F, IsCompact (K i))
    (inside : ∀ i ∈ F, K i ⊆ interior (P i)) :
    ∃ g h : ℝ ≃o ℝ, piecewise g ∧ piecewise h ∧
      (∀ x ∉ Set.Ioo B.x.lo B.x.hi, g x = x) ∧ (∀ y ∉ Set.Ioo B.y.lo B.y.hi, h y = y) ∧
      (∀ x ∈ X, g x ∉ E) ∧ (∀ y ∈ Y, h y ∉ G) ∧
      axisMap g h '' boxSet B = boxSet B ∧
      ∀ i ∈ F, K i ⊆ interior (axisMap g h '' P i) := by
  obtain ⟨ε, pos, retains⟩ := compact_containment_after_motion F K P compact inside
  obtain ⟨g, _, ga, gf, gm, gx⟩ := axis_perturbation size.1 pos X hx E ex
  obtain ⟨h, _, ha, hf, hm, gy⟩ := axis_perturbation size.2 pos Y hy G ey
  refine ⟨g, h, ga, ha, gf, hf, gx, gy, ?_, ?_⟩
  · rw [axis_box_image, gf _ (fun h => h.1.false), gf _ (fun h => h.2.false),
      hf _ (fun h => h.1.false), hf _ (fun h => h.2.false)]
  · apply retains (axisMap g h)
    intro p
    rw [Prod.dist_eq]
    exact max_lt_iff.mpr ⟨by simpa only [axisMap_apply, Real.dist_eq] using gm p.1,
      by simpa only [axisMap_apply, Real.dist_eq] using hm p.2⟩
end Lax610153Proofs

-- Lax610153Proofs.RegionGrid
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
theorem grid_axes (X : Finset ℝ) :
    ∃ f : ℤ → ℝ, StrictMono f ∧ ∀ x ∈ X, ∃ i, f i = x := by
  rcases X.eq_empty_or_nonempty with empty | nonempty
  · subst X
    refine ⟨fun i => i, ?_, by simp⟩
    intro i j hi
    change (i : ℝ) < (j : ℝ)
    exact_mod_cast hi
  have pos := Finset.card_pos.mpr nonempty
  let last := X.card - 1
  have prior : last < X.card := by dsimp [last]; omega
  let rank (i : ℤ) : Fin X.card :=
    ⟨min i.toNat last, (min_le_right _ _).trans_lt prior⟩
  let mid := X.orderEmbOfFin rfl
  let left (i : ℤ) : ℝ := min (i : ℝ) 0
  let right (i : ℤ) : ℝ := max ((i : ℝ) - (last : ℝ)) 0
  let axis (i : ℤ) : ℝ := mid (rank i) + left i + right i
  refine ⟨axis, strictMono_int_of_lt_succ ?_, ?_⟩
  · intro i
    have mRank : rank i ≤ rank (i+1) := by
      change min i.toNat last ≤ min (i+1).toNat last
      exact min_le_min (by omega) le_rfl
    have mMid := mid.monotone mRank
    have castSucc : (i : ℝ) < ((i+1 : ℤ) : ℝ) := by
      exact_mod_cast (show i < i+1 by omega)
    have mLeft : left i ≤ left (i+1) := min_le_min castSucc.le le_rfl
    have mRight : right i ≤ right (i+1) := max_le_max (sub_le_sub_right castSucc.le _) le_rfl
    by_cases neg : i < 0
    · have nonpos : i+1 ≤ 0 := by omega
      have step : left i < left (i+1) := by
        simpa only [left, min_eq_left (show (i : ℝ) ≤ 0 by exact_mod_cast neg.le),
          min_eq_left (show ((i+1 : ℤ) : ℝ) ≤ 0 by exact_mod_cast nonpos)] using castSucc
      exact add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt mMid step) mRight
    by_cases beforeEnd : i < (last : ℤ)
    · have step : mid (rank i) < mid (rank (i+1)) := by
        apply mid.strictMono
        change min i.toNat last < min (i+1).toNat last
        rw [min_eq_left (show i.toNat ≤ last by omega),
          min_eq_left (show (i+1).toNat ≤ last by omega)]
        omega
      exact add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le step mLeft) mRight
    · have start : (last : ℝ) ≤ (i : ℝ) := by exact_mod_cast (le_of_not_gt beforeEnd)
      have step : right i < right (i+1) := by
        change max ((i : ℝ) - (last : ℝ)) 0 < max (((i+1 : ℤ) : ℝ) - (last : ℝ)) 0
        rw [max_eq_left (sub_nonneg.mpr start),
          max_eq_left (sub_nonneg.mpr (start.trans castSucc.le))]
        exact sub_lt_sub_right castSucc _
      exact add_lt_add_of_le_of_lt (add_le_add mMid mLeft) step
  · intro x hx
    have hit : x ∈ Set.range (X.orderEmbOfFin rfl) := by
      rw [X.range_orderEmbOfFin rfl]
      exact hx
    obtain ⟨j, eq⟩ := Set.mem_range.mp hit
    let i : ℤ := (j.val : ℤ)
    have jle : j.val ≤ last := by
      dsimp [last]
      exact Nat.le_pred_of_lt j.isLt
    have ri : rank i = j := by
      apply Fin.ext
      change min ((j.val : ℤ).toNat) last = j.val
      simpa only [Int.toNat_natCast] using min_eq_left jle
    have li : left i = 0 := by simp [left, i]
    have hi : right i = 0 := by
      apply max_eq_right (sub_nonpos.mpr _)
      change ((j.val : ℤ) : ℝ) ≤ (last : ℝ)
      exact_mod_cast jle
    refine ⟨i, ?_⟩
    simpa only [axis, ri, li, hi, add_zero] using eq
private theorem coordinate_cell {f : ℤ → ℝ} {a b : ℤ}
    (ab : a < b) {x : ℝ} (hx : x ∈ Set.Icc (f a) (f b)) :
    ∃ i ∈ Finset.Ico a b, x ∈ Set.Icc (f i) (f (i+1)) := by
  let H := (Finset.Ico a b).filter fun i => f i ≤ x
  have start : a ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl, ab⟩, hx.1⟩
  have nonempty : H.Nonempty := ⟨a, start⟩
  let i := H.max' nonempty
  have hi : i ∈ H := H.max'_mem nonempty
  obtain ⟨cell, left⟩ := Finset.mem_filter.mp hi
  have ib := (Finset.mem_Ico.mp cell).2
  refine ⟨i, cell, left, ?_⟩
  by_cases last : i+1 = b
  · exact last.symm ▸ hx.2
  · by_contra! above
    have next : i+1 ∈ H := Finset.mem_filter.mpr
      ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp cell).1; omega, by omega⟩, above.le⟩
    have impossible := H.le_max' (i+1) next
    change i+1 ≤ i at impossible
    omega
theorem rectangle_mosaic {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {a b c d : ℤ} (ab : a < b) (cd : c < d) :
    mosaic f g ((Finset.Ico a b).product (Finset.Ico c d)) =
      boxSet ⟨⟨f a, f b⟩, ⟨g c, g d⟩⟩ := by
  apply Set.Subset.antisymm
  · intro p hp
    obtain ⟨⟨i,j⟩, site, loc⟩ := Set.mem_iUnion₂.mp hp
    obtain ⟨hi,hj⟩ := Finset.mem_product.mp site
    have ix := Finset.mem_Ico.mp hi
    have iy := Finset.mem_Ico.mp hj
    exact ⟨⟨(hf.monotone ix.1).trans loc.1.1, loc.1.2.trans (hf.monotone (by omega))⟩,
      ⟨(hg.monotone iy.1).trans loc.2.1, loc.2.2.trans (hg.monotone (by omega))⟩⟩
  · intro p hp
    obtain ⟨i,hi,px⟩ := coordinate_cell ab hp.1
    obtain ⟨j,hj,py⟩ := coordinate_cell cd hp.2
    exact Set.mem_iUnion₂.mpr ⟨(i,j),Finset.mem_product.mpr ⟨hi,hj⟩,px,py⟩
private theorem mosaic_biUnion {ι : Type} (f g : ℤ → ℝ) (I : Finset ι) (F : ι → Finset Site) :
    mosaic f g (I.biUnion F) = ⋃ i ∈ I, mosaic f g (F i) := by
  ext z
  constructor
  · intro hz
    obtain ⟨p, hp, inBox⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨i, hi, hp⟩ := Finset.mem_biUnion.mp hp
    exact Set.mem_iUnion₂.mpr ⟨i, hi, Set.mem_iUnion₂.mpr ⟨p, hp, inBox⟩⟩
  · intro hz
    obtain ⟨i, hi, inMosaic⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p, hp, inBox⟩ := Set.mem_iUnion₂.mp inMosaic
    exact Set.mem_iUnion₂.mpr ⟨p, Finset.mem_biUnion.mpr ⟨i, hi, hp⟩, inBox⟩
theorem region_grid {P : Region} (h : IsRegion P) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site), StrictMono f ∧ StrictMono g ∧ mosaic f g W = P := by
  obtain ⟨n, R, size, eqP⟩ := h
  let endpoints (I : Fin n → AxisInterval ℝ) : Finset ℝ :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have inEnds (I : Fin n → AxisInterval ℝ) (i : Fin n) :
      (I i).lo ∈ endpoints I ∧ (I i).hi ∈ endpoints I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, embedX⟩ := grid_axes (endpoints fun i => (R i).x)
  obtain ⟨g, hg, embedY⟩ := grid_axes (endpoints fun i => (R i).y)
  choose a ha using fun i => embedX _ (inEnds (fun j => (R j).x) i).1
  choose b hb using fun i => embedX _ (inEnds (fun j => (R j).x) i).2
  choose c hc using fun i => embedY _ (inEnds (fun j => (R j).y) i).1
  choose d hd using fun i => embedY _ (inEnds (fun j => (R j).y) i).2
  let cells (i : Fin n) := (Finset.Ico (a i) (b i)).product (Finset.Ico (c i) (d i))
  have one (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have ab : a i < b i := hf.lt_iff_lt.mp (by rw [ha i, hb i]; exact (size i).1)
    have cd : c i < d i := hg.lt_iff_lt.mp (by rw [hc i, hd i]; exact (size i).2)
    change mosaic f g ((Finset.Ico (a i) (b i)).product (Finset.Ico (c i) (d i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg ab cd, ha i, hb i, hc i, hd i]
  refine ⟨f,g,Finset.univ.biUnion cells,hf,hg,?_⟩
  rw [mosaic_biUnion, eqP]
  simp [one]
end Lax610153Proofs

-- Lax610153Proofs.GridBlocks
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridDescriptions
theorem mem_block {a b i : ℤ} : i ∈ block a b ↔ a ≤ i ∧ i ≤ b := by
  simp only [block,Finset.mem_image,Finset.mem_range]
  constructor
  · rintro ⟨j,h,rfl⟩
    omega
  · intro h
    exact ⟨(i-a).toNat,by omega,by omega⟩
theorem block_eq (a b : ℤ) : block a b = Finset.Icc a b := by
  ext i; rw [mem_block,Finset.mem_Icc]
theorem block_ico (a b : ℤ) : block a (b-1) = Finset.Ico a b := by
  ext i; rw [mem_block,Finset.mem_Ico]; omega
theorem scale_pos (n : ℕ) : 0 < scale n := by unfold scale; omega
theorem coord_mono (n : ℕ) : StrictMono (coord n) := by
  intro i j h
  exact div_lt_div_of_pos_right (by exact_mod_cast h) (by exact_mod_cast scale_pos n)
@[simp] theorem coord_scaled (n : ℕ) (i : ℤ) : coord n (i*scale n) = i := by
  have pos : (0:ℝ) < scale n := by exact_mod_cast scale_pos n
  unfold coord
  rw [Int.cast_mul,mul_div_cancel_right₀ _ pos.ne']
theorem frame_cells (n : ℕ) : mosaic (coord n) (coord n) (cells n) = frame n := by
  have gap : lower n < upper n := by
    have pos := scale_pos n
    have nn : 0 ≤ upper n := by unfold upper; positivity
    unfold lower; omega
  unfold cells
  rw [block_ico,rectangle_mosaic (coord_mono n) (coord_mono n) gap gap]
  have lo : coord n (lower n) = -1 := by simpa [lower] using coord_scaled n (-1)
  simp [upper,boxSet,frame,lo]
end Lax610153Proofs

-- Lax610153Proofs.Length
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem data_size {A : Type} [Data A] [Width A] [Sized A] {a : A} {t : T}
    (h : Rep a t) : size t = len a :=
  Sized.exact_size a t h
private theorem exact_unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change 1+1+size (unary n) = 2*(n+1)+1
    rw [ih]
    omega
instance : Sized T where
  exact_size a t h := congrArg size (show a = t from h).symm
instance : Sized Bool where
  exact_size b t h := congrArg size (show flag b = t from h).symm
instance : Sized ℕ where
  exact_size n t h := (congrArg size (show unary n = t from h).symm).trans (exact_unary_size n)
instance (n : ℕ) : Sized (Fin n) where
  exact_size i t h := (congrArg size (show unary i.val = t from h).symm).trans (exact_unary_size i.val)
instance : Sized Bin where
  exact_size b t h := congrArg size (show binary b.val = t from h).symm
instance {A B : Type} [Data A] [Data B] [Width A] [Width B] [Sized A] [Sized B] :
    Sized (A × B) where
  exact_size u t h := by
    obtain ⟨a,b,ha,hb,rfl⟩ := h
    change 1+size a+size b = 1+len u.1+len u.2
    rw [data_size ha, data_size hb]
private theorem seqCode_size {A : Type} [Data A] [Width A] [Sized A]
    {l : List A} {t : T} (h : seqCode l t) :
    size t = 1 + (l.map fun a => 1 + len a).sum := by
  induction l generalizing t with
  | nil =>
    change t = .z at h
    subst t
    rfl
  | cons a l ih =>
    obtain ⟨x,y,hx,hy,rfl⟩ := h
    rw [size, data_size hx, ih hy, List.map_cons, List.sum_cons]
    omega
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (List A) where
  exact_size _ _ h := seqCode_size h
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Finset A) where
  exact_size S t h := by
    classical
    obtain ⟨l,nodup,items,rep⟩ := h
    have eq : l.toFinset = S := by
      ext a
      exact List.mem_toFinset.trans (items a)
    change size t = 1 + ∑ a ∈ S, (1 + len a)
    rw [seqCode_size rep, ← eq, List.sum_toFinset _ nodup]
end Lax610153Proofs

-- Lax610153Proofs.BestOrder
namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram
private theorem best_key_injective {n : ℕ} (w : Fin n → ℚ) :
    Function.Injective (key w) := by
  intro a b eq
  have same := congrArg (fun k => (ofLex k).2.toFinset) eq
  simpa [key] using same
private theorem best_key_spec {n : ℕ} (w : Fin n → ℚ) {F : Finset (Family n)} (h : F.Nonempty) :
    best w F ∈ F ∧ ∀ S ∈ F, key w S ≤ key w (best w F) := by
  have found := Finset.max'_mem (F.image (key w)) (h.image _)
  obtain ⟨T, ht, value⟩ := Finset.mem_image.mp found
  have chosen : best w F = T := by
    rw [best, dif_pos h, ← value]
    simp [key]
  rw [chosen]
  exact ⟨ht, fun S hs => value ▸ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ hs))⟩
theorem best_singleton {n : ℕ} (w : Fin n → ℚ) (a : Family n) :
    best w {a} = a :=
  Finset.mem_singleton.mp (best_key_spec w (Finset.singleton_nonempty a)).1
theorem best_insert_nonempty {n : ℕ} (w : Fin n → ℚ) {F : Finset (Family n)}
    (h : F.Nonempty) (a : Family n) :
    best w (insert a F) = if key w (best w F) < key w a then a else best w F := by
  have current := best_key_spec w h
  have inserted := best_key_spec w (Finset.insert_nonempty a F)
  split
  · rename_i better
    apply best_key_injective w
    refine le_antisymm ?_ (inserted.2 a (Finset.mem_insert_self _ _))
    rcases Finset.mem_insert.mp inserted.1 with eq | old
    · rw [eq]
    · exact (current.2 _ old).trans better.le
  · rename_i notBetter
    apply best_key_injective w
    refine le_antisymm ?_ (inserted.2 _ (Finset.mem_insert_of_mem current.1))
    rcases Finset.mem_insert.mp inserted.1 with eq | old
    · rw [eq]
      exact le_of_not_gt notBetter
    · exact current.2 _ old
private def orderWitness {α : Type*} [LT α] (p q : α → Prop) : Prop :=
  ∃ j, (∀ i, i < j → (p i ↔ q i)) ∧
    ((q j ∧ ¬ p j ∧ ¬ ∃ i, p i ∧ j < i) ∨
      (p j ∧ ¬ q j ∧ ∃ i, q i ∧ j < i))
private theorem lex_witness {α : Type*} [LinearOrder α] {l r : List α}
    (lt : List.Lex (· < ·) l r) (sl : l.Pairwise (· < ·)) (sr : r.Pairwise (· < ·)) :
    orderWitness (· ∈ l) (· ∈ r) := by
  induction lt with
  | @nil b tail =>
    have later := (List.pairwise_cons.mp sr).1
    refine ⟨b, ?_, Or.inl ⟨by simp, by simp, by simp⟩⟩
    intro i hi
    refine ⟨by simp, ?_⟩
    intro mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact (lt_irrefl _ hi).elim
    · exact (lt_asymm hi (later _ mem)).elim
  | @rel a l b r ab =>
    have laterL := (List.pairwise_cons.mp sl).1
    have laterR := (List.pairwise_cons.mp sr).1
    have belowL {i : α} (lt : i < a) (mem : i ∈ a :: l) : False := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact lt_irrefl _ lt
      · exact lt_asymm lt (laterL _ mem)
    have belowR {i : α} (lt : i < b) (mem : i ∈ b :: r) : False := by
      rcases List.mem_cons.mp mem with rfl | mem
      · exact lt_irrefl _ lt
      · exact lt_asymm lt (laterR _ mem)
    refine ⟨a, fun i hi => ⟨fun hl => (belowL hi hl).elim, fun hr => (belowR (hi.trans ab) hr).elim⟩,
      Or.inr ⟨by simp, belowR ab, b, by simp, ab⟩⟩
  | @cons a l r lt ih =>
    obtain ⟨laterL, tailL⟩ := List.pairwise_cons.mp sl
    obtain ⟨laterR, tailR⟩ := List.pairwise_cons.mp sr
    obtain ⟨j, agree, first⟩ := ih tailL tailR
    have above : a < j := first.elim (fun h => laterR j h.1) (fun h => laterL j h.1)
    refine ⟨j, fun i hi => ?_, ?_⟩
    · simpa only [List.mem_cons] using
        (or_congr Iff.rfl (agree i hi) : (i = a ∨ i ∈ l) ↔ (i = a ∨ i ∈ r))
    · have ne : j ≠ a := ne_of_gt above
      rcases first with ⟨mem, notMem, last⟩ | ⟨mem, notMem, i, hi, gt⟩
      · refine Or.inl ⟨List.mem_cons_of_mem _ mem, ?_, ?_⟩
        · simpa only [List.mem_cons, ne, false_or] using notMem
        · rintro ⟨i, hi, gt⟩
          rcases List.mem_cons.mp hi with rfl | hi
          · exact lt_asymm above gt
          · exact last ⟨i,hi,gt⟩
      · refine Or.inr ⟨List.mem_cons_of_mem _ mem, ?_, i, List.mem_cons_of_mem _ hi, gt⟩
        simpa only [List.mem_cons, ne, false_or] using notMem
private theorem witness_disagrees {α : Type*} {p q : α → Prop} {j : α} [LT α]
    (side : (q j ∧ ¬ p j ∧ ¬ ∃ i, p i ∧ j < i) ∨ (p j ∧ ¬ q j ∧ ∃ i, q i ∧ j < i)) :
    ¬ (p j ↔ q j) := by
  intro eq
  rcases side with h | h
  · exact h.2.1 (eq.mpr h.1)
  · exact h.2.1 (eq.mp h.1)
private theorem witnesses_asymm {α : Type*} [LinearOrder α] {p q : α → Prop}
    (left : orderWitness p q) (right : orderWitness q p) : False := by
  obtain ⟨a, agreeA, splitA⟩ := left
  obtain ⟨b, agreeB, splitB⟩ := right
  rcases lt_trichotomy a b with lt | rfl | gt
  · exact witness_disagrees splitA (agreeB a lt).symm
  · rcases splitA with ha | ha <;> rcases splitB with hb | hb
    · exact ha.2.1 hb.1
    · exact ha.2.2 hb.2.2
    · exact hb.2.2 ha.2.2
    · exact ha.2.1 hb.1
  · exact witness_disagrees splitB (agreeA b gt).symm
theorem sorted_lt_iff {n : ℕ} (s t : Family n) :
    s.sort (· ≤ ·) < t.sort (· ≤ ·) ↔
      ∃ j, (∀ i, i < j → (i ∈ s ↔ i ∈ t)) ∧
        ((j ∈ t ∧ j ∉ s ∧ ¬ ∃ i ∈ s, j < i) ∨
          (j ∈ s ∧ j ∉ t ∧ ∃ i ∈ t, j < i)) := by
  have sortedS := s.sortedLT_sort.pairwise
  have sortedT := t.sortedLT_sort.pairwise
  let l := s.sort (· ≤ ·)
  let r := t.sort (· ≤ ·)
  have test : l < r ↔ orderWitness (· ∈ l) (· ∈ r) := by
    refine ⟨fun lt => lex_witness lt sortedS sortedT, ?_⟩
    intro first
    rcases lt_trichotomy l r with lr | eq | rl
    · exact lr
    · obtain ⟨j, _, side⟩ := first
      exact (witness_disagrees side (by rw [eq])).elim
    · exact (witnesses_asymm first (lex_witness rl sortedT sortedS)).elim
  simpa only [orderWitness, l, r, Finset.mem_sort] using test
end Lax610153Proofs

-- Lax610153Proofs.Bounds
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.BitTree
theorem eval_size {p : Prog} {x y : T} {t : ℕ} (h : Eval p x y t) : size y ≤ t := by
  induction h <;> first | (simp only [size] at *; omega) | omega
theorem unary_size (n : ℕ) : size (unary n) = 2*n+1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary,size,ih]
    omega
theorem flag_size (b : Bool) : size (flag b) ≤ 3 := by
  cases b <;> decide
theorem binary_size (n : ℕ) : size (binary n) ≤ 4*(Nat.log 2 n+1)+1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases zero : n = 0
    · subst n
      rw [binary]
      simp [size]
    · have unfolds : size (binary n) =
          1 + size (flag (decide (n%2=1))) + size (binary (n/2)) := by
          conv => lhs; rw [binary]
          simp [zero,size]
      rw [unfolds]
      have bitBound := flag_size (decide (n%2=1))
      by_cases more : 2 ≤ n
      · have tailBound := ih (n/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide))
        rw [Nat.log_of_one_lt_of_le (by decide : 1 < (2 : ℕ)) more]
        omega
      · have one : n = 1 := by omega
        subst n
        have leafSize : size (binary 0) = 1 := by rw [binary]; rfl
        change 1 + size (flag (decide ((1 : ℕ)%2=1))) + size (binary 0) ≤
          4*(Nat.log 2 1+1)+1
        rw [leafSize]
        omega
variable {I : Type} {c : Ctx I} {m n : I → ℕ}
theorem bd_const (c : Ctx I) (a : ℕ) : Bdd c.base (fun _ => a) := by
  refine ⟨Nat.clog 2 a, fun i => ?_⟩
  exact (Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) a).trans
    (Nat.pow_le_pow_left (c.two i) _)
theorem bd_add (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i+n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨max e f+1, fun i => ?_⟩
  have basePos : 0 < c.base i := (by decide : 0 < (2 : ℕ)).trans_le (c.two i)
  have left := (he i).trans (Nat.pow_le_pow_right basePos (le_max_left e f))
  have right := (hf i).trans (Nat.pow_le_pow_right basePos (le_max_right e f))
  calc
    m i+n i ≤ (c.base i)^(max e f)+(c.base i)^(max e f) := Nat.add_le_add left right
    _ = (c.base i)^(max e f)*2 := (Nat.mul_two _).symm
    _ ≤ (c.base i)^(max e f)*c.base i := Nat.mul_le_mul_left _ (c.two i)
    _ = (c.base i)^(max e f+1) := (Nat.pow_succ _ _).symm
theorem bd_mul (h : Bdd c.base m) (k : Bdd c.base n) :
    Bdd c.base (fun i => m i*n i) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨f,hf⟩ := k
  refine ⟨e+f, fun i => ?_⟩
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (he i) (hf i)
theorem bd_pow (c : Ctx I) (k : ℕ) : Bdd c.base (fun i => c.base i ^ k) :=
  ⟨k,fun _ => le_rfl⟩
theorem bd_mono {b : I → ℕ} (h : Bdd b m) (small : ∀ i, n i ≤ m i) : Bdd b n := by
  obtain ⟨k,hk⟩ := h
  exact ⟨k,fun i => (small i).trans (hk i)⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyCore
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I J K : Type} {A B : I → Type} [∀ i, Data (A i)] [∀ i, Data (B i)]
  {c : Ctx I} {d : Ctx J} {e : Ctx K} {x : ∀ i, A i} {y : ∀ i, B i}
theorem poly_make (p : Prog) {t : I → ℕ} (cost : Bdd c.base t)
    (ok : ∀ i, ∃ a, Rep (x i) a ∧ Eval p (c.tape i) a (t i)) : Poly c x := by
  obtain ⟨k,h⟩ := cost
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := ok i
  exact ⟨a,r,v.weaken (h i)⟩
theorem poly_change (h : Poly c x) (g : ∀ i a, Rep (x i) a → Rep (y i) a) :
    Poly c y := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨p,k,fun i => ?_⟩
  obtain ⟨a,r,v⟩ := h i
  exact ⟨a,g i _ r,v⟩
theorem poly_tape (c : Ctx I) : Poly c c.tape :=
  poly_make .skip (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.skip _⟩
theorem poly_z (c : Ctx I) : Poly c (fun _ => T.z) :=
  poly_make .zero (bd_add c.fits (bd_const c 1)) fun _ => ⟨_,rfl,.zero _⟩
theorem poly_pull {r : J → I} (h : Poly c x) (u : Ext c d r) :
    Poly d (fun j => x (r j)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨g,b,k⟩ := u.prev
  refine poly_make (.comp g f) (bd_add (bd_add (bd_pow d b) (bd_pow d a)) (bd_const d 1))
    (fun j => ?_)
  obtain ⟨s,rs,es⟩ := k j
  change c.tape (r j) = s at rs
  subst s
  obtain ⟨t,rt,et⟩ := h (r j)
  rw [← u.same j] at et
  exact ⟨t,rt,es.comp et⟩
theorem ext_refl (c : Ctx I) : Ext c c id := ⟨fun _ => rfl,poly_tape c⟩
theorem ext_trans {r : J → I} {s : K → J} (h : Ext c d r) (g : Ext d e s) :
    Ext c e (fun k => r (s k)) :=
  ⟨fun k => (g.same k).trans (h.same _),poly_pull h.prev g⟩
theorem bd_pull {m : I → ℕ} {r : J → I} (h : Bdd c.base m) (u : Ext c d r) :
    Bdd d.base (fun j => m (r j)) := by
  obtain ⟨k,h⟩ := h
  exact ⟨k,fun i => (u.same i).symm ▸ h (r i)⟩
theorem poly_pair (h : Poly c x) (g : Poly c y) : Poly c (fun i => (x i,y i)) := by
  obtain ⟨f,a,h⟩ := h
  obtain ⟨k,b,g⟩ := g
  have fcost := bd_pow c a
  have gcost := bd_pow c b
  refine poly_make (.pair f k)
    (bd_add (bd_add (bd_add (bd_add (bd_add fcost gcost) c.fits) fcost) gcost) (bd_const c 1))
    (fun i => ?_)
  obtain ⟨s,rs,es⟩ := h i
  obtain ⟨t,rt,et⟩ := g i
  exact ⟨.p s t, ⟨s,t,rs,rt,rfl⟩, (es.pair et).weaken (by
    have := eval_size es
    have := eval_size et
    omega)⟩
theorem poly_fst {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).1) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .fst)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨a,ha,(e.comp (.fst a b)).weaken (by omega)⟩
theorem poly_snd {z : ∀ i, A i × B i} (h : Poly c z) : Poly c (fun i => (z i).2) := by
  obtain ⟨f,k,h⟩ := h
  refine poly_make (.comp f .snd)
    (bd_add (bd_add (bd_pow c k) (bd_pow c k)) (bd_const c 2)) (fun i => ?_)
  obtain ⟨_,⟨a,b,ha,hb,rfl⟩,e⟩ := h i
  have := eval_size e
  simp only [size] at this
  exact ⟨b,hb,(e.comp (.snd a b)).weaken (by omega)⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyBool
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I}
variable {A : I → Type} [∀ i, Data (A i)] {x y : ∀ i, A i}
private def restricted (c : Ctx I) (p : I → Prop) : Ctx {i // p i} where
  base i := c.base i
  tape i := c.tape i
  two i := c.two i
  fits := by
    obtain ⟨k,h⟩ := c.fits
    exact ⟨k,fun i => h i⟩
private theorem restrict_ext (c : Ctx I) (p : I → Prop) :
    Ext c (restricted c p) Subtype.val :=
  ⟨fun _ => rfl,poly_tape _⟩
private theorem poly_test {v : I → T} (g : Poly c v)
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) ≠ T.z) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, v (r j) = T.z) → Poly d (fun j => x (r j))) : Poly c x := by
  obtain ⟨p,k,hp⟩ := g
  obtain ⟨q,l,hq⟩ := yes (restrict_ext c (fun i => v i ≠ T.z)) fun j => j.property
  obtain ⟨r,m,hr⟩ := no (restrict_ext c (fun i => v i = T.z)) fun j => j.property
  have gt := bd_pow c k
  refine poly_make (.test p q r)
    (bd_add (bd_add (bd_add (bd_add (bd_add gt (bd_pow c l)) (bd_pow c m))
      c.fits) gt) (bd_const c 1)) (fun i => ?_)
  obtain ⟨tag,code,guardEval⟩ := hp i
  change v i = tag at code
  have sizeTag := eval_size guardEval
  cases tag with
  | z =>
    obtain ⟨out,rep,branch⟩ := hr ⟨i,code⟩
    change Eval r (c.tape i) out (c.base i ^ m) at branch
    exact ⟨out,rep,(guardEval.no branch).weaken (by omega)⟩
  | p a b =>
    have nz : v i ≠ T.z := by simp [code]
    obtain ⟨out,rep,branch⟩ := hq ⟨i,nz⟩
    change Eval q (c.tape i) out (c.base i ^ l) at branch
    exact ⟨out,rep,(guardEval.yes branch).weaken (by omega)⟩
variable {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
theorem poly_cases (g : Poly c (fun i => decide (p i)))
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, p (r j)) → Poly d (fun j => x (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, ¬ p (r j)) → Poly d (fun j => x (r j))) : Poly c x := by
  have test : Poly c (fun i => flag (decide (p i))) := poly_change g (fun _ _ rep => rep)
  refine poly_test test (fun e ready => yes e ?_) (fun e ready => no e ?_)
  · intro j
    by_contra notP
    exact ready j (by simp [flag,notP])
  · intro j isP
    simpa [flag,isP] using ready j
theorem poly_if (g : Poly c (fun i => decide (p i))) (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => if p i then x i else y i) := by
  refine poly_cases g (fun e all => poly_change (poly_pull h e) ?_)
    (fun e all => poly_change (poly_pull k e) ?_)
  · intro j a rep
    simpa only [if_pos (all j)] using rep
  · intro j a rep
    simpa only [if_neg (all j)] using rep
theorem poly_bool (c : Ctx I) (b : Bool) : Poly c (fun _ => b) := by
  cases b
  · exact poly_change (poly_z c) (fun _ _ rep => rep)
  · refine poly_make (.pair .zero .zero)
      (bd_add (bd_add (bd_add c.fits c.fits) c.fits) (bd_const c 5)) (fun i => ?_)
    exact ⟨.p .z .z,rfl,((Eval.zero (c.tape i)).pair (.zero _)).weaken (by simp [size]; omega)⟩
theorem poly_not (g : Poly c (fun i => decide (p i))) : Poly c (fun i => decide (¬p i)) := by
  refine poly_change (poly_if g (poly_bool c false) (poly_bool c true)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_and (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∧ q i)) := by
  refine poly_change (poly_if g h (poly_bool c false)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_or (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ∨ q i)) := by
  refine poly_change (poly_if g (poly_bool c true) h) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_iff (g : Poly c (fun i => decide (p i))) (h : Poly c (fun i => decide (q i))) :
    Poly c (fun i => decide (p i ↔ q i)) := by
  refine poly_change (poly_if g h (poly_not h)) (fun i a rep => ?_)
  by_cases ready : p i <;> simpa [ready] using rep
theorem poly_tag {x : I → T} (h : Poly c x) : Poly c (fun i => decide (x i ≠ T.z)) := by
  refine poly_test h (fun {J d r} _ all => poly_change (poly_bool d true) ?_)
    (fun {J d r} _ all => poly_change (poly_bool d false) ?_)
  · intro j a rep
    simpa [all j] using rep
  · intro j a rep
    simpa [all j] using rep
end Lax610153Proofs

-- Lax610153Proofs.PolySize
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)] {x : ∀ i, A i}
theorem poly_len (h : Poly c x) : Bdd c.base (fun i => len (x i)) := by
  obtain ⟨p,k,h⟩ := h
  refine ⟨k,fun i => ?_⟩
  obtain ⟨y,r,t⟩ := h i
  exact (data_size r).symm.le.trans (eval_size t)
theorem poly_nat_bound {n : I → ℕ} (h : Poly c n) : Bdd c.base n :=
  bd_mono (poly_len h) (fun i => by change n i ≤ 2*n i+1; omega)
theorem poly_const (c : Ctx I) (n : ℕ) : Poly c (fun _ => n) := by
  induction n with
  | zero => exact poly_change (poly_z c) (fun _ _ r => r)
  | succ n ih =>
    apply poly_change (poly_pair (poly_z c) ih)
    rintro i _ ⟨a,b,ha,hb,rfl⟩
    change unary (n+1) = _
    rw [unary]
    exact congrArg₂ T.p ha hb
theorem poly_next {n : I → ℕ} (h : Poly c n) : Poly c (fun i => n i+1) := by
  apply poly_change (poly_pair (poly_z c) h)
  rintro i _ ⟨a,b,ha,hb,rfl⟩
  change unary (n i+1) = _
  rw [unary]
  exact congrArg₂ T.p ha hb
theorem poly_fin_val {n : I → ℕ} {x : ∀ i, Fin (n i)} (h : Poly c x) :
    Poly c (fun i => (x i).val) := poly_change h (fun _ _ r => r)
theorem poly_fin {n : I → ℕ} {x : ∀ i, Fin (n i)}
    (h : Poly c (fun i => (x i).val)) : Poly c x := poly_change h (fun _ _ r => r)
theorem len_pair {U V : Type} [Width U] [Width V] (u : U) (v : V) :
    len (u,v) = 1 + len u + len v := rfl
theorem len_nat (n : ℕ) : len n = 2*n+1 := rfl
theorem len_bin (n : ℕ) : len (Bin.mk n) = size (binary n) := rfl
theorem len_fin {n : ℕ} (i : Fin n) : len i = 2*i.val+1 := rfl
theorem len_bool (b : Bool) : len b ≤ 3 := flag_size b
omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_congr {x y : ∀ i, A i} (h : Poly c x) (he : ∀ i, x i = y i) : Poly c y :=
  funext he ▸ h
end Lax610153Proofs

-- Lax610153Proofs.ListMachineParts
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
theorem poly_nil (c : Ctx I) : Poly c (fun i => ([] : List (A i))) :=
  poly_change (poly_z c) (fun _ _ rep => (show T.z = _ from rep).symm)
theorem poly_cons {a : ∀ i, A i} {l : ∀ i, List (A i)} (ha : Poly c a) (hl : Poly c l) :
    Poly c (fun i => a i :: l i) :=
  poly_change (poly_pair ha hl) (fun _ _ rep => rep)
theorem poly_uncons {a : ∀ i, A i} {l : ∀ i, List (A i)}
    (h : Poly c (fun i => a i :: l i)) : Poly c (fun i => (a i,l i)) :=
  poly_change h (fun _ _ rep => rep)
theorem poly_list_nonempty {l : ∀ i, List (A i)} (h : Poly c l) :
    Poly c (fun i => !(l i).isEmpty) := by
  classical
  obtain ⟨p, k, eval⟩ := h
  let tree (i : I) := (eval i).choose
  have compute : Poly c tree :=
    ⟨p,k,fun i => ⟨tree i,rfl,(eval i).choose_spec.2⟩⟩
  refine poly_congr (poly_tag compute) fun i => ?_
  have rep : seqCode (l i) (tree i) := (eval i).choose_spec.1
  cases eq : l i with
  | nil =>
    rw [eq] at rep
    change tree i = .z at rep
    simp [rep]
  | cons a rest =>
    rw [eq] at rep
    obtain ⟨x,y,_,_,fork⟩ := rep
    simp [fork]
theorem len_list_cons {A : Type} [Width A] (a : A) (l : List A) :
    len (a::l) = 1 + len a + len l := by
  change 1 + ((a::l).map fun x => 1 + len x).sum =
    1 + len a + (1 + (l.map fun x => 1 + len x).sum)
  simp only [List.map_cons, List.sum_cons]
  omega
theorem list_length_le_len {A : Type} [Width A] (l : List A) : l.length ≤ len l := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    rw [len_list_cons, List.length_cons]
    omega
theorem len_list_sublist {A : Type} [Width A] {l r : List A} (sub : List.Sublist l r) : len l ≤ len r := by
  induction sub with
  | slnil => exact le_rfl
  | cons a _ ih => rw [len_list_cons]; omega
  | cons_cons a _ ih => rw [len_list_cons, len_list_cons]; omega
end Lax610153Proofs

-- Lax610153Proofs.PolyLoop
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
private structure LoopInput {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) where
  index : I
  progress : ℕ
  within : progress ≤ n index
  tree : T
  represents : Rep (s index progress) tree
private theorem run_to_end {I : Type} {A : I → Type} [∀ i, Data (A i)]
    (s : ∀ i, ℕ → A i) (n fuel : I → ℕ) (tape : I → T) (body : Prog)
    (exec : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (tape i) a) (.p (flag (decide (j < n i))) (.p (tape i) b)) (fuel i))
    (i : I) (j : ℕ) (within : j ≤ n i) (a : T) (valid : Rep (s i j) a) :
    ∃ b, Rep (s i (n i)) b ∧
      Eval (.loop body) (.p (tape i) a) (.p (tape i) b) ((n i-j+1)*(fuel i+1)) := by
  obtain ⟨next, rep, first⟩ := exec i j within a valid
  by_cases more : j < n i
  · have within' : j + 1 ≤ n i := more
    rw [min_eq_left within'] at rep
    have again : Eval body (.p (tape i) a) (.p (.p .z .z) (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    obtain ⟨b, rb, rest⟩ := run_to_end s n fuel tape body exec i (j+1) within' next rep
    refine ⟨b, rb, (again.more rest).weaken (le_of_eq ?_)⟩
    calc
      fuel i + (n i-(j+1)+1)*(fuel i+1) + 1 =
          ((n i-(j+1)+1)+1)*(fuel i+1) := by
        conv => rhs; rw [Nat.add_mul, Nat.one_mul]
        omega
      _ = (n i-j+1)*(fuel i+1) := by congr 1; omega
  · have done : j = n i := by omega
    rw [min_eq_right (by omega : n i ≤ j+1)] at rep
    have last : Eval body (.p (tape i) a) (.p .z (.p (tape i) next)) (fuel i) := by
      simpa [flag, more] using first
    exact ⟨next, rep, last.stop |>.weaken (by rw [done]; simp)⟩
termination_by n i-j
decreasing_by omega
private theorem prepare_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    ∃ (p : Prog) (startPower bodyPower : ℕ), ∀ i, ∃ y,
      Rep (s i (n i)) y ∧ Eval p (c.tape i) (.p (c.tape i) y)
        (c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1) := by
  obtain ⟨statePower, stateBound⟩ := fits
  let d : Ctx (LoopInput s n) := {
    base := fun q => c.base q.index
    tape := fun q => .p (c.tape q.index) q.tree
    two := fun q => c.two q.index
    fits := by
      obtain ⟨k, bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (bd_pow c statePower)
      refine ⟨k, fun q => ?_⟩
      have h := stateBound q.index q.progress q.within
      rw [← data_size q.represents] at h
      exact (Nat.add_le_add_left h (1 + size (c.tape q.index))).trans (bound q.index) }
  have read : Poly d (fun q => (c.tape q.index, s q.index q.progress)) := by
    refine poly_change (poly_tape d) (fun q t h => ?_)
    change d.tape q = t at h
    subst t
    exact ⟨_, _, rfl, q.represents, rfl⟩
  have previous := poly_fst read
  have extend : Ext c d LoopInput.index := ⟨fun _ => rfl, previous⟩
  have advance := step (u := LoopInput.progress) extend LoopInput.within (poly_snd read)
  have arrange := poly_pair (poly_fst advance) (poly_pair previous (poly_snd advance))
  obtain ⟨body, bodyPower, execute⟩ := arrange
  let fuel := fun i => c.base i ^ bodyPower
  have advanceEval : ∀ i j, j ≤ n i → ∀ a : T, Rep (s i j) a →
      ∃ b, Rep (s i (min (j+1) (n i))) b ∧
        Eval body (.p (c.tape i) a) (.p (flag (decide (j < n i))) (.p (c.tape i) b)) (fuel i) := by
    intro i j h a ha
    obtain ⟨_, ⟨f, _, hf, ⟨t, b, ht, hb, rfl⟩, rfl⟩, exec⟩ :=
      execute (⟨i, j, h, a, ha⟩ : LoopInput s n)
    change flag (decide (j < n i)) = f at hf
    change c.tape i = t at ht
    subst f t
    exact ⟨b, hb, exec⟩
  obtain ⟨start, startPower, startEval⟩ := poly_pair (poly_tape c) init
  refine ⟨.comp start (.loop body), startPower, bodyPower, fun i => ?_⟩
  obtain ⟨_, ⟨t, a, ht, ra, rfl⟩, fromStart⟩ := startEval i
  change c.tape i = t at ht
  subst t
  obtain ⟨b, rb, toEnd⟩ :=
    run_to_end s n fuel c.tape body advanceEval i 0 (Nat.zero_le _) a ra
  exact ⟨b, rb, fromStart.comp toEnd⟩
theorem poly_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (times : Bdd c.base n)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Poly c (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_add times (bd_const c 1))
    (bd_add (bd_pow c bodyPower) (bd_const c 1))
  have result : Poly c (fun i => (c.tape i, s i (n i))) := by
    refine poly_make p
      (bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)) (fun i => ?_)
    obtain ⟨y, ry, ey⟩ := exec i
    exact ⟨_, ⟨_, _, rfl, ry, rfl⟩, ey⟩
  exact poly_snd result
theorem scaled_snd {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Data (B i)] {factor : I → ℕ} {z : ∀ i, A i × B i}
    (h : Scaled c factor z) (pos : ∀ i, 0 < factor i) :
    Scaled c factor (fun i => (z i).2) := by
  obtain ⟨p,k,exec⟩ := h
  obtain ⟨l,bound⟩ := bd_add (bd_mul (bd_const c 2) (bd_pow c k)) (bd_const c 2)
  refine ⟨.comp p .snd,l,fun i => ?_⟩
  obtain ⟨_, ⟨x,y,_,ry,rfl⟩,ev⟩ := exec i
  have output := eval_size ev
  simp only [size] at output
  refine ⟨y,ry,(ev.comp (.snd x y)).weaken ?_⟩
  calc
    factor i * c.base i ^ k + (size x + size y + 2) + 1 ≤
        factor i * (2 * c.base i ^ k) + 2 := by
      rw [Nat.mul_comm 2 (c.base i ^ k), ← Nat.mul_assoc, Nat.mul_two]
      omega
    _ ≤ factor i * (2 * c.base i ^ k) + factor i * 2 :=
      Nat.add_le_add_left (by have := pos i; omega) _
    _ = factor i * (2 * c.base i ^ k + 2) := (Nat.mul_add ..).symm
    _ ≤ factor i * c.base i ^ l := Nat.mul_le_mul_left _ (bound i)
theorem scaled_loop {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    (s : ∀ i, ℕ → A i) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (pos : ∀ i, 0 < n i)
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j ≤ n (r j)) → Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => (decide (u j < n (r j)), s (r j) (min (u j + 1) (n (r j)))))) :
    Scaled c n (fun i => s i (n i)) := by
  obtain ⟨p, startPower, bodyPower, exec⟩ := prepare_loop s n init fits step
  have loopCost := bd_mul (bd_const c 2) (bd_add (bd_pow c bodyPower) (bd_const c 1))
  obtain ⟨k, bound⟩ := bd_add (bd_add (bd_pow c startPower) loopCost) (bd_const c 1)
  have result : Scaled c n (fun i => (c.tape i, s i (n i))) := by
    refine ⟨p,k,fun i => ?_⟩
    obtain ⟨y,ry,ev⟩ := exec i
    refine ⟨_,⟨_,_,rfl,ry,rfl⟩,ev.weaken ?_⟩
    have positive := pos i
    calc
      c.base i ^ startPower + (n i+1)*(c.base i ^ bodyPower+1) + 1 ≤
          n i * c.base i ^ startPower + (n i*2)*(c.base i ^ bodyPower+1) + n i * 1 := by
        apply Nat.add_le_add
        · apply Nat.add_le_add
          · simpa using Nat.mul_le_mul_right (c.base i ^ startPower) (Nat.one_le_of_lt positive)
          · exact Nat.mul_le_mul_right _ (by omega)
        · simpa using Nat.one_le_of_lt positive
      _ = n i * (c.base i ^ startPower + 2*(c.base i ^ bodyPower+1) + 1) := by
        simp only [Nat.mul_add, Nat.mul_assoc]
      _ ≤ n i * c.base i ^ k := Nat.mul_le_mul_left _ (bound i)
  exact scaled_snd result pos
end Lax610153Proofs

-- Lax610153Proofs.ListMachine
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem poly_fold {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {l : ∀ i, List (A i)} {z : ∀ i, B i}
    (f : ∀ i, B i → A i → B i) (ls : Poly c l) (init : Poly c z)
    (fits : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (z i)) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ l (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => (l i).foldl (f i) (z i)) := by
  let n (i : I) := (l i).length
  let state (i : I) (u : ℕ) :=
    ((l i).drop u, ((l i).take u).foldl (f i) (z i))
  have lengthBound : Bdd c.base (fun i => len (l i)) := poly_len ls
  have times : Bdd c.base n := bd_mono lengthBound (fun i => list_length_le_len (l i))
  have initial : Poly c (fun i => state i 0) := by
    simpa [state] using poly_pair ls init
  have stateBound : ∃ k : ℕ, ∀ i u, u ≤ n i → len (state i u) ≤ c.base i ^ k := by
    obtain ⟨k,hk⟩ := fits
    obtain ⟨K,hK⟩ := bd_add (bd_add (bd_const c 1) lengthBound) (bd_pow c k)
    refine ⟨K,fun i u _ => ?_⟩
    change len ((l i).drop u, ((l i).take u).foldl (f i) (z i)) ≤ c.base i ^ K
    rw [len_pair]
    exact (Nat.add_le_add (Nat.add_le_add_left (len_list_sublist (List.drop_sublist u (l i))) 1)
      (hk i _ (List.take_prefix u (l i)))).trans (hK i)
  have run := poly_loop state n initial times stateBound ?_
  · exact poly_congr (poly_snd run) (fun i => by simp [state,n])
  · intro J d r u ext within current
    have suffix := poly_fst current
    have acc := poly_snd current
    have guard : Poly d (fun j => decide (u j < n (r j))) := by
      apply poly_congr (poly_list_nonempty suffix)
      intro j
      change (!((l (r j)).drop (u j)).isEmpty) = decide (u j < n (r j))
      by_cases active : u j < n (r j)
      · have nonempty : ((l (r j)).drop (u j)).isEmpty = false := by
          rw [List.drop_eq_getElem_cons active]
          rfl
        rw [nonempty, decide_eq_true active]
        rfl
      · have empty : (l (r j)).drop (u j) = [] :=
          List.drop_eq_nil_iff.mpr (Nat.le_of_not_gt active)
        simp [empty,active]
    refine poly_cases guard ?_ ?_
    · intro K e t ext' active
      let a (k : K) := (l (r (t k)))[u (t k)]'(active k)
      let tail (k : K) := (l (r (t k))).drop (u (t k)+1)
      have cons : Poly e (fun k => a k :: tail k) :=
        poly_congr (poly_pull suffix ext') (fun k => List.drop_eq_getElem_cons (active k))
      have split := poly_uncons cons
      have previous : Poly e (fun k => (state (r (t k)) (u (t k))).2) :=
        poly_pull (r := t) acc ext'
      have update := step (r := fun k => r (t k)) (a := a) (ext_trans ext ext')
        (fun k => List.getElem_mem (active k)) previous (poly_fst split)
      refine poly_congr (poly_pair (poly_bool e true) (poly_pair (poly_snd split) update)) ?_
      intro k
      have bound : u (t k)+1 ≤ n (r (t k)) := active k
      simp only [active k, decide_true, min_eq_left bound, state, tail]
      rw [List.take_succ_eq_append_getElem (active k), List.foldl_append]
      rfl
    · intro K e t ext' stop
      refine poly_congr (poly_pair (poly_bool e false) (poly_pull current ext')) ?_
      intro k
      have done : u (t k) = n (r (t k)) :=
        le_antisymm (within (t k)) (Nat.le_of_not_gt (stop k))
      have final : min (u (t k)+1) (n (r (t k))) = u (t k) := by omega
      simp only [stop k, decide_false, final]
end Lax610153Proofs

-- Lax610153Proofs.SetFold
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem poly_empty {I : Type} (c : Ctx I) (A : I → Type) [∀ i, Data (A i)] :
    Poly c (fun i => (∅ : Finset (A i))) := by
  refine poly_change (poly_nil (A := A) c) fun i t h => ?_
  exact ⟨[],List.nodup_nil,fun _ => by simp,h⟩
theorem poly_insert_new {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, DecidableEq (A i)] {a : ∀ i, A i} {s : ∀ i, Finset (A i)}
    (x : Poly c a) (y : Poly c s) (ne : ∀ i, a i ∉ s i) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_change (poly_pair x y) ?_
  rintro i _ ⟨u,v,ha,⟨l,unique,members,code⟩,rfl⟩
  refine ⟨a i :: l,List.nodup_cons.mpr ⟨fun h => ne i ((members _).mp h),unique⟩,?_,
    ⟨u,v,ha,code,rfl⟩⟩
  intro b
  rw [List.mem_cons,Finset.mem_insert,members]
theorem poly_set_list {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    {s : ∀ i, Finset (A i)} (h : Poly c s) :
    ∃ l : ∀ i, List (A i), Poly c l ∧ (∀ i, (l i).Nodup) ∧
      (∀ i a, a ∈ l i ↔ a ∈ s i) := by
  classical
  obtain ⟨p,k,run⟩ := h
  have read (i : I) : ∃ (l : List (A i)) (t : T), l.Nodup ∧
      (∀ a, a ∈ l ↔ a ∈ s i) ∧ seqCode l t ∧ Eval p (c.tape i) t (c.base i ^ k) := by
    obtain ⟨t,⟨l,nodup,items,code⟩,eval⟩ := run i
    exact ⟨l,t,nodup,items,code,eval⟩
  choose l t nodup items code eval using read
  exact ⟨l,⟨p,k,fun i => ⟨t i,code i,eval i⟩⟩,nodup,items⟩
theorem poly_fold_set {I : Type} {c : Ctx I} {A B : I → Type}
    [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
    [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
    {s : ∀ i, Finset (A i)}
    (g : ∀ i, Finset (A i) → B i) (f : ∀ i, B i → A i → B i)
    (ls : Poly c s) (init : Poly c (fun i => g i ∅))
    (fits : ∃ k : ℕ, ∀ i u, u ⊆ s i → len (g i u) ≤ c.base i ^ k)
    (ins : ∀ i u a, u ⊆ s i → a ∈ s i → a ∉ u → g i (insert a u) = f i (g i u) a)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I}
      {b : ∀ j, B (r j)} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d b → Poly d a →
      Poly d (fun j => f (r j) (b j) (a j))) :
    Poly c (fun i => g i (s i)) := by
  obtain ⟨l,poly,nodup,items⟩ := poly_set_list ls
  have invariant (i : I) (ys : List (A i)) (unique : ys.Nodup) (within : ∀ y ∈ ys, y ∈ s i) :
      ys.foldl (f i) (g i ∅) = g i ys.toFinset := by
    induction ys using List.reverseRecOn with
    | nil => rfl
    | append_singleton rest a ih =>
      have members : ∀ y ∈ rest, y ∈ s i :=
        fun y hy => within y (List.mem_append_left _ hy)
      have sub : rest.toFinset ⊆ s i := fun _ hy => members _ (List.mem_toFinset.mp hy)
      have ha : a ∈ s i := within a (List.mem_append_right _ (by simp))
      have ne : a ∉ rest.toFinset := by
        intro old
        exact (List.nodup_append'.mp unique).2.2 (List.mem_toFinset.mp old) (by simp)
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil,
        ih (List.nodup_append'.mp unique).1 members, List.toFinset_append,
        show ([a] : List (A i)).toFinset = {a} by simp, Finset.union_singleton, ins i _ _ sub ha ne]
  have length_fit : ∃ k : ℕ, ∀ i ys, List.IsPrefix ys (l i) →
      len (ys.foldl (f i) (g i ∅)) ≤ c.base i ^ k := by
    obtain ⟨k, bound⟩ := fits
    refine ⟨k,fun i ys pref => ?_⟩
    have fromSet : ∀ y ∈ ys, y ∈ s i := fun y hy => (items i y).mp (pref.sublist.subset hy)
    rw [invariant i ys (pref.sublist.nodup (nodup i)) fromSet]
    exact bound i _ (fun _ hy => fromSet _ (List.mem_toFinset.mp hy))
  have folded := poly_fold f poly init length_fit
    (fun ext h => step ext (fun j => (items _ _).mp (h j)))
  refine poly_congr folded fun i => ?_
  rw [invariant i (l i) (nodup i) (fun y => (items i y).mp)]
  congr 1
  ext a
  exact List.mem_toFinset.trans (items i a)
end Lax610153Proofs

-- Lax610153Proofs.PolyCounter
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {n : I → ℕ}
theorem poly_ne_zero (h : Poly c n) : Poly c (fun i => decide (n i ≠ 0)) := by
  have p : Poly c (fun i => unary (n i)) := poly_change h (fun _ _ r => r)
  refine poly_congr (poly_tag p) (fun i => ?_)
  cases n i <;> simp [unary]
theorem poly_pred (h : Poly c n) : Poly c (fun i => n i - 1) := by
  refine poly_cases (poly_ne_zero h) ?_ ?_
  · intro J d r e ne
    have p : Poly d (fun j => (T.z,n (r j)-1)) := by
      refine poly_change (poly_pull h e) (fun j t code => ?_)
      change unary (n (r j)) = t at code
      have hj := ne j
      cases e0 : n (r j) with
      | zero => exact (hj e0).elim
      | succ m =>
        exact ⟨.z,unary m,rfl,rfl,by rw [← code,e0,unary]⟩
    exact poly_snd p
  · intro J d r _ he
    exact poly_congr (poly_const d 0) (fun j => by have := he j; omega)
end Lax610153Proofs

-- Lax610153Proofs.PolyIter
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
    [∀ i, Width (A i)] [∀ i, Sized (A i)]
theorem poly_iter (s : ∀ i, ℕ → A i) {n : I → ℕ}
    (pn : Poly c n) (init : Poly c (fun i => s i 0))
    (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → (∀ j, u j < n (r j)) → Poly d u →
      Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  let w := fun i j => (n i-j,j,s i j)
  have start : Poly c (fun i => w i 0) := poly_pair pn (poly_pair (poly_const c 0) init)
  have times := poly_nat_bound pn
  have small : ∃ k : ℕ, ∀ i j, j ≤ n i → len (w i j) ≤ c.base i ^ k := by
    obtain ⟨l,h⟩ := fits
    obtain ⟨k,hk⟩ := bd_add (bd_add (bd_mul (bd_const c 2) times) (bd_pow c l)) (bd_const c 4)
    refine ⟨k, fun i j hj => le_trans ?_ (hk i)⟩
    dsimp only [w]
    rw [len_pair,len_pair,len_nat,len_nat]
    have := h i j hj
    omega
  suffices last : Poly c (fun i => w i (n i)) from poly_snd (poly_snd last)
  refine poly_loop w n start times small ?_
  intro J d r u e range data
  have left := poly_fst data
  have idx : Poly d u := poly_fst (poly_snd data)
  have val := poly_snd (poly_snd data)
  refine poly_cases (poly_ne_zero left) ?_ ?_
  · intro K z a f guard
    have lt (v : K) : u (a v) < n (r (a v)) := by
      have q : n (r (a v))-u (a v) ≠ 0 := guard v
      omega
    have index := poly_pull idx f
    have update := step (u := fun v => u (a v)) (ext_trans e f) lt index (poly_pull val f)
    refine poly_congr (poly_pair (poly_bool z true) (poly_pair (poly_pred (poly_pull left f))
      (poly_pair (poly_next index) update))) (fun v => ?_)
    simp only [w,lt v,decide_true,min_eq_left (Nat.succ_le_of_lt (lt v)),Nat.sub_sub]
  · intro K z a f guard
    refine poly_congr (poly_pair (poly_bool z false) (poly_pull data f)) (fun v => ?_)
    have q : ¬n (r (a v))-u (a v) ≠ 0 := guard v
    have eq : u (a v) = n (r (a v)) := by have := range (a v); omega
    simp [eq]
end Lax610153Proofs

-- Lax610153Proofs.PolyNat
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {m n : I → ℕ}
private theorem nat_iter (s : I → ℕ → ℕ) (count : Poly c n)
    (init : Poly c (fun i => s i 0)) {b : I → ℕ} (bound : Bdd c.base b)
    (bounded : ∀ i j, j ≤ n i → s i j ≤ b i)
    (step : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ},
      Ext c d r → Poly d (fun j => s (r j) (u j)) → Poly d (fun j => s (r j) (u j + 1))) :
    Poly c (fun i => s i (n i)) := by
  refine poly_iter s count init ?_ (fun e _ _ old => step e old)
  obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) bound) (bd_const c 1)
  refine ⟨k,fun i j range => ?_⟩
  rw [len_nat]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (bounded i j range)) 1).trans (hk i)
theorem poly_add (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i + n i) := by
  refine nat_iter (fun i j => m i+j) k h (bd_add (poly_nat_bound h) (poly_nat_bound k))
    (fun i j hj => Nat.add_le_add_left hj (m i)) ?_
  intro J d r u ext curr
  exact poly_next curr
theorem poly_sub (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i - n i) := by
  refine nat_iter (fun i j => m i-j) k (poly_congr h (fun i => (Nat.sub_zero (m i)).symm))
    (poly_nat_bound h) (fun i j _ => Nat.sub_le (m i) j) ?_
  intro J d r u ext curr
  exact poly_congr (poly_pred curr) (fun j => Nat.sub_sub (m (r j)) (u j) 1)
theorem poly_mul (h : Poly c m) (k : Poly c n) : Poly c (fun i => m i * n i) := by
  refine nat_iter (fun i j => m i*j) k (poly_congr (poly_const c 0) (fun i => (Nat.mul_zero (m i)).symm))
    (bd_mul (poly_nat_bound h) (poly_nat_bound k)) (fun i j hj => Nat.mul_le_mul_left (m i) hj) ?_
  intro J d r u ext curr
  exact poly_congr (poly_add curr (poly_pull h ext)) (fun j => (Nat.mul_succ (m (r j)) (u j)).symm)
theorem poly_lt (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i < n i)) := by
  refine poly_congr (poly_ne_zero (poly_sub k h)) (fun i => ?_)
  by_cases lt : m i < n i
  · have nz : n i - m i ≠ 0 := by omega
    simp [lt,nz]
  · have zero : n i - m i = 0 := by omega
    simp [lt,zero]
theorem poly_le (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i ≤ n i)) := by
  refine poly_congr (poly_not (poly_lt k h)) (fun i => ?_)
  simp only [Nat.not_lt]
theorem poly_eq (h : Poly c m) (k : Poly c n) : Poly c (fun i => decide (m i = n i)) := by
  refine poly_congr (poly_and (poly_le h k) (poly_le k h)) (fun i => ?_)
  have same : (m i ≤ n i ∧ n i ≤ m i) ↔ m i = n i :=
    ⟨fun ⟨a,b⟩ => Nat.le_antisymm a b, fun eq => ⟨eq.le,eq.ge⟩⟩
  simp only [same]
theorem poly_min (h : Poly c m) (k : Poly c n) : Poly c (fun i => min (m i) (n i)) := by
  apply poly_congr (poly_if (poly_le h k) h k)
  intro i
  by_cases le : m i ≤ n i
  · rw [if_pos le,min_eq_left le]
  · rw [if_neg le,min_eq_right (Nat.le_of_not_ge le)]
end Lax610153Proofs

-- Lax610153Proofs.TestCore
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Data (B i)] {J : Type} {d : Ctx J} {r : J → I}
theorem access_pull {f : ∀ i, A i → B i} (h : Access c f) (e : Ext c d r) :
    Access d (fun j => f (r j)) :=
  fun u a => h (ext_trans e u) a
theorem poly_decide {p q : I → Prop} [∀ i, Decidable (p i)] [∀ i, Decidable (q i)]
    (h : Poly c (fun i => decide (p i))) (g : ∀ i, p i ↔ q i) :
    Poly c (fun i => decide (q i)) := by
  refine poly_congr h fun i => ?_
  exact decide_eq_decide.mpr (g i)
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
theorem tests_pull (h : TestsEq c A) (e : Ext c d r) :
    TestsEq d (fun j => A (r j)) :=
  fun u a b => h (ext_trans e u) a b
theorem tests_pair (a : TestsEq c A) (b : TestsEq c B) :
    TestsEq c (fun i => A i × B i) := by
  intro K z s x y u l h
  exact poly_decide (poly_and (a u (poly_fst l) (poly_fst h))
    (b u (poly_snd l) (poly_snd h))) (fun _ => Prod.ext_iff.symm)
theorem tests_nat (c : Ctx I) : TestsEq c (fun _ => ℕ) :=
  fun _ => poly_eq
theorem tests_fin (c : Ctx I) (n : I → ℕ) : TestsEq c (fun i => Fin (n i)) := by
  intro K z s x y u l h
  exact poly_decide (poly_eq (poly_fin_val l) (poly_fin_val h)) (fun _ => Fin.ext_iff.symm)
end Lax610153Proofs

-- Lax610153Proofs.SetQueryPred
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
  {s : ∀ i, Finset (A i)}
theorem poly_nonempty (ls : Poly c s) : Poly c (fun i => decide ((s i).Nonempty)) := by
  obtain ⟨l,read,_,items⟩ := poly_set_list ls
  refine poly_congr (poly_list_nonempty read) fun i => ?_
  cases eq : l i with
  | nil =>
    have none : ¬ (s i).Nonempty := by
      rintro ⟨a,ha⟩
      simpa [eq] using (items i a).mpr ha
    simp [none]
  | cons a rest =>
    have found : (s i).Nonempty := ⟨a,(items i a).mp (by rw [eq]; exact List.mem_cons_self)⟩
    simp [found]
variable [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
theorem poly_all (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∀ a ∈ s i, p i a)) := by
  refine poly_fold_set (B := fun _ => Bool) (fun i u => decide (∀ a ∈ u, p i a))
    (fun i b a => b && decide (p i a)) ls ?_ ?_ ?_ ?_
  · exact poly_congr (poly_bool c true) (fun _ => by simp)
  · refine ⟨2, fun i u _ => (len_bool _).trans ?_⟩
    exact (by decide : 3 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_left (c.two i) _)
  · intro i u a _ _ _
    by_cases yes : p i a <;> simp [yes]
  · intro J d r b a ext mem hb ha
    have guard : Poly d (fun j => decide (b j = true)) :=
      poly_congr hb (fun j => by cases b j <;> decide)
    refine poly_congr (poly_and guard (op ext mem ha)) (fun j => ?_)
    cases b j <;> simp
theorem poly_exists (p : ∀ i, A i → Prop) [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
      Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => decide (∃ a ∈ s i, p i a)) := by
  have all := poly_all (fun i a => ¬ p i a) ls (fun e mem ha => poly_not (op e mem ha))
  exact poly_decide (poly_not all) (fun _ => by simp [not_forall])
end Lax610153Proofs

-- Lax610153Proofs.MemberBound
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem len_set_member {A : Type} [Width A] {a : A} {s : Finset A} (h : a ∈ s) :
    len a ≤ len s := by
  change len a ≤ 1 + ∑ x ∈ s, (1 + len x)
  have term := Finset.single_le_sum (f := fun x => 1 + len x) (fun _ _ => Nat.zero_le _) h
  omega
theorem len_set_mono {A : Type} [Width A] {s t : Finset A} (h : s ⊆ t) :
    len s ≤ len t := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + ∑ x ∈ t, (1 + len x)
  exact Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => Nat.zero_le _)) 1
theorem card_le_len {A : Type} [Width A] (s : Finset A) : s.card ≤ len s := by
  change s.card ≤ 1 + ∑ x ∈ s, (1 + len x)
  have h : (∑ _ ∈ s, (1 : ℕ)) ≤ ∑ x ∈ s, (1 + len x) :=
    Finset.sum_le_sum (fun _ _ => Nat.le_add_right _ _)
  rw [Finset.sum_const_nat (fun _ _ => rfl), Nat.mul_one] at h
  omega
theorem len_set_bound {A : Type} [Width A] {s : Finset A} {m : ℕ}
    (h : ∀ a ∈ s, len a ≤ m) : len s ≤ 1+s.card*(1+m) := by
  change 1 + (∑ x ∈ s, (1 + len x)) ≤ 1 + s.card * (1+m)
  have small : (∑ x ∈ s, (1 + len x)) ≤ ∑ _ ∈ s, (1 + m) :=
    Finset.sum_le_sum (fun x hx => Nat.add_le_add_left (h x hx) 1)
  rw [Finset.sum_const_nat (fun _ _ => rfl)] at small
  exact Nat.add_le_add_left small 1
private theorem seq_member {A : Type} [Data A] {a : A} {l : List A} {t : T}
    (enc : seqCode l t) (mem : a ∈ l) : ∃ x, Rep a x := by
  induction l generalizing t with
  | nil => simp at mem
  | cons y ys ih =>
    obtain ⟨u,v,hu,hv,_⟩ := enc
    rcases List.mem_cons.mp mem with rfl | h
    · exact ⟨u,hu⟩
    · exact ih hv h
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
  {s : ∀ i, Finset (A i)}
theorem poly_card_bound (ls : Poly c s) : Bdd c.base (fun i => (s i).card) :=
  bd_mono (poly_len ls) (fun i => card_le_len (s i))
theorem poly_member_bound (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    ∃ k : ℕ, ∀ i a, a ∈ s i → len (f i a) ≤ c.base i ^ k := by
  have repr : ∀ i a, a ∈ s i → ∃ x, Rep a x := by
    obtain ⟨_,_,runs⟩ := ls
    intro i a ha
    obtain ⟨_,⟨_,_,mem,enc⟩,_⟩ := runs i
    exact seq_member enc ((mem a).mpr ha)
  let J := Σ i, {a : A i // a ∈ s i}
  let enc (j : J) := Classical.choose (repr j.1 j.2.val j.2.property)
  have rc (j : J) : Rep j.2.val (enc j) := Classical.choose_spec (repr j.1 j.2.val j.2.property)
  let d : Ctx J := {
    base := fun j => c.base j.1
    tape := fun j => .p (c.tape j.1) (enc j)
    two := fun j => c.two j.1
    fits := by
      obtain ⟨k,bound⟩ := bd_add (bd_add (bd_const c 1) c.fits) (poly_len ls)
      refine ⟨k, fun j => ?_⟩
      have h := (data_size (rc j)).le.trans (len_set_member j.2.property)
      exact (Nat.add_le_add_left h (1 + size (c.tape j.1))).trans (bound j.1) }
  have read : Poly d (fun j => (c.tape j.1, j.2.val)) := by
    refine poly_change (poly_tape d) (fun j t h => ?_)
    change d.tape j = t at h
    subst t
    exact ⟨_,_,rfl,rc j,rfl⟩
  have extend : Ext c d (fun j => j.1) := ⟨fun _ => rfl,poly_fst read⟩
  obtain ⟨k,bound⟩ := poly_len (op extend (fun j => j.2.property) (poly_snd read))
  exact ⟨k, fun i a ha => bound ⟨i,⟨a,ha⟩⟩⟩
end Lax610153Proofs

-- Lax610153Proofs.SetQuery
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A : I → Type}
  [∀ i, Data (A i)] [∀ i, DecidableEq (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {a : ∀ i, A i} {s t : ∀ i, Finset (A i)}
theorem poly_mem (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => decide (a i ∈ s i)) := by
  refine poly_decide (poly_exists (fun i b => a i = b) ls
    (fun ext _ hy => eq ext (poly_pull x ext) hy)) ?_
  intro i
  exact ⟨fun ⟨_,hb,rfl⟩ => hb, fun ha => ⟨_,ha,rfl⟩⟩
theorem poly_subset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊆ t i)) := by
  exact poly_decide (poly_all (fun i a => a ∈ t i) ls
    (fun ext _ ha => poly_mem (tests_pull eq ext) ha (poly_pull lt ext))) (fun _ => Iff.rfl)
theorem poly_ssubset (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (s i ⊂ t i)) :=
  poly_decide (poly_and (poly_subset eq ls lt) (poly_not (poly_subset eq lt ls)))
    (fun _ => lt_iff_le_not_ge.symm)
theorem poly_disjoint (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => decide (Disjoint (s i) (t i))) := by
  exact poly_decide (poly_all (fun i a => a ∉ t i) ls
    (fun ext _ ha => poly_not (poly_mem (tests_pull eq ext) ha (poly_pull lt ext))))
    (fun _ => Finset.disjoint_left.symm)
theorem tests_set (eq : TestsEq c A) : TestsEq c (fun i => Finset (A i)) := by
  intro J d r x y ext hx hy
  have tests : TestsEq d (fun j => A (r j)) := tests_pull eq ext
  exact poly_decide (poly_and (poly_subset tests hx hy) (poly_subset tests hy hx))
    (fun _ => le_antisymm_iff.symm)
theorem poly_insert (eq : TestsEq c A) (x : Poly c a) (ls : Poly c s) :
    Poly c (fun i => insert (a i) (s i)) := by
  refine poly_cases (poly_mem eq x ls) ?_ ?_
  · intro J d r ext present
    exact poly_congr (poly_pull ls ext) (fun j => (Finset.insert_eq_of_mem (present j)).symm)
  · intro J d r ext absent
    exact poly_insert_new (poly_pull x ext) (poly_pull ls ext) absent
end Lax610153Proofs

-- Lax610153Proofs.SetRange
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {n : I → ℕ}
theorem poly_range (h : Poly c n) : Poly c (fun i => Finset.range (n i)) := by
  have count := poly_nat_bound h
  have bound := bd_add (bd_const c 1)
    (bd_mul count (bd_add (bd_mul (bd_const c 2) count) (bd_const c 2)))
  refine poly_iter (fun _ j => Finset.range j) h (poly_empty c (fun _ => ℕ)) ?_ ?_
  · obtain ⟨k,hk⟩ := bound
    refine ⟨k, fun i j hj => ?_⟩
    have fits : ∀ a ∈ Finset.range j, len a ≤ 2*n i+1 := by
      intro a ha
      rw [Finset.mem_range] at ha
      rw [len_nat]
      omega
    apply (len_set_bound fits).trans
    rw [Finset.card_range]
    exact (Nat.add_le_add_left (Nat.mul_le_mul hj (by omega)) 1).trans (hk i)
  · intro J d r u _ _ index old
    have fresh (j : J) : u j ∉ Finset.range (u j) := by simp
    refine poly_congr (poly_insert_new index old fresh) (fun j => ?_)
    ext a
    simp only [Finset.mem_insert, Finset.mem_range]
    omega
private theorem map_code {U V : Type} [Data U] [Data V] {l : List U} {t : T} {f : U → V}
    (enc : seqCode l t) (encode : ∀ x ∈ l, ∀ a, Rep x a → Rep (f x) a) :
    seqCode (l.map f) t := by
  induction l generalizing t with
  | nil => exact enc
  | cons x xs ih =>
    obtain ⟨a,b,ra,rb,rfl⟩ := enc
    exact ⟨a,b,encode x (by simp) a ra,ih rb (fun y hy => encode y (by simp [hy])),rfl⟩
theorem poly_univ (h : Poly c n) :
    Poly c (fun i => (Finset.univ : Finset (Fin (n i)))) := by
  refine poly_change (poly_range h) ?_
  rintro i t ⟨l,nodup,items,enc⟩
  by_cases empty : n i = 0
  · have nil : l = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a ha
      have lt := Finset.mem_range.mp ((items a).mp ha)
      omega
    subst l
    refine ⟨[], List.nodup_nil, ?_, enc⟩
    intro a
    have ha := a.isLt
    omega
  · let cast (a : ℕ) : Fin (n i) :=
      if ha : a < n i then ⟨a,ha⟩ else ⟨0,Nat.pos_of_ne_zero empty⟩
    have lt (a : ℕ) (ha : a ∈ l) := Finset.mem_range.mp ((items a).mp ha)
    have value (a : ℕ) (ha : a ∈ l) : (cast a).val = a := by simp [cast,lt a ha]
    refine ⟨l.map cast, List.Nodup.map_on ?_ nodup, ?_, map_code enc ?_⟩
    · intro x hx y hy eq
      simpa only [value x hx,value y hy] using congrArg Fin.val eq
    · intro a
      simp only [Finset.mem_univ, iff_true]
      have ha : a.val ∈ l := (items a.val).mpr (Finset.mem_range.mpr a.isLt)
      exact List.mem_map.mpr ⟨a.val,ha,Fin.ext (value a.val ha)⟩
    · intro a ha x hx
      change unary (cast a).val = x
      rw [value a ha]
      exact hx
variable {A : I → Type} [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {s : ∀ i, Finset (A i)}
theorem poly_card (h : Poly c s) : Poly c (fun i => (s i).card) := by
  classical
  refine poly_fold_set (fun _ u => u.card) (fun _ b _ => b+1) h
    (poly_const c 0) ?_ ?_ (fun _ _ b _ => poly_next b)
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) (poly_card_bound h)) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Finset.card_le_card sub)) 1).trans (hk i)
  · intro i u a _ _ fresh
    exact Finset.card_insert_of_notMem fresh
theorem poly_sum (f : ∀ i, A i → ℕ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => ∑ a ∈ s i, f i a) := by
  classical
  obtain ⟨m,hm⟩ := poly_member_bound f ls op
  have sumBound := bd_mul (poly_card_bound ls) (bd_pow c m)
  refine poly_fold_set (fun i u => ∑ a ∈ u, f i a) (fun i b a => b+f i a) ls
    (poly_congr (poly_const c 0) (fun _ => Finset.sum_empty.symm)) ?_ ?_
    (fun ext mem b a => poly_add b (op ext mem a))
  · obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) sumBound) (bd_const c 1)
    refine ⟨k, fun i u sub => ?_⟩
    have total : (∑ a ∈ u, f i a) ≤ (s i).card * c.base i ^ m := calc
      _ ≤ ∑ _ ∈ u, c.base i ^ m := Finset.sum_le_sum (fun a ha => by
        have small := hm i a (sub ha)
        rw [len_nat] at small
        omega)
      _ = u.card * c.base i ^ m := Finset.sum_const_nat (fun _ _ => rfl)
      _ ≤ _ := Nat.mul_le_mul_right _ (Finset.card_le_card sub)
    rw [len_nat]
    exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 total) 1).trans (hk i)
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,Nat.add_comm]
private def minCode (s : Finset ℕ) : ℕ :=
  if h : s.Nonempty then s.min' h + 1 else 0
theorem poly_minimum {s : I → Finset ℕ} (ls : Poly c s) (h : ∀ i, (s i).Nonempty) :
    Poly c (fun i => (s i).min' (h i)) := by
  have fold : Poly c (fun i => minCode (s i)) := by
    refine poly_fold_set (fun _ u => minCode u)
      (fun _ old a => if old ≠ 0 then min old (a+1) else a+1) ls
      (poly_congr (poly_const c 0) (fun _ => by simp [minCode])) ?_ ?_ ?_
    · obtain ⟨k, hk⟩ := bd_add (poly_len ls) (bd_const c 2)
      refine ⟨k, fun i u sub => ?_⟩
      by_cases nonempty : u.Nonempty
      · have mem := len_set_member (sub (Finset.min'_mem u nonempty))
        simp only [minCode,dif_pos nonempty,len_nat] at *
        have bound := hk i
        omega
      · simp only [minCode,dif_neg nonempty,len_nat]
        exact (by omega : 2 * 0 + 1 ≤ len (s i) + 2).trans (hk i)
    · intro i u a _ _ _
      have nonempty : (insert a u).Nonempty := ⟨a,Finset.mem_insert_self a u⟩
      by_cases nu : u.Nonempty
      · simp only [minCode,dif_pos nonempty,dif_pos nu,Finset.min'_insert a u nu,
          Nat.add_one_ne_zero,ne_eq,not_false_eq_true,if_true]
        rw [Nat.succ_min_succ,min_comm]
      · have empty := Finset.not_nonempty_iff_eq_empty.mp nu
        subst u
        simp [minCode,Finset.min'_singleton]
    · intro J d r b a _ _ old curr
      have next := poly_next curr
      exact poly_if (poly_ne_zero old) (poly_min old next) next
  refine poly_congr (poly_pred fold) (fun i => ?_)
  simp [minCode,h i]
end Lax610153Proofs

-- Lax610153Proofs.SetOps
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)]
open Finset
variable [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
  {s t : ∀ i, Finset (A i)}
omit [∀ i, Width (A i)] [∀ i, Sized (A i)] in
theorem poly_singleton {a : ∀ i, A i} (x : Poly c a) :
    Poly c (fun i => ({a i} : Finset (A i))) :=
  poly_change (poly_insert_new x (poly_empty c A) (by simp)) (by simp)
theorem len_union {U : Type} [Width U] [DecidableEq U] (s t : Finset U) :
    len (s ∪ t) ≤ len s + len t := by
  let w := fun a : U => 1 + len a
  change 1 + (∑ a ∈ s ∪ t, w a) ≤ 1 + (∑ a ∈ s, w a) + (1 + (∑ a ∈ t, w a))
  have := Finset.sum_union_inter (s₁:=s) (s₂:=t) (f:=w)
  omega
theorem poly_union (eq : TestsEq c A) (ls : Poly c s) (lt : Poly c t) :
    Poly c (fun i => s i ∪ t i) := by
  refine poly_fold_set (fun i u => u ∪ t i) (fun _ b a => insert a b) ls
    (by simpa using lt) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := bd_add (poly_len ls) (poly_len lt)
    exact ⟨k,fun i u h => (len_union u (t i)).trans
      ((Nat.add_le_add_right (len_set_mono h) _).trans (hk i))⟩
  · intro J d r b a e _ pb pa
    exact poly_insert (tests_pull eq e) pa pb
theorem poly_image (eq : TestsEq c B) (f : ∀ i, A i → B i) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).image (f i)) := by
  refine poly_fold_set (fun i u => u.image (f i)) (fun i b a => insert (f i a) b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1)
      (bd_mul (poly_card_bound ls) (bd_add (bd_const c 1) (bd_pow c k)))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    refine (len_set_bound (m := c.base i ^ k) ?_).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _
        (card_image_le.trans (card_le_card h))) _)
    intro v hv
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
    exact hk i a (h ha)
  · intro J d r b a e ha pb pa
    exact poly_insert (tests_pull eq e) (op e ha pa) pb
theorem len_biUnion {U V : Type} [Width V] [DecidableEq V]
    (s : Finset U) (f : U → Finset V) {m : ℕ} (h : ∀ a ∈ s, len (f a) ≤ m) :
    len (s.biUnion f) ≤ 1+s.card*m := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [biUnion_empty,card_empty]
    change 1 + (∑ x ∈ (∅ : Finset V), (1 + len x)) ≤ _
    simp
  | @insert a s ha ih =>
    rw [biUnion_insert,card_insert_of_notMem ha, Nat.add_mul, one_mul]
    have p := ih (fun b hb => h b (mem_insert_of_mem hb))
    exact (len_union _ _).trans (by have := h a (mem_insert_self _ _); omega)
theorem poly_biUnion (eq : TestsEq c B) (f : ∀ i, A i → Finset (B i)) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => (s i).biUnion (f i)) := by
  refine poly_fold_set (fun i u => u.biUnion (f i)) (fun i b a => f i a ∪ b)
    ls (by simpa using poly_empty c B) ?_ (by intros; simp) ?_
  · obtain ⟨k,hk⟩ := poly_member_bound f ls op
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1) (bd_mul (poly_card_bound ls) (bd_pow c k))
    refine ⟨l,fun i u h => le_trans ?_ (hl i)⟩
    exact (len_biUnion u (f i) (fun a ha => hk i a (h ha))).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card h)) _)
  · intro J d r b a e ha pb pa
    exact poly_union (tests_pull eq e) (op e ha pa) pb
theorem poly_filter (eq : TestsEq c A) (p : ∀ i, A i → Prop)
    [∀ i, DecidablePred (p i)] (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a →
        Poly d (fun j => decide (p (r j) (a j)))) :
    Poly c (fun i => (s i).filter (p i)) := by
  refine poly_fold_set (fun i u => u.filter (p i))
    (fun i b a => if p i a then insert a b else b)
    ls (by simpa using poly_empty c A) ?_ (by intros; simp [filter_insert]) ?_
  · obtain ⟨k,hk⟩ := poly_len ls
    exact ⟨k,fun i u h => (len_set_mono (Subset.trans (filter_subset (p i) u) h)).trans (hk i)⟩
  · intro J d r b a e ha pb pa
    exact poly_if (op e ha pa) (poly_insert (tests_pull eq e) pa pb) pb
theorem poly_product {v : ∀ i, Finset (B i)} (a : TestsEq c A) (b : TestsEq c B)
    (ls : Poly c s) (lt : Poly c v) :
    Poly c (fun i => (s i).product (v i)) := by
  have eq : TestsEq c (fun i => A i × B i) := tests_pair a b
  refine poly_congr (poly_biUnion eq (fun i x => (v i).image (fun y => (x,y))) ls
    ?_) (fun i => ?_)
  · intro J d r x e _ px
    refine poly_image (B:=fun j => A (r j) × B (r j)) (fun v l h => eq (ext_trans e v) l h) (fun j y => (x j,y)) (poly_pull lt e) ?_
    intro K z q y u _ py
    exact poly_pair (poly_pull px u) py
  · ext ⟨x,y⟩
    simp
end Lax610153Proofs

-- Lax610153Proofs.Finite
namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram Lax263307.WeightedIndependentSet
variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)
theorem mem_states {X : Family n} :
    X ∈ states D ↔ (∃ j, (X, j) ∈ D) ∧ X ≠ ∅ := by
  simp [states]
theorem mem_costs {X : Family n} {j : ℕ} :
    j ∈ costs D X ↔ (X, j) ∈ D := by
  simp [costs]
theorem cost_minimum {X : Family n} {j : ℕ} (h : (X, j) ∈ D) :
    (X, cost D X) ∈ D ∧ cost D X ≤ j := by
  have hj := (mem_costs D).mpr h
  have hn : (costs D X).Nonempty := ⟨j, hj⟩
  rw [cost, dif_pos hn]
  exact ⟨(mem_costs D).mp (min'_mem _ hn), min'_le _ _ hj⟩
theorem mem_transitions {X : Family n} {C : Finset (Family n)} :
    C ∈ transitions D W G X ↔ C ⊆ states D ∧ Admissible D W G X C := by
  rw [transitions, mem_filter, mem_powerset]
theorem best_spec {F : Finset (Family n)} (h : F.Nonempty) :
    best w F ∈ F ∧ ∀ S ∈ F, weight w S ≤ weight w (best w F) := by
  have hm := Finset.max'_mem (F.image (key w)) (h.image _)
  obtain ⟨T, ht, he⟩ := Finset.mem_image.mp hm
  have chosen : best w F = T := by
    rw [best, dif_pos h, ← he]
    exact Finset.sort_toFinset _ _
  rw [chosen]
  refine ⟨ht, fun S hs => ?_⟩
  have hk : key w S ≤ key w T := by
    rw [he]
    exact le_max' _ _ (mem_image_of_mem _ hs)
  exact (Prod.Lex.toLex_le_toLex'.mp hk).1
theorem exhaustive_spec : (G.IsIndepSet (exhaustive G w)) ∧
    ∀ S : Family n, G.IsIndepSet S → weight w S ≤ weight w (exhaustive G w) := by
  let F := (univ : Family n).powerset.filter fun S : Family n => G.IsIndepSet S
  have hm (S : Family n) : S ∈ F ↔ G.IsIndepSet S := by
    simp [F]
  have hn : F.Nonempty := ⟨∅, (hm ∅).mpr (by simp [SimpleGraph.IsIndepSet])⟩
  have hs := best_spec w hn
  exact ⟨(hm _).mp hs.1, fun S hi => hs.2 S ((hm S).mpr hi)⟩
theorem solve_eq (X : Family n) :
    solve D W G w X = best w (choices D W G X (solve D W G w)) := by
  unfold solve
  rw [Finset.strongInduction_eq]
  apply congrArg (best w)
  unfold choices
  apply congrArg (fun F : Finset (Family n) => X.image (fun i => ({i} : Family n)) ∪ F)
  apply Finset.image_congr
  intro C hc
  apply Finset.biUnion_congr rfl
  intro Y hy
  exact dif_pos (((mem_transitions D W G).mp hc).2.2.1 Y hy)
private theorem choices_nonempty {X : Family n} (hx : X.Nonempty) :
    (choices D W G X (solve D W G w)).Nonempty :=
  (hx.image (fun i => ({i} : Family n))).mono subset_union_left
theorem solve_sound (X : Family n) :
    solve D W G w X ⊆ X ∧ G.IsIndepSet (solve D W G w X) := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rw [solve_eq]
    by_cases h : (choices D W G X (solve D W G w)).Nonempty
    · have hbest := (best_spec w h).1
      generalize best w (choices D W G X (solve D W G w)) = S at hbest ⊢
      rcases mem_union.mp hbest with hs | hs
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
        exact ⟨singleton_subset_iff.mpr hi, by simp [SimpleGraph.IsIndepSet]⟩
      · obtain ⟨C, hc, rfl⟩ := mem_image.mp hs
        obtain ⟨_, _, child, pair, _⟩ := (mem_transitions D W G).mp hc
        have sub (Y) (hy : Y ∈ C) := (ih Y (child Y hy)).1
        refine ⟨biUnion_subset.mpr (fun Y hy => (sub Y hy).trans (child Y hy).1), ?_⟩
        intro i hi j hj ne
        obtain ⟨Y, hy, hi⟩ := mem_biUnion.mp hi
        obtain ⟨Z, hz, hj⟩ := mem_biUnion.mp hj
        by_cases eq : Y = Z
        · subst Z
          exact (ih Y (child Y hy)).2 hi hj ne
        · exact (pair hy hz eq).2 i (sub Y hy hi) j (sub Z hz hj)
    · rw [best, dif_neg h]
      simp [SimpleGraph.IsIndepSet]
theorem solve_singleton {X : Family n} {i : Fin n} (hi : i ∈ X) :
    weight w {i} ≤ weight w (solve D W G w X) := by
  have h := best_spec w (choices_nonempty D W G w ⟨i, hi⟩)
  rw [solve_eq]
  exact h.2 _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hi)))
theorem solve_children {X : Family n} {C : Finset (Family n)}
    (hc : C ∈ transitions D W G X) :
    (∑ Y ∈ C, weight w (solve D W G w Y)) ≤ weight w (solve D W G w X) := by
  have hm : C.biUnion (solve D W G w) ∈ choices D W G X (solve D W G w) :=
    mem_union.mpr (Or.inr (mem_image_of_mem _ hc))
  have hd : (C : Set (Family n)).PairwiseDisjoint (solve D W G w) := by
    intro Y hy Z hz ne
    have pair := ((mem_transitions D W G).mp hc).2.2.2.1
    exact (pair hy hz ne).1.mono (solve_sound D W G w Y).1 (solve_sound D W G w Z).1
  have h := (best_spec w ⟨_, hm⟩).2 _ hm
  rw [← solve_eq] at h
  unfold weight at h ⊢
  rw [sum_biUnion hd] at h
  exact h
theorem compare_children {X : Family n} {C : Finset (Family n)}
    (hw : ∀ i, 0 ≤ w i) (hs : C ⊆ states D) (sub : ∀ Y ∈ C, Y ⊆ X)
    (pair : (C : Set (Family n)).Pairwise (Compatible G))
    (budget : (∑ Y ∈ C, cost D Y) ≤ W) :
    (∑ Y ∈ C, weight w (solve D W G w Y)) ≤ weight w (solve D W G w X) := by
  rcases C.eq_empty_or_nonempty with h | hn
  · rw [h, sum_empty]
    exact sum_nonneg (fun i _ => hw i)
  by_cases hx : X ∈ C
  · have only : C = {X} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨hx, fun Y hy => ?_⟩
      by_contra ne
      obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr ((mem_states D).mp (hs hy)).2
      exact disjoint_left.mp (pair hy hx ne).1 hi (sub Y hy hi)
    rw [only, sum_singleton]
  · apply solve_children
    apply (mem_transitions D W G).mpr
    exact ⟨hs, hn, fun Y hy => Finset.ssubset_iff_subset_ne.mpr
      ⟨sub Y hy, fun eq => hx (eq ▸ hy)⟩, pair, budget⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyBest
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions Lax610153.DynamicProgram
open Lax263307.WeightedIndependentSet
private theorem best_poly_sorted_lt {I : Type} {c : Ctx I} {n : I → ℕ}
    {a b : ∀ i, Family (n i)} (x : Poly c a) (y : Poly c b) :
    Poly c (fun i => decide ((a i).sort (· ≤ ·) < (b i).sort (· ≤ ·))) := by
  classical
  let span (i : I) := a i ∪ b i
  let before (i : I) (z : Fin (n i)) :=
    ∀ k ∈ span i, k < z → (k ∈ a i ↔ k ∈ b i)
  let pivot (i : I) (z : Fin (n i)) := before i z ∧
    ((z ∈ b i ∧ z ∉ a i ∧ ¬ ∃ k ∈ a i, z < k) ∨
      (z ∈ a i ∧ z ∉ b i ∧ ∃ k ∈ b i, z < k))
  have spanP : Poly c span := poly_union (tests_fin c n) x y
  have search : Poly c (fun i => decide (∃ z ∈ span i, pivot i z)) := by
    refine poly_congr (poly_exists pivot spanP ?_) (fun _ => decide_eq_decide.mpr Iff.rfl)
    intro J d r z ext _ hz
    have left := poly_pull x ext
    have right := poly_pull y ext
    have eq : TestsEq d (fun j => Fin (n (r j))) := tests_fin d (fun j => n (r j))
    have earlier : Poly d (fun j => decide (before (r j) (z j))) := by
      refine poly_congr (poly_all (fun j k => k < z j → (k ∈ a (r j) ↔ k ∈ b (r j)))
        (poly_pull spanP ext) ?_) (fun _ => decide_eq_decide.mpr Iff.rfl)
      intro K e r' k ext' _ hk
      have below : Poly e (fun v => decide (k v < z (r' v))) :=
        poly_lt (poly_fin_val hk) (poly_fin_val (poly_pull hz ext'))
      have innerEq : TestsEq e (fun v => Fin (n (r (r' v)))) := tests_fin e (fun v => n (r (r' v)))
      have memA := poly_mem innerEq hk (poly_pull left ext')
      have memB := poly_mem innerEq hk (poly_pull right ext')
      refine poly_decide (poly_or (poly_not below) (poly_iff memA memB)) (fun v => ?_)
      by_cases lt : k v < z (r' v) <;> simp [lt]
    have greaterA : Poly d (fun j => decide (∃ k ∈ a (r j), z j < k)) :=
      poly_congr (poly_exists (fun j k => z j < k) left
        (fun ext' _ hk => poly_lt (poly_fin_val (poly_pull hz ext')) (poly_fin_val hk))) (fun _ => decide_eq_decide.mpr Iff.rfl)
    have greaterB : Poly d (fun j => decide (∃ k ∈ b (r j), z j < k)) :=
      poly_congr (poly_exists (fun j k => z j < k) right
        (fun ext' _ hk => poly_lt (poly_fin_val (poly_pull hz ext')) (poly_fin_val hk))) (fun _ => decide_eq_decide.mpr Iff.rfl)
    have memA := poly_mem eq hz left
    have memB := poly_mem eq hz right
    exact poly_and earlier (poly_or (poly_and memB (poly_and (poly_not memA) (poly_not greaterA)))
      (poly_and memA (poly_and (poly_not memB) greaterB)))
  refine poly_decide search (fun i => Iff.trans ?_ (sorted_lt_iff (a i) (b i)).symm)
  constructor
  · rintro ⟨z, _, agree, side⟩
    refine ⟨z, fun k hk => ?_, side⟩
    by_cases mem : k ∈ span i
    · exact agree k mem hk
    · have absent : k ∉ a i ∧ k ∉ b i := by simpa only [span, Finset.mem_union, not_or] using mem
      simp [absent.1, absent.2]
  · rintro ⟨z, agree, side⟩
    have member : z ∈ span i := Finset.mem_union.mpr (side.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1))
    exact ⟨z, member, fun k _ hk => agree k hk, side⟩
theorem poly_key_lt {I : Type} {c : Ctx I} {n : I → ℕ} {w : ∀ i, Fin (n i) → ℚ}
    {a b : ∀ i, Family (n i)} (x : Poly c a) (y : Poly c b)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => decide (key (w i) (a i) < key (w i) (b i))) := by
  have lt := cmp (ext_refl c) x y
  have gt := cmp (ext_refl c) y x
  have equal : Poly c (fun i => decide (weight (w i) (a i) = weight (w i) (b i))) := by
    refine poly_decide (poly_and (poly_not lt) (poly_not gt)) (fun i => ?_)
    constructor
    · exact fun h => le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)
    · intro h
      simp [h]
  exact poly_decide (poly_or lt (poly_and equal (best_poly_sorted_lt x y)))
    (fun i => by simp only [key, Prod.Lex.toLex_lt_toLex, id_eq])
theorem poly_best {I : Type} {c : Ctx I} {n : I → ℕ} {F : ∀ i, Finset (Family (n i))}
    {w : ∀ i, Fin (n i) → ℚ} (ls : Poly c F)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => best (w i) (F i)) := by
  let state (i : I) (S : Finset (Family (n i))) := (decide S.Nonempty, best (w i) S)
  let next (i : I) (b : Bool × Family (n i)) (a : Family (n i)) :=
    (true, if b.1 = true then if key (w i) b.2 < key (w i) a then a else b.2 else a)
  suffices result : Poly c (fun i => state i (F i)) from poly_snd result
  refine poly_fold_set state next ls ?_ ?_ ?_ ?_
  · exact poly_congr (poly_pair (poly_bool c false) (poly_empty c (fun i => Fin (n i))))
      (fun i => by simp [state, best])
  · obtain ⟨k, bound⟩ := bd_add (poly_len ls) (bd_const c 5)
    refine ⟨k, fun i S sub => le_trans ?_ (bound i)⟩
    have small : len (best (w i) S) ≤ len (F i) + 1 := by
      by_cases ne : S.Nonempty
      · exact (len_set_member (sub (best_spec (w i) ne).1)).trans (Nat.le_add_right _ _)
      · have emptyBest : best (w i) S = ∅ := dif_neg ne
        rw [emptyBest]
        change 1 ≤ len (F i) + 1
        omega
    rw [len_pair]
    have boolBound := len_bool (decide S.Nonempty)
    change 1 + len (decide S.Nonempty) + len (best (w i) S) ≤ len (F i) + 5
    omega
  · intro i S a _ _ _
    by_cases ne : S.Nonempty
    · simp [state, next, ne, best_insert_nonempty (w i) ne a]
    · have empty := Finset.not_nonempty_iff_eq_empty.mp ne
      subst S
      simp [state, next, best_singleton]
  · intro J d r b a ext _ prev curr
    have isSome : Poly d (fun j => decide ((b j).1 = true)) :=
      poly_congr (poly_fst prev) (fun j => by cases (b j).1 <;> rfl)
    have old : Poly d (fun j => (b j).2) := poly_snd prev
    have preferred : Poly d (fun j => decide (key (w (r j)) (b j).2 < key (w (r j)) (a j))) :=
      poly_key_lt (w := fun j => w (r j)) old curr (fun e p q => cmp (ext_trans ext e) p q)
    have choose : Poly d (fun j => if key (w (r j)) (b j).2 < key (w (r j)) (a j)
        then a j else (b j).2) :=
      poly_if preferred curr old
    exact poly_pair (poly_bool d true) (poly_if isSome choose curr)
end Lax610153Proofs

-- Lax610153Proofs.RecordFields
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
open Lax610153.Ranking Lax610153.Records
instance : Sized ℚ where
  exact_size q t h := data_size (a := ratFields q) (t := t) h
instance {A : Type} [Data A] [Width A] [Sized A] : Sized (Box A) where
  exact_size R t h := data_size (a := boxFields R) (t := t) h
variable {I : Type} {c : Ctx I} {A : I → Type} [∀ i, Data (A i)]
  {q : I → ℚ} {R : ∀ i, Box (A i)}
theorem poly_rat_fields (h : Poly c q) : Poly c (fun i => ratFields (q i)) :=
  poly_change h (fun _ _ v => v)
theorem poly_box_fields (h : Poly c R) : Poly c (fun i => boxFields (R i)) :=
  poly_change h (fun _ _ v => v)
theorem poly_box (h : Poly c (fun i => boxFields (R i))) : Poly c R :=
  poly_change h (fun _ _ v => v)
end Lax610153Proofs

-- Lax610153Proofs.PolyCompatCore
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram Lax610153.Tabulation
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)] [∀ i, DecidableEq (A i)]
  [∀ i, Data (B i)] [∀ i, Width (B i)] [∀ i, Sized (B i)] [∀ i, DecidableEq (B i)]
theorem poly_cross_test {s : ∀ i, Finset (A i)} {t : ∀ i, Finset (B i)}
    (p : ∀ i, A i → B i → Prop) [∀ i, DecidableRel (p i)]
    (ls : Poly c s) (lt : Poly c t)
    (test : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)} {b : ∀ j, B (r j)},
      Ext c d r → Poly d a → Poly d b → Poly d (fun j => decide (p (r j) (a j) (b j)))) :
    Poly c (fun i => decide (∀ a ∈ s i, ∀ b ∈ t i, p i a b)) := by
  refine poly_all (fun i a => ∀ b ∈ t i, p i a b) ls ?_
  intro J d r a e _ ha
  refine poly_all (fun j b => p (r j) (a j) b) (poly_pull lt e) ?_
  intro K v q b e' _ hb
  exact test (ext_trans e e') (poly_pull ha e') hb
theorem poly_pairwise {s : ∀ i, Finset (A i)} (eq : TestsEq c A)
    (p : ∀ i, A i → A i → Prop) [∀ i, DecidableRel (p i)] (ls : Poly c s)
    (test : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, A (r j)},
      Ext c d r → Poly d a → Poly d b → Poly d (fun j => decide (p (r j) (a j) (b j)))) :
    Poly c (fun i => decide ((s i : Set (A i)).Pairwise (p i))) := by
  refine poly_decide (poly_cross_test (fun i a b => a ≠ b → p i a b) ls ls ?_)
    (fun _ => Iff.rfl)
  intro J d r a b e ha hb
  refine poly_decide (poly_or (eq e ha hb) (test e ha hb)) ?_
  intro j
  by_cases same : a j = b j <;> simp [same]
variable {n : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {a b : ∀ i, Fin (n i)} {X Y : ∀ i, Family (n i)}
theorem poly_adj (pr : Access c R) (x : Poly c a) (y : Poly c b) :
    Poly c (fun i => decide ((graph (R i)).Adj (a i) (b i))) := by
  have one := poly_box_fields (pr (ext_refl c) x)
  have two := poly_box_fields (pr (ext_refl c) y)
  have xGap := poly_lt (poly_fst (poly_snd one)) (poly_fst two)
  have xBack := poly_lt (poly_fst (poly_snd two)) (poly_fst one)
  have yGap := poly_lt (poly_snd (poly_snd (poly_snd one))) (poly_fst (poly_snd (poly_snd two)))
  have yBack := poly_lt (poly_snd (poly_snd (poly_snd two))) (poly_fst (poly_snd (poly_snd one)))
  have gaps := poly_or xGap (poly_or xBack (poly_or yGap yBack))
  exact poly_decide (poly_and (poly_not (tests_fin c n (ext_refl c) x y)) (poly_not gaps))
    (fun _ => Iff.rfl)
theorem poly_independent (pr : Access c R) (x : Poly c X) :
    Poly c (fun i => decide ((graph (R i)).IsIndepSet (X i))) := by
  have pairwise := poly_pairwise (tests_fin c n) (fun i a b => ¬ (graph (R i)).Adj a b) x (by
    intro J d r a b e ha hb
    exact poly_not (poly_adj (R := fun j => R (r j)) (access_pull (f := R) pr e) ha hb))
  exact poly_congr pairwise (fun _ => decide_eq_decide.mpr Iff.rfl)
theorem poly_compatible (pr : Access c R) (x : Poly c X) (y : Poly c Y) :
    Poly c (fun i => decide (Compatible (graph (R i)) (X i) (Y i))) := by
  have cross := poly_cross_test (fun i a b => ¬ (graph (R i)).Adj a b) x y (by
    intro J d r a b e ha hb
    exact poly_not (poly_adj (R := fun j => R (r j)) (access_pull (f := R) pr e) ha hb))
  refine poly_cases (poly_disjoint (tests_fin c n) x y) ?_ ?_
  · intro J d r e apart
    refine poly_congr (poly_pull cross e) fun j => decide_eq_decide.mpr ?_
    exact ⟨fun h => ⟨apart j,h⟩,fun h => h.2⟩
  · intro J d r _ touch
    exact poly_congr (poly_bool d false) (fun j => by simp [Compatible,touch j])
theorem poly_lookup {T : ∀ i, Table (n i)} (pt : Poly c T) (x : Poly c X) :
    Poly c (fun i => lookup (T i) (X i)) := by
  have finEq : TestsEq c (fun i => Fin (n i)) := tests_fin c n
  have famEq : TestsEq c (fun i => Family (n i)) := tests_set (A := fun i => Fin (n i)) finEq
  have rowEq : TestsEq c (fun i => Family (n i) × Family (n i)) :=
    tests_pair (A := fun i => Family (n i)) (B := fun i => Family (n i)) famEq famEq
  have filtered := poly_filter rowEq (fun i p => p.1 = X i) pt
    (fun e _ hp => famEq e (poly_fst hp) (poly_pull x e))
  exact poly_biUnion finEq (fun _ => Prod.snd) filtered (fun _ _ hp => poly_snd hp)
end Lax610153Proofs

-- Lax610153Proofs.Budget
namespace Lax610153Proofs
open Finset Lax610153.DynamicProgram Lax610153.Definitions
open Lax610153.Tabulation
variable {n : ℕ} (D : Descriptions n)
theorem generate_spec (k B : ℕ) (C : Finset (Family n)) :
    C ∈ generate D k B ↔ C ⊆ states D ∧ C.card ≤ k ∧ (∑ Y ∈ C, cost D Y) ≤ B := by
  induction k generalizing B C with
  | zero =>
      rw [generate, mem_singleton]
      constructor
      · rintro rfl
        simp
      · exact fun h => card_eq_zero.mp (Nat.eq_zero_of_le_zero h.2.1)
  | succ k ih =>
      rw [generate, mem_insert]
      constructor
      · rintro (rfl | hC)
        · simp
        obtain ⟨Y, hY, hC⟩ := mem_biUnion.mp hC
        obtain ⟨hY, hcost⟩ := mem_filter.mp hY
        obtain ⟨C', hC', rfl⟩ := mem_image.mp hC
        obtain ⟨hsub, hcard, hsum⟩ := (ih _ _).mp hC'
        refine ⟨insert_subset hY hsub, (card_insert_le _ _).trans (Nat.succ_le_succ hcard), ?_⟩
        by_cases hmem : Y ∈ C'
        · simpa only [insert_eq_of_mem hmem] using hsum.trans (Nat.sub_le B _)
        · rw [sum_insert hmem]
          omega
      · rintro ⟨hsub, hcard, hsum⟩
        by_cases hEmpty : C = ∅
        · exact Or.inl hEmpty
        obtain ⟨Y, hY⟩ := nonempty_iff_ne_empty.mpr hEmpty
        let C' := C.erase Y
        have hRebuild : insert Y C' = C := insert_erase hY
        have hSub' : C' ⊆ states D := (erase_subset Y C).trans hsub
        have hCard' : C'.card ≤ k := by
          have hErase : C'.card + 1 = C.card := card_erase_add_one hY
          omega
        have hSum' : cost D Y + (∑ Z ∈ C', cost D Z) ≤ B := by
          calc
            _ = ∑ Z ∈ insert Y C', cost D Z := (sum_insert (notMem_erase Y C)).symm
            _ ≤ B := hRebuild ▸ hsum
        refine Or.inr (mem_biUnion.mpr ⟨Y, mem_filter.mpr ⟨hsub hY, by omega⟩, ?_⟩)
        exact mem_image.mpr ⟨C', (ih _ _).mpr ⟨hSub', hCard', by omega⟩, hRebuild⟩
theorem budget_transitions (W : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (X : Family n) :
    (generate D (states D).card W).filter (Admissible D W G X) = transitions D W G X := by
  ext C
  simp only [transitions, mem_filter, mem_powerset, generate_spec]
  constructor
  · rintro ⟨⟨hsub, _, _⟩, hAd⟩
    exact ⟨hsub, hAd⟩
  · rintro ⟨hsub, hAd⟩
    exact ⟨⟨hsub, card_le_card hsub, hAd.2.2.2⟩, hAd⟩
end Lax610153Proofs

-- Lax610153Proofs.PolyGenerate
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.DynamicProgram Lax610153.Tabulation
open Finset
variable {I : Type} {c : Ctx I} {n : I → ℕ} {D : ∀ i, Descriptions (n i)}
theorem poly_states (pd : Poly c D) : Poly c (fun i => states (D i)) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have image := poly_image eq (fun _ p => p.1) pd (fun _ _ p => poly_fst p)
  exact poly_filter eq (fun _ X => X ≠ ∅) image
    (fun ext _ fam => poly_not (eq ext fam (poly_empty _ _)))
theorem poly_cost {X : ∀ i, Family (n i)} (pd : Poly c D) (x : Poly c X) :
    Poly c (fun i => cost (D i) (X i)) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have pairEq : TestsEq c (fun i => Family (n i) × ℕ) :=
    tests_pair (c := c) (A := fun i => Family (n i)) (B := fun _ => ℕ) eq (@tests_nat I c)
  have filter := poly_filter pairEq (fun i p => p.1 = X i) pd
    (fun ext _ p => eq ext (poly_fst p) (poly_pull x ext))
  have values : Poly c (fun i => costs (D i) (X i)) := by
    unfold costs
    exact poly_image (B := fun _ => ℕ) (@tests_nat I c) (fun _ p => p.2) filter
      (fun _ _ p => poly_snd p)
  refine poly_cases (poly_ne_zero (poly_card values)) ?_ ?_
  · intro J d r ext guard
    have nonempty (j : J) : (costs (D (r j)) (X (r j))).Nonempty :=
      card_pos.mp (Nat.pos_of_ne_zero (guard j))
    refine poly_congr (poly_minimum (poly_pull values ext) nonempty) (fun j => ?_)
    simp [cost, nonempty j]
  · intro J d r _ guard
    refine poly_congr (poly_const d 0) (fun j => ?_)
    have empty : costs (D (r j)) (X (r j)) = ∅ := card_eq_zero.mp (not_not.mp (guard j))
    simp [cost, empty]
private theorem advance_eq {n : ℕ} (D : Descriptions n) (k W : ℕ) :
    insert ∅ (((states D).biUnion fun X => (generate D k W).image (insert X)).filter
      (fun C => (∑ X ∈ C, cost D X) ≤ W)) = generate D (k+1) W := by
  ext C
  rw [mem_insert,mem_filter,generate_spec]
  constructor
  · rintro (rfl | ⟨mem, sum⟩)
    · simp
    · obtain ⟨X,hX,source⟩ := mem_biUnion.mp mem
      obtain ⟨S,hS,rfl⟩ := mem_image.mp source
      obtain ⟨sub, small, _⟩ := (generate_spec D _ _ _).mp hS
      exact ⟨insert_subset hX sub, (card_insert_le _ _).trans (Nat.succ_le_succ small), sum⟩
  · rintro ⟨sub, small, sum⟩
    by_cases empty : C = ∅
    · exact Or.inl empty
    · obtain ⟨X,hX⟩ := nonempty_iff_ne_empty.mpr empty
      let S := C.erase X
      have reconstruct : insert X S = C := insert_erase hX
      have smaller : S.card ≤ k := by
        have := card_erase_add_one hX
        change (C.erase X).card ≤ k
        omega
      have hS : S ∈ generate D k W := by
        apply (generate_spec D _ _ _).mpr
        exact ⟨(erase_subset X C).trans sub, smaller,
          (sum_le_sum_of_subset_of_nonneg (erase_subset X C) (fun _ _ _ => Nat.zero_le _)).trans sum⟩
      exact Or.inr ⟨mem_biUnion.mpr ⟨X,sub hX,mem_image.mpr ⟨S,hS,reconstruct⟩⟩,sum⟩
theorem poly_generate {W : I → ℕ} (pd : Poly c D) (pw : Poly c W)
    (size : Bdd c.base (fun i => (generate (D i) (states (D i)).card (W i)).card)) :
    Poly c (fun i => generate (D i) (states (D i)).card (W i)) := by
  have ps := poly_states pd
  have byCard := poly_card ps
  have families : TestsEq c (fun i => Family (n i)) :=
    tests_set (c := c) (A := fun i => Fin (n i)) (@tests_fin I c n)
  have groups : TestsEq c (fun i => Finset (Family (n i))) :=
    tests_set (c := c) (A := fun i => Family (n i)) families
  refine poly_iter (fun i k => generate (D i) k (W i)) byCard
    (poly_singleton (poly_empty c (fun i => Family (n i)))) ?_ ?_
  · obtain ⟨k,hk⟩ := poly_len ps
    obtain ⟨b,hb⟩ := bd_add (bd_const c 1) (bd_mul size (bd_add (bd_const c 1) (bd_pow c k)))
    refine ⟨b, fun i j hj => ?_⟩
    have sub : generate (D i) j (W i) ⊆ generate (D i) (states (D i)).card (W i) := by
      intro S hS
      obtain ⟨inside, count, budget⟩ := (generate_spec (D i) _ _ _).mp hS
      exact (generate_spec (D i) _ _ _).mpr ⟨inside, count.trans hj, budget⟩
    have inside : ∀ S ∈ generate (D i) j (W i), len S ≤ c.base i ^ k :=
      fun S hS => (len_set_mono ((generate_spec (D i) _ _ _).mp hS).1).trans (hk i)
    exact (len_set_bound inside).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_card sub)) 1).trans (hb i))
  · intro J d r u ext _ _ old
    have groupEq : TestsEq d (fun j => Finset (Family (n (r j)))) :=
      tests_pull (A := fun i => Finset (Family (n i))) groups ext
    have next := poly_biUnion groupEq
      (fun j X => (generate (D (r j)) (u j) (W (r j))).image (insert X))
      (poly_pull ps ext) (by
        intro K e p X ex _ px
        have groupEq' : TestsEq e (fun k => Finset (Family (n (r (p k))))) :=
          tests_pull (A := fun j => Finset (Family (n (r j)))) groupEq ex
        refine poly_image groupEq' (fun k S => insert (X k) S) (poly_pull old ex) ?_
        intro L z q S ee _ prev
        exact poly_insert
          (tests_pull (A := fun i => Family (n i)) families (ext_trans ext (ext_trans ex ee)))
          (poly_pull px ee) prev)
    have filtered := poly_filter groupEq (fun j S => (∑ X ∈ S, cost (D (r j)) X) ≤ W (r j))
      next (by
        intro K e p S ex _ set
        have ambient : Ext c e (fun k => r (p k)) := ext_trans ext ex
        have total := poly_sum (fun k X => cost (D (r (p k))) X) set (by
          intro L z q X ee _ value
          have all : Ext c z (fun l => r (p (q l))) :=
            ext_trans (r := fun k => r (p k)) (s := q) ambient ee
          have table : Poly z (fun l => D (r (p (q l)))) := poly_pull pd all
          exact poly_cost (n := fun l => n (r (p (q l)))) table value)
        exact poly_le total (poly_pull pw ambient))
    exact poly_congr (poly_insert groupEq (poly_empty d (fun j => Family (n (r j)))) filtered)
      (fun j => advance_eq (D (r j)) (u j) (W (r j)))
end Lax610153Proofs

-- Lax610153Proofs.PolyCompat
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram
private theorem poly_bool_and {I : Type} {c : Ctx I} {a b : I → Bool}
    (pa : Poly c a) (pb : Poly c b) : Poly c (fun i => a i && b i) := by
  have ha : Poly c (fun i => decide (a i = true)) :=
    poly_congr pa (fun i => by cases a i <;> decide)
  have hb : Poly c (fun i => decide (b i = true)) :=
    poly_congr pb (fun i => by cases b i <;> decide)
  exact poly_congr (poly_and ha hb) (fun i => by cases a i <;> cases b i <;> decide)
theorem poly_admissible {I : Type} {c : Ctx I} {n W : I → ℕ}
    {D : ∀ i, Descriptions (n i)} {R : ∀ i, Fin (n i) → Box ℕ}
    {X : ∀ i, Family (n i)} {S : ∀ i, Finset (Family (n i))}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R) (x : Poly c X) (s : Poly c S) :
    Poly c (fun i => decide (Admissible (D i) (W i) (graph (R i)) (X i) (S i))) := by
  have eq : TestsEq c (fun i => Family (n i)) :=
    tests_set (A := fun i => Fin (n i)) (tests_fin c n)
  have proper := poly_all (fun i Y => Y ⊂ X i) s (by
    intro J d r Y ext _ hy
    exact poly_ssubset (tests_fin d (fun j => n (r j))) hy (poly_pull (r := r) x ext))
  have pairwise := poly_pairwise eq (fun i Y Z => Compatible (graph (R i)) Y Z) s (by
    intro J d r Y Z ext hy hz
    exact poly_compatible (R := fun j => R (r j)) (access_pull (f := R) pr ext) hy hz)
  have total := poly_sum (fun i Y => cost (D i) Y) s
    (fun e _ hy => poly_cost (poly_pull pd e) hy)
  have checks := poly_bool_and (poly_nonempty s)
    (poly_bool_and proper (poly_bool_and pairwise (poly_le total pw)))
  refine poly_congr checks fun j => Bool.eq_iff_iff.mpr ?_
  simp only [Bool.and_eq_true, decide_eq_true_eq, Admissible]
  exact ⟨fun h => decide_eq_true h,fun h => of_decide_eq_true h⟩
end Lax610153Proofs

-- Lax610153Proofs.Tabulation
namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.DynamicProgram Lax610153.Tabulation
variable {n : ℕ} (D : Descriptions n) (W : ℕ) (G : SimpleGraph (Fin n))
  [DecidableRel G.Adj] (w : Fin n → ℚ)
private theorem entry_correct (X : Family n) (T : Table n)
    (earlier : ∀ Y ∈ states D, Y ⊂ X → lookup T Y = solve D W G w Y) :
    entry D W G w T X = solve D W G w X := by
  rw [solve_eq, entry]
  rw [budget_transitions]
  unfold choices
  apply congrArg (best w)
  apply congrArg (fun F : Finset (Family n) => X.image (fun i => ({i} : Family n)) ∪ F)
  apply Finset.image_congr
  intro C hc
  obtain ⟨sub, _, proper, _⟩ := (mem_transitions D W G).mp hc
  apply Finset.biUnion_congr rfl
  exact fun Y hy => earlier Y (sub hy) (proper Y hy)
private theorem lookup_spec (T : Table n) (k : ℕ)
    (h : ∀ X S, (X, S) ∈ T ↔ X ∈ states D ∧ X.card ≤ k ∧ S = solve D W G w X)
    (Y : Family n) (hy : Y ∈ states D) (size : Y.card ≤ k) :
    lookup T Y = solve D W G w Y := by
  ext i
  constructor
  · intro hi
    obtain ⟨⟨X, S⟩, hpFilter, hiS⟩ := mem_biUnion.mp hi
    obtain ⟨hp, he⟩ := mem_filter.mp hpFilter
    change X = Y at he
    subst Y
    obtain ⟨_, _, rfl⟩ := (h X S).mp hp
    exact hiS
  · intro hi
    exact mem_biUnion.mpr ⟨(Y, solve D W G w Y),
      mem_filter.mpr ⟨(h Y _).mpr ⟨hy, size, rfl⟩, rfl⟩, hi⟩
theorem table_spec (k : ℕ) (X S : Family n) :
    (X, S) ∈ table D W G w k ↔ X ∈ states D ∧ X.card ≤ k ∧ S = solve D W G w X := by
  induction k generalizing X S with
  | zero =>
    simp only [table, Finset.notMem_empty, false_iff]
    rintro ⟨hx, hsize, _⟩
    exact ((mem_states D).mp hx).2 (card_eq_zero.mp (Nat.eq_zero_of_le_zero hsize))
  | succ k ih =>
    have step (Y : Family n) (hy : Y.card = k + 1) :
        entry D W G w (table D W G w k) Y = solve D W G w Y := by
      apply entry_correct
      intro Z hz sub
      have := Finset.card_lt_card sub
      exact lookup_spec D W G w _ k ih Z hz (by omega)
    rw [table]
    rw [mem_union, ih]
    constructor
    · rintro (⟨hx, hsize, hs⟩ | h)
      · exact ⟨hx, hsize.trans (Nat.le_succ k), hs⟩
      obtain ⟨Y, hy, e⟩ := mem_image.mp h
      obtain ⟨hy, hsize⟩ := mem_filter.mp hy
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
      exact ⟨hy, hsize.le, step Y hsize⟩
    · rintro ⟨hx, hsize, rfl⟩
      rcases Nat.eq_or_lt_of_le hsize with h | h
      · exact Or.inr (mem_image.mpr ⟨X, mem_filter.mpr ⟨hx, h⟩,
          Prod.ext rfl (step X h)⟩)
      · exact Or.inl ⟨hx, Nat.le_of_lt_succ h, rfl⟩
theorem run_eq_answer : run D W G w = answer D W G w := by
  unfold run answer
  split
  · rfl
  apply entry_correct
  intro Y hy sub
  have hsize := Finset.card_lt_card sub
  rw [Finset.card_univ, Fintype.card_fin] at hsize
  exact lookup_spec D W G w _ _ (table_spec D W G w (n-1)) Y hy (by omega)
end Lax610153Proofs

-- Lax610153Proofs.PolyTable
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.Tabulation Lax263307.WeightedIndependentSet
variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {w : ∀ i, Fin (n i) → ℚ} {D : ∀ i, Descriptions (n i)}
theorem poly_entry_choices {X : ∀ i, Family (n i)} {T : ∀ i, Table (n i)}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pt : Poly c T) (px : Poly c X) :
    Poly c (fun i => (X i).image (fun j => {j}) ∪
      ((generate (D i) (states (D i)).card (W i)).filter
        (Admissible (D i) (W i) (graph (R i)) (X i))).image
        (fun C => C.biUnion (lookup (T i)))) := by
  have eq : TestsEq c (fun i => Family (n i)) := tests_set (A:=fun i => Fin (n i)) (tests_fin c n)
  apply poly_union eq
  · apply poly_image eq _ px
    intro J d r a _ _ pa
    exact poly_singleton pa
  · apply poly_image eq
    · have e2 : TestsEq c (fun i => Finset (Family (n i))) :=
        tests_set (c:=c) (A:=fun i => Family (n i)) eq
      apply poly_filter e2 _ gen
      intro J d r a e _ pa
      exact poly_admissible (poly_pull pd e) (poly_pull pw e) (fun f x => pr (ext_trans e f) x)
        (poly_pull px e) pa
    · intro J d r S e _ ps
      apply poly_biUnion (tests_fin d (fun j => n (r j))) _ ps
      intro K z u a g _ pa
      exact poly_lookup (poly_pull pt (ext_trans e g)) pa
theorem poly_entry {X : ∀ i, Family (n i)} {T : ∀ i, Table (n i)}
    (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pt : Poly c T) (px : Poly c X)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => entry (D i) (W i) (graph (R i)) (w i) (T i) (X i)) := by
  unfold entry
  exact poly_best (w:=w) (poly_entry_choices pd pw pr gen pt px) cmp
theorem len_table {m : ℕ} (F : Descriptions m) (B : ℕ) (A : Fin m → Box ℕ)
    (v : Fin m → ℚ) (k : ℕ) :
    len (table F B (graph A) v k) ≤
      1 + (states F).card * (1 + (1 + len (univ : Family m) + len (univ : Family m))) := by
  have sub : table F B (graph A) v k ⊆
      (states F).image (fun X => (X,solve F B (graph A) v X)) := by
    rintro ⟨X,Y⟩ h
    obtain ⟨hx,_,rfl⟩ := (table_spec F B (graph A) v k X Y).mp h
    exact mem_image_of_mem _ hx
  have card := (card_le_card sub).trans card_image_le
  refine (len_set_bound (m := 1 + len (univ : Family m) + len (univ : Family m)) ?_).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ card) _)
  rintro ⟨X,Y⟩ _
  exact Nat.add_le_add (Nat.add_le_add_left (len_set_mono (subset_univ X)) _)
    (len_set_mono (subset_univ Y))
theorem poly_table {m : I → ℕ}
    (pn : Poly c n) (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (gen : Poly c (fun i => generate (D i) (states (D i)).card (W i)))
    (pm : Poly c m)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => table (D i) (W i) (graph (R i)) (w i) (m i)) := by
  have ps := poly_states pd
  refine poly_iter (fun i => table (D i) (W i) (graph (R i)) (w i)) pm ?_ ?_ ?_
  · simp only [table]
    exact poly_empty c _
  · have b := poly_len (poly_univ pn)
    have a := bd_const c 1
    obtain ⟨k,h⟩ := bd_add a (bd_mul (poly_card_bound ps) (bd_add a (bd_add (bd_add a b) b)))
    exact ⟨k, fun i j _ => (len_table _ _ _ _ j).trans (h i)⟩
  · intro J d r u e _ pu pt
    have eq : TestsEq d (fun j => Family (n (r j))) :=
      tests_set (A := fun j => Fin (n (r j))) (tests_fin d (fun j => n (r j)))
    have ee : TestsEq d (fun j => Family (n (r j)) × Family (n (r j))) :=
      tests_pair (c:=d) (A:=fun j => Family (n (r j))) (B:=fun j => Family (n (r j))) eq eq
    simp only [table]
    apply poly_union ee pt
    apply poly_image ee
    · apply poly_filter eq _ (poly_pull ps e)
      intro K z q a g _ pa
      exact poly_eq (poly_card pa) (poly_next (poly_pull pu g))
    · intro K z q a g _ pa
      have h := ext_trans e g
      refine poly_pair pa (poly_entry (poly_pull pd h) (poly_pull pw h) ?_
        (poly_pull gen h) (poly_pull pt g) pa ?_)
      · exact fun t x => pr (ext_trans e (ext_trans g t)) x
      · exact fun t x y => cmp (ext_trans e (ext_trans g t)) x y
theorem poly_dp (pn : Poly c n) (pd : Poly c D) (pw : Poly c W) (pr : Access c R)
    (branch : ∀ i, W i ≤ n i)
    (size : Bdd c.base (fun i => (generate (D i) (states (D i)).card (W i)).card))
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => run (D i) (W i) (graph (R i)) (w i)) := by
  have gen := poly_generate pd pw size
  have tableOk := poly_table (w:=w) (R:=R) pn pd pw pr gen (poly_pred pn) cmp
  exact poly_congr (poly_entry (w:=w) (R:=R) pd pw pr gen tableOk (poly_univ pn) cmp)
    (fun i => by rw [run, if_neg (not_lt.mpr (branch i))])
end Lax610153Proofs

-- Lax610153Proofs.PolyInt
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Signed
instance : Sized ℤ where
  exact_size v _ h := data_size (A := Bool × ℕ) (show Rep (signed v) _ from h)
theorem len_int (v : ℤ) : len v ≤ 2*v.natAbs+5 := by
  change 1 + size (flag (decide (v < 0))) + (2*v.natAbs+1) ≤ _
  have h := flag_size (decide (v < 0))
  omega
variable {I : Type} {c : Ctx I} {x y : I → ℤ} {m n : I → ℕ}
private theorem poly_signed (h : Poly c x) : Poly c (fun i => signed (x i)) :=
  poly_change h (fun _ _ rep => rep)
private theorem poly_from_signed (h : Poly c (fun i => signed (x i))) : Poly c x :=
  poly_change h (fun _ _ rep => rep)
theorem poly_int_negative (h : Poly c x) : Poly c (fun i => decide (x i < 0)) :=
  poly_fst (poly_signed h)
theorem poly_int_natAbs (h : Poly c x) : Poly c (fun i => (x i).natAbs) :=
  poly_snd (poly_signed h)
theorem poly_int_toNat (h : Poly c x) : Poly c (fun i => (x i).toNat) := by
  refine poly_congr (poly_if (poly_int_negative h) (poly_const c 0) (poly_int_natAbs h)) ?_
  intro i
  split <;> omega
private theorem poly_negpart (h : Poly c x) : Poly c (fun i => (-x i).toNat) := by
  refine poly_congr (poly_if (poly_int_negative h) (poly_int_natAbs h) (poly_const c 0)) ?_
  intro i
  split <;> omega
theorem poly_int (h : Poly c n) : Poly c (fun i => (n i : ℤ)) := by
  apply poly_from_signed
  refine poly_congr (poly_pair (poly_bool c false) h) ?_
  intro i
  simp [signed]
theorem poly_int_const (c : Ctx I) (v : ℤ) : Poly c (fun _ => v) :=
  poly_from_signed (poly_pair (poly_bool c (decide (v < 0))) (poly_const c v.natAbs))
private theorem poly_diff (h : Poly c m) (k : Poly c n) : Poly c (fun i => (m i : ℤ)-(n i : ℤ)) := by
  have lt := poly_lt h k
  apply poly_from_signed
  refine poly_congr (poly_pair lt (poly_if lt (poly_sub k h) (poly_sub h k))) ?_
  intro i
  have sign : m i < n i ↔ (m i : ℤ)-(n i : ℤ) < 0 := by omega
  unfold signed
  apply Prod.ext
  · simp only [sign]
  · dsimp only
    split <;> omega
theorem poly_int_add (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i + y i) := by
  refine poly_congr (poly_diff (poly_add (poly_int_toNat h) (poly_int_toNat k))
    (poly_add (poly_negpart h) (poly_negpart k))) ?_
  intro i
  simp only [Int.natCast_add]
  omega
theorem poly_int_neg (h : Poly c x) : Poly c (fun i => -x i) := by
  exact poly_congr (poly_diff (poly_negpart h) (poly_int_toNat h)) (fun i => by omega)
theorem poly_int_sub (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i - y i) :=
  poly_congr (poly_int_add h (poly_int_neg k)) (fun _ => (sub_eq_add_neg _ _).symm)
theorem poly_int_mul (h : Poly c x) (k : Poly c y) : Poly c (fun i => x i * y i) := by
  have xp := poly_int_toNat h
  have xn := poly_negpart h
  have yp := poly_int_toNat k
  have yn := poly_negpart k
  refine poly_congr (poly_diff (poly_add (poly_mul xp yp) (poly_mul xn yn))
    (poly_add (poly_mul xp yn) (poly_mul xn yp))) ?_
  intro i
  simp only [Int.natCast_add,Int.natCast_mul]
  calc
    _ = ((x i).toNat - ((-x i).toNat : ℤ)) * ((y i).toNat - ((-y i).toNat : ℤ)) := by ring
    _ = x i * y i := by
      congr 1 <;> omega
theorem poly_int_lt (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i < y i)) := by
  refine poly_congr (poly_lt (poly_add (poly_int_toNat h) (poly_negpart k))
    (poly_add (poly_int_toNat k) (poly_negpart h))) ?_
  intro i
  have compare : (x i).toNat + (-y i).toNat < (y i).toNat + (-x i).toNat ↔ x i < y i := by
    omega
  simp only [compare]
theorem poly_int_le (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i ≤ y i)) :=
  poly_congr (poly_not (poly_int_lt k h)) (fun _ => by simp only [not_lt])
theorem poly_int_eq (h : Poly c x) (k : Poly c y) : Poly c (fun i => decide (x i = y i)) := by
  refine poly_congr (poly_and (poly_int_le h k) (poly_int_le k h)) ?_
  intro i
  have compare : (x i ≤ y i ∧ y i ≤ x i) ↔ x i = y i := le_antisymm_iff.symm
  simp only [compare]
end Lax610153Proofs

-- Lax610153Proofs.PolyIntSum
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength Lax610153.Signed
private theorem sum_natAbs_le {A : Type} (s : Finset A) (f : A → ℤ) :
    (∑ a ∈ s, f a).natAbs ≤ ∑ a ∈ s, (f a).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s fresh ih =>
    rw [Finset.sum_insert fresh, Finset.sum_insert fresh]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
theorem poly_int_sum {I : Type} {c : Ctx I} {A : I → Type}
    [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)] [∀ i, DecidableEq (A i)]
    {s : ∀ i, Finset (A i)} (f : ∀ i, A i → ℤ) (ls : Poly c s)
    (op : ∀ {J : Type} {d : Ctx J} {r : J → I} {a : ∀ j, A (r j)},
      Ext c d r → (∀ j, a j ∈ s (r j)) → Poly d a → Poly d (fun j => f (r j) (a j))) :
    Poly c (fun i => ∑ a ∈ s i, f i a) := by
  refine poly_fold_set (fun i u => ∑ a ∈ u, f i a) (fun i b a => b + f i a) ls
    (poly_congr (poly_int_const c 0) (fun _ => Finset.sum_empty.symm)) ?_ ?_ ?_
  · obtain ⟨k,memberLen⟩ := poly_member_bound f ls op
    have budget := bd_add (bd_mul (bd_const c 2) (bd_mul (poly_card_bound ls) (bd_pow c k)))
      (bd_const c 5)
    obtain ⟨l,bound⟩ := budget
    refine ⟨l,fun i u hu => ?_⟩
    have sizes : ∀ a ∈ u, (f i a).natAbs ≤ (c.base i)^k := by
      intro a mem
      apply Nat.le_trans ?_ (memberLen i a (hu mem))
      change (f i a).natAbs ≤ 1 + size (flag (decide (f i a < 0))) + (2*(f i a).natAbs+1)
      omega
    have absBound : (∑ a ∈ u, f i a).natAbs ≤ (s i).card * (c.base i)^k := by
      calc
        (∑ a ∈ u, f i a).natAbs ≤ ∑ a ∈ u, (f i a).natAbs := sum_natAbs_le u (f i)
        _ ≤ ∑ _ ∈ u, (c.base i)^k := Finset.sum_le_sum sizes
        _ = u.card * (c.base i)^k := Finset.sum_const_nat (fun _ _ => rfl)
        _ ≤ (s i).card * (c.base i)^k := Nat.mul_le_mul_right _ (Finset.card_le_card hu)
    exact (len_int _).trans
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 2 absBound) 5).trans (bound i))
  · intro i u a _ _ fresh
    rw [Finset.sum_insert fresh,add_comm]
  · intro J d r b a ext member curr item
    exact poly_int_add curr (op ext member item)
end Lax610153Proofs

-- Lax610153Proofs.PolyGrid
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CellGrid Lax610153.GridDescriptions
open Lax610153.Ranking Lax610153.PlaneNet
variable {I : Type} {c : Ctx I} {n : I → ℕ}
theorem tests_int (c : Ctx I) : TestsEq c (fun _ => ℤ) :=
  fun _ => poly_int_eq
theorem tests_site (c : Ctx I) : TestsEq c (fun _ => Site) :=
  tests_pair (A := fun _ : I => ℤ) (B := fun _ : I => ℤ) (tests_int c) (tests_int c)
theorem poly_block {x y : I → ℤ} (a : Poly c x) (b : Poly c y) :
    Poly c (fun i => block (x i) (y i)) := by
  have count := poly_int_toNat (poly_int_sub (poly_int_add b (poly_int_const c 1)) a)
  refine poly_image (tests_int c) (fun i (j : ℕ) => x i+(j:ℤ)) (poly_range count) ?_
  intro J d r j ext _ curr
  exact poly_int_add (poly_pull a ext) (poly_int curr)
private theorem poly_scale (hn : Poly c n) : Poly c (fun i => scale (n i)) :=
  poly_int_add (poly_int hn) (poly_int_const c 1)
private theorem poly_lower (hn : Poly c n) : Poly c (fun i => lower (n i)) :=
  poly_int_neg (poly_scale hn)
private theorem poly_upper (hn : Poly c n) : Poly c (fun i => upper (n i)) :=
  poly_int_mul (poly_int_mul (poly_int_const c 2) (poly_int hn)) (poly_scale hn)
theorem poly_cells (hn : Poly c n) : Poly c (fun i => cells (n i)) := by
  have axis := poly_block (poly_lower hn) (poly_int_sub (poly_upper hn) (poly_int_const c 1))
  exact poly_product (tests_int c) (tests_int c) axis axis
theorem poly_nodes (hn : Poly c n) : Poly c (fun i => nodes (n i)) := by
  have axis := poly_block (poly_lower hn) (poly_upper hn)
  exact poly_product (tests_int c) (tests_int c) axis axis
theorem poly_alphabet (hn : Poly c n) : Poly c (fun i => alphabet (n i)) :=
  poly_product (tests_site c) (tests_int c) (poly_nodes hn)
    (poly_block (poly_int_const c (-2)) (poly_int_const c 2))
private theorem poly_halo_axis (hn : Poly c n) {x y : I → ℕ} (lo : Poly c x) (hi : Poly c y) :
    Poly c (fun i => block ((x i : ℤ)*scale (n i)-1) ((y i : ℤ)*scale (n i))) := by
  have spacing := poly_scale hn
  exact poly_block (poly_int_sub (poly_int_mul (poly_int lo) spacing) (poly_int_const c 1))
    (poly_int_mul (poly_int hi) spacing)
theorem poly_halo {R : I → Box ℕ} (hn : Poly c n)
    (xl : Poly c (fun i => (R i).x.lo)) (xh : Poly c (fun i => (R i).x.hi))
    (yl : Poly c (fun i => (R i).y.lo)) (yh : Poly c (fun i => (R i).y.hi)) :
    Poly c (fun i => halo (n i) (R i)) :=
  poly_product (tests_int c) (tests_int c) (poly_halo_axis hn xl xh) (poly_halo_axis hn yl yh)
private theorem poly_site_le {p q : I → Site} (h : Poly c p) (k : Poly c q) :
    Poly c (fun i => decide (p i ≤ q i)) :=
  poly_decide (poly_and (poly_int_le (poly_fst h) (poly_fst k))
    (poly_int_le (poly_snd h) (poly_snd k))) (fun _ => Iff.rfl)
theorem poly_decode {D : I → Code} (hn : Poly c n) (h : Poly c D) :
    Poly c (fun i => decode (n i) (D i)) := by
  refine poly_filter (tests_site c)
    (fun i (p : Site) => (∑ e ∈ D i, if e.1 ≤ p then e.2 else 0) = 1) (poly_cells hn) ?_
  intro J d r p ext _ curr
  have edgeTotal := poly_int_sum (fun j (e : Site × ℤ) => if e.1 ≤ p j then e.2 else 0)
    (poly_pull h ext) (fun sub _ e =>
      poly_if (poly_site_le (poly_fst e) (poly_pull curr sub)) (poly_snd e) (poly_int_const _ 0))
  exact poly_int_eq edgeTotal (poly_int_const d 1)
private theorem poly_west {p : I → Site} (h : Poly c p) : Poly c (fun i => west (p i)) :=
  poly_pair (poly_int_sub (poly_fst h) (poly_int_const c 1)) (poly_snd h)
private theorem poly_south {p : I → Site} (h : Poly c p) : Poly c (fun i => south (p i)) :=
  poly_pair (poly_fst h) (poly_int_sub (poly_snd h) (poly_int_const c 1))
private theorem poly_grid_bit {U : I → Finset Site} {p : I → Site} (h : Poly c U) (k : Poly c p) :
    Poly c (fun i => bit (U i) (p i)) :=
  poly_if (poly_mem (tests_site c) k h) (poly_int_const c 1) (poly_int_const c 0)
private theorem poly_grid_change {U : I → Finset Site} {p : I → Site} (h : Poly c U) (k : Poly c p) :
    Poly c (fun i => Lax610153.GridDescriptions.change (U i) (p i)) :=
  poly_int_sub (poly_int_sub (poly_grid_bit h k) (poly_grid_bit h (poly_west k)))
    (poly_int_sub (poly_grid_bit h (poly_south k)) (poly_grid_bit h (poly_west (poly_south k))))
theorem poly_count {U : I → Finset Site} (hn : Poly c n) (h : Poly c U) :
    Poly c (fun i => Lax610153.GridDescriptions.count (n i) (U i)) :=
  poly_sum (fun i p => (Lax610153.GridDescriptions.change (U i) p).natAbs) (poly_nodes hn)
    (fun ext _ p => poly_int_natAbs (poly_grid_change (poly_pull h ext) p))
end Lax610153Proofs

-- Lax610153Proofs.CodeGrowth
namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.GridDescriptions
theorem codes_complete {n j : ℕ} {D : Code} (sub : D ⊆ alphabet n) (size : D.card ≤ j) :
    D ∈ codes n j := by
  induction j generalizing D with
  | zero =>
    have empty : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero size)
    simp [empty, codes]
  | succ j ih =>
    rw [codes]
    by_cases empty : D = ∅
    · simp [empty]
    obtain ⟨e, he⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    have rem : (D.erase e).card ≤ j := by
      have count := Finset.card_erase_add_one he
      omega
    have smaller := ih (fun _ h => sub (Finset.mem_of_mem_erase h)) rem
    exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨e,sub he,Finset.mem_image.mpr ⟨D.erase e,smaller,Finset.insert_erase he⟩⟩)
theorem codes_card (n j : ℕ) : (codes n j).card ≤ ((alphabet n).card + 1)^j := by
  induction j with
  | zero => simp [codes]
  | succ j ih =>
    let B := (alphabet n).card + 1
    let step := fun e => (codes n j).image (insert e)
    have union : ((alphabet n).biUnion step).card ≤ (alphabet n).card * B^j :=
      Finset.card_biUnion_le_card_mul _ _ _ fun _ _ => Finset.card_image_le.trans ih
    have pos : 1 ≤ B^j := by
      have : 0 < B := Nat.zero_lt_succ _
      exact Nat.succ_le_of_lt (pow_pos this _)
    change (insert ∅ ((alphabet n).biUnion step)).card ≤ B^(j+1)
    calc
      _ ≤ ((alphabet n).biUnion step).card + 1 := Finset.card_insert_le _ _
      _ ≤ (alphabet n).card * B^j + B^j := Nat.add_le_add union pos
      _ = B^(j+1) := by rw [pow_succ]; dsimp [B]; ring
private theorem node_axis_card (n : ℕ) :
    (block (lower n) (upper n)).card = 2*n^2+3*n+2 := by
  rw [block_eq, Int.card_Icc]
  have difference : upper n + 1 - lower n = ((2*n^2+3*n+2 : ℕ) : ℤ) := by
    simp only [upper, lower, scale, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [difference, Int.toNat_natCast]
theorem alphabet_card (n : ℕ) (large : 2 ≤ n) : (alphabet n).card + 1 ≤ n^12 := by
  have short : (block (-2 : ℤ) 2).card = 5 := by
    rw [block_eq, Int.card_Icc]
    decide
  have side : 2*n^2+3*n+2 ≤ 4*n^2 := by
    have lin : 3*n+2 ≤ 4*n := by omega
    have quad : 4*n ≤ 2*n^2 := by
      calc
        4*n = (2*2)*n := by rfl
        _ ≤ (2*n)*n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 large)
        _ = 2*n^2 := by ring
    omega
  have pos : 1 ≤ n^4 := Nat.succ_le_of_lt (pow_pos (by omega) _)
  have eight : 81 ≤ n^8 :=
    (by decide : 81 ≤ (2 : ℕ)^8).trans (Nat.pow_le_pow_left large _)
  have grids : (nodes n).card = (2*n^2+3*n+2)*(2*n^2+3*n+2) := by
    change ((block (lower n) (upper n)) ×ˢ (block (lower n) (upper n))).card = _
    rw [Finset.card_product, node_axis_card]
  change ((nodes n) ×ˢ (block (-2 : ℤ) 2)).card + 1 ≤ _
  rw [Finset.card_product, short, grids]
  calc
    _ ≤ (4*n^2)*(4*n^2)*5 + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul side side)) _
    _ = 80*n^4 + 1 := by ring
    _ ≤ 80*n^4 + n^4 := Nat.add_le_add_left pos _
    _ = 81*n^4 := by ring
    _ ≤ n^8 * n^4 := Nat.mul_le_mul_right _ eight
    _ = n^12 := (pow_add n 8 4).symm
theorem cost_growth {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (j : ℕ) :
    (atCost R j).card ≤ n^(12*j) := by
  calc
    (atCost R j).card ≤ ((codes n j).image (describe R)).card := Finset.card_filter_le _ _
    _ ≤ (codes n j).card := Finset.card_image_le
    _ ≤ ((alphabet n).card + 1)^j := codes_card n j
    _ ≤ (n^12)^j := Nat.pow_le_pow_left (alphabet_card n large) _
    _ = n^(12*j) := (pow_mul n 12 j).symm
end Lax610153Proofs

-- Lax610153Proofs.PolyEnumerate
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.CellGrid Lax610153.GridDescriptions Lax610153.Ranking
variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
private theorem tests_symbol (c : Ctx I) : TestsEq c (fun _ => Site × ℤ) :=
  tests_pair (A := fun _ : I => Site) (B := fun _ : I => ℤ) (tests_site c) (tests_int c)
private theorem tests_code (c : Ctx I) : TestsEq c (fun _ => Code) :=
  tests_set (A := fun _ : I => Site × ℤ) (tests_symbol c)
private theorem tests_description (c : Ctx I) (n : I → ℕ) :
    TestsEq c (fun i => Family (n i) × ℕ) :=
  tests_pair (A := fun i => Family (n i)) (B := fun _ : I => ℕ)
    (tests_set (A := fun i => Fin (n i)) (tests_fin c n)) (tests_nat c)
private theorem code_subset (n j : ℕ) {C : Code} (mem : C ∈ codes n j) : C ⊆ alphabet n := by
  induction j generalizing C with
  | zero =>
    have empty : C = ∅ := by simpa [codes] using mem
    simp [empty]
  | succ j ih =>
    rw [codes] at mem
    rcases Finset.mem_insert.mp mem with rfl | ha
    · simp
    · obtain ⟨e,he,inside⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨D,hD,rfl⟩ := Finset.mem_image.mp inside
      exact Finset.insert_subset_iff.mpr ⟨he,ih hD⟩
private theorem code_card_bounded {n j W : ℕ} (large : 2 ≤ n) (range : j ≤ W) :
    (codes n j).card ≤ (n^W)^12 := by
  have pos : 0 < n^12 := Nat.pow_pos (by omega)
  calc
    _ ≤ ((alphabet n).card + 1)^j := codes_card n j
    _ ≤ (n^12)^j := Nat.pow_le_pow_left (alphabet_card n large) _
    _ ≤ (n^12)^W := Nat.pow_le_pow_right pos range
    _ = (n^W)^12 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 12 W]
theorem poly_codes (pn : Poly c n) (pw : Poly c W)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => codes (n i) (W i)) := by
  have initial : Poly c (fun i => codes (n i) 0) :=
    poly_singleton (poly_empty c (fun _ => Site × ℤ))
  refine poly_iter (fun i j => codes (n i) j) pw initial ?_ ?_
  · obtain ⟨k,hk⟩ := size
    obtain ⟨l,hl⟩ := bd_add (bd_const c 1)
      (bd_mul (bd_pow c (k*12)) (bd_add (bd_const c 1) (poly_len (poly_alphabet pn))))
    refine ⟨l,fun i j hj => ?_⟩
    have cap : (codes (n i) j).card ≤ (c.base i)^(k*12) := by
      rw [pow_mul]
      exact (code_card_bounded (large i) hj).trans (Nat.pow_le_pow_left (hk i) _)
    have widths : ∀ D ∈ codes (n i) j, len D ≤ len (alphabet (n i)) :=
      fun D hd => len_set_mono (code_subset _ _ hd)
    apply (len_set_bound widths).trans
    exact (Nat.add_le_add_left (Nat.mul_le_mul_right _ cap) 1).trans (hl i)
  · intro J d r u ext _ _ prev
    have next : Poly d (fun j => (alphabet (n (r j))).biUnion
        fun e => (codes (n (r j)) (u j)).image (insert e)) := by
      refine poly_biUnion (tests_code d) (fun j e => (codes (n (r j)) (u j)).image (insert e))
        (poly_alphabet (poly_pull pn ext)) ?_
      intro K z v e outer _ entry
      refine poly_image (tests_code z) (fun j D => insert (e j) D) (poly_pull prev outer) ?_
      intro L t w D inner _ code
      exact poly_insert (tests_symbol t) (poly_pull entry inner) code
    exact poly_insert (tests_code d) (poly_empty d (fun _ => Site × ℤ)) next
theorem poly_contained {U : I → Finset Site} (pn : Poly c n) (pr : Access c R) (h : Poly c U) :
    Poly c (fun i => contained (R i) (U i)) := by
  refine poly_filter (tests_fin c n) (fun i a => halo (n i) (R i a) ⊆ U i) (poly_univ pn) ?_
  intro J d r a ext _ item
  have fields := poly_box_fields (pr ext item)
  have haloEval := poly_halo (poly_pull pn ext) (poly_fst fields) (poly_fst (poly_snd fields))
    (poly_fst (poly_snd (poly_snd fields))) (poly_snd (poly_snd (poly_snd fields)))
  exact poly_subset (tests_site d) haloEval (poly_pull h ext)
theorem poly_describe {D : I → Code} (pn : Poly c n) (pr : Access c R) (h : Poly c D) :
    Poly c (fun i => describe (R i) (D i)) := by
  have dec := poly_decode pn h
  exact poly_pair (poly_contained pn pr dec) (poly_count pn dec)
theorem poly_atCost (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => atCost (R i) (W i)) := by
  have mapped := poly_image (tests_description c n) (fun i D => describe (R i) D)
    (poly_codes pn pw large size)
    (fun ext _ h => poly_describe (poly_pull pn ext) (fun inner a => pr (ext_trans ext inner) a) h)
  refine poly_filter (tests_description c n) (fun i e => e.1 ≠ ∅ ∧ e.2 = W i) mapped ?_
  intro J d r a ext _ item
  have testFamily : TestsEq d (fun j => Family (n (r j))) :=
    tests_set (A := fun j => Fin (n (r j))) (tests_fin d (fun j => n (r j)))
  have empty := poly_empty d (fun j => Fin (n (r j)))
  have isEmpty := testFamily (ext_refl d) (poly_fst item) empty
  exact poly_and (poly_not isEmpty) (poly_eq (poly_snd item) (poly_pull pw ext))
theorem poly_enumerate (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (large : ∀ i, 2 ≤ n i) (size : Bdd c.base (fun i => n i ^ W i)) :
    Poly c (fun i => enumerate (R i) (W i)) := by
  refine poly_biUnion (tests_description c n) (fun i j => atCost (R i) j)
    (poly_range (poly_next pw)) ?_
  intro J d r u ext mem item
  have bound : Bdd d.base (fun j => n (r j) ^ u j) := by
    apply bd_mono (bd_pull size ext)
    intro j
    have range := Finset.mem_range.mp (mem j)
    exact Nat.pow_le_pow_right (by have := large (r j); omega) (by omega)
  exact poly_atCost (poly_pull pn ext) item (fun inner a => pr (ext_trans ext inner) a) (fun j => large (r j)) bound
end Lax610153Proofs

-- Lax610153Proofs.Ranking
namespace Lax610153Proofs
open Lax610153.Ranking
theorem endKey_lt_startKey_iff (allowTouch : Bool) (hi lo : ℚ) (i j : ℕ) :
    endKey allowTouch hi i < startKey allowTouch lo j ↔ separates allowTouch hi lo := by
  cases allowTouch with
  | false =>
    simp [endKey, startKey, separates, Prod.Lex.toLex_lt_toLex]
  | true =>
    simpa [endKey, startKey, separates, Prod.Lex.toLex_lt_toLex] using
      (le_iff_lt_or_eq : hi ≤ lo ↔ hi < lo ∨ hi = lo).symm
section FiniteRanks
variable {α : Type*} [LinearOrder α]
theorem rank_lt_of_lt {s : Finset α} {a b : α} (ha : a ∈ s) (hab : a < b) :
    rank s a < rank s b := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, lt_trans hx.2 hab⟩
  · intro he
    have hm : a ∈ s.filter (fun x => x < b) := Finset.mem_filter.mpr ⟨ha, hab⟩
    rw [← he] at hm
    exact (lt_irrefl a) (Finset.mem_filter.mp hm).2
theorem rank_lt_iff {s : Finset α} {a b : α} (ha : a ∈ s) (hb : b ∈ s) :
    rank s a < rank s b ↔ a < b := by
  refine ⟨?_, rank_lt_of_lt ha⟩
  intro h
  rcases lt_trichotomy a b with hab | hEq | hba
  · exact hab
  · subst b
    exact (lt_irrefl _ h).elim
  · exact (lt_asymm h (rank_lt_of_lt hb hba)).elim
end FiniteRanks
theorem rankAxis_end_lt_start {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ) (i j : Fin n) :
    (rankAxis a p i).hi < (rankAxis a p j).lo ↔ separates a (p i).hi (p j).lo := by
  have he : endKey a (p i).hi i.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hs : startKey a (p j).lo j.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  exact (rank_lt_iff he hs).trans (endKey_lt_startKey_iff _ _ _ _ _)
theorem rankAxis_positive {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ)
    (i : Fin n) (h : (p i).lo < (p i).hi) :
    (rankAxis a p i).lo < (rankAxis a p i).hi := by
  have hs : startKey a (p i).lo i.val ∈ axisKeys a p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  apply rank_lt_of_lt hs
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)
theorem rankBox_separated_iff {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) (i j : Fin n) :
    separatedBy (· < ·) (rankBox a R i) (rankBox a R j) ↔
      separatedBy (separates a) (R i) (R j) := by
  simp only [separatedBy, rankBox, rankAxis_end_lt_start]
private def endpointKey {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ)
    (u : Fin n × Bool) : Key :=
  if u.2 then endKey a (p u.1).hi u.1.val else startKey a (p u.1).lo u.1.val
private theorem endpoint_eq_rank {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ)
    (u : Fin n × Bool) : endpoint a p u = rank (axisKeys a p) (endpointKey a p u) := by
  cases h : u.2 <;> simp [endpoint, endpointKey, rankAxis, h]
private theorem endpointKey_mem {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ)
    (u : Fin n × Bool) : endpointKey a p u ∈ axisKeys a p := by
  have himage {f : Fin n → Key} : f u.1 ∈ Finset.univ.image f :=
    Finset.mem_image.mpr ⟨u.1, Finset.mem_univ _, rfl⟩
  cases h : u.2 with
  | false =>
    have hs : startKey a (p u.1).lo u.1.val ∈ axisKeys a p :=
      Finset.mem_union.mpr (Or.inl himage)
    simpa [endpointKey, h] using hs
  | true =>
    have he : endKey a (p u.1).hi u.1.val ∈ axisKeys a p :=
      Finset.mem_union.mpr (Or.inr himage)
    simpa [endpointKey, h] using he
theorem rank_lt_card {α : Type*} [LinearOrder α] {s : Finset α}
    {x : α} (hx : x ∈ s) : rank s x < s.card := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨Finset.filter_subset _ _, ?_⟩
  intro heq
  have hmem : x ∈ s.filter (fun y => y < x) := by
    rw [heq]
    exact hx
  exact lt_irrefl x (Finset.mem_filter.mp hmem).2
theorem endpoint_bound {n : ℕ} (a : Bool) (p : Fin n → AxisInterval ℚ) (u : Fin n × Bool) :
    endpoint a p u < 2 * n := by
  rw [endpoint_eq_rank]
  apply lt_of_lt_of_le (rank_lt_card (endpointKey_mem a p u))
  unfold axisKeys
  refine (Finset.card_union_le _ _).trans ?_
  rw [Nat.two_mul]
  have hcard : (Finset.univ : Finset (Fin n)).card = n := by
    simp only [Finset.card_def, Finset.val_univ_fin, Multiset.coe_card, List.length_finRange]
  exact Nat.add_le_add
    (Finset.card_image_le.trans hcard.le)
    (Finset.card_image_le.trans hcard.le)
end Lax610153Proofs

-- Lax610153Proofs.SnapAxis
namespace Lax610153Proofs
open Lax610153.GridDescriptions Lax610153.Ranking
theorem snap_axis (n : ℕ) (S : Finset ℝ) (sz : S.card ≤ n) :
    ∃ g : ℝ ≃o ℝ,
      (∀ i : ℤ, -1 ≤ i → i ≤ 2 * (n : ℤ) → g (i : ℝ) = (i : ℝ)) ∧
      ∀ x ∈ S, ∃ i : ℤ, coord n i = g x := by
  classical
  let fixed : Finset ℝ := (Finset.Icc (-1 : ℤ) (2 * (n : ℤ))).image fun i : ℤ => (i : ℝ)
  let X := S ∪ fixed
  let offset (x : ℝ) : ℤ := if x = (⌊x⌋ : ℝ) then 0 else (rank S x : ℤ) + 1
  let index (x : ℝ) : ℤ := ⌊x⌋ * scale n + offset x
  let move (x : ℝ) := coord n (index x)
  have pos : 0 < (scale n : ℝ) := by simp [scale, add_pos_of_nonneg_of_pos]
  have value (x : ℝ) : move x = (⌊x⌋ : ℝ) + (offset x : ℝ) / (scale n : ℝ) := by
    simp only [move, coord, index, Int.cast_add, Int.cast_mul, add_div]
    rw [mul_div_cancel_right₀ _ pos.ne']
  have snap_int (i : ℤ) : move (i : ℝ) = (i : ℝ) := by
    simp [value, offset, Int.floor_intCast]
  have selected {x : ℝ} (hx : x ∈ X) (nonint : x ≠ (⌊x⌋ : ℝ)) : x ∈ S := by
    rcases Finset.mem_union.mp hx with hs | hi
    · exact hs
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hi
      exact (nonint (by simp)).elim
  have offset_bounds {x : ℝ} (hx : x ∈ X) : 0 ≤ offset x ∧ offset x < scale n := by
    by_cases int : x = (⌊x⌋ : ℝ)
    · simp only [offset, if_pos int, scale]
      omega
    · have rankBound := lt_of_lt_of_le (rank_lt_card (selected hx int)) sz
      simp only [offset, if_neg int, scale]
      omega
  have bounds {x : ℝ} (hx : x ∈ X) : (⌊x⌋ : ℝ) ≤ move x ∧ move x < (⌊x⌋ : ℝ) + 1 := by
    obtain ⟨lo, hi⟩ := offset_bounds hx
    rw [value]
    constructor
    · exact le_add_of_nonneg_right (div_nonneg (by exact_mod_cast lo) pos.le)
    · apply add_lt_add_right
      exact (div_lt_one pos).mpr (by exact_mod_cast hi)
  have increasing : ∀ x ∈ X, ∀ y ∈ X, x < y → move x < move y := by
    intro x hx y hy xy
    rcases lt_or_eq_of_le (Int.floor_mono xy.le) with floors | floors
    · have step : ⌊x⌋ + 1 ≤ ⌊y⌋ := by omega
      have stepReal : (⌊x⌋ : ℝ) + 1 ≤ (⌊y⌋ : ℝ) := by exact_mod_cast step
      exact (bounds hx).2.trans_le (stepReal.trans (bounds hy).1)
    · have yNonint : y ≠ (⌊y⌋ : ℝ) := by
        intro h
        have lo := Int.floor_le x
        rw [floors, ← h] at lo
        exact (not_lt_of_ge lo) xy
      have hOffset : offset x < offset y := by
        by_cases xInt : x = (⌊x⌋ : ℝ)
        · simp only [offset, if_pos xInt, if_neg yNonint]
          omega
        · have hr := rank_lt_of_lt (selected hx xInt) xy
          simp only [offset, if_neg xInt, if_neg yNonint]
          omega
      rw [value, value, floors]
      have offsetReal : (offset x : ℝ) < (offset y : ℝ) := by exact_mod_cast hOffset
      exact add_lt_add_right (div_lt_div_of_pos_right offsetReal pos) _
  let events := X.image fun x => (x, move x)
  obtain ⟨f, mono, onto, agrees, -⟩ := interpolate_events events (by
    intro p hp q hq ne
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hq
    rcases lt_trichotomy x y with lt | eq | gt
    · exact Or.inl ⟨lt, increasing x hx y hy lt⟩
    · subst y
      exact (ne rfl).elim
    · exact Or.inr ⟨gt, increasing y hy x hx gt⟩)
  have interpolation {x : ℝ} (hx : x ∈ X) : f x = move x :=
    agrees (x, move x) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  refine ⟨StrictMono.orderIsoOfRightInverse f mono _ (Function.rightInverse_surjInv onto), ?_, ?_⟩
  · intro i low high
    have mem : (i : ℝ) ∈ X := Finset.mem_union.mpr (Or.inr
      (Finset.mem_image.mpr ⟨i, Finset.mem_Icc.mpr ⟨low, high⟩, rfl⟩))
    exact (interpolation mem).trans (snap_int i)
  · intro x hx
    exact ⟨index x, (interpolation (Finset.mem_union.mpr (Or.inl hx))).symm⟩
end Lax610153Proofs

-- Lax610153Proofs.TileSide
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Spines
open Lax610153.Regions Lax610153.Extensions Lax610153.Lines Lax610153.Tiling
open Lax610153.Mixed Lax610153.Rotate Lax610153.Sectors Lax610153.Patterns Lax610153.Groups
open Lax610153.Atlas Lax610153.Orders Lax610153.Panels Lax610153.Banks
variable {B R : Cell} {D M : Set Rod} {E : Set Stroke} {F : Finset Cell}
variable {L : Cell → Labels} {i : Rod}
private def projection (R : Cell) (v : Bool) : AxisInterval ℝ :=
  if v then R.x else R.y
private theorem corner_projection_aux (d : Dir) (v : Bool) :
    coord (corner R d) v = edge (projection R v) (sign d v) := by
  cases v <;> rfl
end Lax610153Proofs

-- Lax610153Proofs.Grid
namespace Lax610153Proofs
open Lax610153.Regions Lax610153.Ranking Lax610153.Definitions
private theorem uniform_radius {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 < f i) : ∃ δ > 0, ∀ i, δ ≤ f i := by
  classical
  have h : ∀ s : Finset ι, ∃ δ > 0, ∀ i ∈ s, δ ≤ f i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨δ, hδ, hδs⟩ := ih
      refine ⟨min δ (f i), lt_min hδ (hf i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hδs j hj)
  obtain ⟨δ, hδ, hbound⟩ := h Finset.univ
  exact ⟨δ, hδ, fun i => hbound i (Finset.mem_univ _)⟩
private theorem offset_cut {p t e : ℝ} (ht : 0 < t) (h : t < |p - e|) (side : Bool) :
    (offset p t side < e ↔ p < e) ∧ (e < offset p t side ↔ e < p) := by
  rcases le_total p e with hpe | hep
  · rw [abs_of_nonpos (sub_nonpos.mpr hpe)] at h
    have hlt : p < e := by linarith
    have hoff : offset p t side < e := by
      cases side <;> simp [offset] <;> linarith
    exact ⟨iff_of_true hoff hlt, iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt)⟩
  · rw [abs_of_nonneg (sub_nonneg.mpr hep)] at h
    have hlt : e < p := by linarith
    have hoff : e < offset p t side := by
      cases side <;> simp [offset] <;> linarith
    exact ⟨iff_of_false (not_lt_of_gt hoff) (not_lt_of_gt hlt), iff_of_true hoff hlt⟩
private theorem interval_offsets {k : ℕ} (B : Fin k → AxisInterval ℝ) (p : ℝ)
    (hp : ∀ i, p ≠ (B i).lo ∧ p ≠ (B i).hi) :
    ∃ δ > 0, ∀ i t, t ∈ Set.Ioo 0 δ →
      (offset p t true ∈ Set.Icc (B i).lo (B i).hi ↔
        offset p t false ∈ Set.Icc (B i).lo (B i).hi) := by
  obtain ⟨δ, hδ, h⟩ := uniform_radius
    (fun i => min |p - (B i).lo| |p - (B i).hi|)
    (fun i => lt_min (abs_pos.mpr (sub_ne_zero.mpr (hp i).1))
      (abs_pos.mpr (sub_ne_zero.mpr (hp i).2)))
  refine ⟨δ, hδ, ?_⟩
  intro i t ht
  have hlo : t < |p - (B i).lo| := ht.2.trans_le ((h i).trans (min_le_left _ _))
  have hhi : t < |p - (B i).hi| := ht.2.trans_le ((h i).trans (min_le_right _ _))
  have hmem (side : Bool) :
      offset p t side ∈ Set.Icc (B i).lo (B i).hi ↔ p ∈ Set.Icc (B i).lo (B i).hi := by
    simpa only [Set.mem_Icc, not_lt] using
      and_congr (not_congr (offset_cut ht.1 hlo side).1) (not_congr (offset_cut ht.1 hhi side).2)
  exact (hmem true).trans (hmem false).symm
private theorem quadrant_congr_near {P : Region} {p : Point} {δ : ℝ}
    {r u r' u' : Bool} (hδ : 0 < δ)
    (h : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
      (offset p.1 x r, offset p.2 y u) ∈ P ↔ (offset p.1 x r', offset p.2 y u') ∈ P) :
    quadrant P p r u ↔ quadrant P p r' u' := by
  have transfer {s t s' t' : Bool}
      (hmap : ∀ x ∈ Set.Ioo 0 δ, ∀ y ∈ Set.Ioo 0 δ,
        (offset p.1 x s, offset p.2 y t) ∈ P → (offset p.1 x s', offset p.2 y t') ∈ P)
      (hq : quadrant P p s t) : quadrant P p s' t' := by
    obtain ⟨ε, hε, hq⟩ := hq
    refine ⟨min δ ε, lt_min hδ hε, ?_⟩
    intro x hx y hy
    have toδ {v : ℝ} (hv : v ∈ Set.Ioo 0 (min δ ε)) : v ∈ Set.Ioo 0 δ :=
      ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩
    have toε {v : ℝ} (hv : v ∈ Set.Ioo 0 (min δ ε)) : v ∈ Set.Ioo 0 ε :=
      ⟨hv.1, hv.2.trans_le (min_le_right _ _)⟩
    exact hmap x (toδ hx) y (toδ hy) (hq x (toε hx) y (toε hy))
  exact ⟨transfer (fun x hx y hy => (h x hx y hy).mp),
    transfer (fun x hx y hy => (h x hx y hy).mpr)⟩
theorem corners_grid {k : ℕ} (A : Fin k → Box ℝ) {z : Point × Bool}
    (hz : z ∈ corners (⋃ i, boxSet (A i))) :
    (∃ i, z.1.1 = (A i).x.lo ∨ z.1.1 = (A i).x.hi) ∧
      (∃ i, z.1.2 = (A i).y.lo ∨ z.1.2 = (A i).y.hi) := by
  constructor
  · by_contra hn
    obtain ⟨δ, hδ, h⟩ := interval_offsets (fun i => (A i).x) z.1.1
      (fun i => not_or.mp (fun hi => hn ⟨i, hi⟩))
    have hq (b : Bool) : quadrant (⋃ i, boxSet (A i)) z.1 true b ↔
        quadrant (⋃ i, boxSet (A i)) z.1 false b := by
      refine quadrant_congr_near hδ ?_
      intro x hx y _
      simp only [Set.mem_iUnion, boxSet, Set.mem_prod]
      exact exists_congr (fun i => and_congr_left' (h i x hx))
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (hq true), propext (hq false)] at hz
    simp at hz
  · by_contra hn
    obtain ⟨δ, hδ, h⟩ := interval_offsets (fun i => (A i).y) z.1.2
      (fun i => not_or.mp (fun hi => hn ⟨i, hi⟩))
    have hq (b : Bool) : quadrant (⋃ i, boxSet (A i)) z.1 b true ↔
        quadrant (⋃ i, boxSet (A i)) z.1 b false := by
      refine quadrant_congr_near hδ ?_
      intro x _ y hy
      simp only [Set.mem_iUnion, boxSet, Set.mem_prod]
      exact exists_congr (fun i => and_congr_right' (h i y hy))
    simp only [corners, Set.mem_ofPred_eq] at hz
    rw [propext (hq true), propext (hq false)] at hz
    tauto
theorem corners_finite {P : Region} (h : IsRegion P) : (corners P).Finite := by
  obtain ⟨k, A, _, rfl⟩ := h
  let X : Set ℝ := Set.range (fun i : Fin k => (A i).x.lo) ∪ Set.range (fun i : Fin k => (A i).x.hi)
  let Y : Set ℝ := Set.range (fun i : Fin k => (A i).y.lo) ∪ Set.range (fun i : Fin k => (A i).y.hi)
  have hX : X.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hY : Y.Finite := (Set.finite_range _).union (Set.finite_range _)
  apply ((hX.prod hY).prod (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
  intro z hz
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := corners_grid A hz
  exact ⟨⟨hi.imp (fun h => ⟨i, h.symm⟩) (fun h => ⟨i, h.symm⟩),
    hj.imp (fun h => ⟨j, h.symm⟩) (fun h => ⟨j, h.symm⟩)⟩, Set.mem_univ _⟩
end Lax610153Proofs

-- Lax610153Proofs.LineInterval
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Spines Lax610153.Extensions
open Lax610153.Regions Lax610153.Shapes Lax610153.Patterns
open Lax610153.Sectors Lax610153.Groups Lax610153.Slices
private theorem coord_mono_aux (v : Bool) : Monotone (fun p : Point => coord p v) := by
  cases v
  · exact fun _ _ h => h.2
  · exact fun _ _ h => h.1
end Lax610153Proofs

-- Lax610153Proofs.SlabChain
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Groups Lax610153.Panels
open scoped Classical
theorem region_isClosed {P : Region} (h : IsRegion P) : IsClosed P := by
  obtain ⟨k, boxes, _, rfl⟩ := h
  exact isClosed_iUnion_of_finite fun i =>
    isClosed_Icc.prod isClosed_Icc
theorem region_closure_interior {P : Region} (h : IsRegion P) : closure (interior P) = P := by
  have sub := closure_minimal interior_subset (region_isClosed h)
  refine Set.Subset.antisymm sub ?_
  obtain ⟨k, boxes, properBoxes, rfl⟩ := h
  intro p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hp
  have subBox : boxSet (boxes i) ⊆ ⋃ j, boxSet (boxes j) :=
    Set.subset_iUnion (fun j => boxSet (boxes j)) i
  have eq : closure (interior (boxSet (boxes i))) = boxSet (boxes i) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc, closure_prod_eq,
      closure_Ioo (properBoxes i).1.ne, closure_Ioo (properBoxes i).2.ne]
  exact closure_mono (interior_mono subBox) (eq.symm ▸ hi)
inductive SlabPeeling (U : Finset Region) : Region → Finset Region → Prop
  | leaf (P : Region) (host : IsRegion P) : SlabPeeling U P {P}
  | split {P R : Region} {V : Finset Region} (cut : R ∈ U)
      (host : IsRegion P) (part : IsRegion R) (sub : R ⊆ P)
      (next : SlabPeeling U R V) :
      SlabPeeling U P (insert (closure (P \ R)) V)
theorem SlabPeeling.mono {U U' V : Finset Region} {P : Region}
    (tree : SlabPeeling U P V) (h : U ⊆ U') : SlabPeeling U' P V := by
  induction tree with
  | leaf P host => exact .leaf P host
  | split cut host part sub _ ih => exact .split (h cut) host part sub ih
end Lax610153Proofs

-- Lax610153Proofs.CellQuadrant
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions Lax610153.CellGrid
private theorem index_from_interior {f : ℤ → ℝ} (hf : StrictMono f)
    {i j : ℤ} {t : ℝ} (hi : t ∈ Set.Ioo (f i) (f (i + 1)))
    (hj : t ∈ Set.Icc (f j) (f (j + 1))) : i = j := by
  rcases lt_trichotomy i j with ij | eq | ji
  · exact (hi.2.not_ge ((hf.monotone (show i + 1 ≤ j by omega)).trans hj.1)).elim
  · exact eq
  · exact (hi.1.not_ge (hj.2.trans (hf.monotone (show j + 1 ≤ i by omega)))).elim
theorem square_interior_unique {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {p q : Site} {x : Point} (hx : x ∈ interior (boxSet (square f g p)))
    (hy : x ∈ boxSet (square f g q)) : p = q := by
  rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc] at hx
  exact Prod.ext (index_from_interior hf hx.1 hy.1) (index_from_interior hg hx.2 hy.2)
private def axisGap (f : ℤ → ℝ) (p : ℤ) (r : Bool) : ℝ :=
  if r then f (p + 1) - f p else f p - f (p - 1)
private theorem axisGap_pos {f : ℤ → ℝ} (hf : StrictMono f) (p : ℤ) (r : Bool) :
    0 < axisGap f p r := by
  cases r
  · exact sub_pos.mpr (hf (by omega))
  · exact sub_pos.mpr (hf (by omega))
private theorem near_axis {f : ℤ → ℝ} {p : ℤ} {r : Bool} {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (axisGap f p r)) :
    offset (f p) t r ∈ Set.Ioo (f (if r then p else p - 1)) (f ((if r then p else p - 1) + 1)) := by
  obtain ⟨pos, room⟩ := ht
  cases r <;> simp only [axisGap, offset, Bool.false_eq_true, if_false, if_true,
    sub_add_cancel, Set.mem_Ioo] at room ⊢ <;> constructor <;> linarith
theorem cell_quadrant {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) (r u : Bool) :
    quadrant (mosaic f g W) (node f g p) r u ↔ incident p r u ∈ W := by
  have gx := axisGap_pos hf p.1 r
  have gy := axisGap_pos hg p.2 u
  have inward {x y : ℝ} (hx : x ∈ Set.Ioo 0 (axisGap f p.1 r))
      (hy : y ∈ Set.Ioo 0 (axisGap g p.2 u)) :
      (offset (node f g p).1 x r, offset (node f g p).2 y u) ∈
        interior (boxSet (square f g (incident p r u))) := by
    rw [boxSet, interior_prod_eq, interior_Icc, interior_Icc]
    exact ⟨near_axis hx, near_axis hy⟩
  constructor
  · rintro ⟨δ, δpos, around⟩
    obtain ⟨x, xpos, xlt⟩ := exists_between (lt_min δpos gx)
    obtain ⟨y, ypos, ylt⟩ := exists_between (lt_min δpos gy)
    obtain ⟨q, hq, atQ⟩ := Set.mem_iUnion₂.mp
      (around x ⟨xpos, xlt.trans_le (min_le_left _ _)⟩ y ⟨ypos, ylt.trans_le (min_le_left _ _)⟩)
    have eq := square_interior_unique hf hg
      (inward ⟨xpos, xlt.trans_le (min_le_right _ _)⟩ ⟨ypos, ylt.trans_le (min_le_right _ _)⟩) atQ
    exact eq.symm ▸ hq
  · intro mem
    refine ⟨min (axisGap f p.1 r) (axisGap g p.2 u), lt_min gx gy, ?_⟩
    intro x hx y hy
    exact Set.mem_iUnion₂.mpr ⟨incident p r u, mem, interior_subset
      (inward ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩ ⟨hy.1, hy.2.trans_le (min_le_right _ _)⟩)⟩
theorem grid_corners {f g : ℤ → ℝ} (_hf : StrictMono f) (_hg : StrictMono g)
    (W : Finset Site) {z : Point × Bool} (hz : z ∈ corners (mosaic f g W)) :
    ∃ p : Site, node f g p = z.1 := by
  classical
  let e := (Fintype.equivFin ↥W).symm
  let A (i : Fin (Fintype.card ↥W)) := square f g (e i).val
  have eq : mosaic f g W = ⋃ i, boxSet (A i) := by
    ext x
    constructor
    · intro hx
      obtain ⟨p, hp, atP⟩ := Set.mem_iUnion₂.mp hx
      refine Set.mem_iUnion.mpr ⟨e.symm ⟨p, hp⟩, ?_⟩
      simpa only [A, e.apply_symm_apply] using atP
    · intro hx
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion₂.mpr ⟨(e i).val, (e i).property, hi⟩
  rw [eq] at hz
  obtain ⟨⟨i, hx⟩, ⟨j, hy⟩⟩ := corners_grid A hz
  have xx : ∃ a : ℤ, f a = z.1.1 := by
    rcases hx with lo | hi
    · exact ⟨(e i).val.1, lo.symm⟩
    · exact ⟨(e i).val.1 + 1, hi.symm⟩
  have yy : ∃ b : ℤ, g b = z.1.2 := by
    rcases hy with lo | hi
    · exact ⟨(e j).val.2, lo.symm⟩
    · exact ⟨(e j).val.2 + 1, hi.symm⟩
  obtain ⟨a, ha⟩ := xx
  obtain ⟨b, hb⟩ := yy
  exact ⟨(a, b), Prod.ext ha hb⟩
end Lax610153Proofs

-- Lax610153Proofs.CornerProjection
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
theorem region_grid_point {P : Region} (reg : IsRegion P) (p : Point) :
    ∃ (f g : ℤ → ℝ) (W : Finset Site) (z : Site),
      StrictMono f ∧ StrictMono g ∧ mosaic f g W = P ∧ node f g z = p := by
  obtain ⟨n, R, sizes, description⟩ := reg
  let ends (I : Fin n → AxisInterval ℝ) :=
    (Finset.univ.image fun i => (I i).lo) ∪ (Finset.univ.image fun i => (I i).hi)
  have endpoints (I : Fin n → AxisInterval ℝ) (i : Fin n) :
      (I i).lo ∈ ends I ∧ (I i).hi ∈ ends I :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  obtain ⟨f, hf, mapX⟩ := grid_axes (insert p.1 (ends fun i => (R i).x))
  obtain ⟨g, hg, mapY⟩ := grid_axes (insert p.2 (ends fun i => (R i).y))
  obtain ⟨a, ha⟩ := mapX p.1 (Finset.mem_insert_self _ _)
  obtain ⟨b, hb⟩ := mapY p.2 (Finset.mem_insert_self _ _)
  choose l hl using fun i => mapX _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).x) i).1)
  choose r hr using fun i => mapX _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).x) i).2)
  choose u hu using fun i => mapY _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).y) i).1)
  choose v hv using fun i => mapY _ (Finset.mem_insert_of_mem (endpoints (fun j => (R j).y) i).2)
  let cells (i : Fin n) := (Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))
  have each (i : Fin n) : mosaic f g (cells i) = boxSet (R i) := by
    have lr : l i < r i := hf.lt_iff_lt.mp (by rw [hl i, hr i]; exact (sizes i).1)
    have uv : u i < v i := hg.lt_iff_lt.mp (by rw [hu i, hv i]; exact (sizes i).2)
    change mosaic f g ((Finset.Ico (l i) (r i)).product (Finset.Ico (u i) (v i))) = boxSet (R i)
    rw [rectangle_mosaic hf hg lr uv, hl i, hr i, hu i, hv i]
  let W := Finset.univ.biUnion cells
  refine ⟨f, g, W, (a,b), hf, hg, ?_, Prod.ext ha hb⟩
  rw [description]
  ext x
  constructor
  · intro hx
    obtain ⟨z, hz, own⟩ := Set.mem_iUnion₂.mp hx
    obtain ⟨i, _, hzi⟩ := Finset.mem_biUnion.mp hz
    have mem : x ∈ mosaic f g (cells i) := Set.mem_iUnion₂.mpr ⟨z, hzi, own⟩
    exact Set.mem_iUnion.mpr ⟨i, each i ▸ mem⟩
  · intro hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    have mem : x ∈ mosaic f g (cells i) := (each i).symm ▸ hi
    obtain ⟨z,hz,own⟩ := Set.mem_iUnion₂.mp mem
    exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hz⟩, own⟩
private theorem first_transition {ι : Type*} (W : Finset ι) (key : ι → ℤ) (L R : ℤ → ι)
    (keyL : ∀ i, key (L i) = i) (keyR : ∀ i, key (R i) = i)
    {i : ℤ} (different : ¬ (L i ∈ W ↔ R i ∈ W)) :
    ∃ j, ¬ (L j ∈ W ↔ R j ∈ W) ∧ (L (j-1) ∈ W ↔ R (j-1) ∈ W) := by
  let J := (W.image key).filter (fun j => ¬ (L j ∈ W ↔ R j ∈ W))
  have recognized (j : ℤ) (diff : ¬ (L j ∈ W ↔ R j ∈ W)) : j ∈ J := by
    apply Finset.mem_filter.mpr
    refine ⟨?_, diff⟩
    by_cases inL : L j ∈ W
    · exact Finset.mem_image.mpr ⟨L j, inL, keyL j⟩
    · have inR : R j ∈ W := by
        by_contra outR
        exact diff (iff_of_false inL outR)
      exact Finset.mem_image.mpr ⟨R j, inR, keyR j⟩
  let j := J.min' ⟨i, recognized i different⟩
  have hj : j ∈ J := J.min'_mem _
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  by_contra diff
  have impossible := J.min'_le (j-1) (recognized (j-1) diff)
  change j ≤ j-1 at impossible
  omega
private theorem mosaic_corner_projection {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (a b : ℤ) :
    let P := mosaic f g W
    let p := node f g (a,b)
    ((∃ u, ¬ (quadrant P p true u ↔ quadrant P p false u)) → ∃ z ∈ corners P, z.1.1 = p.1) ∧
    ((∃ r, ¬ (quadrant P p r true ↔ quadrant P p r false)) → ∃ z ∈ corners P, z.1.2 = p.2) := by
  dsimp only
  have occupancy (i j : ℤ) (r u : Bool) :
      quadrant (mosaic f g W) (node f g (i,j)) r u ↔
        ((if r then i else i-1), (if u then j else j-1)) ∈ W :=
    cell_quadrant hf hg W (i,j) r u
  constructor
  · rintro ⟨u, diff⟩
    rw [occupancy, occupancy] at diff
    have varies : ¬ ((a, (if u then b else b-1)) ∈ W ↔ (a-1, (if u then b else b-1)) ∈ W) := by
      simpa only [if_true, Bool.false_eq_true, if_false] using diff
    obtain ⟨j, above, below⟩ :=
      first_transition W Prod.snd (fun j => (a,j)) (fun j => (a-1,j)) (fun _ => rfl) (fun _ => rfl) varies
    refine ⟨(node f g (a,j),false), ?_, rfl⟩
    simp only [corners, Set.mem_ofPred_eq, occupancy, Bool.false_eq_true, if_false, if_true, true_and]
    tauto
  · rintro ⟨r, diff⟩
    rw [occupancy, occupancy] at diff
    have varies : ¬ (((if r then a else a-1), b) ∈ W ↔ ((if r then a else a-1), b-1) ∈ W) := by
      simpa only [if_true, Bool.false_eq_true, if_false] using diff
    obtain ⟨i, right, left⟩ :=
      first_transition W Prod.fst (fun i => (i,b)) (fun i => (i,b-1)) (fun _ => rfl) (fun _ => rfl) varies
    refine ⟨(node f g (i,b),false), ?_, rfl⟩
    simp only [corners, Set.mem_ofPred_eq, occupancy, Bool.false_eq_true, if_false, if_true, true_and]
    tauto
theorem corner_projection {P : Region} (reg : IsRegion P) (p : Point) :
    ((∃ u, ¬ (quadrant P p true u ↔ quadrant P p false u)) → ∃ z ∈ corners P, z.1.1 = p.1) ∧
    ((∃ r, ¬ (quadrant P p r true ↔ quadrant P p r false)) → ∃ z ∈ corners P, z.1.2 = p.2) := by
  obtain ⟨f,g,W,⟨a,b⟩,hf,hg,eqP,eqp⟩ := region_grid_point reg p
  rw [← eqP, ← eqp]
  exact mosaic_corner_projection hf hg W a b
end Lax610153Proofs

-- Lax610153Proofs.ComponentReflex
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
variable {P Q : Region} {p x : Point} {r u : Bool}
theorem closed_sector (closed : IsClosed P) (inside : quadrant P p r u) :
    ∃ δ > 0, ∀ a ∈ Set.Icc 0 δ, ∀ b ∈ Set.Icc 0 δ, (offset p.1 a r,offset p.2 b u) ∈ P := by
  obtain ⟨δ,pos,fill⟩ := inside
  let j (z : Point) : Point := (offset p.1 z.1 r,offset p.2 z.2 u)
  have maps : Set.MapsTo j (Set.Ioo 0 δ ×ˢ Set.Ioo 0 δ) P :=
    fun z hz => fill _ hz.1 _ hz.2
  have cont : Continuous j := by
    cases r <;> cases u <;> simp only [j,offset,if_true,if_false,Bool.false_eq_true] <;> fun_prop
  have c := maps.closure cont
  rw [closure_prod_eq,closure_Ioo pos.ne,closed.closure_eq] at c
  exact ⟨δ,pos,fun a ha b hb => c (x := (a,b)) ⟨ha,hb⟩⟩
private theorem offset_window {p a d : ℝ} (ha : a ∈ Set.Ioo (p-d) (p+d)) :
    ∃ r : Bool, ∃ t ∈ Set.Icc 0 d, offset p t r = a := by
  rcases le_total p a with h|h
  · exact ⟨true,a-p,⟨sub_nonneg.mpr h,by linarith [ha.2]⟩,by simp [offset]⟩
  · exact ⟨false,p-a,⟨sub_nonneg.mpr h,by linarith [ha.1]⟩,by simp [offset]⟩
theorem interior_quadrants (closed : IsClosed P) :
    p ∈ interior P ↔ ∀ r u, quadrant P p r u := by
  constructor
  · intro hp r u
    obtain ⟨δ,pos,sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo] at sub
    refine ⟨δ,pos,?_⟩
    intro a ha b hb
    apply sub
    constructor
    · cases r <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [ha.1,ha.2]
    · cases u <;> simp only [offset,if_true,if_false,Bool.false_eq_true,Set.mem_Ioo] <;>
        constructor <;> linarith [hb.1,hb.2]
  intro all
  choose d pos fill using fun r u => closed_sector closed (all r u)
  obtain ⟨i,_,low⟩ := Finset.exists_min_image (Finset.univ : Finset (Bool × Bool))
    (fun i => d i.1 i.2) Finset.univ_nonempty
  apply mem_interior_iff_mem_nhds.mpr
  refine Metric.mem_nhds_iff.mpr ⟨_,pos i.1 i.2,?_⟩
  rw [← ball_prod_same p.1 p.2,Real.ball_eq_Ioo,Real.ball_eq_Ioo]
  rintro ⟨a,b⟩ ⟨ha,hb⟩
  obtain ⟨r,t,ht,rfl⟩ := offset_window ha
  obtain ⟨u,z,hz,rfl⟩ := offset_window hb
  have le : d i.1 i.2 ≤ d r u := low (r,u) (Finset.mem_univ _)
  exact fill r u _ ⟨ht.1,ht.2.trans le⟩ _ ⟨hz.1,hz.2.trans le⟩
end Lax610153Proofs

-- Lax610153Proofs.CellLinked
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
variable {f g : ℤ → ℝ} {P : Region}
theorem proper_square (hf : StrictMono f) (hg : StrictMono g) (p : Site) :
    proper (square f g p) :=
  ⟨hf (lt_add_one _),hg (lt_add_one _)⟩
theorem box_regular {Q : Box ℝ} (h : proper Q) : closure (interior (boxSet Q)) = boxSet Q := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc,closure_prod_eq,
    closure_Ioo h.1.ne,closure_Ioo h.2.ne]
theorem box_open_nonempty {Q : Box ℝ} (h : proper Q) : (interior (boxSet Q)).Nonempty := by
  rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
  exact (Set.nonempty_Ioo.mpr h.1).prod (Set.nonempty_Ioo.mpr h.2)
theorem finite_boxes {α : Type*} (W : Finset α) (R : α → Box ℝ)
    (reg : ∀ i ∈ W, proper (R i)) : IsRegion (⋃ i ∈ W, boxSet (R i)) := by
  let e := (Fintype.equivFin ↥W).symm
  refine ⟨_,fun j => R (e j).val,fun j => reg _ (e j).property,?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion.mpr ⟨e.symm ⟨i,hi⟩,by simpa only [Equiv.apply_symm_apply] using hx⟩
  · intro hx
    obtain ⟨j,hx⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨_,(e j).property,hx⟩
theorem mosaic_region (hf : StrictMono f) (hg : StrictMono g) (W : Finset Site) :
    IsRegion (mosaic f g W) :=
  finite_boxes W (square f g) (fun p _ => proper_square hf hg p)
theorem incident_occupied (hf : StrictMono f) (hg : StrictMono g)
    {W : Finset Site} {p : Site} {x : Point} (hx : x ∈ interior (mosaic f g W))
    (hit : x ∈ boxSet (square f g p)) : p ∈ W := by
  rw [← box_regular (proper_square hf hg p)] at hit
  obtain ⟨y,hy,inCell⟩ := mem_closure_iff.mp hit _ isOpen_interior hx
  obtain ⟨q,hq,inside⟩ := Set.mem_iUnion₂.mp (interior_subset hy)
  exact (square_interior_unique hf hg inCell inside).symm ▸ hq
end Lax610153Proofs

-- Lax610153Proofs.GridFrontier
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open scoped Classical
private theorem axis_cell_index {f : ℤ → ℝ} (hf : StrictMono f) {i j : ℤ} {x : ℝ}
    (inside : x ∈ Set.Ioo (f i) (f (i+1))) (closed : x ∈ Set.Icc (f j) (f (j+1))) : i = j := by
  rcases lt_trichotomy i j with before | same | after
  · exact (not_lt_of_ge ((hf.monotone (show i+1 ≤ j by omega)).trans closed.1) inside.2).elim
  · exact same
  · exact (not_lt_of_ge (closed.2.trans (hf.monotone (show j+1 ≤ i by omega))) inside.1).elim
theorem horizontal_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {x : ℝ} (hx : x ∈ Set.Ioo (f p.1) (f (p.1+1))) :
    ((x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1,p.2-1) ∈ W) ∧
    ((x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W)) := by
  let below : Site := (p.1,p.2-1)
  have higher : g p.2 < g (p.2+1) := hg (by omega)
  have lower : g (p.2-1) < g p.2 := hg (by omega)
  have upBox : (x,g p.2) ∈ boxSet (square f g p) := ⟨⟨hx.1.le,hx.2.le⟩,le_rfl,higher.le⟩
  have downBox : (x,g p.2) ∈ boxSet (square f g below) := by
    refine ⟨⟨hx.1.le,hx.2.le⟩,lower.le,?_⟩
    change g p.2 ≤ g (p.2-1+1)
    rw [sub_add_cancel]
  have mem : (x,g p.2) ∈ mosaic f g W ↔ p ∈ W ∨ below ∈ W := by
    constructor
    · intro hit
      obtain ⟨q,hq,inBox⟩ := Set.mem_iUnion₂.mp hit
      have eqX : p.1 = q.1 := axis_cell_index hf hx inBox.1
      have first : q.2 ≤ p.2 := hg.le_iff_le.mp inBox.2.1
      have last : p.2 ≤ q.2+1 := hg.le_iff_le.mp inBox.2.2
      by_cases same : q.2 = p.2
      · exact Or.inl (Prod.ext eqX.symm same ▸ hq)
      · have eqY : q.2 = p.2-1 := by omega
        have eq : q = below := Prod.ext eqX.symm eqY
        exact Or.inr (eq ▸ hq)
    · rintro (hin | hin)
      · exact Set.mem_iUnion₂.mpr ⟨p,hin,upBox⟩
      · exact Set.mem_iUnion₂.mpr ⟨below,hin,downBox⟩
  have inside : (x,g p.2) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ below ∈ W := by
    constructor
    · intro atPoint
      exact ⟨incident_occupied hf hg atPoint upBox,incident_occupied hf hg atPoint downBox⟩
    · rintro ⟨up,down⟩
      let N := Set.Ioo (f p.1) (f (p.1+1)) ×ˢ Set.Ioo (g (p.2-1)) (g (p.2+1))
      have sub : N ⊆ mosaic f g W := by
        rintro ⟨a,b⟩ ⟨xNear,yNear⟩
        by_cases low : b ≤ g p.2
        · refine Set.mem_iUnion₂.mpr ⟨below,down,⟨xNear.1.le,xNear.2.le⟩,yNear.1.le,?_⟩
          change b ≤ g (p.2-1+1)
          rwa [sub_add_cancel]
        · exact Set.mem_iUnion₂.mpr ⟨p,up,⟨xNear.1.le,xNear.2.le⟩,(le_of_not_ge low),yNear.2.le⟩
      exact (interior_maximal sub (isOpen_Ioo.prod isOpen_Ioo)) ⟨hx,lower,higher⟩
  refine ⟨mem,inside,?_⟩
  change (x,g p.2) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ below ∈ W)
  rw [frontier, (region_isClosed (mosaic_region hf hg W)).closure_eq, Set.mem_sdiff, mem, inside]
  tauto
private def swappedCells (W : Finset Site) : Finset Site := W.image Prod.swap
private theorem swapped_mem (W : Finset Site) (p : Site) : p.swap ∈ swappedCells W ↔ p ∈ W := by
  constructor
  · intro hp
    obtain ⟨q,hq,eq⟩ := Finset.mem_image.mp hp
    have same : q = p := by simpa only [Prod.swap_swap] using congrArg Prod.swap eq
    exact same ▸ hq
  · exact fun hp => Finset.mem_image_of_mem _ hp
private theorem swap_mosaic (f g : ℤ → ℝ) (W : Finset Site) :
    Homeomorph.prodComm ℝ ℝ '' mosaic f g W = mosaic g f (swappedCells W) := by
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hy
    exact Set.mem_iUnion₂.mpr ⟨p.swap,(swapped_mem W p).mpr hp,inCell.2,inCell.1⟩
  · intro hz
    obtain ⟨q,hq,inCell⟩ := Set.mem_iUnion₂.mp hz
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact ⟨z.swap,Set.mem_iUnion₂.mpr ⟨p,hp,inCell.2,inCell.1⟩,rfl⟩
private theorem image_at {e : Point ≃ₜ Point} {P : Region} {x : Point} :
    e x ∈ e '' P ↔ x ∈ P := by
  constructor
  · rintro ⟨y,hy,eq⟩
    exact e.injective eq ▸ hy
  · exact fun hy => ⟨x,hy,rfl⟩
theorem vertical_edge_status {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) {y : ℝ} (hy : y ∈ Set.Ioo (g p.2) (g (p.2+1))) :
    ((f p.1,y) ∈ mosaic f g W ↔ p ∈ W ∨ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ interior (mosaic f g W) ↔ p ∈ W ∧ (p.1-1,p.2) ∈ W) ∧
    ((f p.1,y) ∈ frontier (mosaic f g W) ↔ ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W)) := by
  let e := Homeomorph.prodComm ℝ ℝ
  let z : Point := (f p.1,y)
  have moved : e '' mosaic f g W = mosaic g f (swappedCells W) := swap_mosaic f g W
  have mem : (y,f p.1) ∈ mosaic g f (swappedCells W) ↔ z ∈ mosaic f g W := by
    rw [← moved]
    exact image_at (e := e) (x := z)
  have inside : (y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ z ∈ interior (mosaic f g W) := by
    rw [← moved, ← e.image_interior]
    exact image_at (e := e) (x := z)
  have rim : (y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ z ∈ frontier (mosaic f g W) := by
    rw [← moved, ← e.image_frontier]
    exact image_at (e := e) (x := z)
  have status := horizontal_edge_status hg hf (swappedCells W) p.swap hy
  change ((y,f p.1) ∈ mosaic g f (swappedCells W) ↔ p.swap ∈ swappedCells W ∨
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ interior (mosaic g f (swappedCells W)) ↔ p.swap ∈ swappedCells W ∧
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W) ∧
    ((y,f p.1) ∈ frontier (mosaic g f (swappedCells W)) ↔ ¬ (p.swap ∈ swappedCells W ↔
    ((p.1-1,p.2) : Site).swap ∈ swappedCells W)) at status
  simpa only [mem,inside,rim,swapped_mem,z] using status
theorem horizontal_edge_eq {f g : ℤ → ℝ} (hf : StrictMono f) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) =
      Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f (p.1+1)) ×ˢ Set.uIcc (g p.2) (g p.2) = _
  rw [Set.uIcc_of_le (hf.monotone (by omega)), Set.uIcc_self]
theorem vertical_edge_eq {f g : ℤ → ℝ} (hg : StrictMono g) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) =
      {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
  rw [Set.uIcc_prod_eq]
  change Set.uIcc (f p.1) (f p.1) ×ˢ Set.uIcc (g p.2) (g (p.2+1)) = _
  rw [Set.uIcc_of_le (hg.monotone (by omega)), Set.uIcc_self]
theorem horizontal_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (east p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1,p.2-1) ∈ W) := by
  rw [horizontal_edge_eq hf]
  have length : f p.1 < f (p.1+1) := hf (by omega)
  constructor
  · intro sub
    obtain ⟨x,lo,hi⟩ := exists_between length
    exact (horizontal_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨⟨lo.le,hi.le⟩,rfl⟩)
  · intro mixed
    have closedEdge : closure (Set.Ioo (f p.1) (f (p.1+1)) ×ˢ {g p.2}) =
        Set.Icc (f p.1) (f (p.1+1)) ×ˢ {g p.2} := by
      rw [closure_prod_eq, closure_Ioo length.ne, isClosed_singleton.closure_eq]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hy
    exact (horizontal_edge_status hf hg W p hx).2.2.mpr mixed
theorem vertical_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    Set.uIcc (node f g p) (node f g (north p)) ⊆ frontier (mosaic f g W) ↔
      ¬ (p ∈ W ↔ (p.1-1,p.2) ∈ W) := by
  rw [vertical_edge_eq hg]
  have length : g p.2 < g (p.2+1) := hg (by omega)
  constructor
  · intro sub
    obtain ⟨y,lo,hi⟩ := exists_between length
    exact (vertical_edge_status hf hg W p ⟨lo,hi⟩).2.2.mp (sub ⟨rfl,lo.le,hi.le⟩)
  · intro mixed
    have closedEdge : closure ({f p.1} ×ˢ Set.Ioo (g p.2) (g (p.2+1))) =
        {f p.1} ×ˢ Set.Icc (g p.2) (g (p.2+1)) := by
      rw [closure_prod_eq, isClosed_singleton.closure_eq, closure_Ioo length.ne]
    rw [← closedEdge]
    apply closure_minimal _ isClosed_frontier
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact (vertical_edge_status hf hg W p hy).2.2.mpr mixed
theorem grid_vertex_interior {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (p : Site) :
    node f g p ∈ interior (mosaic f g W) ↔ ∀ r u, incident p r u ∈ W :=
  (interior_quadrants (region_isClosed (mosaic_region hf hg W))).trans
    (forall_congr' fun r => forall_congr' fun u => cell_quadrant hf hg W p r u)
end Lax610153Proofs

-- Lax610153Proofs.SplitNetwork
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid Lax610153.Spines
open Lax610153.IndexTree Lax610153.GridIndex Lax610153.GridNetwork
open scoped Classical
theorem edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    {A : Finset Site} {x y : Site} (e : edge A x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g A) := by
  rcases e with ⟨eastward,rfl⟩ | ⟨westward,rfl⟩ | ⟨northward,rfl⟩ | ⟨southward,rfl⟩
  · exact (horizontal_frontier hf hg A x).mpr eastward
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg A y).mpr westward
  · exact (vertical_frontier hf hg A x).mpr northward
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg A y).mpr southward
end Lax610153Proofs

-- Lax610153Proofs.MarkEdge
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking
open Lax610153.CellGrid Lax610153.GridIndex Lax610153.Guides
theorem grid_edge_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (e : edge W x y) :
    Set.uIcc (node f g x) (node f g y) ⊆ frontier (mosaic f g W) := by
  rcases e with ⟨eh,rfl⟩ | ⟨eh,rfl⟩ | ⟨ev,rfl⟩ | ⟨ev,rfl⟩
  · exact (horizontal_frontier hf hg W _).mpr eh
  · rw [Set.uIcc_comm]
    exact (horizontal_frontier hf hg W _).mpr eh
  · exact (vertical_frontier hf hg W _).mpr ev
  · rw [Set.uIcc_comm]
    exact (vertical_frontier hf hg W _).mpr ev
private theorem horizontal_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (east x)) \ {node f g x,node f g (east x)})
    (hit : p ∈ frontier (mosaic f g W)) : hor W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [horizontal_edge_eq hf] at on
  obtain ⟨bounds,level⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : f x.1 < u := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext eq.symm rfl))))
  have upper : u < f (x.1+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext eq rfl)))))
  exact (horizontal_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit
private theorem vertical_open_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) {p : Point}
    (relative : p ∈ Set.uIcc (node f g x) (node f g (north x)) \ {node f g x,node f g (north x)})
    (hit : p ∈ frontier (mosaic f g W)) : ver W x := by
  obtain ⟨u,v⟩ := p
  obtain ⟨on,ends⟩ := relative
  rw [vertical_edge_eq hg] at on
  obtain ⟨level,bounds⟩ := on
  obtain rfl := Set.mem_singleton_iff.mp level
  have lower : g x.2 < v := lt_of_le_of_ne bounds.1 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inl (Prod.ext rfl eq.symm))))
  have upper : v < g (x.2+1) := lt_of_le_of_ne bounds.2 (fun eq =>
    ends (Set.mem_insert_iff.mpr (Or.inr (Set.mem_singleton_iff.mpr (Prod.ext rfl eq)))))
  exact (vertical_edge_status hf hg W x ⟨lower,upper⟩).2.2.mp hit
theorem open_frontier_edge {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {p : Point}
    (on : p ∈ Set.uIcc (node f g x) (node f g y) \ {node f g x,node f g y})
    (hit : p ∈ frontier (mosaic f g W)) : edge W x y := by
  have opposite : p ∈ Set.uIcc (node f g y) (node f g x) \ {node f g y,node f g x} := by
    rwa [Set.uIcc_comm,Set.pair_comm]
  rcases adj with eastward | northward | westward | southward
  · subst y
    exact Or.inl ⟨horizontal_open_frontier hf hg W x on hit,rfl⟩
  · subst y
    exact Or.inr (Or.inr (Or.inl ⟨vertical_open_frontier hf hg W x on hit,rfl⟩))
  · subst x
    exact Or.inr (Or.inl ⟨horizontal_open_frontier hf hg W y opposite hit,rfl⟩)
  · subst x
    exact Or.inr (Or.inr (Or.inr ⟨vertical_open_frontier hf hg W y opposite hit,rfl⟩))
private theorem occupied_incident {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) (hit : node f g x ∈ mosaic f g W) :
    ∃ r u : Bool, incident x r u ∈ W := by
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have xl : p.1 ≤ x.1 := hf.le_iff_le.mp inCell.1.1
  have xr : x.1 ≤ p.1+1 := hf.le_iff_le.mp inCell.1.2
  have yl : p.2 ≤ x.2 := hg.le_iff_le.mp inCell.2.1
  have yr : x.2 ≤ p.2+1 := hg.le_iff_le.mp inCell.2.2
  have xs : p.1 = x.1 ∨ p.1 = x.1-1 := by omega
  have ys : p.2 = x.2 ∨ p.2 = x.2-1 := by omega
  rcases xs with sx | sx <;> rcases ys with sy | sy
  · exact ⟨true,true,(Prod.ext sx sy : p = incident x true true) ▸ hp⟩
  · exact ⟨true,false,(Prod.ext sx sy : p = incident x true false) ▸ hp⟩
  · exact ⟨false,true,(Prod.ext sx sy : p = incident x false true) ▸ hp⟩
  · exact ⟨false,false,(Prod.ext sx sy : p = incident x false false) ▸ hp⟩
theorem node_on_frontier {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) (x : Site) :
    node f g x ∈ frontier (mosaic f g W) ↔ ∃ y, edge W x y := by
  constructor
  · intro rim
    have closed := region_isClosed (mosaic_region hf hg W)
    have hit : node f g x ∈ mosaic f g W := closed.closure_eq ▸ rim.1
    obtain ⟨r,u,occ⟩ := occupied_incident hf hg W x hit
    by_contra noEdge
    have eastAgree : (incident x true true ∈ W ↔ incident x true false ∈ W) := by
      by_contra gap
      exact noEdge ⟨east x,Or.inl ⟨by simpa [hor,incident] using gap,rfl⟩⟩
    have northAgree : (incident x true true ∈ W ↔ incident x false true ∈ W) := by
      by_contra gap
      exact noEdge ⟨north x,Or.inr (Or.inr (Or.inl ⟨by simpa [ver,incident] using gap,rfl⟩))⟩
    have done : east (incident x false true) = x := by
      simp [east,incident]
    have westAgree : (incident x false true ∈ W ↔ incident x false false ∈ W) := by
      by_contra gap
      exact noEdge ⟨incident x false true,Or.inr (Or.inl ⟨by simpa [hor,incident] using gap,done.symm⟩)⟩
    have all : ∀ a b, incident x a b ∈ W ↔ incident x true true ∈ W := by
      intro a b
      cases a <;> cases b
      · exact westAgree.symm.trans northAgree.symm
      · exact northAgree.symm
      · exact eastAgree.symm
      · exact Iff.rfl
    have tt := (all r u).mp occ
    exact rim.2 ((grid_vertex_interior hf hg W x).mpr (fun a b => (all a b).mpr tt))
  · rintro ⟨y,e⟩
    exact (grid_edge_frontier hf hg W e) Set.left_mem_uIcc
end Lax610153Proofs

-- Lax610153Proofs.BoundaryNet
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.BoundaryTime Lax610153.PlaneNet
open scoped Classical
private theorem boundary_from_link {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) {x y : Site} (adj : neighbor x y) {z : Point}
    (on : z ∈ Set.uIcc (node f g x) (node f g y))
    (rim : z ∈ frontier (mosaic f g W)) : z ∈ lines f g (edge W) := by
  have byNode (p : Site) (hp : node f g p ∈ frontier (mosaic f g W)) :
      node f g p ∈ lines f g (edge W) := by
    obtain ⟨q,e⟩ := (node_on_frontier hf hg W p).mp hp
    exact ⟨p,q,e,Set.left_mem_uIcc⟩
  by_cases endpoint : z ∈ ({node f g x,node f g y} : Set Point)
  · rcases Set.mem_insert_iff.mp endpoint with eq | eq
    · subst z
      exact byNode x rim
    · obtain rfl := Set.mem_singleton_iff.mp eq
      exact byNode y rim
  exact ⟨x,y,open_frontier_edge hf hg W adj ⟨on,endpoint⟩ rim,on⟩
theorem boundary_lines {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (W : Finset Site) : lines f g (edge W) = frontier (mosaic f g W) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨p,q,e,hz⟩
    exact edge_frontier hf hg e hz
  intro z rim
  have closed := region_isClosed (mosaic_region hf hg W)
  have hit : z ∈ mosaic f g W := closed.closure_eq ▸ rim.1
  obtain ⟨p,hp,inCell⟩ := Set.mem_iUnion₂.mp hit
  have sub : boxSet (square f g p) ⊆ mosaic f g W :=
    fun _ h => Set.mem_iUnion₂.mpr ⟨p,hp,h⟩
  have cellRim : z ∈ frontier (boxSet (square f g p)) :=
    ⟨subset_closure inCell,fun inside => rim.2 (interior_mono sub inside)⟩
  have hx : f p.1 ≤ f (p.1+1) := hf.monotone (by omega)
  have hy : g p.2 ≤ g (p.2+1) := hg.monotone (by omega)
  change z ∈ frontier (Set.Icc (f p.1) (f (p.1+1)) ×ˢ Set.Icc (g p.2) (g (p.2+1))) at cellRim
  rw [frontier_prod_eq,isClosed_Icc.closure_eq,isClosed_Icc.closure_eq,
    frontier_Icc hx,frontier_Icc hy] at cellRim
  rcases cellRim with ⟨zx,zy⟩ | ⟨zx,zy⟩
  · rcases Set.mem_insert_iff.mp zy with lower | upper
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor p (east p)) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,Set.mem_singleton_iff.mpr lower⟩
    · apply boundary_from_link hf hg W (Or.inl rfl : neighbor (north p) (east (north p))) _ rim
      rw [horizontal_edge_eq hf]
      exact ⟨zx,upper⟩
  · rcases Set.mem_insert_iff.mp zx with lower | upper
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor p (north p)) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨Set.mem_singleton_iff.mpr lower,zy⟩
    · apply boundary_from_link hf hg W (Or.inr (Or.inl rfl) : neighbor (east p) (north (east p))) _ rim
      rw [vertical_edge_eq hg]
      exact ⟨upper,zy⟩
private def nextTime (U : ℝ → Prop) (a b : ℝ) :=
  (a < b ∧ ∀ v, U v → ¬ (a < v ∧ v < b)) ∨
    (b < a ∧ ∀ v, U v → ¬ (v < b ∨ a < v))
end Lax610153Proofs

-- Lax610153Proofs.CoarseGrid
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridIndex Lax610153.GridDescriptions Lax610153.PlaneNet
open scoped Classical
private theorem frontier_axes {P : Region} {n : ℕ} (reg : IsRegion P)
    (corn : ∀ z ∈ corners P, ∃ p : Site, node (coord n) (coord n) p = z.1) :
    ∀ z ∈ frontier P, (∃ i : ℤ, z.1 = coord n i) ∨ (∃ j : ℤ, z.2 = coord n j) := by
  obtain ⟨f,g,W,hf,hg,rfl⟩ := region_grid reg
  have horizontal (p : Site) (he : hor W p) :
      ∀ z ∈ Set.uIcc (node f g p) (node f g (east p)), ∃ j : ℤ, z.2 = coord n j := by
    have diff : ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) true false) := by
      rw [cell_quadrant hf hg,cell_quadrant hf hg]
      exact he
    obtain ⟨corner,atCorner,same⟩ := (corner_projection reg (node f g p)).2 ⟨true,diff⟩
    obtain ⟨q,eq⟩ := corn corner atCorner
    intro z on
    rw [horizontal_edge_eq hf] at on
    exact ⟨q.2,(Set.mem_singleton_iff.mp on.2).trans
      (same.symm.trans (congrArg Prod.snd eq).symm)⟩
  have vertical (p : Site) (he : ver W p) :
      ∀ z ∈ Set.uIcc (node f g p) (node f g (north p)), ∃ i : ℤ, z.1 = coord n i := by
    have diff : ¬ (quadrant (mosaic f g W) (node f g p) true true ↔
        quadrant (mosaic f g W) (node f g p) false true) := by
      rw [cell_quadrant hf hg,cell_quadrant hf hg]
      exact he
    obtain ⟨corner,atCorner,same⟩ := (corner_projection reg (node f g p)).1 ⟨true,diff⟩
    obtain ⟨q,eq⟩ := corn corner atCorner
    intro z on
    rw [vertical_edge_eq hg] at on
    exact ⟨q.1,(Set.mem_singleton_iff.mp on.1).trans
      (same.symm.trans (congrArg Prod.fst eq).symm)⟩
  intro z hz
  rw [← boundary_lines hf hg W] at hz
  obtain ⟨p,q,e,on⟩ := hz
  rcases e with ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩ | ⟨h,rfl⟩
  · exact Or.inr (horizontal p h z on)
  · exact Or.inr (horizontal q h z (by rwa [Set.uIcc_comm]))
  · exact Or.inl (vertical p h z on)
  · exact Or.inl (vertical q h z (by rwa [Set.uIcc_comm]))
private theorem no_grid_coordinate {n : ℕ} {i j : ℤ} {x : ℝ}
    (hx : x ∈ Set.Ioo (coord n i) (coord n (i+1))) : x ≠ coord n j := by
  rintro rfl
  have lo := (coord_mono n).lt_iff_lt.mp hx.1
  have hi := (coord_mono n).lt_iff_lt.mp hx.2
  omega
theorem coarse_grid {P : Region} {n : ℕ} (reg : IsRegion P) (inF : P ⊆ frame n)
    (corn : ∀ z ∈ corners P, ∃ p : Site, node (coord n) (coord n) p = z.1) :
    ∃ U ⊆ cells n, mosaic (coord n) (coord n) U = P := by
  let cell (p : Site) := boxSet (square (coord n) (coord n) p)
  let U := (cells n).filter fun p => cell p ⊆ P
  have closed := region_isClosed reg
  have cellRegular (p : Site) : closure (interior (cell p)) = cell p :=
    box_regular (proper_square (coord_mono n) (coord_mono n) p)
  have full (p : Site) (hit : (interior (cell p) ∩ P).Nonempty) : cell p ⊆ P := by
    have absent {z : Point} (hz : z ∈ interior (cell p)) : z ∉ frontier P := by
      intro hr
      have inner : z.1 ∈ Set.Ioo (coord n p.1) (coord n (p.1+1)) ∧
          z.2 ∈ Set.Ioo (coord n p.2) (coord n (p.2+1)) := by
        simpa only [cell,boxSet,interior_prod_eq,interior_Icc,Set.mem_prod,square] using hz
      rcases frontier_axes reg corn z hr with ⟨i,eq⟩ | ⟨j,eq⟩
      · exact no_grid_coordinate inner.1 eq
      · exact no_grid_coordinate inner.2 eq
    have cover : interior (cell p) ⊆ interior P ∪ Pᶜ := by
      intro z hz
      by_cases inP : z ∈ P
      · exact Or.inl (by
          by_contra out
          exact absent hz ⟨subset_closure inP,out⟩)
      · exact Or.inr inP
    have sep : Disjoint (interior P) Pᶜ :=
      Set.disjoint_left.mpr fun _ h no => no (interior_subset h)
    have conn : IsPreconnected (interior (cell p)) := by
      change IsPreconnected (interior (boxSet (square (coord n) (coord n) p)))
      rw [boxSet,interior_prod_eq,interior_Icc,interior_Icc]
      exact isPreconnected_Ioo.prod isPreconnected_Ioo
    rcases IsPreconnected.subset_or_subset isOpen_interior closed.isOpen_compl sep cover conn
      with within | away
    · rw [← cellRegular p]
      exact closure_minimal (within.trans interior_subset) closed
    · obtain ⟨z,hz,hP⟩ := hit
      exact (away hz hP).elim
  refine ⟨U,Finset.filter_subset _ _,Set.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨p,hp,atCell⟩ := Set.mem_iUnion₂.mp hz
    exact (Finset.mem_filter.mp hp).2 atCell
  · have near : interior P ⊆ mosaic (coord n) (coord n) U := by
      intro z hz
      have atFrame := inF (interior_subset hz)
      rw [← frame_cells n] at atFrame
      obtain ⟨p,hp,atCell⟩ := Set.mem_iUnion₂.mp atFrame
      have zCl : z ∈ closure (interior (cell p)) := (cellRegular p).symm ▸ atCell
      obtain ⟨w,within,pCell⟩ := mem_closure_iff.mp zCl _ isOpen_interior hz
      have inU : p ∈ U := Finset.mem_filter.mpr ⟨hp,full p ⟨w,pCell,interior_subset within⟩⟩
      exact Set.mem_iUnion₂.mpr ⟨p,inU,atCell⟩
    calc
      P = closure (interior P) := (region_closure_interior reg).symm
      _ ⊆ mosaic (coord n) (coord n) U :=
        closure_minimal near (region_isClosed (mosaic_region (coord_mono n) (coord_mono n) U))
end Lax610153Proofs

-- Lax610153Proofs.Frame
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
theorem ranked_frame {n : ℕ} (a : Bool) (R : Fin n → Box ℚ) :
    IsFrame (rankBox a R) (frame n) := by
  have pos : (-1 : ℝ) < 2 * n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  constructor
  · exact ⟨⟨⟨-1, 2 * n⟩, ⟨-1, 2 * n⟩⟩, ⟨pos, pos⟩, rfl⟩
  intro i
  have bound (p : Fin n → AxisInterval ℚ) :
      ((rankAxis a p i).hi : ℝ) < 2 * n := by
    have e : (rankAxis a p i).hi < 2 * n := endpoint_bound a p (i, true)
    exact_mod_cast e
  have lower (x : ℕ) : (-1 : ℝ) < x := by linarith [Nat.cast_nonneg (α := ℝ) x]
  rw [frame, interior_prod_eq, interior_Icc]
  intro p hp
  exact ⟨⟨lt_of_lt_of_le (lower _) hp.1.1, lt_of_le_of_lt hp.1.2 (bound fun j => (R j).x)⟩,
         ⟨lt_of_lt_of_le (lower _) hp.2.1, lt_of_le_of_lt hp.2.2 (bound fun j => (R j).y)⟩⟩
end Lax610153Proofs

-- Lax610153Proofs.Contact
namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.Definitions
private theorem disjoint_Icc_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    Disjoint (Set.Icc a₁ a₂) (Set.Icc b₁ b₂) ↔ a₂ < b₁ ∨ b₂ < a₁ := by
  simp only [Set.disjoint_iff_inter_eq_empty, Set.Icc_inter_Icc, Set.Icc_eq_empty_iff,
    not_le, inf_lt_iff, lt_sup_iff, not_lt_of_ge ha, not_lt_of_ge hb, false_or, or_false]
  exact or_comm
private theorem disjoint_Ioo_iff {a₁ a₂ b₁ b₂ : ℝ} (ha : a₁ < a₂) (hb : b₁ < b₂) :
    Disjoint (Set.Ioo a₁ a₂) (Set.Ioo b₁ b₂) ↔ a₂ ≤ b₁ ∨ b₂ ≤ a₁ := by
  simp only [Set.Ioo_disjoint_Ioo, min_le_iff, le_max_iff,
    not_le_of_gt ha, not_le_of_gt hb, false_or, or_false]
  exact or_comm
theorem occupied_disjoint_iff_of_valid (a : Bool) (A B : Box ℚ)
    (ha : validBox a A) (hb : validBox a B) :
    Disjoint (occupied a A) (occupied a B) ↔ separatedBy (separates a) A B := by
  cases a with
  | false =>
    have hax : (A.x.lo : ℝ) ≤ A.x.hi := Rat.cast_le.mpr ha.1
    have hay : (A.y.lo : ℝ) ≤ A.y.hi := Rat.cast_le.mpr ha.2
    have hbx : (B.x.lo : ℝ) ≤ B.x.hi := Rat.cast_le.mpr hb.1
    have hby : (B.y.lo : ℝ) ≤ B.y.hi := Rat.cast_le.mpr hb.2
    simp only [occupied, separatedBy, separates, Bool.false_eq_true, if_false,
      Set.disjoint_prod, disjoint_Icc_iff hax hbx, disjoint_Icc_iff hay hby,
      Rat.cast_lt, or_assoc]
  | true =>
    have hax : (A.x.lo : ℝ) < A.x.hi := Rat.cast_lt.mpr ha.1
    have hay : (A.y.lo : ℝ) < A.y.hi := Rat.cast_lt.mpr ha.2
    have hbx : (B.x.lo : ℝ) < B.x.hi := Rat.cast_lt.mpr hb.1
    have hby : (B.y.lo : ℝ) < B.y.hi := Rat.cast_lt.mpr hb.2
    simp only [occupied, separatedBy, separates, if_true,
      Set.disjoint_prod, disjoint_Ioo_iff hax hbx, disjoint_Ioo_iff hay hby,
      Rat.cast_le, or_assoc]
theorem validBox_of_proper {α : Type} [LinearOrder α] (a : Bool) {B : Box α}
    (h : proper B) : validBox a B := by
  cases a
  · exact ⟨h.1.le, h.2.le⟩
  · exact h
theorem occupied_disjoint_iff (a : Bool) (A B : Box ℚ) (ha : proper A) (hb : proper B) :
    Disjoint (occupied a A) (occupied a B) ↔ separatedBy (separates a) A B :=
  occupied_disjoint_iff_of_valid a A B (validBox_of_proper a ha) (validBox_of_proper a hb)
theorem closed_disjoint_iff (A B : Box ℕ) (ha : proper A) (hb : proper B) :
    Disjoint (closed A) (closed B) ↔ separatedBy (· < ·) A B := by
  have hax : (A.x.lo : ℝ) ≤ A.x.hi := Nat.cast_le.mpr ha.1.le
  have hay : (A.y.lo : ℝ) ≤ A.y.hi := Nat.cast_le.mpr ha.2.le
  have hbx : (B.x.lo : ℝ) ≤ B.x.hi := Nat.cast_le.mpr hb.1.le
  have hby : (B.y.lo : ℝ) ≤ B.y.hi := Nat.cast_le.mpr hb.2.le
  simp only [closed, separatedBy, Set.disjoint_prod, disjoint_Icc_iff hax hbx,
    disjoint_Icc_iff hay hby, Nat.cast_lt, or_assoc]
theorem rank_proper {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, proper (R i)) (i : Fin n) : proper (rankBox a R i) :=
  ⟨rankAxis_positive a (fun j => (R j).x) i (hR i).1,
   rankAxis_positive a (fun j => (R j).y) i (hR i).2⟩
theorem rankAxis_positive_closed {n : ℕ} (p : Fin n → AxisInterval ℚ)
    (i : Fin n) (h : (p i).lo ≤ (p i).hi) :
    (rankAxis false p i).lo < (rankAxis false p i).hi := by
  rcases lt_or_eq_of_le h with lt | eq
  · exact rankAxis_positive false p i lt
  have hs : startKey false (p i).lo i.val ∈ axisKeys false p :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  apply rank_lt_of_lt hs
  simp [startKey, endKey, eq, Prod.Lex.toLex_lt_toLex]
theorem rank_proper_of_valid {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, validBox a (R i)) (i : Fin n) : proper (rankBox a R i) := by
  cases a
  · exact ⟨rankAxis_positive_closed (fun j => (R j).x) i (hR i).1,
      rankAxis_positive_closed (fun j => (R j).y) i (hR i).2⟩
  · exact rank_proper true R hR i
theorem independent_iff_of_valid {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, validBox a (R i)) (S : Family n) :
    Independent a R S ↔ (graph (rankBox a R)).IsIndepSet S := by
  constructor
  · intro h i hi j hj ne adj
    exact adj.2 ((rankBox_separated_iff a R i j).mpr
      ((occupied_disjoint_iff_of_valid a _ _ (hR i) (hR j)).mp (h hi hj ne)))
  · intro h i hi j hj ne
    apply (occupied_disjoint_iff_of_valid a _ _ (hR i) (hR j)).mpr
    apply (rankBox_separated_iff a R i j).mp
    by_contra hsep
    exact h hi hj ne ⟨ne, hsep⟩
theorem independent_iff {n : ℕ} (a : Bool) (R : Fin n → Box ℚ)
    (hR : ∀ i, proper (R i)) (S : Family n) :
    Independent a R S ↔ (graph (rankBox a R)).IsIndepSet S :=
  independent_iff_of_valid a R (fun i => validBox_of_proper a (hR i)) S
end Lax610153Proofs

-- Lax610153Proofs.Comparison
namespace Lax610153Proofs
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.Regions
open Lax610153.Dissection Lax610153.DynamicProgram Lax263307.WeightedIndependentSet
variable {n : ℕ} (B : Fin n → Box ℕ) (W : ℕ) (F : Region)
  (D : Descriptions n) (w : Fin n → ℚ)
theorem mem_inside {P : Region} {i : Fin n} :
    i ∈ inside B P ↔ closed (B i) ⊆ interior P := by
  classical
  simp [inside]
theorem inside_mono {P Q : Region} (h : Q ⊆ P) : inside B Q ⊆ inside B P := by
  intro i hi
  exact (mem_inside B).mpr (((mem_inside B).mp hi).trans (interior_mono h))
theorem inside_frame (h : IsFrame B F) : inside B F = univ :=
  eq_univ_of_forall (fun i => (mem_inside B).mpr (h.2 i))
theorem finite_descriptions : ∃ D : Descriptions n, Enumerates B W F D := by
  classical
  let possible (p : Family n × ℕ) := p.1 ≠ ∅ ∧ ∃ P : Region,
    IsRegion P ∧ P ⊆ F ∧ sides P = p.2 ∧ inside B P = p.1
  refine ⟨(((univ : Family n).powerset ×ˢ range (W+1)).filter possible), ?_⟩
  intro X j
  simp [possible, and_left_comm]
theorem inside_compatible (hb : ∀ i, proper (B i)) {P Q : Region}
    (h : Disjoint (interior P) (interior Q)) :
    Compatible (graph B) (inside B P) (inside B Q) := by
  have sep (i) (hi : i ∈ inside B P) (j) (hj : j ∈ inside B Q) :=
    (closed_disjoint_iff _ _ (hb i) (hb j)).mp
      (h.mono ((mem_inside B).mp hi) ((mem_inside B).mp hj))
  constructor
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have no := sep i hi i hj
    rcases no with hx | hx | hy | hy
    · exact lt_asymm hx (hb i).1
    · exact lt_asymm hx (hb i).1
    · exact lt_asymm hy (hb i).2
    · exact lt_asymm hy (hb i).2
  · exact fun i hi j hj adj => adj.2 (sep i hi j hj)
theorem node_bounds {P : Region} {S : Family n} (t : Isolates B W P S) :
    IsRegion P ∧ sides P ≤ W := by
  cases t with
  | leaf _ _ disk budget _ _ => exact ⟨disk.1, budget⟩
  | split _ _ _ disk _ _ _ _ budget _ => exact ⟨disk.1, (Nat.le_add_right _ _).trans budget⟩
theorem compare_step (hb : ∀ i, proper (B i)) (hw : ∀ i, 0 ≤ w i)
    (enum : Enumerates B W F D) {P : Region} (hp : P ⊆ F)
    (A : Finset Region) (T : Region → Family n)
    (sub : ∀ Q ∈ A, Q ⊆ P) (apart : (A : Set Region).PairwiseDisjoint interior)
    (budget : sides P + (∑ Q ∈ A, sides Q) ≤ W)
    (next : ∀ Q ∈ A, Isolates B W Q (T Q))
    (ih : ∀ Q ∈ A, T Q ⊆ inside B Q ∧
      weight w (T Q) ≤ weight w (solve D W (graph B) w (inside B Q))) :
    A.biUnion T ⊆ inside B P ∧
    weight w (A.biUnion T) ≤ weight w (solve D W (graph B) w (inside B P)) := by
  classical
  refine ⟨biUnion_subset.mpr (fun Q hq => (ih Q hq).1.trans (inside_mono B (sub Q hq))), ?_⟩
  let live := A.filter (fun Q => inside B Q ≠ ∅)
  let C := live.image (inside B)
  have old : live ⊆ A := filter_subset _ _
  have nz {Q} (hq : Q ∈ live) : inside B Q ≠ ∅ := (mem_filter.mp hq).2
  have comp : (A : Set Region).Pairwise (fun Q R => Compatible (graph B) (inside B Q) (inside B R)) :=
    fun _ hq _ hr ne => inside_compatible B hb (apart hq hr ne)
  have inj : Set.InjOn (inside B) live := by
    intro Q hq R hr eq
    by_contra ne
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.mpr (nz hq)
    exact Finset.disjoint_left.mp (comp (old hq) (old hr) ne).1 hi (eq ▸ hi)
  have descr (Q) (hq : Q ∈ live) : (inside B Q, sides Q) ∈ D := by
    have h := node_bounds B W (next Q (old hq))
    exact (enum _ _).mpr ⟨nz hq, h.2, Q, h.1, (sub Q (old hq)).trans hp, rfl, rfl⟩
  have statesC : C ⊆ states D := by
    intro Y hy
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    exact (mem_states D).mpr ⟨⟨_, descr Q hq⟩, nz hq⟩
  have subC : ∀ Y ∈ C, Y ⊆ inside B P := by
    intro Y hy
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    exact inside_mono B (sub Q (old hq))
  have pairC : (C : Set (Family n)).Pairwise (Compatible (graph B)) := by
    intro Y hy Z hz ne
    obtain ⟨Q, hq, rfl⟩ := mem_image.mp hy
    obtain ⟨R, hr, rfl⟩ := mem_image.mp hz
    exact comp (old hq) (old hr) (ne_of_apply_ne _ ne)
  have costC : (∑ Y ∈ C, cost D Y) ≤ W := by
    rw [show C = live.image (inside B) from rfl, sum_image inj]
    calc
      _ ≤ ∑ Q ∈ live, sides Q := sum_le_sum (fun Q hq => (cost_minimum D (descr Q hq)).2)
      _ ≤ ∑ Q ∈ A, sides Q := sum_le_sum_of_subset old
      _ ≤ W := (Nat.le_add_left _ _).trans budget
  have disjointT : (A : Set Region).PairwiseDisjoint T :=
    fun _ hq _ hr ne => (comp hq hr ne).1.mono (ih _ hq).1 (ih _ hr).1
  have pay : weight w (A.biUnion T) = ∑ Q ∈ live, weight w (T Q) := by
    unfold weight
    rw [sum_biUnion disjointT]
    symm
    apply sum_subset old
    intro Q hq hd
    have e : inside B Q = ∅ := by
      by_contra ne
      exact hd (mem_filter.mpr ⟨hq, ne⟩)
    have t : T Q = ∅ := subset_empty.mp (e ▸ (ih Q hq).1)
    rw [t, sum_empty]
  apply le_trans _ (compare_children D W (graph B) w hw statesC subC pairC costC)
  rw [pay, show C = live.image (inside B) from rfl, sum_image inj]
  exact sum_le_sum fun Q hq => (ih Q (old hq)).2
theorem compare_dissection (hb : ∀ i, proper (B i)) (hw : ∀ i, 0 ≤ w i)
    (enum : Enumerates B W F D) {P : Region} {S : Family n}
    (t : Isolates B W P S) : P ⊆ F → S ⊆ inside B P ∧
    weight w S ≤ weight w (solve D W (graph B) w (inside B P)) := by
  induction t with
  | leaf P S _ _ small within =>
    intro _
    refine ⟨within, ?_⟩
    rcases S.eq_empty_or_nonempty with h | ⟨i, hi⟩
    · rw [h, weight, sum_empty]
      exact sum_nonneg fun j _ => hw j
    · have e := eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j hj => Finset.card_le_one_iff.mp small hj hi⟩
      exact e.symm ▸ solve_singleton D W (graph B) w (within hi)
  | split P children T _ _ sub _ apart budget next ih =>
    intro hp
    exact compare_step B W F D w hb hw enum hp children T sub apart budget next
      (fun Q hq => ih Q hq ((sub Q hq).trans hp))
end Lax610153Proofs

-- Lax610153Proofs.SnapRegion
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridDescriptions Lax610153.Dissection
private theorem fixed_frame {n : ℕ} (g h : ℝ ≃o ℝ)
    (fx : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → g (i:ℝ) = i)
    (fy : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → h (i:ℝ) = i) :
    axisMap g h '' frame n = frame n := by
  have xl := fx (-1) le_rfl (by omega)
  have yl := fy (-1) le_rfl (by omega)
  have xh := fx (2*n) (by omega) le_rfl
  have yh := fy (2*n) (by omega) le_rfl
  norm_num at xl yl xh yh
  simpa [boxSet,frame,xl,yl,xh,yh] using
    axis_box_image g h ⟨⟨-1, 2*n⟩, ⟨-1, 2*n⟩⟩
private theorem fixed_rank {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) (g h : ℝ ≃o ℝ)
    (fx : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → g (i:ℝ) = i)
    (fy : ∀ i : ℤ, -1 ≤ i → i ≤ 2*(n:ℤ) → h (i:ℝ) = i) (i : Fin n) :
    axisMap g h '' closed (rankBox a B i) = closed (rankBox a B i) := by
  let R := rankBox a B i
  have bound {u : ℝ ≃o ℝ} (f : ∀ t : ℤ, -1 ≤ t → t ≤ 2*(n:ℤ) → u (t:ℝ) = t)
      (j : ℕ) (lt : j < 2*n) : u (j:ℝ) = j := by
    simpa using f j (by omega) (by omega)
  have xl := bound fx R.x.lo (endpoint_bound a (fun j => (B j).x) (i,false))
  have xh := bound fx R.x.hi (endpoint_bound a (fun j => (B j).x) (i,true))
  have yl := bound fy R.y.lo (endpoint_bound a (fun j => (B j).y) (i,false))
  have yh := bound fy R.y.hi (endpoint_bound a (fun j => (B j).y) (i,true))
  change axisMap g h '' closed R = closed R
  simpa [boxSet,closed,xl,xh,yl,yh] using
    axis_box_image g h ⟨⟨R.x.lo, R.x.hi⟩, ⟨R.y.lo, R.y.hi⟩⟩
theorem snap_region {n : ℕ} (a : Bool) (B : Fin n → Box ℚ) {P : Region}
    (reg : IsRegion P) (within : P ⊆ frame n) (sz : sides P ≤ n) :
    ∃ U ⊆ cells n, sides (mosaic (coord n) (coord n) U) = sides P ∧
      inside (rankBox a B) (mosaic (coord n) (coord n) U) = inside (rankBox a B) P := by
  let C := (corners_finite reg).toFinset
  have small : C.card ≤ n := by
    rwa [sides,Set.ncard_eq_toFinset_card _ (corners_finite reg)] at sz
  obtain ⟨g,fx,dx⟩ := snap_axis n (C.image (fun z => z.1.1)) (Finset.card_image_le.trans small)
  obtain ⟨h,fy,dy⟩ := snap_axis n (C.image (fun z => z.1.2)) (Finset.card_image_le.trans small)
  have sub : axisMap g h '' P ⊆ frame n :=
    (Set.image_mono (f := axisMap g h) within).trans (fixed_frame g h fx fy).subset
  have corn : ∀ z ∈ corners (axisMap g h '' P),
      ∃ p : Site, node (coord n) (coord n) p = z.1 := by
    rw [axis_corners]
    rintro _ ⟨z,hz,rfl⟩
    have mem : z ∈ C := Set.Finite.mem_toFinset _ |>.mpr hz
    obtain ⟨i,ix⟩ := dx z.1.1 (Finset.mem_image.mpr ⟨z,mem,rfl⟩)
    obtain ⟨j,jy⟩ := dy z.1.2 (Finset.mem_image.mpr ⟨z,mem,rfl⟩)
    exact ⟨(i,j), Prod.ext ix jy⟩
  obtain ⟨U,hu,eq⟩ := coarse_grid ((axis_region_iff g h P).mpr reg) sub corn
  refine ⟨U,hu,?_⟩
  rw [eq,axis_sides]
  refine ⟨rfl,?_⟩
  ext i
  rw [mem_inside,mem_inside,← axis_image_interior,← fixed_rank a B g h fx fy i]
  exact (Set.image_subset_image_iff (axisMap g h).injective).trans
    (by rw [fixed_rank a B g h fx fy])
end Lax610153Proofs

-- Lax610153Proofs.RecoverCells
namespace Lax610153Proofs
open Lax610153 Lax610153.CellGrid Lax610153.GridDescriptions
open Lax610153.PlaneNet
private theorem cell_bounds {n : ℕ} {p : Site} :
    p ∈ cells n ↔ (lower n ≤ p.1 ∧ p.1 ≤ upper n-1) ∧
      (lower n ≤ p.2 ∧ p.2 ≤ upper n-1) := by
  change p ∈ (block (lower n) (upper n-1) ×ˢ block (lower n) (upper n-1)) ↔ _
  simp only [Finset.mem_product, mem_block]
private theorem prefix_nodes {n : ℕ} {p : Site} (hp : p ∈ cells n) :
    (nodes n).filter (fun q => q ≤ p) = block (lower n) p.1 ×ˢ block (lower n) p.2 := by
  have bounds := cell_bounds.mp hp
  ext q
  change q ∈ (block (lower n) (upper n) ×ˢ block (lower n) (upper n)).filter
    (fun q => q ≤ p) ↔ _
  simp only [Finset.mem_filter, Finset.mem_product, mem_block, Prod.le_def]
  omega
private theorem sum_block_sub {a b : ℤ} (ab : a ≤ b) (f : ℤ → ℤ) :
    (∑ i ∈ block a b, (f i - f (i-1))) = f b - f (a-1) := by
  unfold block
  rw [Finset.sum_image]
  · let g (j : ℕ) := f (a-1+(j:ℤ))
    have index : a-1+((b+1-a).toNat:ℤ) = b := by omega
    calc
      (∑ j ∈ Finset.range (b+1-a).toNat, (f (a+j) - f (a+j-1))) =
          ∑ j ∈ Finset.range (b+1-a).toNat, (g (j+1) - g j) := by
        apply Finset.sum_congr rfl
        intro j _
        have here : a-1+((j+1:ℕ):ℤ) = a+j := by omega
        have before : a-1+(j:ℤ) = a+j-1 := by omega
        simp only [g, here, before]
      _ = g (b+1-a).toNat - g 0 := Finset.sum_range_sub _ _
      _ = f b - f (a-1) := by simp only [g, index, Nat.cast_zero, add_zero]
  · intro i _ j _ eq
    change a+(i:ℤ) = a+(j:ℤ) at eq
    omega
private theorem prefix_changes {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n)
    {p : Site} (hp : p ∈ cells n) :
    (∑ q ∈ block (lower n) p.1 ×ˢ block (lower n) p.2, GridDescriptions.change U q) =
      bit U p := by
  let f (i j : ℤ) := bit U (i,j)
  let g (i j : ℤ) := f i j - f (i-1) j
  have zeroX (j : ℤ) : f (lower n-1) j = 0 := by
    apply if_neg
    intro hit
    have bound := (cell_bounds.mp (sub hit)).1.1
    omega
  have zeroY (i : ℤ) : f i (lower n-1) = 0 := by
    apply if_neg
    intro hit
    have bound := (cell_bounds.mp (sub hit)).2.1
    omega
  have h := cell_bounds.mp hp
  have inner (i : ℤ) :
      (∑ j ∈ block (lower n) p.2, GridDescriptions.change U (i,j)) =
        f i p.2 - f (i-1) p.2 := by
    change (∑ j ∈ block (lower n) p.2, (g i j - g i (j-1))) = _
    rw [sum_block_sub h.2.1]
    simp [g, zeroY]
  rw [Finset.sum_product]
  simp_rw [inner]
  rw [sum_block_sub h.1.1, zeroX, sub_zero]
private theorem encoded_prefix {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n)
    {p : Site} (hp : p ∈ cells n) :
    (∑ e ∈ encode n U, if e.1 ≤ p then e.2 else 0) = bit U p := by
  unfold encode
  rw [Finset.sum_image]
  · rw [Finset.sum_filter]
    calc
      _ = ∑ q ∈ nodes n, if q ≤ p then GridDescriptions.change U q else 0 := by
        apply Finset.sum_congr rfl
        intro q _
        by_cases zero : GridDescriptions.change U q = 0 <;> simp [zero]
      _ = ∑ q ∈ (nodes n).filter (fun q => q ≤ p), GridDescriptions.change U q :=
        (Finset.sum_filter _ _).symm
      _ = bit U p := by rw [prefix_nodes hp, prefix_changes sub hp]
  · intro x _ y _ eq
    exact congrArg Prod.fst eq
theorem decode_encode {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n) :
    decode n (encode n U) = U := by
  ext p
  rw [decode, Finset.mem_filter]
  constructor
  · rintro ⟨hp, sum⟩
    rw [encoded_prefix sub hp] at sum
    by_contra absent
    simp [bit, absent] at sum
  · intro mem
    have hp := sub mem
    exact ⟨hp, by rw [encoded_prefix sub hp]; simp [bit, mem]⟩
end Lax610153Proofs

-- Lax610153Proofs.Halo
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open Lax610153.Dissection Lax610153.GridDescriptions
private theorem halo_axis {a b : ℤ} : block a b = Finset.Ico a (b+1) := by
  ext i
  rw [mem_block, Finset.mem_Ico]
  omega
private theorem halo_axis_point (n : ℕ) {a b : ℕ} (ab : a ≤ b) {i : ℤ}
    (hi : i ∈ block ((a:ℤ)*scale n-1) ((b:ℤ)*scale n)) :
    ∃ x : ℝ, x ∈ Set.Icc (a:ℝ) b ∧ x ∈ Set.Icc (coord n i) (coord n (i+1)) := by
  let A := (a:ℤ)*scale n
  let B := (b:ℤ)*scale n
  have bounds : A - 1 ≤ i ∧ i ≤ B := mem_block.mp hi
  have order : A ≤ B := mul_le_mul_of_nonneg_right (by exact_mod_cast ab) (scale_pos n).le
  let j := max A i
  have inRank : j ∈ Set.Icc A B := ⟨le_max_left _ _, max_le order bounds.2⟩
  have inCell : j ∈ Set.Icc i (i+1) :=
    ⟨le_max_right _ _, max_le (by omega) (by omega)⟩
  have mono := (coord_mono n).monotone
  refine ⟨coord n j, ?_, mono inCell.1, mono inCell.2⟩
  have low := mono inRank.1
  have high := mono inRank.2
  change coord n ((a:ℤ)*scale n) ≤ coord n j at low
  change coord n j ≤ coord n ((b:ℤ)*scale n) at high
  simpa only [Set.mem_Icc, coord_scaled, Int.cast_natCast] using (And.intro low high)
private theorem halo_interior (n : ℕ) (B : Box ℕ) (ok : proper B) :
    closed B ⊆ interior (mosaic (coord n) (coord n) (halo n B)) := by
  let a := (B.x.lo:ℤ)*scale n
  let b := (B.x.hi:ℤ)*scale n
  let c := (B.y.lo:ℤ)*scale n
  let d := (B.y.hi:ℤ)*scale n
  have ab : a < b := mul_lt_mul_of_pos_right (by exact_mod_cast ok.1) (scale_pos n)
  have cd : c < d := mul_lt_mul_of_pos_right (by exact_mod_cast ok.2) (scale_pos n)
  change closed B ⊆ interior (mosaic (coord n) (coord n)
    ((block (a-1) b).product (block (c-1) d)))
  rw [halo_axis, halo_axis, rectangle_mosaic (coord_mono n) (coord_mono n)
    (by omega : a-1 < b+1) (by omega : c-1 < d+1),
    boxSet, interior_prod_eq, interior_Icc, interior_Icc]
  have ha : coord n (a-1) < (B.x.lo:ℝ) := by
    simpa only [a, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : a-1 < a)
  have hb : (B.x.hi:ℝ) < coord n (b+1) := by
    simpa only [b, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : b < b+1)
  have hc : coord n (c-1) < (B.y.lo:ℝ) := by
    simpa only [c, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : c-1 < c)
  have hd : (B.y.hi:ℝ) < coord n (d+1) := by
    simpa only [d, coord_scaled, Int.cast_natCast] using coord_mono n (by omega : d < d+1)
  intro z hz
  exact ⟨⟨ha.trans_le hz.1.1, hz.1.2.trans_lt hb⟩, ⟨hc.trans_le hz.2.1, hz.2.2.trans_lt hd⟩⟩
theorem halo_iff (n : ℕ) (B : Box ℕ) (ok : proper B) (U : Finset Site) :
    halo n B ⊆ U ↔ closed B ⊆ interior (mosaic (coord n) (coord n) U) := by
  constructor
  · intro sub
    apply (halo_interior n B ok).trans (interior_mono ?_)
    intro z hz
    obtain ⟨p, hp, atCell⟩ := Set.mem_iUnion₂.mp hz
    exact Set.mem_iUnion₂.mpr ⟨p, sub hp, atCell⟩
  · intro sub p hp
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hp
    obtain ⟨x, xBox, xCell⟩ := halo_axis_point n ok.1.le hx
    obtain ⟨y, yBox, yCell⟩ := halo_axis_point n ok.2.le hy
    have inRank : (x,y) ∈ closed B := ⟨xBox,yBox⟩
    have inCell : (x,y) ∈ boxSet (square (coord n) (coord n) p) := ⟨xCell,yCell⟩
    exact incident_occupied (coord_mono n) (coord_mono n) (sub inRank) inCell
theorem contained_eq {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i)) (U : Finset Site) :
    contained R U = inside R (mosaic (coord n) (coord n) U) := by
  classical
  ext i
  simp only [contained, inside, Finset.mem_filter, Finset.mem_univ, true_and]
  exact halo_iff n (R i) (ok i) U
end Lax610153Proofs

-- Lax610153Proofs.GridImbalance
namespace Lax610153Proofs
open Lax610153.CellGrid
open scoped BigOperators
def gridVerts (W : Finset Site) : Finset Site :=
  W ∪ W.image east ∪ W.image north ∪ W.image (fun p => east (north p))
def imbalance (W : Finset Site) (p : Site) : ℤ :=
  let a := incident p true true ∈ W
  let b := incident p false true ∈ W
  let c := incident p false false ∈ W
  let d := incident p true false ∈ W
  (if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) -
    2 * ((if a ∧ b then 1 else 0) + (if b ∧ c then 1 else 0) +
      (if c ∧ d then 1 else 0) + (if d ∧ a then 1 else 0)) +
    4 * (if a ∧ b ∧ c ∧ d then 1 else 0)
private def corner (r u : Bool) (q : Site) : Site :=
  (if r then q.1 else q.1 + 1, if u then q.2 else q.2 + 1)
end Lax610153Proofs

-- Lax610153Proofs.CodeCount
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.GridDescriptions
open scoped Classical
private theorem flag_count {n : ℕ} (U : Finset Site) (p : Site) :
    (change U p).natAbs =
      ∑ b : Bool, if (node (coord n) (coord n) p,b) ∈
        corners (mosaic (coord n) (coord n) U) then (1 : ℕ) else 0 := by
  have expand : change U p =
      (bit U (incident p true true) - bit U (incident p false true)) -
      (bit U (incident p true false) - bit U (incident p false false)) := rfl
  rw [expand,Fintype.sum_bool]
  by_cases a : incident p true true ∈ U <;>
    by_cases b : incident p false true ∈ U <;>
    by_cases c : incident p false false ∈ U <;>
    by_cases d : incident p true false ∈ U <;>
    norm_num [corners,bit,cell_quadrant (coord_mono n) (coord_mono n),a,b,c,d]
private theorem incident_node {n : ℕ} {p : Site} {r u : Bool}
    (h : incident p r u ∈ cells n) : p ∈ nodes n := by
  have hm := Finset.mem_product.mp h
  obtain ⟨xl,xh⟩ := mem_block.mp hm.1
  obtain ⟨yl,yh⟩ := mem_block.mp hm.2
  refine Finset.mem_product.mpr ⟨mem_block.mpr ⟨?_,?_⟩,mem_block.mpr ⟨?_,?_⟩⟩ <;>
    cases r <;> cases u <;> simp [incident] at xl xh yl yh <;> omega
theorem count_sides {n : ℕ} {U : Finset Site} (sub : U ⊆ cells n) :
    Lax610153.GridDescriptions.count n U = sides (mosaic (coord n) (coord n) U) := by
  let P := mosaic (coord n) (coord n) U
  let toCorner (z : Site × Bool) : Point × Bool := (node (coord n) (coord n) z.1,z.2)
  let D := ((nodes n).product (Finset.univ : Finset Bool)).filter fun z => toCorner z ∈ corners P
  have injective : Function.Injective toCorner := by
    intro x y eq
    change (node (coord n) (coord n) x.1,x.2) = (node (coord n) (coord n) y.1,y.2) at eq
    have eqNode := congrArg Prod.fst eq
    exact Prod.ext (Prod.ext ((coord_mono n).injective (congrArg Prod.fst eqNode))
      ((coord_mono n).injective (congrArg Prod.snd eqNode))) (congrArg (fun z : Point × Bool => z.2) eq)
  have full : corners P = toCorner '' (D : Set (Site × Bool)) := by
    ext z
    constructor
    · intro hz
      obtain ⟨p,eq⟩ := grid_corners (coord_mono n) (coord_mono n) U hz
      have mem : p ∈ nodes n := by
        by_contra out
        have none (r u : Bool) : ¬ quadrant P z.1 r u := by
          rw [← eq,cell_quadrant (coord_mono n) (coord_mono n)]
          exact fun occupied => out (incident_node (sub occupied))
        simp [corners,none] at hz
      have maps : toCorner (p,z.2) = z := Prod.ext eq rfl
      refine ⟨(p,z.2),?_,maps⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨mem,Finset.mem_univ _⟩,by rw [maps]; exact hz⟩
    · rintro ⟨w,hw,rfl⟩
      exact (Finset.mem_filter.mp hw).2
  have cardinal : sides P = D.card := by
    rw [sides,full,Set.ncard_image_of_injective _ injective,Set.ncard_coe_finset]
  have sumFlags : Lax610153.GridDescriptions.count n U =
      ∑ p ∈ nodes n, ∑ b : Bool, if toCorner (p,b) ∈ corners P then (1 : ℕ) else 0 := by
    exact Finset.sum_congr rfl (fun p _ => flag_count U p)
  change Lax610153.GridDescriptions.count n U = sides P
  rw [sumFlags,cardinal,← Finset.sum_product',← Finset.sum_filter]
  simp [D]
private theorem change_bounds (U : Finset Site) (p : Site) : -2 ≤ change U p ∧ change U p ≤ 2 := by
  have bitBounds (q : Site) : 0 ≤ bit U q ∧ bit U q ≤ 1 := by unfold bit; split <;> omega
  have a := bitBounds p
  have b := bitBounds (Lax610153.PlaneNet.west p)
  have c := bitBounds (Lax610153.PlaneNet.south p)
  have d := bitBounds (Lax610153.PlaneNet.west (Lax610153.PlaneNet.south p))
  unfold change
  omega
theorem encode_bounds {n : ℕ} {U : Finset Site} (_sub : U ⊆ cells n) :
    encode n U ⊆ alphabet n ∧ (encode n U).card ≤ Lax610153.GridDescriptions.count n U := by
  constructor
  · intro entry mem
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp mem
    exact Finset.mem_product.mpr ⟨(Finset.mem_filter.mp hp).1,mem_block.mpr (change_bounds U p)⟩
  · unfold encode
    refine Finset.card_image_le.trans ?_
    have cardFilter : ((nodes n).filter fun p => change U p ≠ 0).card =
        ∑ p ∈ nodes n, if change U p ≠ 0 then (1 : ℕ) else 0 := by
      rw [← Finset.sum_filter]
      simp
    rw [cardFilter]
    apply Finset.sum_le_sum
    intro p _
    split
    · rename_i nonzero
      exact Nat.one_le_iff_ne_zero.mpr (fun h => nonzero (Int.natAbs_eq_zero.mp h))
    · exact Nat.zero_le _
end Lax610153Proofs

-- Lax610153Proofs.MosaicContact
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.CellGrid
open Lax610153.Spines Lax610153.Extensions Lax610153.Lines
open scoped Classical
theorem mosaic_subset_iff {f g : ℤ → ℝ} (hf : StrictMono f) (hg : StrictMono g)
    (U V : Finset Site) : mosaic f g U ⊆ mosaic f g V ↔ U ⊆ V := by
  constructor
  · intro sub i hi
    obtain ⟨x,hx⟩ := box_open_nonempty (proper_square hf hg i)
    have hit : x ∈ mosaic f g V := sub (Set.mem_iUnion₂.mpr ⟨i,hi,interior_subset hx⟩)
    obtain ⟨j,hj,hx'⟩ := Set.mem_iUnion₂.mp hit
    exact (square_interior_unique hf hg hx hx').symm ▸ hj
  · intro sub x hx
    obtain ⟨i,hi,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨i,sub hi,hx⟩
end Lax610153Proofs

-- Lax610153Proofs.Enumeration
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.Dissection Lax610153.GridDescriptions
private theorem realized_description {n : ℕ} (R : Fin n → Box ℕ)
    (ok : ∀ i, proper (R i)) (D : Code) :
    ∃ P : Region, IsRegion P ∧ P ⊆ frame n ∧
      sides P = (describe R D).2 ∧ inside R P = (describe R D).1 := by
  have sub : decode n D ⊆ cells n := Finset.filter_subset _ _
  have inFrame := (mosaic_subset_iff (coord_mono n) (coord_mono n) _ _).mpr sub
  rw [frame_cells] at inFrame
  exact ⟨_,mosaic_region (coord_mono n) (coord_mono n) _,inFrame,
    (count_sides sub).symm,(contained_eq R ok (decode n D)).symm⟩
theorem enumerate_exact_of_ranked_proper {n : ℕ} (a : Bool) (B : Fin n → Box ℚ)
    (properR : ∀ i, proper (rankBox a B i)) {W : ℕ} (small : W ≤ n) :
    Enumerates (rankBox a B) W (frame n) (enumerate (rankBox a B) W) := by
  intro X j
  rw [enumerate, Finset.mem_biUnion]
  constructor
  · rintro ⟨d,hd,atD⟩
    obtain ⟨img,ne,eq⟩ := Finset.mem_filter.mp atD
    obtain ⟨D,_,pair⟩ := Finset.mem_image.mp img
    have witness := realized_description _ properR D
    rw [pair] at witness
    change j = d at eq
    exact ⟨ne,eq.le.trans (Nat.le_of_lt_succ (Finset.mem_range.mp hd)),witness⟩
  · rintro ⟨ne,jW,P,reg,inF,side,ins⟩
    obtain ⟨U,sub,same,containedSame⟩ :=
      snap_region a B reg inF (side.le.trans (jW.trans small))
    have cost := (count_sides sub).trans (same.trans side)
    obtain ⟨alph,size⟩ := encode_bounds sub
    refine ⟨j,Finset.mem_range.mpr (Nat.lt_succ_of_le jW),Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨encode n U,codes_complete alph (size.trans cost.le),?_⟩,ne,rfl⟩⟩
    unfold describe
    rw [decode_encode sub]
    exact Prod.ext ((contained_eq _ properR U).trans (containedSame.trans ins)) cost
theorem enumerate_exact {n : ℕ} (a : Bool) (B : Fin n → Box ℚ)
    (ok : ∀ i, proper (B i)) {W : ℕ} (small : W ≤ n) :
    Enumerates (rankBox a B) W (frame n) (enumerate (rankBox a B) W) :=
  enumerate_exact_of_ranked_proper a B (rank_proper a B ok) small
end Lax610153Proofs

-- Lax610153Proofs.GenerateGrowth
namespace Lax610153Proofs
open Lax610153.DynamicProgram Lax610153.Tabulation
open scoped BigOperators
theorem generate_growth {n : ℕ} (D : Descriptions n) (a : ℕ)
    (pos : ∀ X ∈ states D, 0 < cost D X)
    (sizes : ∀ j, ((states D).filter (fun X => cost D X = j)).card ≤ a^j)
    (arith : ∀ B : ℕ, 1 + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) ≤ (2*a)^B)
    (k B : ℕ) : (generate D k B).card ≤ (2*a)^B := by
  induction k generalizing B with
  | zero =>
    simp only [generate,Finset.card_singleton]
    exact (Nat.le_add_right _ _).trans (arith B)
  | succ k ih =>
    let S := (states D).filter fun X => cost D X ≤ B
    let children X := (generate D k (B - cost D X)).image (fun C => insert X C)
    have childBound (X : Lax610153.Definitions.Family n) :
        (children X).card ≤ (2*a)^(B-cost D X) :=
      Finset.card_image_le.trans (ih (B-cost D X))
    have allowed (X : Lax610153.Definitions.Family n) (inS : X ∈ S) :
        cost D X ∈ Finset.Icc 1 B := by
      obtain ⟨mem,budget⟩ := Finset.mem_filter.mp inS
      exact Finset.mem_Icc.mpr ⟨pos X mem,budget⟩
    have group :
        (∑ X ∈ S, (2*a)^(B-cost D X)) =
          ∑ j ∈ Finset.Icc 1 B, (S.filter (fun X => cost D X = j)).card * (2*a)^(B-j) := by
      calc
        _ = ∑ j ∈ Finset.Icc 1 B, ∑ X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-cost D X) :=
          (Finset.sum_fiberwise_of_maps_to allowed (fun X => (2*a)^(B-cost D X))).symm
        _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have eq :
              (∑ X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-cost D X)) =
                ∑ _X ∈ S.filter (fun X => cost D X = j), (2*a)^(B-j) := by
            refine Finset.sum_congr rfl fun X hx => ?_
            rw [(Finset.mem_filter.mp hx).2]
          rw [eq,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
    have subClass (j : ℕ) :
        S.filter (fun X => cost D X = j) ⊆ (states D).filter (fun X => cost D X = j) := by
      intro X hx
      obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp mem).1,eq⟩
    have count :
        (∑ X ∈ S, (2*a)^(B-cost D X)) ≤ ∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j) := by
      rw [group]
      exact Finset.sum_le_sum fun j _ =>
        Nat.mul_le_mul_right _ ((Finset.card_le_card (subClass j)).trans (sizes j))
    change (insert ∅ (S.biUnion children)).card ≤ _
    calc
      _ ≤ (S.biUnion children).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ X ∈ S, (2*a)^(B-cost D X)) + 1 :=
        Nat.add_le_add_right (Finset.card_biUnion_le.trans
          (Finset.sum_le_sum (fun X _ => childBound X))) 1
      _ ≤ (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) + 1 := Nat.add_le_add_right count 1
      _ ≤ (2*a)^B := by simpa only [Nat.add_comm] using arith B
end Lax610153Proofs

-- Lax610153Proofs.CompositionBound
namespace Lax610153Proofs
private theorem composition_sum (a B : ℕ) :
    a^B + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) = (2*a)^B := by
  induction B with
  | zero => simp
  | succ B ih =>
    have split : Finset.Icc 1 (B+1) = insert (B+1) (Finset.Icc 1 B) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have absent : B+1 ∉ Finset.Icc 1 B := by simp
    have factor :
        (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B+1-j)) =
          (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) * (2*a) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      have exponent : B+1-j = B-j+1 := by
        have := (Finset.mem_Icc.mp hj).2
        omega
      rw [exponent, pow_succ, mul_assoc]
    rw [split, Finset.sum_insert absent, Nat.sub_self, pow_zero, mul_one, factor]
    calc
      a^(B+1) + (a^(B+1) + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) * (2*a)) =
          (a^B + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j))) * (2*a) := by
        simp only [pow_succ a B]
        ring
      _ = (2*a)^(B+1) := by rw [ih, pow_succ]
theorem composition_bound (a : ℕ) (ha : 1 ≤ a) (B : ℕ) :
    1 + (∑ j ∈ Finset.Icc 1 B, a^j * (2*a)^(B-j)) ≤ (2*a)^B := by
  rw [← composition_sum a B]
  apply Nat.add_le_add_right
  simpa only [one_pow] using (Nat.pow_le_pow_left ha B)
theorem transitions_power {n : ℕ} (large : 2 ≤ n) (W : ℕ) :
    (2*n^12)^W ≤ n^(13*W) := by
  calc
    (2*n^12)^W ≤ (n*n^12)^W := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ large) W
    _ = n^(13*W) := by rw [← pow_succ', pow_mul]
end Lax610153Proofs

-- Lax610153Proofs.StateGrowth
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram Lax610153.GridDescriptions
private theorem minimum_description {n : ℕ} (R : Fin n → Box ℕ) (W : ℕ)
    {X : Family n} (hX : X ∈ states (enumerate R W)) :
    (X, cost (enumerate R W) X) ∈ atCost R (cost (enumerate R W) X) ∧
      cost (enumerate R W) X ≤ W := by
  obtain ⟨k, hk⟩ := ((mem_states (enumerate R W)).mp hX).1
  have smallest := (cost_minimum (enumerate R W) hk).1
  obtain ⟨j, hj, desc⟩ := Finset.mem_biUnion.mp smallest
  have same : cost (enumerate R W) X = j := (Finset.mem_filter.mp desc).2.2
  subst j
  exact ⟨desc, Nat.le_of_lt_succ (Finset.mem_range.mp hj)⟩
theorem states_growth {n : ℕ} (R : Fin n → Box ℕ) (large : 2 ≤ n) (W j : ℕ) :
    ((states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j)).card ≤
      n^(12*j) := by
  have included : (states (enumerate R W)).filter (fun X => cost (enumerate R W) X = j) ⊆
      (atCost R j).image Prod.fst := by
    intro X h
    obtain ⟨hX, eq⟩ := Finset.mem_filter.mp h
    have witness : (X,j) ∈ atCost R j := eq ▸ (minimum_description R W hX).1
    exact Finset.mem_image.mpr ⟨(X,j), witness, rfl⟩
  exact (Finset.card_le_card included).trans (Finset.card_image_le.trans (cost_growth R large j))
end Lax610153Proofs

-- Lax610153Proofs.StatePositive
namespace Lax610153Proofs
open Lax610153.Ranking Lax610153.Definitions Lax610153.GridDescriptions Lax610153.DynamicProgram
private theorem halo_nonempty {n : ℕ} {B : Box ℕ} (ok : proper B) :
    (halo n B).Nonempty := by
  have hx : (B.x.lo : ℤ) * scale n ≤ (B.x.hi : ℤ) * scale n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ok.1.le) (scale_pos n).le
  have hy : (B.y.lo : ℤ) * scale n ≤ (B.y.hi : ℤ) * scale n :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ok.2.le) (scale_pos n).le
  exact ⟨((B.x.lo : ℤ) * scale n, (B.y.lo : ℤ) * scale n),
    Finset.mem_product.mpr ⟨mem_block.mpr ⟨by omega,hx⟩,mem_block.mpr ⟨by omega,hy⟩⟩⟩
theorem states_positive {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i)) (W : ℕ) :
    ∀ X ∈ states (enumerate R W), 0 < cost (enumerate R W) X := by
  intro X state
  obtain ⟨⟨j,hj⟩,nonempty⟩ := (mem_states (enumerate R W)).mp state
  have minEntry := ((cost_minimum (enumerate R W)) hj).1
  obtain ⟨d,_,atD⟩ := Finset.mem_biUnion.mp minEntry
  obtain ⟨C,_,describes⟩ := Finset.mem_image.mp (Finset.mem_filter.mp atD).1
  have Xeq : contained R (decode n C) = X := congrArg Prod.fst describes
  have costEq : Lax610153.GridDescriptions.count n (decode n C) = cost (enumerate R W) X :=
    congrArg Prod.snd describes
  have decCells : decode n C ⊆ cells n := Finset.filter_subset _ _
  apply Nat.pos_of_ne_zero
  intro zero
  have codeEmpty : encode n (decode n C) = ∅ := by
    apply Finset.card_eq_zero.mp
    have bound := (encode_bounds decCells).2
    rw [costEq,zero] at bound
    exact Nat.eq_zero_of_le_zero bound
  have decEmpty : decode n C = ∅ := by
    rw [← decode_encode decCells,codeEmpty]
    simp [decode]
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr nonempty
  rw [← Xeq,decEmpty] at hi
  have sub : halo n (R i) ⊆ ∅ := (Finset.mem_filter.mp hi).2
  obtain ⟨p,hp⟩ := halo_nonempty (n := n) (ok i)
  exact Finset.notMem_empty p (sub hp)
end Lax610153Proofs

-- Lax610153Proofs.SearchBound
namespace Lax610153Proofs
open Lax610153.Definitions Lax610153.Regions Lax610153.Ranking Lax610153.CellGrid
open scoped Classical
open Lax610153.GridDescriptions Lax610153.Tabulation Lax610153.DynamicProgram
open Lax610153.CappedWidth Lax610153.Algorithm Lax610153.Dissection
open Lax610153.SearchCounts
theorem candidates_bound {n : ℕ} (R : Fin n → Box ℕ) (ok : ∀ i, proper (R i))
    (large : 2 ≤ n) (W d B : ℕ) :
    (generate (enumerate R W) d B).card ≤ n^(13*B) := by
  have size (j : ℕ) := states_growth R large W j
  simp only [pow_mul] at size
  have pos : 1 ≤ n^12 := Nat.one_le_pow _ _ (by omega)
  exact (generate_growth _ _ (states_positive R ok W) size
    (composition_bound _ pos) d B).trans (transitions_power large B)
end Lax610153Proofs

-- Lax610153Proofs.MagnitudeCount
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
theorem bin_lt_count (a : ℕ) : a < 2^(Nat.log 2 a+1) := by
  by_cases zero : a = 0
  · simp [zero]
  · rw [← Nat.log2_eq_log_two]
    exact (Nat.log2_lt zero).mp (Nat.lt_succ_self _)
theorem bin_size_of_lt_pow {a k : ℕ} (small : a < 2^k) :
    size (binary a) ≤ 4*k+1 := by
  by_cases zero : a = 0
  · subst a
    rw [binary]
    simp [size]
  · have count : Nat.log 2 a+1 ≤ k := by
      rw [← Nat.log2_eq_log_two]
      exact Nat.succ_le_of_lt ((Nat.log2_lt zero).mpr small)
    have bound := binary_size a
    omega
private def digits (a : ℕ) : ℕ := if a = 0 then 0 else Nat.log 2 a+1
private theorem digits_tail {a : ℕ} (pos : a ≠ 0) : digits a = digits (a/2)+1 := by
  by_cases next : a/2 = 0
  · have : a = 1 := by omega
    subst a
    decide
  · have more : 2 ≤ a := by omega
    rw [digits, if_neg pos, digits, if_neg next, Nat.log_of_one_lt_of_le (by decide : 1 < (2:ℕ)) more]
private theorem bin_step {a : ℕ} (pos : a ≠ 0) :
    binary a = .p (flag (decide (a%2=1))) (binary (a/2)) := by
  conv => lhs; rw [binary]
  simp [pos]
private theorem bin_leaf : binary 0 = .z := by rw [binary]; rfl
private def countBody : Prog :=
  .test .fst
    (.pair (.pair .zero .zero) (.pair (.comp .fst .snd) (.pair .zero .snd)))
    (.pair .zero .snd)
private def countProg : Prog :=
  .test .skip (.comp (.pair .skip .zero) (.loop countBody)) (.pair .zero .zero)
private theorem count_body_more (b r u : T) {B : ℕ}
    (fits : size (.p (.p b r) u) ≤ B) :
    ∃ t ≤ 40*B, Eval countBody (.p (.p b r) u) (.p (flag true) (.p r (.p .z u))) t := by
  let x := T.p (.p b r) u
  have guard := Eval.fst (.p b r) u
  have zero := Eval.zero x
  have yes := zero.pair zero
  have tail := guard.comp (Eval.snd b r)
  have succ := zero.pair (Eval.snd (.p b r) u)
  refine ⟨_, ?_, Eval.yes guard (yes.pair (tail.pair succ))⟩
  simp only [size, x] at fits ⊢
  omega
private theorem count_body_done (u : T) {B : ℕ} (fits : size (.p .z u) ≤ B) :
    ∃ t ≤ 40*B, Eval countBody (.p .z u) (.p .z u) t := by
  refine ⟨_, ?_, Eval.no (Eval.fst .z u) ((Eval.zero (.p .z u)).pair (Eval.snd .z u))⟩
  simp only [size] at fits ⊢
  omega
private theorem count_loop (a : ℕ) {B : ℕ} (acc : ℕ)
    (fits : size (.p (binary a) (unary acc)) ≤ B) :
    Eval (.loop countBody) (.p (binary a) (unary acc)) (unary (acc + digits a))
      (50*B*(size (binary a)+1)) := by
  induction a using Nat.strong_induction_on generalizing acc with
  | h a ih =>
    by_cases zero : a = 0
    · subst a
      rw [bin_leaf] at fits ⊢
      obtain ⟨t, ht, run⟩ := count_body_done (unary acc) fits
      change Eval (.loop countBody) (.p .z (unary acc)) (unary acc) (50*B*(size .z+1))
      have positive : 0 < B := by simp only [size] at fits; omega
      exact (Eval.stop run).weaken (by simp only [size]; omega)
    · let b := flag (decide (a%2=1))
      have split : binary a = .p b (binary (a/2)) := bin_step zero
      have rawFits : size (.p (.p b (binary (a/2))) (unary acc)) ≤ B := by
        simpa only [split] using fits
      obtain ⟨t, ht, run⟩ := count_body_more b (binary (a/2)) (unary acc) rawFits
      have flag_pos : 0 < size b := by
        cases b <;> simp only [size] <;> omega
      have nextFits : size (.p (binary (a/2)) (unary (acc+1))) ≤ B := by
        simp only [size, unary_size] at rawFits ⊢
        omega
      have tail := ih (a/2) (Nat.div_lt_self (Nat.pos_of_ne_zero zero) (by decide)) (acc+1) nextFits
      have result : acc + 1 + digits (a/2) = acc + digits a := by rw [digits_tail zero]; omega
      rw [result] at tail
      rw [split]
      apply (Eval.more run tail).weaken
      have positive : 0 < B := by simp only [size] at fits; omega
      calc
        t + 50*B*(size (binary (a/2))+1) + 1 ≤
            50*B + 50*B*(size (binary (a/2))+1) := by omega
        _ = 50*B*(size (binary (a/2))+2) := by ring
        _ ≤ 50*B*(size (.p b (binary (a/2)))+1) := by
          apply Nat.mul_le_mul_left
          simp only [size]
          omega
private theorem count_run (a : ℕ) :
    Eval countProg (binary a) (unary (Nat.log 2 a+1))
      (100*(size (binary a)+2)^2) := by
  by_cases zero : a = 0
  · subst a
    rw [bin_leaf]
    have run := Eval.no (y := .comp (.pair .skip .zero) (.loop countBody))
      (Eval.skip .z) ((Eval.zero .z).pair (Eval.zero .z))
    exact run.weaken (by decide)
  · let x := binary a
    have value : x = .p (flag (decide (a%2=1))) (binary (a/2)) := bin_step zero
    have guard : Eval .skip x (.p (flag (decide (a%2=1))) (binary (a/2))) (size x+1) := by
      rw [← value]
      exact Eval.skip x
    have seed := (Eval.skip x).pair (Eval.zero x)
    have loop := count_loop a (B := size x+2) 0 (by simp [x, size, unary]; omega)
    have done : unary (0 + digits a) = unary (Nat.log 2 a+1) := by simp [digits, zero]
    rw [done] at loop
    have run := Eval.yes (n := .pair .zero .zero) guard (seed.comp loop)
    change Eval countProg x (unary (Nat.log 2 a+1)) (100*(size x+2)^2)
    apply run.weaken
    rw [← value]
    change size x + 1 + (size x + 1 + (size x + 1) + size x + size x + 1 + 1 +
      50 * (size x + 2) * (size x + 1) + 1) + size x + size x + 1 ≤ 100 * (size x + 2)^2
    nlinarith [Nat.zero_le (size x)]
theorem poly_bin_count {I : Type} {c : Ctx I} {a : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => Nat.log 2 (a i)+1) := by
  obtain ⟨p,k,evaluate⟩ := h
  let side (i : I) := c.base i ^ k + 2
  have sideBound : Bdd c.base side := bd_add (bd_pow c k) (bd_const c 2)
  have countBound : Bdd c.base (fun i => 100*(side i)^2) := by
    simpa only [pow_two] using bd_mul (bd_const c 100) (bd_mul sideBound sideBound)
  refine poly_make (.comp p countProg) (bd_add (bd_add (bd_pow c k) countBound) (bd_const c 1)) ?_
  intro i
  obtain ⟨v, rep, run⟩ := evaluate i
  change binary (a i) = v at rep
  subst v
  have sizeBound : size (binary (a i))+2 ≤ side i := Nat.add_le_add_right (eval_size run) 2
  refine ⟨_, rfl, (run.comp (count_run (a i))).weaken ?_⟩
  exact Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left sizeBound 2)) _) 1
end Lax610153Proofs

-- Lax610153Proofs.BinBits
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I} {a : I → ℕ} {b : I → Bool}
private theorem bin_zero_code : binary 0 = T.z := by rw [binary]; rfl
private theorem bin_positive_code {n : ℕ} (nz : n ≠ 0) :
    binary n = T.p (flag (decide (n%2=1))) (binary (n/2)) := by
  conv_lhs => rw [binary]
  simp only [dif_neg nz]
private theorem bin_code_empty (n : ℕ) : binary n = T.z ↔ n = 0 := by
  by_cases h : n = 0
  · exact ⟨fun _ => h, fun e => e.symm ▸ bin_zero_code⟩
  · simp [bin_positive_code h, h]
private theorem poly_fixed_tree (c : Ctx I) (t : T) : Poly c (fun _ => t) := by
  induction t with
  | z => exact poly_z c
  | p a b ha hb =>
    apply poly_change (poly_pair ha hb)
    rintro i _ ⟨x,y,hx,hy,rfl⟩
    exact congrArg₂ T.p hx hy
theorem poly_bin_const (c : Ctx I) (n : ℕ) : Poly c (fun _ => Bin.mk n) :=
  poly_change (poly_fixed_tree c (binary n)) fun _ _ rep => rep
theorem poly_bin_is_zero (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => decide (a i = 0)) := by
  have codes : Poly c (fun i => binary (a i)) := poly_change h fun _ _ rep => rep
  have tags := poly_tag codes
  simp only [ne_eq, bin_code_empty] at tags
  simpa only [ne_eq, not_not] using poly_not (p := fun i => a i ≠ 0) tags
private theorem poly_bin_unpair (h : Poly c (fun i => Bin.mk (a i))) (nz : ∀ i, a i ≠ 0) :
    Poly c (fun i => (decide (a i%2=1), Bin.mk (a i/2))) := by
  apply poly_change h
  intro i t rep
  change binary (a i) = t at rep
  rw [bin_positive_code (nz i)] at rep
  exact ⟨_,_,rfl,rfl,rep.symm⟩
theorem poly_bin_bit (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => decide (a i % 2 = 1)) := by
  refine poly_cases (poly_bin_is_zero h) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bool d false)
    intro j t rep
    simpa [zero j] using rep
  · intro J d r ext nz
    exact poly_fst (poly_bin_unpair (poly_pull h ext) nz)
theorem poly_bin_tail (h : Poly c (fun i => Bin.mk (a i))) :
    Poly c (fun i => Bin.mk (a i / 2)) := by
  refine poly_cases (poly_bin_is_zero h) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bin_const d 0)
    intro j t rep
    simpa [zero j] using rep
  · intro J d r ext nz
    exact poly_snd (poly_bin_unpair (poly_pull h ext) nz)
theorem poly_bin_push (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c b) :
    Poly c (fun i => Bin.mk (2 * a i + if b i then 1 else 0)) := by
  have bit_true : Poly c (fun i => decide (b i = true)) := by simpa using k
  have bit_false : Poly c (fun i => decide (b i = false)) := by
    have opposite (i : I) : (¬ b i = true) = (b i = false) := by cases b i <;> simp
    simpa only [opposite] using poly_not bit_true
  refine poly_cases (poly_and (poly_bin_is_zero h) bit_false) ?_ ?_
  · intro J d r _ zero
    apply poly_change (poly_bin_const d 0)
    intro j t rep
    simpa [(zero j).1, (zero j).2] using rep
  · intro J d r ext nz
    apply poly_change (poly_pair (poly_pull k ext) (poly_pull h ext))
    rintro j t ⟨low,high,hl,hh,rfl⟩
    let n := 2 * a (r j) + if b (r j) then 1 else 0
    have half : n/2 = a (r j) := by
      dsimp [n]
      cases b (r j) <;> simp
      omega
    have lowBitFormula (v : ℕ) (digit : Bool) :
        decide ((2*v + if digit then 1 else 0)%2=1) = digit := by
      cases digit <;> simp
    have lowBit : decide (n%2=1) = b (r j) := lowBitFormula _ _
    have npos : n ≠ 0 := by
      intro zero
      have tailZero : a (r j) = 0 := by rw [zero] at half; omega
      have bitZero : b (r j) = false := by rw [zero] at lowBit; exact lowBit.symm
      exact nz j ⟨tailZero,bitZero⟩
    change binary n = T.p low high
    rw [bin_positive_code npos, half, lowBit]
    exact congrArg₂ T.p hl hh
end Lax610153Proofs

-- Lax610153Proofs.PolyMask
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.Mask
theorem binary_power_size {m n : ℕ} (h : m ≤ 2^n) :
    len (Bin.mk m) ≤ 4*(n+1)+1 := by
  rw [len_bin]
  have grow : (2:ℕ)^n < 2^(n+1) := by
    rw [Nat.pow_succ]
    have pos : 0 < (2:ℕ)^n := Nat.pow_pos (by decide)
    omega
  exact bin_size_of_lt_pow (h.trans_lt grow)
theorem poly_two_pow {I : Type} {c : Ctx I} {n : I → ℕ} (pn : Poly c n) :
    Poly c (fun i => Bin.mk (2^n i)) := by
  have cap := bd_add (bd_mul (bd_const c 4) (poly_nat_bound pn)) (bd_const c 5)
  refine poly_iter (fun _ j => Bin.mk (2^j)) pn (poly_bin_const c 1) ?_ ?_
  · obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans (binary_power_size le_rfl) (le_trans ?_ (he i))⟩
    change 4*(j+1)+1 ≤ 4*n i+5
    omega
  · intro J d r u _ _ _ old
    refine poly_congr (poly_bin_push old (poly_bool d false)) (fun j => ?_)
    simp [Nat.pow_succ, Nat.mul_comm]
theorem mask_surjective {n : ℕ} (s : Family n) : ∃ m < 2^n, subset n m = s := by
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨0,Nat.pow_pos (by decide),by simp [subset]⟩
  | insert a s _ ih =>
    obtain ⟨m,small,correct⟩ := ih
    refine ⟨2^a.val ||| m, ?_, ?_⟩
    · apply Nat.lt_pow_two_of_testBit
      intro i hi
      have above : a.val < i := a.isLt.trans_le hi
      have mSmall := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hi)
      rw [Nat.testBit_or, Nat.testBit_two_pow_of_ne above.ne, Nat.testBit_lt_two_pow mSmall]
      rfl
    · rw [← correct]
      ext i
      simp only [subset, Finset.mem_filter, Finset.mem_univ, true_and,
        Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_insert]
      have indices : a.val = i.val ↔ i = a :=
        ⟨fun eq => Fin.ext eq.symm, fun eq => congrArg Fin.val eq.symm⟩
      rw [indices]
private def prefixMask (n m j : ℕ) : Family n :=
  Finset.univ.filter fun i => i.val < j ∧ m.testBit i.val = true
private def maskState (n m j : ℕ) : Bin × Family n :=
  (Bin.mk (m/2^j), prefixMask n m j)
private theorem maskStep {n m j : ℕ} (room : j < n) :
    (if m/2^j%2 = 1 then insert ⟨j,room⟩ (prefixMask n m j) else prefixMask n m j) =
      prefixMask n m (j+1) := by
  ext i
  by_cases bit : m/2^j%2 = 1
  · simp only [if_pos bit, prefixMask, Finset.mem_insert, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (rfl | ⟨lt,selected⟩)
      · exact ⟨Nat.lt_succ_self _, by simp [Nat.testBit_eq_decide_div_mod_eq,bit]⟩
      · exact ⟨lt.trans (Nat.lt_succ_self _),selected⟩
    · rintro ⟨lt,selected⟩
      by_cases eq : i.val = j
      · exact Or.inl (Fin.ext eq)
      · exact Or.inr ⟨by omega,selected⟩
  · simp only [if_neg bit, prefixMask, Finset.mem_filter, Finset.mem_univ,true_and]
    constructor
    · exact fun ⟨lt,selected⟩ => ⟨lt.trans (Nat.lt_succ_self _),selected⟩
    · rintro ⟨lt,selected⟩
      refine ⟨?_,selected⟩
      by_contra! above
      have eq : i.val = j := by omega
      have wrong : m.testBit j = true := eq ▸ selected
      simp [Nat.testBit_eq_decide_div_mod_eq,bit] at wrong
theorem poly_mask {I : Type} {c : Ctx I} {n m : I → ℕ}
    (pn : Poly c n) (pm : Poly c (fun i => Bin.mk (m i))) :
    Poly c (fun i => subset (n i) (m i)) := by
  let s (i : I) (j : ℕ) := maskState (n i) (m i) j
  let digits (i : I) := Nat.log 2 (m i)+1
  have nBound := poly_nat_bound pn
  have digitsBound : Bdd c.base digits := poly_nat_bound (poly_bin_count pm)
  have tailBound := bd_add (bd_mul (bd_const c 4) digitsBound) (bd_const c 1)
  have setBound := bd_add (bd_const c 1)
    (bd_mul nBound (bd_add (bd_mul (bd_const c 2) nBound) (bd_const c 2)))
  have cap := bd_add (bd_add (bd_const c 1) tailBound) setBound
  have fits : ∃ e : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j _ => le_trans ?_ (he i)⟩
    have boundTail : len (Bin.mk (m i/2^j)) ≤ 4*digits i+1 :=
      bin_size_of_lt_pow ((Nat.div_le_self (m i) _).trans_lt (bin_lt_count (m i)))
    have setItems (a : Fin (n i)) (_ : a ∈ prefixMask (n i) (m i) j) : len a ≤ 2*n i+1 := by
      rw [len_fin]
      have := a.isLt
      omega
    have boundSet : len (prefixMask (n i) (m i) j) ≤ 1+n i*(2*n i+2) := by
      apply (len_set_bound setItems).trans
      have few : (prefixMask (n i) (m i) j).card ≤ n i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
      apply Nat.add_le_add_left
      exact Nat.mul_le_mul_left _ (by omega : 1+(2*n i+1) ≤ 2*n i+2) |>.trans
        (Nat.mul_le_mul_right _ few)
    dsimp only [s, maskState]
    rw [len_pair]
    exact Nat.add_le_add (Nat.add_le_add_left boundTail 1) boundSet
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair pm (poly_empty c (fun i => Fin (n i))))
    intro i
    simp [s, maskState, prefixMask]
  have result : Poly c (fun i => s i (n i)) := by
    refine poly_iter s pn init fits ?_
    intro J d r u _ room idx old
    let pick (j : J) : Fin (n (r j)) := ⟨u j,room j⟩
    have pickPoly : Poly d pick := poly_fin idx
    have tail : Poly d (fun j => Bin.mk (m (r j)/2^(u j))) := poly_fst old
    have chosen : Poly d (fun j => prefixMask (n (r j)) (m (r j)) (u j)) := poly_snd old
    have fresh (j : J) : pick j ∉ prefixMask (n (r j)) (m (r j)) (u j) := by
      simp [prefixMask,pick]
    have next := poly_if (poly_bin_bit tail) (poly_insert_new pickPoly chosen fresh) chosen
    refine poly_congr (poly_pair (poly_bin_tail tail) next) (fun j => ?_)
    dsimp only [s, maskState]
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
    exact congrArg (fun U => (Bin.mk (m (r j)/2^(u j+1)),U)) (maskStep (room j))
  refine poly_congr (poly_snd result) (fun i => ?_)
  ext a
  simp [s,maskState,prefixMask,subset]
end Lax610153Proofs

-- Lax610153Proofs.BinAdd
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
private theorem loop_by_step {I X : Type} [Data X] [Width X] [Sized X] {c : Ctx I}
    (s : I → ℕ → X) (n : I → ℕ) (init : Poly c (fun i => s i 0))
    (times : Bdd c.base n) (fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k)
    (body : ∀ {J : Type} {d : Ctx J} {r : J → I} {u : J → ℕ}, Ext c d r →
      Poly d (fun j => s (r j) (u j)) →
      Poly d (fun j => decide (u j < n (r j))) ∧ Poly d (fun j => s (r j) (u j+1))) :
    Poly c (fun i => s i (n i)) := by
  apply poly_loop s n init times fits
  intro J d r u ext hu current
  obtain ⟨go,next⟩ := body ext current
  apply poly_change (poly_pair go (poly_if go next current))
  intro j t rep
  by_cases step : u j < n (r j)
  · simpa only [if_pos step, min_eq_left (Nat.succ_le_of_lt step)] using rep
  · have last : u j = n (r j) := le_antisymm (hu j) (Nat.le_of_not_gt step)
    have stopped : min (u j+1) (n (r j)) = u j :=
      (min_eq_right (by omega)).trans last.symm
    simpa only [if_neg step, stopped] using rep
private def digitValue (b : Bool) : ℕ := if b then 1 else 0
private theorem digit_le (b : Bool) : digitValue b ≤ 1 := by cases b <;> decide
private def radixStep (n : ℕ) (b : Bool) : ℕ := 2*n + digitValue b
private theorem push_len (n : ℕ) (b : Bool) :
    len (Bin.mk (radixStep n b)) ≤ len (Bin.mk n) + 4 := by
  change size (binary (radixStep n b)) ≤ size (binary n) + 4
  by_cases zero : radixStep n b = 0
  · conv_lhs => rw [binary]
    simp only [dif_pos zero, size]
    omega
  · have half : radixStep n b / 2 = n := by
      have bound := digit_le b
      unfold radixStep
      omega
    conv_lhs => rw [binary]
    simp only [dif_neg zero, size, half]
    have bound := flag_size (decide (radixStep n b % 2 = 1))
    omega
private abbrev ReadState := Bin × List Bool
private def readValue (s : ReadState) : ℕ :=
  s.2.foldl radixStep s.1.val
private def pushDigit (v : Bin) (b : Bool) : Bin :=
  Bin.mk (radixStep v.val b)
private theorem fold_digits_size (l : List Bool) (v : Bin) :
    len (l.foldl pushDigit v) ≤ len v + 4*l.length := by
  induction l generalizing v with
  | nil => simp
  | cons b bs ih =>
    rw [List.foldl_cons, List.length_cons]
    have rest := ih (pushDigit v b)
    have one : len (pushDigit v b) ≤ len v+4 := by
      cases v
      exact push_len _ _
    omega
private theorem fold_digits_value (l : List Bool) (v : Bin) :
    l.foldl pushDigit v = Bin.mk (l.foldl radixStep v.val) := by
  induction l generalizing v with
  | nil => cases v; rfl
  | cons b bs ih => exact ih (pushDigit v b)
private theorem poly_read_value {I : Type} {c : Ctx I} {s : I → ReadState}
    (h : Poly c s) : Poly c (fun i => Bin.mk (readValue (s i))) := by
  have init := poly_fst h
  have ls := poly_snd h
  have times : Bdd c.base (fun i => (s i).2.length) :=
    bd_mono (poly_len ls) (fun i => list_length_le_len (s i).2)
  obtain ⟨k, space⟩ := bd_add (poly_len init) (bd_mul (bd_const c 4) times)
  have folded := poly_fold (fun _ => pushDigit) ls init ⟨k, fun i ys pref => ?_⟩ ?_
  · exact poly_congr folded (fun i => fold_digits_value (s i).2 (s i).1)
  · exact (fold_digits_size ys (s i).1).trans
      ((Nat.add_le_add_left (Nat.mul_le_mul_left 4 pref.length_le) _).trans (space i))
  · intro J d r v b _ _ hv hb
    exact poly_bin_push (a := fun j => (v j).val) hv hb
private theorem poly_switch {I X : Type} [Data X] {c : Ctx I} {b : I → Bool}
    {x y : I → X} (test : Poly c b) (yes : Poly c x) (no : Poly c y) :
    Poly c (fun i => if b i then x i else y i) :=
  poly_if (p := fun i => b i = true) (by simpa using test) yes no
private theorem poly_map_three {I : Type} {c : Ctx I} {b d e : I → Bool}
    (f : Bool → Bool → Bool → Bool) (hb : Poly c b) (hd : Poly c d) (he : Poly c e) :
    Poly c (fun i => f (b i) (d i) (e i)) := by
  let row (x y : Bool) := poly_switch he (poly_bool c (f x y true)) (poly_bool c (f x y false))
  have table := poly_switch hb (poly_switch hd (row true true) (row true false))
    (poly_switch hd (row false true) (row false false))
  apply poly_change table
  intro i t rep
  cases h₁ : b i <;> cases h₂ : d i <;> cases h₃ : e i <;>
    simpa only [h₁,h₂,h₃,Bool.false_eq_true,if_false,if_true] using rep
private def columnValue (x y carry : Bool) : ℕ := digitValue x + digitValue y + digitValue carry
private def outputDigit (x y carry : Bool) : Bool := decide (columnValue x y carry % 2 = 1)
private def outputCarry (x y carry : Bool) : Bool := decide (2 ≤ columnValue x y carry)
private theorem column_split (x y carry : Bool) :
    2*digitValue (outputCarry x y carry) + digitValue (outputDigit x y carry) =
      columnValue x y carry := by
  cases x <;> cases y <;> cases carry <;> decide
private theorem number_split (a : ℕ) : 2*(a/2) + digitValue (decide (a%2=1)) = a := by
  unfold digitValue
  by_cases bit : a%2=1 <;> simp only [decide_eq_true_eq, bit, if_true, if_false] <;> omega
private abbrev ScanState := Bin × (Bin × (Bool × List Bool))
private def scanStep (s : ScanState) : ScanState :=
  let a := s.1.val
  let b := s.2.1.val
  let x := decide (a%2=1)
  let y := decide (b%2=1)
  let carry := s.2.2.1
  (Bin.mk (a/2),(Bin.mk (b/2),(outputCarry x y carry,outputDigit x y carry :: s.2.2.2)))
private def scanState (a b : ℕ) : ℕ → ScanState
  | 0 => (Bin.mk a,(Bin.mk b,(false,[])))
  | k+1 => scanStep (scanState a b k)
private theorem scan_tails (a b k : ℕ) :
    (scanState a b k).1.val = a/(2^k) ∧ (scanState a b k).2.1.val = b/(2^k) := by
  induction k with
  | zero => simp [scanState]
  | succ k ih => simp [scanState, scanStep, ih.1, ih.2, Nat.pow_succ, Nat.div_div_eq_div_mul]
private theorem scan_digits_length (a b k : ℕ) :
    (scanState a b k).2.2.2.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [scanState, scanStep, ih]
private def scanLimit (a b : ℕ) : ℕ :=
  if max a b = 0 then 0 else Nat.log 2 (max a b) + 1
private theorem scan_live (a b k : ℕ) :
    k < scanLimit a b ↔ a/2^k ≠ 0 ∨ b/2^k ≠ 0 := by
  have tail (x : ℕ) : x/2^k ≠ 0 ↔ 2^k ≤ x := by
    rw [ne_eq, Nat.div_eq_zero_iff]
    simp
  rw [tail, tail, ← le_max_iff]
  by_cases zero : max a b = 0
  · simp [scanLimit, zero]
  · rw [scanLimit,if_neg zero,Nat.lt_succ_iff,Nat.le_log_iff_pow_le (by decide) zero]
private theorem scan_steps_le (a b : ℕ) :
    scanLimit a b ≤ (Nat.log 2 a+1)+(Nat.log 2 b+1) := by
  unfold scanLimit
  rcases le_total a b with ab | ba
  · rw [max_eq_right ab]
    split <;> omega
  · rw [max_eq_left ba]
    split <;> omega
private theorem digit_stack_size (bs : List Bool) : len bs ≤ 4*bs.length+1 := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [len_list_cons, List.length_cons]
    have bit := flag_size b
    change len b ≤ 3 at bit
    omega
private theorem scan_size (a b k : ℕ) :
    len (scanState a b k) ≤ 4*(Nat.log 2 a+1)+4*(Nat.log 2 b+1)+4*k+9 := by
  let s := scanState a b k
  have first : s.1.val ≤ a := (scan_tails a b k).1.le.trans (Nat.div_le_self _ _)
  have second : s.2.1.val ≤ b := (scan_tails a b k).2.le.trans (Nat.div_le_self _ _)
  have l₁ := (binary_size s.1.val).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.log_mono_right first) 1)) 1)
  have l₂ := (binary_size s.2.1.val).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.log_mono_right second) 1)) 1)
  have carry := flag_size s.2.2.1
  have digits := (digit_stack_size s.2.2.2)
  change len s.2.2.2 ≤ 4*(scanState a b k).2.2.2.length+1 at digits
  rw [scan_digits_length] at digits
  change 1 + size (binary s.1.val) + (1 + size (binary s.2.1.val) +
    (1 + size (flag s.2.2.1) + len s.2.2.2)) ≤ _
  omega
private def scannedValue (s : ScanState) : ℕ :=
  readValue (Bin.mk (s.1.val+s.2.1.val+digitValue s.2.2.1),s.2.2.2)
private theorem scan_step_value (s : ScanState) : scannedValue (scanStep s) = scannedValue s := by
  simp only [scannedValue, scanStep, readValue, List.foldl_cons]
  congr 1
  unfold radixStep
  have left := number_split s.1.val
  have right := number_split s.2.1.val
  have carry := column_split (decide (s.1.val%2=1)) (decide (s.2.1.val%2=1)) s.2.2.1
  unfold columnValue at carry
  omega
private theorem scan_value (a b k : ℕ) : scannedValue (scanState a b k) = a+b := by
  induction k with
  | zero => simp [scanState,scannedValue,readValue,digitValue]
  | succ k ih => exact (scan_step_value _).trans ih
private theorem poly_scan_step {I : Type} {c : Ctx I} {s : I → ScanState}
    (h : Poly c s) : Poly c (fun i => scanStep (s i)) := by
  have left := poly_fst h
  have right := poly_fst (poly_snd h)
  have shiftA := poly_bin_tail (a := fun i => (s i).1.val) left
  have shiftB := poly_bin_tail (a := fun i => (s i).2.1.val) right
  have lowA := poly_bin_bit (a := fun i => (s i).1.val) left
  have lowB := poly_bin_bit (a := fun i => (s i).2.1.val) right
  have carry := poly_fst (poly_snd (poly_snd h))
  have digits := poly_snd (poly_snd (poly_snd h))
  have bit := poly_map_three outputDigit lowA lowB carry
  have nextCarry := poly_map_three outputCarry lowA lowB carry
  exact poly_pair shiftA (poly_pair shiftB (poly_pair nextCarry (poly_cons bit digits)))
theorem poly_bin_add {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => Bin.mk (a i + b i)) := by
  let n := fun i => scanLimit (a i) (b i)
  have bound {x : I → ℕ} (p : Poly c (fun i => Bin.mk (x i))) :
      Bdd c.base (fun i => Nat.log 2 (x i)+1) := poly_nat_bound (poly_bin_count p)
  have times : Bdd c.base n := bd_mono (bd_add (bound h) (bound k))
    (fun i => scan_steps_le (a i) (b i))
  have init : Poly c (fun i => scanState (a i) (b i) 0) :=
    poly_pair h (poly_pair k (poly_pair (poly_bool c false) (poly_nil c)))
  have four := bd_const c 4
  have space := bd_add (bd_add (bd_add (bd_mul four (bound h))
    (bd_mul four (bound k))) (bd_mul four times)) (bd_const c 9)
  obtain ⟨e,space⟩ := space
  have final : Poly c (fun i => scanState (a i) (b i) (n i)) := by
    refine loop_by_step (fun i => scanState (a i) (b i)) n init times ⟨e,?_⟩ ?_
    · intro i j hj
      have fit := scan_size (a i) (b i) j
      have enough := Nat.mul_le_mul_left 4 hj
      exact fit.trans ((Nat.add_le_add_right (Nat.add_le_add_left enough _) 9).trans (space i))
    · intro J d r u _ state
      refine ⟨?_,poly_scan_step state⟩
      have zeroA := poly_bin_is_zero
        (a := fun j => (scanState (a (r j)) (b (r j)) (u j)).1.val) (poly_fst state)
      have zeroB := poly_bin_is_zero
        (a := fun j => (scanState (a (r j)) (b (r j)) (u j)).2.1.val)
        (poly_fst (poly_snd state))
      apply poly_change (poly_not (poly_and zeroA zeroB))
      intro j t rep
      obtain ⟨left,right⟩ := scan_tails (a (r j)) (b (r j)) (u j)
      have eq : (¬ ((scanState (a (r j)) (b (r j)) (u j)).1.val = 0 ∧
          (scanState (a (r j)) (b (r j)) (u j)).2.1.val = 0)) ↔ u j < n (r j) := by
        rw [left,right,scan_live]
        tauto
      simpa only [eq] using rep
  let s := fun i => scanState (a i) (b i) (n i)
  have carry := poly_fst (poly_snd (poly_snd final))
  have digits := poly_snd (poly_snd (poly_snd final))
  have initialValue := poly_bin_push (poly_bin_const c 0) carry
  apply poly_change (poly_read_value (poly_pair initialValue digits))
  intro i t rep
  have lastA : (s i).1.val = 0 := by
    rw [show (s i).1.val = a i/(2^(n i)) from (scan_tails _ _ _).1]
    by_contra absent
    exact (Nat.lt_irrefl _) ((scan_live (a i) (b i) (n i)).mpr (Or.inl absent))
  have lastB : (s i).2.1.val = 0 := by
    rw [show (s i).2.1.val = b i/(2^(n i)) from (scan_tails _ _ _).2]
    by_contra absent
    exact (Nat.lt_irrefl _) ((scan_live (a i) (b i) (n i)).mpr (Or.inr absent))
  have total : readValue (Bin.mk (digitValue (s i).2.2.1),(s i).2.2.2) = a i + b i := by
    have correct : scannedValue (s i) = a i+b i := scan_value _ _ _
    simpa only [scannedValue,lastA,lastB,zero_add] using correct
  simp only [Nat.mul_zero, Nat.zero_add] at rep
  change Rep (Bin.mk (readValue (Bin.mk (digitValue (s i).2.2.1),(s i).2.2.2))) t at rep
  rwa [total] at rep
end Lax610153Proofs

-- Lax610153Proofs.MagnitudeCompare
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
private def compareState (a b j : ℕ) : Bin × Bin × Bool :=
  (Bin.mk (a/2^j), Bin.mk (b/2^j), decide (a%2^j < b%2^j))
private theorem compare_bit (a b j : ℕ) :
    a%2^(j+1) < b%2^(j+1) ↔
      (¬ (a/2^j%2 = 1) ∧ b/2^j%2 = 1) ∨
        ((a/2^j%2 = 1 ↔ b/2^j%2 = 1) ∧ a%2^j < b%2^j) := by
  have pow : 0 < (2:ℕ)^j := Nat.pow_pos (by decide)
  have left := Nat.mod_lt a pow
  have right := Nat.mod_lt b pow
  rw [Nat.pow_succ, Nat.mod_mul (x := a), Nat.mod_mul (x := b)]
  by_cases am : a/2^j%2 = 1 <;> by_cases bm : b/2^j%2 = 1
  · simp [am,bm]
  · have bzero : b/2^j%2 = 0 := by omega
    simp [am,bzero]
    omega
  · have azero : a/2^j%2 = 0 := by omega
    simp [azero,bm]
    omega
  · have azero : a/2^j%2 = 0 := by omega
    have bzero : b/2^j%2 = 0 := by omega
    simp [azero,bzero]
private theorem poly_compare_advance {I : Type} {c : Ctx I} {a b n o : I → ℕ}
    (ha : Poly c (fun i => Bin.mk (a i))) (hb : Poly c (fun i => Bin.mk (b i)))
    (count : Poly c n) (start : Poly c (fun i => compareState (a i) (b i) (o i))) :
    Poly c (fun i => compareState (a i) (b i) (o i+n i)) := by
  let s (i : I) (j : ℕ) := compareState (a i) (b i) (o i+j)
  have la := poly_nat_bound (poly_bin_count ha)
  have lb := poly_nat_bound (poly_bin_count hb)
  have cap := bd_add (bd_mul (bd_const c 4) (bd_add la lb)) (bd_const c 7)
  have fits : ∃ k : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ k := by
    obtain ⟨k,hk⟩ := cap
    refine ⟨k, fun i j _ => le_trans ?_ (hk i)⟩
    have asmall := (Nat.div_le_self (a i) (2^(o i+j))).trans_lt (bin_lt_count (a i))
    have bsmall := (Nat.div_le_self (b i) (2^(o i+j))).trans_lt (bin_lt_count (b i))
    dsimp only [s, compareState]
    rw [len_pair, len_pair, len_bin, len_bin]
    have ab := bin_size_of_lt_pow asmall
    have bb := bin_size_of_lt_pow bsmall
    have flags := len_bool (decide (a i%2^(o i+j) < b i%2^(o i+j)))
    omega
  have initial : Poly c (fun i => s i 0) := poly_congr start (fun i => by simp [s])
  refine poly_iter s count initial fits ?_
  intro J d r u _ _ _ old
  let pos (j : J) := o (r j)+u j
  have left : Poly d (fun j => Bin.mk (a (r j)/2^(pos j))) := poly_fst old
  have right : Poly d (fun j => Bin.mk (b (r j)/2^(pos j))) := poly_fst (poly_snd old)
  have prior : Poly d (fun j => decide (a (r j)%2^(pos j) < b (r j)%2^(pos j))) :=
    poly_snd (poly_snd old)
  have lbit := poly_bin_bit left
  have rbit := poly_bin_bit right
  have flagPoly := poly_or (poly_and (poly_not lbit) rbit) (poly_and (poly_iff lbit rbit) prior)
  refine poly_congr (poly_pair (poly_bin_tail left) (poly_pair (poly_bin_tail right) flagPoly)) ?_
  intro j
  have flags : decide ((¬ (a (r j)/2^pos j%2=1) ∧ b (r j)/2^pos j%2=1) ∨
      ((a (r j)/2^pos j%2=1 ↔ b (r j)/2^pos j%2=1) ∧
        a (r j)%2^pos j < b (r j)%2^pos j)) =
      decide (a (r j)%2^(pos j+1) < b (r j)%2^(pos j+1)) := by
    rw [decide_eq_decide]
    exact (compare_bit _ _ _).symm
  have shift : o (r j)+(u j+1) = pos j+1 := by dsimp [pos]; omega
  dsimp only [s, compareState]
  rw [shift, ← flags]
  simp only [Nat.div_div_eq_div_mul, Nat.pow_succ]
theorem poly_bin_lt {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => decide (a i < b i)) := by
  let da (i : I) := Nat.log 2 (a i)+1
  let db (i : I) := Nat.log 2 (b i)+1
  have initial : Poly c (fun i => compareState (a i) (b i) 0) := by
    apply poly_congr (poly_pair h (poly_pair k (poly_bool c false)))
    intro i
    simp [compareState, Nat.mod_one]
  have first : Poly c (fun i => compareState (a i) (b i) (da i)) := by
    simpa only [Nat.zero_add] using poly_compare_advance h k (poly_bin_count h) initial
  have both : Poly c (fun i => compareState (a i) (b i) (da i+db i)) :=
    poly_compare_advance h k (poly_bin_count k) first
  refine poly_congr (poly_snd (poly_snd both)) ?_
  intro i
  have pa : a i < 2^(da i+db i) := (bin_lt_count (a i)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : da i ≤ da i+db i))
  have pb : b i < 2^(da i+db i) := (bin_lt_count (b i)).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega : db i ≤ da i+db i))
  simp only [compareState, Nat.mod_eq_of_lt pa, Nat.mod_eq_of_lt pb]
theorem poly_bin_le {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => decide (a i ≤ b i)) := by
  simpa only [not_lt] using poly_not (poly_bin_lt k h)
end Lax610153Proofs

-- Lax610153Proofs.ExhaustiveTime
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength Lax610153.Definitions
open Lax610153.Ranking Lax610153.DynamicProgram Lax610153.Tabulation
open Lax610153.Mask Lax263307.WeightedIndependentSet
private def searched {n : ℕ} (R : Fin n → Box ℕ) (j : ℕ) : Finset (Family n) :=
  insert ∅ (((Finset.range j).image (subset n)).filter fun S => (graph R).IsIndepSet S)
private def searchState {n : ℕ} (R : Fin n → Box ℕ) (w : Fin n → ℚ) (j : ℕ) :
    Bin × Family n :=
  (Bin.mk j, best w (searched R j))
private theorem search_next {n : ℕ} (R : Fin n → Box ℕ) (w : Fin n → ℚ) (j : ℕ) :
    best w (searched R (j+1)) =
      if (graph R).IsIndepSet (subset n j) ∧ key w (best w (searched R j)) < key w (subset n j)
      then subset n j else best w (searched R j) := by
  by_cases keep : (graph R).IsIndepSet (subset n j)
  · have extend : searched R (j+1) = insert (subset n j) (searched R j) := by
      simp [searched, Finset.range_add_one, Finset.filter_insert, keep, Finset.insert_comm]
    have nonempty : (searched R j).Nonempty := Finset.insert_nonempty _ _
    rw [extend, best_insert_nonempty w nonempty (subset n j)]
    simp [keep]
  · have unchanged : searched R (j+1) = searched R j := by
      simp [searched, Finset.range_add_one, Finset.filter_insert, keep]
    simp [unchanged, keep]
private theorem search_full {n : ℕ} (R : Fin n → Box ℕ) :
    searched R (2^n) = (Finset.univ : Family n).powerset.filter fun S : Family n => (graph R).IsIndepSet S := by
  have all : (Finset.range (2^n)).image (subset n) = (Finset.univ : Finset (Family n)) := by
    apply Finset.eq_univ_of_forall
    intro a
    obtain ⟨m,small,eq⟩ := mask_surjective a
    exact Finset.mem_image.mpr ⟨m,Finset.mem_range.mpr small,eq⟩
  have powerset : (Finset.univ : Family n).powerset = (Finset.univ : Finset (Family n)) := by
    ext a
    simp
  have empty : (graph R).IsIndepSet (∅ : Family n) := by
    simp [SimpleGraph.IsIndepSet]
  rw [searched, all, powerset]
  exact Finset.insert_eq_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,empty⟩)
theorem exhaustive_time {I : Type} {c : Ctx I} {n : I → ℕ}
    {R : ∀ i, Fin (n i) → Box ℕ} {w : ∀ i, Fin (n i) → ℚ}
    (pn : Poly c n) (pr : Access c R)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Scaled c (fun i => 2 ^ n i) (fun i => exhaustive (graph (R i)) (w i)) := by
  let s (i : I) (j : ℕ) := searchState (R i) (w i) j
  let count (i : I) := 2 ^ n i
  have positive (i : I) : 0 < count i := Nat.pow_pos (by decide)
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair (poly_bin_const c 0) (poly_empty c (fun i => Fin (n i))))
    intro i
    simp [s, searchState, searched, best_singleton]
  have nBound := poly_nat_bound pn
  have idxBound := bd_add (bd_mul (bd_const c 4) nBound) (bd_const c 5)
  have setBound := bd_add (bd_const c 1)
    (bd_mul nBound (bd_add (bd_mul (bd_const c 2) nBound) (bd_const c 2)))
  have allBounds := bd_add (bd_add (bd_const c 1) idxBound) setBound
  have fits : ∃ k : ℕ, ∀ i j, j ≤ count i → len (s i j) ≤ c.base i ^ k := by
    obtain ⟨k, hk⟩ := allBounds
    refine ⟨k, fun i j room => le_trans ?_ (hk i)⟩
    let B := best (w i) (searched (R i) j)
    have items (a : Fin (n i)) (_ : a ∈ B) : len a ≤ 2*n i+1 := by
      rw [len_fin]
      have := a.isLt
      omega
    have few : B.card ≤ n i := (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    have bBound : len B ≤ 1+n i*(2*n i+2) := by
      apply (len_set_bound items).trans
      rw [show 1+(2*n i+1) = 2*n i+2 by omega]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ few) 1
    have counter : len (Bin.mk j) ≤ 4*n i+5 := (binary_power_size room).trans (by omega)
    change len (Bin.mk j,B) ≤ (1+(4*n i+5))+(1+n i*(2*n i+2))
    rw [len_pair]
    exact Nat.add_le_add (Nat.add_le_add_left counter 1) bBound
  have run : Scaled c count (fun i => s i (count i)) := by
    refine scaled_loop s count init positive fits ?_
    intro J d r u ext room old
    have counter : Poly d (fun j => Bin.mk (u j)) := poly_fst old
    have past : Poly d (fun j => best (w (r j)) (searched (R (r j)) (u j))) := poly_snd old
    have candidate := poly_mask (poly_pull pn ext) counter
    have isIndep := poly_independent (R := fun j => R (r j)) (access_pull (f := R) pr ext) candidate
    have better := poly_key_lt (w := fun j => w (r j)) past candidate
      (fun e p q => cmp (ext_trans ext e) p q)
    have prefer := poly_and isIndep better
    have ahead := poly_pair (poly_bin_add counter (poly_bin_const d 1))
      (poly_if prefer candidate past)
    have limit := poly_two_pow (poly_pull pn ext)
    have guard : Poly d (fun j => decide (u j < count (r j))) := poly_bin_lt counter limit
    refine poly_congr (poly_pair guard (poly_if guard ahead old)) ?_
    intro j
    by_cases more : u j < count (r j)
    · rw [if_pos more, min_eq_left more]
      dsimp only [s, searchState]
      rw [search_next]
    · have stop : count (r j) ≤ u j+1 := Nat.le_succ_of_le (Nat.le_of_not_gt more)
      have atEnd : u j = count (r j) := (room j).antisymm (Nat.le_of_not_gt more)
      rw [if_neg more, min_eq_right stop, atEnd]
  have output := scaled_snd run positive
  have final : (fun i => (s i (count i)).2) = (fun i => exhaustive (graph (R i)) (w i)) := by
    funext i
    change best (w i) (searched (R i) (2^n i)) = exhaustive (graph (R i)) (w i)
    rw [search_full, exhaustive]
  exact final ▸ output
end Lax610153Proofs

-- Lax610153Proofs.ScaledCompose
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
variable {I : Type} {c : Ctx I} {A B : I → Type}
  [∀ i, Data (A i)] [∀ i, Data (B i)] {x : ∀ i, A i} {y : ∀ i, B i} {f : I → ℕ}
private def scaleRestrict (c : Ctx I) (p : I → Prop) : Ctx {i // p i} where
  base i := c.base i.val
  tape i := c.tape i.val
  two i := c.two i.val
  fits := by
    obtain ⟨k,hk⟩ := c.fits
    exact ⟨k,fun i => hk i.val⟩
private theorem scaleRestrict_ext (c : Ctx I) (p : I → Prop) : Ext c (scaleRestrict c p) Subtype.val :=
  ⟨fun _ => rfl,poly_tape _⟩
theorem scaled_cases {p : I → Prop} [∀ i, Decidable (p i)] (pos : ∀ i, 0 < f i)
    (h : Poly c (fun i => decide (p i)))
    (yes : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, p (r j)) → Scaled d (fun j => f (r j)) (fun j => y (r j)))
    (no : ∀ {J : Type} {d : Ctx J} {r : J → I},
      Ext c d r → (∀ j, ¬p (r j)) → Scaled d (fun j => f (r j)) (fun j => y (r j))) :
    Scaled c f y := by
  obtain ⟨guard,k,evalGuard⟩ := h
  obtain ⟨onYes,m,evalYes⟩ := yes (scaleRestrict_ext c p) Subtype.property
  obtain ⟨onNo,n,evalNo⟩ := no (scaleRestrict_ext c (fun i => ¬p i)) Subtype.property
  let overhead i := c.base i ^ k + size (c.tape i) + c.base i ^ k + 1
  have overheadBound : Bdd c.base overhead :=
    bd_add (bd_add (bd_add (bd_pow c k) c.fits) (bd_pow c k)) (bd_const c 1)
  obtain ⟨l,bound⟩ := bd_add overheadBound (bd_add (bd_pow c m) (bd_pow c n))
  have cost (i : I) {tag branch : ℕ} (tagBound : tag ≤ c.base i ^ k)
      (branchBound : branch ≤ c.base i ^ m + c.base i ^ n) :
      c.base i ^ k + f i * branch + size (c.tape i) + tag + 1 ≤ f i * c.base i ^ l := by
    have costBranch := Nat.mul_le_mul_left (f i) branchBound
    calc
      _ ≤ overhead i + f i * (c.base i ^ m + c.base i ^ n) := by
        dsimp only [overhead]
        omega
      _ ≤ f i * overhead i + f i * (c.base i ^ m + c.base i ^ n) :=
        Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (pos i)) _
      _ = f i * (overhead i + (c.base i ^ m + c.base i ^ n)) := (Nat.mul_add ..).symm
      _ ≤ _ := Nat.mul_le_mul_left _ (bound i)
  refine ⟨.test guard onYes onNo,l,fun i => ?_⟩
  obtain ⟨tag,rep,run⟩ := evalGuard i
  change flag (decide (p i)) = tag at rep
  by_cases live : p i
  · have eq : .p T.z T.z = tag := by simpa [flag,live] using rep
    rw [← eq] at run
    obtain ⟨out,ry,branch⟩ := evalYes ⟨i,live⟩
    change Eval onYes (c.tape i) out (f i * c.base i ^ m) at branch
    exact ⟨out,ry,(run.yes branch).weaken (cost i (eval_size run) (Nat.le_add_right _ _))⟩
  · have eq : T.z = tag := by simpa [flag,live] using rep
    rw [← eq] at run
    obtain ⟨out,ry,branch⟩ := evalNo ⟨i,live⟩
    change Eval onNo (c.tape i) out (f i * c.base i ^ n) at branch
    exact ⟨out,ry,(run.no branch).weaken (cost i (eval_size run) (Nat.le_add_left _ _))⟩
end Lax610153Proofs

-- Lax610153Proofs.RankedTime
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
open Finset Lax610153.Definitions Lax610153.Ranking Lax610153.DynamicProgram
open Lax610153.Tabulation Lax263307.WeightedIndependentSet
variable {I : Type} {c : Ctx I} {n W : I → ℕ} {R : ∀ i, Fin (n i) → Box ℕ}
  {w : ∀ i, Fin (n i) → ℚ} {D : ∀ i, Descriptions (n i)}
open Lax610153.GridDescriptions
theorem poly_large_branch (pn : Poly c n) (pw : Poly c W) (pr : Access c R)
    (ok : ∀ i j, proper (R i j)) (large : ∀ i, 2 ≤ n i)
    (branch : ∀ i, W i ≤ n i)
    (capacity : ∀ i, n i ^ W i ≤ c.base i)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Poly c (fun i => run (enumerate (R i) (W i)) (W i) (graph (R i)) (w i)) := by
  have size : Bdd c.base (fun i => n i ^ W i) :=
    ⟨1,fun i => by rw [pow_one]; exact capacity i⟩
  have pd := poly_enumerate (R:=R) pn pw pr large size
  refine poly_dp (R:=R) (w:=w) pn pd pw pr branch ⟨13,fun i => ?_⟩ cmp
  refine (candidates_bound (R i) (ok i) (large i) (W i) _ _).trans ?_
  rw [Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (capacity i) _
open Lax610153.BinaryTime
theorem scans_pos (n W : ℕ) : 0 < scans n W := by
  unfold scans
  split <;> positivity
theorem ranked_time (pn : Poly c n) (pc : Poly c (fun i => min (n i+1) (W i)))
    (pr : Access c R) (ok : ∀ i j, proper (R i j)) (large : ∀ i, 2 ≤ W i)
    (capacity : ∀ i, W i ≤ n i → n i ^ W i ≤ c.base i)
    (cmp : ∀ {J : Type} {d : Ctx J} {r : J → I} {a b : ∀ j, Family (n (r j))},
      Ext c d r → Poly d a → Poly d b →
        Poly d (fun j => decide (weight (w (r j)) (a j) < weight (w (r j)) (b j)))) :
    Scaled c (fun i => scans (n i) (W i))
      (fun i => run (enumerate (R i) (W i)) (W i) (graph (R i)) (w i)) := by
  have branch : Poly c (fun i => decide (n i < W i)) :=
    poly_decide (poly_lt pn pc) (fun i => by simp)
  refine scaled_cases (fun _ => scans_pos _ _) branch ?_ ?_
  · intro J d r h small
    have hr : Access d (fun j => R (r j)) := fun u x => pr (ext_trans h u) x
    have result := exhaustive_time (w:=fun j => w (r j)) (R:=fun j => R (r j))
      (poly_pull pn h) hr (fun u x y => cmp (ext_trans h u) x y)
    simp only [scans,run,small,if_true]
    exact result
  · intro J d r h g
    have le (j : J) := Nat.le_of_not_lt (g j)
    have pw : Poly d (fun j => W (r j)) :=
      poly_congr (poly_pull pc h) (fun j => min_eq_right (Nat.le_succ_of_le (le j)))
    have room (j : J) : n (r j) ^ W (r j) ≤ d.base j :=
      (capacity _ (le j)).trans_eq (h.same j).symm
    have result := poly_large_branch (R:=fun j => R (r j)) (w:=fun j => w (r j))
      (poly_pull pn h) pw (fun u x => pr (ext_trans h u) x)
      (fun j => ok (r j)) (fun j => (large _).trans (le j)) le room
      (fun u x y => cmp (ext_trans h u) x y)
    simpa only [Lax610153.Computing.Poly, Scaled, scans, g, if_false, one_mul] using result
end Lax610153Proofs

-- Lax610153Proofs.MagnitudeMultiply
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
private def multiplyState (a b j : ℕ) : Bin × Bin × Bin :=
  (Bin.mk (b/2^j), Bin.mk (a*2^j), Bin.mk (a*(b%2^j)))
private theorem product_lt_power {a b p q : ℕ} (ha : a < 2^p) (hb : b ≤ 2^q) :
    a*b < 2^(p+q) := by
  calc
    a*b ≤ a*2^q := Nat.mul_le_mul_left _ hb
    _ < 2^p*2^q := Nat.mul_lt_mul_of_pos_right ha (Nat.pow_pos (by decide))
    _ = _ := (Nat.pow_add _ _ _).symm
private theorem multiply_bit (a b j : ℕ) :
    (if b/2^j%2 = 1 then a*(b%2^j)+a*2^j else a*(b%2^j)) = a*(b%2^(j+1)) := by
  rw [Nat.pow_succ, Nat.mod_mul]
  by_cases odd : b/2^j%2 = 1
  · simp [odd, Nat.mul_add]
  · have zero : b/2^j%2 = 0 := by omega
    simp [zero]
theorem poly_bin_mul {I : Type} {c : Ctx I} {a b : I → ℕ}
    (h : Poly c (fun i => Bin.mk (a i))) (k : Poly c (fun i => Bin.mk (b i))) :
    Poly c (fun i => Bin.mk (a i*b i)) := by
  let da (i : I) := Nat.log 2 (a i)+1
  let db (i : I) := Nat.log 2 (b i)+1
  let s (i : I) (j : ℕ) := multiplyState (a i) (b i) j
  have hcount : Poly c da := poly_bin_count h
  have kcount : Poly c db := poly_bin_count k
  have start : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair k (poly_pair h (poly_bin_const c 0)))
    intro i
    simp [s, multiplyState, Nat.mod_one]
  have cap := bd_add (bd_mul (bd_const c 12)
    (bd_add (poly_nat_bound hcount) (poly_nat_bound kcount))) (bd_const c 5)
  have fits : ∃ e : ℕ, ∀ i j, j ≤ db i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e, fun i j reach => le_trans ?_ (he i)⟩
    have alo : a i < 2^(da i) := bin_lt_count (a i)
    have blo : b i < 2^(db i) := bin_lt_count (b i)
    have inputSmall := (Nat.div_le_self (b i) (2^j)).trans_lt blo
    have shifted := product_lt_power alo (Nat.pow_le_pow_right (by decide) reach)
    have spent : a i*(b i%2^j) < 2^(da i+db i) :=
      product_lt_power alo ((Nat.mod_le (b i) (2^j)).trans blo.le)
    have ib := bin_size_of_lt_pow inputSmall
    have sb := bin_size_of_lt_pow shifted
    have cb := bin_size_of_lt_pow spent
    dsimp only [s, multiplyState]
    rw [len_pair, len_pair, len_bin, len_bin, len_bin]
    omega
  have all : Poly c (fun i => s i (db i)) := by
    refine poly_iter s kcount start fits ?_
    intro J d r u _ _ _ prior
    have rest : Poly d (fun j => Bin.mk (b (r j)/2^(u j))) := poly_fst prior
    have shifted : Poly d (fun j => Bin.mk (a (r j)*2^(u j))) := poly_fst (poly_snd prior)
    have acc : Poly d (fun j => Bin.mk (a (r j)*(b (r j)%2^(u j)))) := poly_snd (poly_snd prior)
    have next := poly_if (poly_bin_bit rest) (poly_bin_add acc shifted) acc
    refine poly_congr (poly_pair (poly_bin_tail rest)
      (poly_pair (poly_bin_push shifted (poly_bool d false)) next)) ?_
    intro j
    dsimp only [s, multiplyState]
    simp only [if_false, Bool.false_eq_true, Nat.add_zero]
    have half : b (r j)/2^(u j+1) = b (r j)/2^u j/2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have twice : 2*(a (r j)*2^u j) = a (r j)*2^(u j+1) := by
      rw [Nat.pow_succ]
      ac_rfl
    rw [half, twice, ← multiply_bit (a (r j)) (b (r j)) (u j)]
    split <;> rfl
  refine poly_congr (poly_snd (poly_snd all)) ?_
  intro i
  have enough : b i < 2^(db i) := bin_lt_count (b i)
  simp only [s, multiplyState, Nat.mod_eq_of_lt enough]
end Lax610153Proofs

-- Lax610153Proofs.PolyRat
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.Records
variable {I : Type} {c : Ctx I} {x y : I → ℚ}
theorem poly_rat_sign (h : Poly c x) : Poly c (fun i => decide ((x i).num < 0)) :=
  poly_fst (poly_rat_fields h)
theorem poly_rat_num_abs (h : Poly c x) : Poly c (fun i => Bin.mk (x i).num.natAbs) :=
  poly_fst (poly_snd (poly_rat_fields h))
theorem poly_rat_den (h : Poly c x) : Poly c (fun i => Bin.mk (x i).den) :=
  poly_snd (poly_snd (poly_rat_fields h))
private theorem rat_signed_compare (x y : ℚ) :
    (x < y) ↔
      if x.num < 0 then
        if y.num < 0 then y.num.natAbs*x.den < x.num.natAbs*y.den else True
      else if y.num < 0 then False else x.num.natAbs*y.den < y.num.natAbs*x.den := by
  rw [Rat.lt_iff]
  have xd : (0:ℤ) < x.den := by exact_mod_cast x.den_pos
  have yd : (0:ℤ) < y.den := by exact_mod_cast y.den_pos
  by_cases nx : x.num < 0 <;> by_cases ny : y.num < 0
  · simp only [if_pos nx, if_pos ny]
    have ax := Int.eq_neg_natAbs_of_nonpos nx.le
    have ay := Int.eq_neg_natAbs_of_nonpos ny.le
    conv => lhs; rw [ax,ay,neg_mul,neg_mul,neg_lt_neg_iff]
    exact_mod_cast (Iff.rfl :
      ((y.num.natAbs:ℤ) * x.den < (x.num.natAbs:ℤ) * y.den) ↔
      ((y.num.natAbs:ℤ) * x.den < (x.num.natAbs:ℤ) * y.den))
  · simp only [if_pos nx, if_neg ny, iff_true]
    exact (mul_neg_of_neg_of_pos nx yd).trans_le (mul_nonneg (le_of_not_gt ny) xd.le)
  · simp only [if_neg nx, if_pos ny, iff_false]
    exact not_lt_of_ge
      ((mul_neg_of_neg_of_pos ny xd).le.trans (mul_nonneg (le_of_not_gt nx) yd.le))
  · simp only [if_neg nx, if_neg ny]
    have ax := Int.eq_natAbs_of_nonneg (le_of_not_gt nx)
    have ay := Int.eq_natAbs_of_nonneg (le_of_not_gt ny)
    conv => lhs; rw [ax,ay]
    exact_mod_cast (Iff.rfl :
      ((x.num.natAbs:ℤ) * y.den < (y.num.natAbs:ℤ) * x.den) ↔
      ((x.num.natAbs:ℤ) * y.den < (y.num.natAbs:ℤ) * x.den))
theorem poly_rat_lt (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i < y i)) := by
  have left := poly_bin_mul (poly_rat_num_abs h) (poly_rat_den k)
  have right := poly_bin_mul (poly_rat_num_abs k) (poly_rat_den h)
  have samePos := poly_bin_lt left right
  have sameNeg := poly_bin_lt right left
  have posCase := poly_if (poly_rat_sign k) (poly_bool c false) samePos
  have negCase := poly_if (poly_rat_sign k) sameNeg (poly_bool c true)
  refine poly_congr (poly_if (poly_rat_sign h) negCase posCase) ?_
  intro i
  have test := rat_signed_compare (x i) (y i)
  by_cases sx : (x i).num < 0 <;> by_cases sy : (y i).num < 0 <;>
    simp only [sx, sy, if_true, if_false] at test ⊢
  · rw [decide_eq_decide]
    exact test.symm
  · exact (decide_eq_true (test.mpr trivial)).symm
  · exact (decide_eq_false (fun h => test.mp h)).symm
  · rw [decide_eq_decide]
    exact test.symm
theorem poly_rat_le (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i ≤ y i)) := by
  simpa only [not_lt] using poly_not (poly_rat_lt k h)
theorem poly_rat_eq (h : Poly c x) (k : Poly c y) :
    Poly c (fun i => decide (x i = y i)) := by
  refine poly_congr (poly_and (poly_rat_le h k) (poly_rat_le k h)) ?_
  intro i
  rw [decide_eq_decide]
  exact le_antisymm_iff.symm
end Lax610153Proofs

-- Lax610153Proofs.PolyRank
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing
open Lax610153.CodeLength
open Lax610153.Records Lax610153.Ranking
instance : Sized Key where
  exact_size k t h := data_size (a := keyFields k) (t := t) h
variable {I : Type} {c : Ctx I} {a : I → Bool} {q : I → ℚ} {m : I → ℕ}
theorem poly_key_fields {k : I → Key} (h : Poly c k) : Poly c (fun i => keyFields (k i)) :=
  poly_change h fun _ _ v => v
theorem poly_key_start (p : Poly c a) (h : Poly c q) (s : Poly c m) :
    Poly c (fun i => startKey (a i) (q i) (m i)) := by
  have e : Poly c (fun i => decide (a i = true)) := by simpa using p
  exact poly_change (poly_pair h (poly_pair (poly_if e (poly_const c 1) (poly_const c 0)) s))
    (fun _ _ v => v)
theorem poly_key_end (p : Poly c a) (h : Poly c q) (s : Poly c m) :
    Poly c (fun i => endKey (a i) (q i) (m i)) := by
  have e : Poly c (fun i => decide (a i = true)) := by simpa using p
  exact poly_change (poly_pair h (poly_pair (poly_if e (poly_const c 0) (poly_const c 1)) s))
    (fun _ _ v => v)
theorem poly_endpoint_lt {k l : I → Key} (h : Poly c k) (g : Poly c l) :
    Poly c (fun i => decide (k i < l i)) := by
  have a := poly_key_fields h
  have b := poly_key_fields g
  have u := poly_snd a
  have v := poly_snd b
  have w := poly_or (poly_lt (poly_fst u) (poly_fst v))
    (poly_and (poly_eq (poly_fst u) (poly_fst v)) (poly_lt (poly_snd u) (poly_snd v)))
  refine poly_decide (poly_or (poly_rat_lt (poly_fst a) (poly_fst b))
    (poly_and (poly_rat_eq (poly_fst a) (poly_fst b)) w)) ?_
  intro i
  simp only [keyFields,Prod.Lex.lt_iff]
theorem tests_endpoint (c : Ctx I) : TestsEq c (fun _ => Key) := by
  intro J d r x y _ l h
  refine poly_decide (poly_and (poly_not (poly_endpoint_lt l h))
    (poly_not (poly_endpoint_lt h l))) ?_
  intro j
  rw [not_lt,not_lt,and_comm,le_antisymm_iff.symm]
variable {n : I → ℕ} {s : ∀ i, Fin (n i)} {p : ∀ i, Fin (n i) → AxisInterval ℚ}
theorem poly_axisKeys (pn : Poly c n) (pa : Poly c a)
    (lo : Access c (fun i j => (p i j).lo)) (hi : Access c (fun i j => (p i j).hi)) :
    Poly c (fun i => axisKeys (a i) (p i)) := by
  unfold axisKeys
  apply poly_union (tests_endpoint c)
  · apply poly_image (tests_endpoint c) _ (poly_univ pn)
    intro J d r x u _ t
    exact poly_key_start (poly_pull pa u) (lo u t) (poly_fin_val t)
  · apply poly_image (tests_endpoint c) _ (poly_univ pn)
    intro J d r x u _ t
    exact poly_key_end (poly_pull pa u) (hi u t) (poly_fin_val t)
theorem poly_rank {keys : I → Finset Key} {v : I → Key}
    (ps : Poly c keys) (x : Poly c v) :
    Poly c (fun i => rank (keys i) (v i)) := by
  apply poly_card
  apply poly_filter (tests_endpoint c) (fun i y => y < v i) ps
  intro J d r y e _ py
  exact poly_endpoint_lt py (poly_pull x e)
theorem poly_rankAxis (pn : Poly c n) (pa : Poly c a)
    (lo : Access c (fun i j => (p i j).lo)) (hi : Access c (fun i j => (p i j).hi))
    (ps : Poly c s) :
    Poly c (fun i => ((rankAxis (a i) (p i) (s i)).lo,(rankAxis (a i) (p i) (s i)).hi)) := by
  have keys := poly_axisKeys (p := p) pn pa lo hi
  exact poly_pair (poly_rank keys (poly_key_start pa (lo (ext_refl c) ps) (poly_fin_val ps)))
    (poly_rank keys (poly_key_end pa (hi (ext_refl c) ps) (poly_fin_val ps)))
theorem poly_rankBox {R : ∀ i, Fin (n i) → Box ℚ} (pn : Poly c n) (pa : Poly c a)
    (pr : Access c R) : Access c (fun i => rankBox (a i) (R i)) := by
  intro J d r x e px
  have u := poly_pull pn e
  have b := poly_pull pa e
  have hl := poly_rankAxis (p := fun j y => (R (r j) y).x) u b
    (fun v y => poly_fst (poly_box_fields (pr (ext_trans e v) y)))
    (fun v y => poly_fst (poly_snd (poly_box_fields (pr (ext_trans e v) y)))) px
  have hr := poly_rankAxis (p := fun j y => (R (r j) y).y) u b
    (fun v y => poly_fst (poly_snd (poly_snd (poly_box_fields (pr (ext_trans e v) y)))))
    (fun v y => poly_snd (poly_snd (poly_snd (poly_box_fields (pr (ext_trans e v) y))))) px
  exact poly_box (poly_pair (poly_fst hl) (poly_pair (poly_snd hl) hr))
end Lax610153Proofs

-- Lax610153Proofs.PolyArray
namespace Lax610153Proofs
open Lax610153.Computing Lax610153.CodeLength
variable {I : Type} {c : Ctx I} {n : I → ℕ} {A : I → Type}
  [∀ i, Data (A i)] [∀ i, Width (A i)] [∀ i, Sized (A i)]
  {f : ∀ i, Fin (n i) → A i}
private theorem array_head {B : Type} {N j : ℕ} (g : Fin N → B) (range : j < N) :
    g ⟨j,range⟩ :: (List.ofFn g).drop (j+1) = (List.ofFn g).drop j := by
  have index : j < (List.ofFn g).length := by simpa using range
  simpa using (List.cons_getElem_drop_succ (l := List.ofFn g) (h := index))
theorem poly_array (h : Poly c (fun i => List.ofFn (f i))) : Access c f := by
  intro J d r x ext index
  have rows := poly_pull h ext
  let tail (j : J) (u : ℕ) := (List.ofFn (f (r j))).drop u
  have init : Poly d (fun j => tail j 0) := rows
  have final : Poly d (fun j => tail j (x j).val) := by
    refine poly_iter tail (poly_fin_val index) init ?_ ?_
    · obtain ⟨k,hk⟩ := poly_len rows
      exact ⟨k,fun j u _ => (len_list_sublist (List.drop_sublist u (List.ofFn (f (r j))))).trans (hk j)⟩
    · intro K z a u _ early _ prev
      have range (j : K) : u j < n (r (a j)) := (early j).trans (x (a j)).isLt
      have split : Poly z (fun j => f (r (a j)) ⟨u j,range j⟩ :: tail (a j) (u j+1)) :=
        poly_congr prev (fun j => (array_head (f (r (a j))) (range j)).symm)
      exact poly_snd (poly_uncons split)
  have front : Poly d (fun j => f (r j) (x j) :: tail j ((x j).val+1)) :=
    poly_congr final (fun j => (array_head (f (r j)) (x j).isLt).symm)
  exact poly_fst (poly_uncons front)
private theorem len_list_bound {B : Type} [Width B] (l : List B) {M : ℕ}
    (small : ∀ a ∈ l, len a ≤ M) : len l ≤ 1+l.length*(1+M) := by
  induction l with
  | nil =>
    change 1 ≤ 1+0*(1+M)
    simp
  | cons a l ih =>
    have h := small a (List.mem_cons_self ..)
    have next := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    rw [len_list_cons,List.length_cons,Nat.succ_mul]
    omega
theorem poly_tabulate (pn : Poly c n) (pf : Access c f) :
    Poly c (fun i => List.ofFn (f i)) := by
  let row (i : I) (j : ℕ) := (List.ofFn (f i)).drop (n i-j)
  have hp : ∃ k : ℕ, ∀ i a, a ∈ (Finset.univ : Finset (Fin (n i))) →
      len (f i a) ≤ c.base i ^ k := poly_member_bound f (poly_univ pn) (fun e _ x => pf e x)
  obtain ⟨k,memberLen⟩ := hp
  have space := bd_add (bd_const c 1) (bd_mul (poly_nat_bound pn) (bd_add (bd_const c 1) (bd_pow c k)))
  have init : Poly c (fun i => row i 0) :=
    poly_congr (poly_nil (A := A) c) (fun i => by simp [row])
  have final := poly_iter row pn init ?_ ?_
  · exact poly_congr final (fun i => by simp [row])
  · obtain ⟨b,hb⟩ := space
    refine ⟨b,fun i j _ => ?_⟩
    have width : ∀ a ∈ List.ofFn (f i), len a ≤ c.base i ^ k := by
      intro a mem
      obtain ⟨q,rfl⟩ := List.mem_ofFn.mp mem
      exact memberLen i q (Finset.mem_univ q)
    have maximum := len_list_bound (List.ofFn (f i)) width
    rw [List.length_ofFn] at maximum
    exact (len_list_sublist (List.drop_sublist (n i-j) (List.ofFn (f i)))).trans
      (maximum.trans (hb i))
  · intro J d r u ext early counter prev
    have range (j : J) : n (r j)-(u j+1) < n (r j) := by
      have := early j
      omega
    let index (j : J) : Fin (n (r j)) := ⟨n (r j)-(u j+1),range j⟩
    have idx : Poly d index := poly_fin (poly_sub (poly_pull pn ext) (poly_next counter))
    refine poly_congr (poly_cons (pf ext idx) prev) (fun j => ?_)
    have step : n (r j)-(u j+1)+1 = n (r j)-u j := by
      have := early j
      omega
    simpa only [row,index,step] using (array_head (f (r j)) (range j))
end Lax610153Proofs

-- Lax610153Proofs.StackCompile
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.BitStacks
private theorem stack_push_main (b : Bool) (tail : List Bool) :
    Runs (.push .main b) (initial tail) (initial (b :: tail)) 1 := by
  simpa [initial, mkStackConfig] using Runs.push (initial tail) .main b
private theorem stack_pop_main (b : Bool) (tail : List Bool) :
    Runs (.pop .main) (initial (b :: tail)) (initial tail) 1 := by
  simpa [initial] using
    (Runs.pop (r := .main) (s := initial (b :: tail)) (b := b) (rest := tail) rfl)
private theorem stack_fork_bits (a b : T) (tail : List Bool) :
    bits (.p a b) ++ tail = true :: (bits a ++ (bits b ++ tail)) := by
  simp [bits, List.append_assoc]
private def StackSimulation (p : Prog) (x y : T) (t : ℕ) : Prop :=
  ∀ tail : List Bool, match p with
  | .loop f => ∃ u, u+1 ≤ 64*t ∧ Runs (loopScan (compile f))
      (initial (bits x ++ tail)) (initial (false :: (bits y ++ tail))) u
  | _ => ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u
private theorem stack_simulation_run {p : Prog} {x y : T} {t : ℕ}
    (sim : StackSimulation p x y t) (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u := by
  cases p with
  | loop f =>
    obtain ⟨u, bound, run⟩ := sim tail
    exact ⟨u+1, bound, .seq run (stack_pop_main false _)⟩
  | _ => exact sim tail
private theorem stack_simulation {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    StackSimulation p x y t := by
  induction eval with
  | skip x =>
    intro tail
    exact ⟨0, Nat.zero_le _, .skip _⟩
  | zero x =>
    intro tail
    obtain ⟨u, bound, drop⟩ := stack_drop x tail
    exact ⟨u+1, by omega, .seq drop (stack_push_main false tail)⟩
  | fst a b =>
    intro tail
    obtain ⟨u, hu, swap⟩ := stack_swap a b tail
    obtain ⟨v, hv, drop⟩ := stack_drop b (bits a ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    have run := Runs.seq pop (Runs.seq swap drop)
    simp only [stack_fork_bits, compile]
    exact ⟨1+(u+v), by omega, run⟩
  | snd a b =>
    intro tail
    obtain ⟨u, hu, drop⟩ := stack_drop a (bits b ++ tail)
    have pop := stack_pop_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨1+u, by omega, .seq pop drop⟩
  | @comp f g x y out i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runG⟩ := stack_simulation_run simG tail
    exact ⟨u+v, by omega, .seq runF runG⟩
  | @pair f g x a b i j evalF evalG simF simG =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runF⟩ := stack_simulation_run simF (bits x ++ tail)
    obtain ⟨w, hw, swapAX⟩ := stack_swap a x tail
    obtain ⟨z, hz, runG⟩ := stack_simulation_run simG (bits a ++ tail)
    obtain ⟨q, hq, swapBA⟩ := stack_swap b a tail
    have finish := stack_push_main true (bits a ++ (bits b ++ tail))
    simp only [stack_fork_bits, compile]
    exact ⟨u+(v+(w+(z+(q+1)))), by omega,
      .seq copy (.seq runF (.seq swapAX (.seq runG (.seq swapBA finish))))⟩
  | @yes c y n x a b out i j evalC evalY simC simY =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop (.p a b) (bits x ++ tail)
    obtain ⟨z, hz, runY⟩ := stack_simulation_run simY tail
    have check : Test.topTrue.check (initial (bits (.p a b) ++ (bits x ++ tail)) .main) = true := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.yes check (.seq drop runY)))⟩
  | @no c y n x out i j evalC evalN simC simN =>
    intro tail
    obtain ⟨u, hu, copy⟩ := stack_copy x tail
    obtain ⟨v, hv, runC⟩ := stack_simulation_run simC (bits x ++ tail)
    obtain ⟨w, hw, drop⟩ := stack_drop .z (bits x ++ tail)
    obtain ⟨z, hz, runN⟩ := stack_simulation_run simN tail
    have check : Test.topTrue.check (initial (bits .z ++ (bits x ++ tail)) .main) = false := rfl
    exact ⟨u+(v+(w+z+1)), by omega,
      .seq copy (.seq runC (.no check (.seq drop runN)))⟩
  | @stop f x out i evalF simF =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (false :: (bits out ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (false :: (bits out ++ tail)))
    exact ⟨u+1+1, by omega, .stop body rfl⟩
  | @more f x y out i j evalF evalLoop simF simLoop =>
    intro tail
    obtain ⟨u, hu, runF⟩ := stack_simulation_run simF tail
    obtain ⟨v, hv, runLoop⟩ := simLoop tail
    have body : Runs (loopBody (compile f)) (initial (bits x ++ tail))
        (initial (true :: false :: false :: (bits y ++ tail))) (u+1) :=
      .seq runF (stack_pop_main true (true :: false :: false :: (bits y ++ tail)))
    have stripFlag : Runs trueFlag (initial (true :: false :: false :: (bits y ++ tail)))
        (initial (bits y ++ tail)) 3 :=
      .seq (stack_pop_main true _) (.seq (stack_pop_main false _) (stack_pop_main false _))
    exact ⟨(u+1)+3+v+1, by omega, .more body rfl stripFlag runLoop⟩
  | @weaken p x y i j eval le ih =>
    intro tail
    cases p with
    | loop f =>
      obtain ⟨u, hu, run⟩ := ih tail
      exact ⟨u, by omega, run⟩
    | _ =>
      obtain ⟨u, hu, run⟩ := stack_simulation_run ih tail
      exact ⟨u, by omega, run⟩
theorem stack_compile_prefix {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t)
    (tail : List Bool) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x ++ tail)) (initial (bits y ++ tail)) u :=
  stack_simulation_run (stack_simulation eval) tail
theorem stack_compile {p : Prog} {x y : T} {t : ℕ} (eval : Eval p x y t) :
    ∃ u ≤ 64*t, Runs (compile p) (initial (bits x)) (initial (bits y)) u := by
  simpa only [List.append_nil] using stack_compile_prefix eval []
end Lax610153Proofs

-- Lax610153Proofs.PolyAccuracy
namespace Lax610153Proofs
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
theorem poly_nat_to_bin {I : Type} {c : Ctx I} {n : I → ℕ} (pn : Poly c n) :
    Poly c (fun i => Bin.mk (n i)) := by
  have cap := bd_add (bd_mul (bd_const c 4) (poly_nat_bound pn)) (bd_const c 1)
  refine poly_iter (fun _ j => Bin.mk j) pn (poly_bin_const c 0) ?_ ?_
  · obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans ?_ (he i)⟩
    have bound := bin_size_of_lt_pow (Nat.lt_two_pow_self (n := j))
    change size (binary j) ≤ 4*n i+1
    omega
  · intro J d r u _ _ _ old
    exact poly_bin_add old (poly_bin_const d 1)
private theorem inverse_ceil_le {ε : ℚ} (pos : 0 < ε) (j : ℕ) :
    ⌈1 / ε⌉₊ ≤ j ↔ ε.den ≤ j*ε.num.natAbs := by
  have numerator := Rat.num_nonneg.mpr pos.le
  have den : (0:ℚ) < ε.den := by exact_mod_cast ε.den_pos
  have absEq : (ε.num.natAbs:ℚ) = (ε.num:ℚ) := by
    simpa only [Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ℚ)) (Int.natAbs_of_nonneg numerator)
  have val : (j:ℚ)*ε = ((j:ℚ)*(ε.num.natAbs:ℚ))/(ε.den:ℚ) := by
    rw [absEq, mul_div_assoc, Rat.num_div_den]
  calc
    ⌈1 / ε⌉₊ ≤ j ↔ 1 / ε ≤ (j:ℚ) := Nat.ceil_le
    _ ↔ 1 ≤ (j:ℚ)*ε := div_le_iff₀ pos
    _ ↔ 1 ≤ ((j:ℚ)*(ε.num.natAbs:ℚ))/(ε.den:ℚ) := by rw [val]
    _ ↔ (ε.den:ℚ) ≤ (j:ℚ)*(ε.num.natAbs:ℚ) := by rw [le_div_iff₀ den, one_mul]
    _ ↔ ε.den ≤ j*ε.num.natAbs := by exact_mod_cast Iff.rfl
private def roundedState (ε : ℚ) (j : ℕ) : Bin × ℕ :=
  (Bin.mk (j+1), min (j+1) ⌈1/ε⌉₊)
theorem poly_rounded {I : Type} {c : Ctx I} {n : I → ℕ} {ε : I → ℚ}
    (pn : Poly c n) (pe : Poly c ε) (hp : ∀ i, 0 < ε i) :
    Poly c (fun i => min (n i+1) (max 1 ⌈1/ε i⌉₊)) := by
  let s (i : I) (j : ℕ) := roundedState (ε i) j
  have positive (i : I) : 1 ≤ ⌈1/ε i⌉₊ :=
    Nat.one_le_ceil_iff.mpr (div_pos zero_lt_one (hp i))
  have init : Poly c (fun i => s i 0) := by
    apply poly_congr (poly_pair (poly_bin_const c 1) (poly_const c 1))
    intro i
    change (Bin.mk 1,1) = (Bin.mk 1,min 1 ⌈1/ε i⌉₊)
    rw [min_eq_left (positive i)]
  have cap := bd_add (bd_mul (bd_const c 6) (poly_nat_bound pn)) (bd_const c 9)
  have fits : ∃ e : ℕ, ∀ i j, j ≤ n i → len (s i j) ≤ c.base i ^ e := by
    obtain ⟨e,he⟩ := cap
    refine ⟨e,fun i j hj => le_trans ?_ (he i)⟩
    have binLen := bin_size_of_lt_pow (Nat.lt_two_pow_self (n := j+1))
    have val := min_le_left (j+1) (⌈1/ε i⌉₊)
    dsimp only [s, roundedState]
    rw [len_pair, len_bin, len_nat]
    omega
  have final : Poly c (fun i => s i (n i)) := by
    refine poly_iter s pn init fits ?_
    intro J d r u ext _ idx old
    have epsilon := poly_pull pe ext
    have candidate : Poly d (fun j => Bin.mk (u j+1)) := poly_fst old
    have product := poly_bin_mul candidate (poly_rat_num_abs epsilon)
    have enough := poly_bin_le (poly_rat_den epsilon) product
    have prev : Poly d (fun j => min (u j+1) ⌈1/ε (r j)⌉₊) := poly_snd old
    have next := poly_if enough prev (poly_next (poly_next idx))
    refine poly_congr (poly_pair (poly_bin_add candidate (poly_bin_const d 1)) next) ?_
    intro j
    dsimp only [s, roundedState]
    by_cases found : (ε (r j)).den ≤ (u j+1)*(ε (r j)).num.natAbs
    · have least := (inverse_ceil_le (hp (r j)) (u j+1)).mpr found
      rw [if_pos found, min_eq_right least, min_eq_right (least.trans (Nat.le_succ _))]
    · have later := mt (inverse_ceil_le (hp (r j)) (u j+1)).mp found
      rw [if_neg found, min_eq_left (by omega)]
  refine poly_congr (poly_snd final) (fun i => ?_)
  change min (n i+1) ⌈1/ε i⌉₊ = min (n i+1) (max 1 ⌈1/ε i⌉₊)
  rw [max_eq_right (positive i)]
end Lax610153Proofs

namespace RectMachine
open Lax610153.BitStacks
abbrev Word := List Bool
inductive Op (L : Type) where
 | push (r : Stack) (b : Bool) (n : L)
 | pop (r : Stack) (n : L)
 | test (r : Stack) (t : Test) (y n : L)

variable {L U : Type}
def Op.map (e : L → U) : Op L → Op U
 | .push r b n => .push r b (e n)
 | .pop r n => .pop r (e n)
 | .test r t y n => .test r t (e y) (e n)

def Op.act (s : Config) : Op L → L × Config
 | .push r b n => (n, s.set r (b :: s r))
 | .pop r n => (n, s.set r (s r).tail)
 | .test r t y n => (if t.check (s r) then y else n, s)

inductive Flow (f : L → Op L) : Code → L → L → Prop
 | skip (j) : Flow f .skip j j
 | push {j r b k} : f j = .push r b k → Flow f (.push r b) j k
 | pop {j r k} : f j = .pop r k → Flow f (.pop r) j k
 | seq {j k l p q} : Flow f p j k → Flow f q k l → Flow f (.seq p q) j l
 | branch {j k l o r t p q} : f j = .test r t k l → Flow f p k o → Flow f q l o →
      Flow f (.branch r t p q) j o
 | loop {j k l o r t p q} : f k = .test r t l o → Flow f p j k → Flow f q l j →
      Flow f (.iterate p r t q) j o

structure Block (p : Code) where
  A : Type
  [fin : Fintype A]
  start : Option A
  body : A → Op (Option A)
  ok : ∀ {L : Type} (f : L → Op L) (e : A → L) (z : L),
    (∀ i, f (e i) = (body i).map (fun j => (j.map e).getD z)) →
    Flow f p ((start.map e).getD z) z

def link (e : L → U) (z : U) (i : Option L) := (i.map e).getD z

theorem map_link {V : Type} (x : Op (Option L)) (e : L → U) (z : Option U)
    (g : U → V) (v : V) :
    (x.map (link (some ∘ e) z)).map (link g v) =
      x.map (link (g ∘ e) (link g v z)) := by
  have h (i) : link g v (link (some ∘ e) z i) = link (g ∘ e) (link g v z) i := by
    cases i <;> rfl
  cases x <;> simp only [Op.map,h]

theorem link_link {V : Type} (i : Option L) (e : L → U) (z : Option U)
    (g : U → V) (v : V) :
    link g v (link (some ∘ e) z i) = link (g ∘ e) (link g v z) i := by
  cases i <;> rfl

def block : (p : Code) → Block p
 | .skip => ⟨Empty, none, Empty.elim, fun _ _ z _ => .skip z⟩
 | .push r b => ⟨Unit, some (), fun _ => .push r b none,
     fun _ _ _ h => .push (h ())⟩
 | .pop r => ⟨Unit,some (),fun _ => .pop r none,fun _ _ _ h => .pop (h ())⟩
 | .seq p q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let k : Option (a.A ⊕ b.A) := b.start.map Sum.inr
   ⟨a.A ⊕ b.A, link (some ∘ Sum.inl) k a.start,
     Sum.elim (fun i => (a.body i).map (link (some ∘ Sum.inl) k))
              (fun i => (b.body i).map (link (some ∘ Sum.inr) none)), by
       intro D f e z h
       change Flow _ _ (link e z _) _
       rw [link_link]
       apply Flow.seq (k := link e z k)
       · apply a.ok
         intro i
         exact (h (.inl i)).trans (map_link _ Sum.inl k e z)
       · have eq : link e z k = link (e ∘ Sum.inr) z b.start := by
           unfold k
           cases b.start <;> rfl
         rw [eq]
         apply b.ok
         intro i
         exact (h (.inr i)).trans (map_link _ Sum.inr none e z)⟩
 | .branch r t p q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let u : a.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inl
   let v : b.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inr
   ⟨Unit ⊕ a.A ⊕ b.A, some (.inl ()),
     Sum.elim (fun _ => .test r t (link (some ∘ u) none a.start) (link (some ∘ v) none b.start))
       (Sum.elim (fun i => (a.body i).map (link (some ∘ u) none))
                 (fun i => (b.body i).map (link (some ∘ v) none))), by
       intro D f e z h
       have hz := h (.inl ())
       change f _ = Op.test _ _ (link e z (link (some ∘ u) none a.start))
         (link e z (link (some ∘ v) none b.start)) at hz
       rw [link_link,link_link] at hz
       exact .branch hz (a.ok f (e ∘ u) z fun i => (h (u i)).trans (map_link _ u none e z))
         (b.ok f (e ∘ v) z fun i => (h (v i)).trans (map_link _ v none e z))⟩
 | .iterate p r t q =>
   let a := block p
   let b := block q
   letI := a.fin
   letI := b.fin
   let u : a.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inl
   let v : b.A → Unit ⊕ a.A ⊕ b.A := Sum.inr ∘ Sum.inr
   let k : Option (Unit ⊕ a.A ⊕ b.A) := some (.inl ())
   let l := link (some ∘ u) k a.start
   ⟨Unit ⊕ a.A ⊕ b.A, l,
     Sum.elim (fun _ => .test r t (link (some ∘ v) l b.start) none)
       (Sum.elim (fun i => (a.body i).map (link (some ∘ u) k))
                 (fun i => (b.body i).map (link (some ∘ v) l))), by
       intro D f e z h
       have hz := h (.inl ())
       change f _ = Op.test _ _ (link e z (link (some ∘ v) l b.start)) z at hz
       rw [link_link] at hz
       have hp : Flow f p (link e z l) (e (.inl ())) := by
         unfold l
         rw [link_link]
         exact a.ok f (e ∘ u) (link e z k) fun i => (h (u i)).trans (map_link _ u k e z)
       exact .loop hz hp (b.ok f (e ∘ v) (link e z l) fun i => (h (v i)).trans (map_link _ v l e z))⟩

def advance (f : L → Op L) (s : L × Config) := (f s.1).act s.2

theorem path {p : Code} {s v : Config} {n : ℕ} (h : Runs p s v n)
    (f : L → Op L) {a b : L} (g : Flow f p a b) :
    (advance f)^[n] (a,s) = (b,v) := by
  induction h generalizing a b with
  | skip => cases g; rfl
  | push => cases g with | push e => simp [advance,e,Op.act]
  | pop h => cases g with | pop e => simp [advance,e,Op.act,h]
  | seq _ _ i j =>
    cases g with | seq hp hq => rw [add_comm,Function.iterate_add_apply,i hp,j hq]
  | yes t _ i =>
    cases g with | branch e hp _ =>
      rw [Function.iterate_succ_apply]
      simpa [advance,e,Op.act,t] using i hp
  | no t _ i =>
    cases g with | branch e _ hq =>
      rw [Function.iterate_succ_apply]
      simpa [advance,e,Op.act,t] using i hq
  | stop _ t i =>
    cases g with | loop e hp _ =>
      rw [Function.iterate_succ_apply',i hp]
      simp [advance,e,Op.act,t]
  | @more p q r t s mid step out i j k _ test _ _ x y z =>
    have gg := g
    cases g with | loop e hp hq =>
      rw [show i+j+k+1=k+(j+1)+i by omega,Function.iterate_add_apply,x hp,
        Function.iterate_add_apply,Function.iterate_succ_apply]
      rename_i i₁ i₂
      have m : advance f (i₁,mid) = (i₂,mid) := by
        simp [advance,e,Op.act,test]
      rw [m,y hq,z gg]
end RectMachine


namespace RectMachine
open Lax610153.BitStacks Lax610153Proofs
open Lax610153.BitStacks.Stack in
def clockCopy : Code :=
 .iterate .skip count .nonempty (.seq (.pop count) (.seq (.push left true) (.push right true)))

def unitTape (n : ℕ) := List.replicate n true
@[simp] theorem ut0 : unitTape 0 = [] := rfl
theorem uts (n) : unitTape (n+1) = true :: unitTape n := List.replicate_succ
@[simp] theorem ul (n) : (unitTape n).length = n := List.length_replicate
@[simp] theorem ur (n) : (unitTape n).reverse = unitTape n := List.reverse_replicate
@[simp] theorem ua (n k) : unitTape n ++ unitTape k = unitTape (n+k) := (List.replicate_add ..).symm

theorem copy_run (x l : List Bool) (n k : ℕ) :
 Runs clockCopy (mkStackConfig x l (unitTape k) (unitTape n))
   (mkStackConfig x (unitTape n ++ l) (unitTape (n+k)) []) (4*n+1) := by
 induction n generalizing k l with
 | zero => simp only [ut0,List.nil_append,zero_add,mul_zero]; exact .stop (.skip _) rfl
 | succ n ih =>
   let a := mkStackConfig x l (unitTape k) (unitTape (n+1))
   have h : a .count = true :: unitTape n := uts n
   have p := Runs.pop (s:=a) (r:=.count) h
   simp only [a,stack_set_count] at p
   have v := Runs.seq p (.seq (.push _ .left true) (.push _ .right true))
   simp only [stack_set_left,stack_set_right] at v
   have w := ih (true :: l) (k+1)
   rw [uts k] at w
   have y := Runs.more (.skip a) (r:=.count) (test:=.nonempty)
     (by rw [h];rfl) v w
   rw [show n+1+k=n+(k+1) by omega,show 4*(n+1)+1=0+(1+(1+1))+(4*n+1)+1 by omega]
   rw [show unitTape (n+1) ++ l = unitTape n ++ true :: l from by
     rw [show n+1=n+1 from rfl,← ua,List.append_assoc];rfl]
   exact y

def returnC : Code := .iterate .skip .left .topTrue (moveBit .left .count true)

theorem ret_run (x l r : List Bool) (n k : ℕ) :
 Runs returnC (mkStackConfig x (unitTape n ++ false :: l) r (unitTape k))
   (mkStackConfig x (false :: l) r (unitTape (n+k))) (3*n+1) := by
 induction n generalizing k with
 | zero => simp only [ut0,List.nil_append,zero_add,mul_zero]; exact .stop (.skip _) rfl
 | succ n ih =>
   let a := mkStackConfig x (unitTape (n+1) ++ false :: l) r (unitTape k)
   have h : a .left = true :: (unitTape n ++ false :: l) := by simp only [a,uts,List.cons_append];rfl
   have p := Runs.pop (s:=a) (r:=.left) h
   simp only [a,stack_set_left] at p
   have v := Runs.seq p (.push _ .count true)
   simp only [stack_set_count] at v
   have w := ih (k+1)
   rw [uts k] at w
   rw [show n+1+k=n+(k+1) by omega,show 3*(n+1)+1=0+(1+1)+(3*n+1)+1 by omega]
   exact Runs.more (.skip a) (r:=.left) (test:=.topTrue) (by rw [h];rfl) v w

def clockRow : Code := .seq (.push .left false)
  (.seq clockCopy (.seq returnC (.pop .left)))

theorem row_run (x l : List Bool) (n k : ℕ) :
 Runs clockRow (mkStackConfig x l (unitTape k) (unitTape n))
   (mkStackConfig x l (unitTape (n+k)) (unitTape n)) (7*n+4) := by
 have i := Runs.push (mkStackConfig x l (unitTape k) (unitTape n)) .left false
 simp only [stack_set_left] at i
 have r := ret_run x l (unitTape (n+k)) n 0
 rw [Nat.add_zero,ut0] at r
 have z := Runs.pop (s:=mkStackConfig x (false::l) (unitTape (n+k)) (unitTape n))
    (r:=.left) (b:=false) (rest:=l) rfl
 rw [stack_set_left] at z
 rw [show 7*n+4=1+((4*n+1)+((3*n+1)+1)) by omega]
 exact .seq i (.seq (copy_run x (false::l) n k) (.seq r z))

def rowsC : Code := .iterate .skip .main .nonempty
   (.seq (.branch .main .topTrue (moveBit .main .left true) (moveBit .main .left false)) clockRow)

theorem rows_run (x l : List Bool) (n k : ℕ) :
 Runs rowsC (mkStackConfig x l (unitTape k) (unitTape n))
   (mkStackConfig [] (x.reverse ++ l) (unitTape (x.length*n+k)) (unitTape n))
   (x.length*(7*n+8)+1) := by
 induction x generalizing k l with
 | nil => simp only [List.length_nil,List.reverse_nil,List.nil_append,zero_mul,zero_add];exact .stop (.skip _) rfl
 | cons b x ih =>
   let a := mkStackConfig (b::x) l (unitTape k) (unitTape n)
   have p := Runs.pop (s:=a) (r:=.main) (b:=b) (rest:=x) rfl
   simp only [a,stack_set_main] at p
   have v := Runs.seq p (.push _ .left b)
   simp only [stack_set_left] at v
   have m : Runs (.branch .main .topTrue (moveBit .main .left true) (moveBit .main .left false))
        a (mkStackConfig x (b::l) (unitTape k) (unitTape n)) 3 := by
     unfold a; cases b
     · exact .no rfl v
     · exact .yes rfl v
   rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
     show (x.length+1)*n+k=x.length*n+(n+k) by ring,
     show (x.length+1)*(7*n+8)+1=0+(3+(7*n+4))+(x.length*(7*n+8)+1)+1 by ring]
   exact .more (.skip a) rfl (.seq m (row_run x (b::l) n k)) (ih _ _)

def multiplyC : Code := .seq rowsC (.seq (flipStack .left .main)
   (.seq (clear .count) (flipStack .right .count)))

def timed (x : List Bool) (k : ℕ) := mkStackConfig x [] [] (unitTape k)
theorem multiply_run (x : List Bool) (k : ℕ) :
 Runs multiplyC (timed x k) (timed x (x.length*k)) (11*x.length*k+12*x.length+2*k+4) := by
 have a := rows_run x [] k 0
 simp only [ut0,Nat.add_zero,List.append_nil] at a
 have b := stack_flip .left .main (by decide) x.reverse
   (mkStackConfig [] x.reverse (unitTape (x.length*k)) (unitTape k)) rfl
 have c := stack_clear .count (unitTape k) (mkStackConfig x [] (unitTape (x.length*k)) (unitTape k)) rfl
 have d := stack_flip .right .count (by decide) (unitTape (x.length*k))
   (mkStackConfig x [] (unitTape (x.length*k)) []) rfl
 simp [mkStackConfig] at b c d
 rw [show 11*x.length*k+12*x.length+2*k+4=x.length*(7*k+8)+1+
      ((4*x.length+1)+((2*k+1)+(4*(x.length*k)+1))) by ring]
 exact .seq a (.seq b (.seq c d))

def powerC : ℕ → Code
 | 0 => .push .count true
 | d+1 => .seq (powerC d) multiplyC

theorem power_run (x : List Bool) (d : ℕ) (h : 2 ≤ x.length) :
 ∃ t ≤ (1+30*d)*x.length^d, Runs (powerC d) (initial x) (timed x (x.length^d)) t := by
 induction d with
 | zero =>
   rw [pow_zero]
   refine ⟨1,by simp,?_⟩
   simpa [initial,timed,powerC,unitTape,mkStackConfig] using Runs.push (initial x) .count true
 | succ d ih =>
   obtain ⟨t,ht,p⟩ := ih
   have m := multiply_run x (x.length^d)
   rw [pow_succ']
   refine ⟨_,?_,.seq p m⟩
   have pos : 1 ≤ x.length^d := Nat.one_le_pow d _ (by omega)
   have l := Nat.mul_le_mul_left x.length pos
   have r := Nat.mul_le_mul_right (x.length^d) h
   have e := Nat.mul_le_mul_left (1+30*d) (show x.length^d ≤ x.length*x.length^d by omega)
   nlinarith

def prep (d : ℕ) : Code :=
 .seq (.push .main false) (.seq (.push .main false)
  (.seq (powerC d) (.seq (.pop .main) (.pop .main))))

theorem prep_run (x : List Bool) (d : ℕ) :
 ∃ t ≤ (1+30*d)*(x.length+2)^d+4, Runs (prep d) (initial x) (timed x ((x.length+2)^d)) t := by
 obtain ⟨t,ht,p⟩ := power_run (false::false::x) d (by simp)
 have i := Runs.push (initial x) .main false
 have j := Runs.push (initial (false::x)) .main false
 simp [initial,mkStackConfig] at i j
 let n := (x.length+2)^d
 have k := Runs.pop (s:=timed (false::false::x) n) (r:=.main) (b:=false) (rest:=false::x) rfl
 have l := Runs.pop (s:=timed (false::x) n) (r:=.main) (b:=false) (rest:=x) rfl
 simp only [timed,stack_set_main] at k l
 exact ⟨1+(1+(t+(1+1))),by change t ≤ (1+30*d)*(x.length+2)^d at ht;omega,.seq i (.seq j (.seq p (.seq k l)))⟩

end RectMachine


namespace RectMachine
open Lax610153.BitStacks Turing OMA.S_e_misr_ptas

def actN {A : Type} (f : A → Op (Option A)) : Option A → Op (Option A)
 | none => .test .main .nonempty none none
 | some a => f a

variable {A B : Type}

theorem done (f : A → Op (Option A)) (s : Config) :
 advance (actN f) (none,s) = (none,s) := by simp [advance,actN,Op.act]

theorem traceBlock {p : Code} (b : Block p) {s u : Config} {t : ℕ} (h : Runs p s u t) :
 (advance (actN b.body))^[t] (b.start,s) = (none,u) := by
 have he : (fun i : Option b.A => (i.map some).getD none) = id := by funext i;cases i <;> rfl
 have hf := b.ok (actN b.body) some none (by
   intro i
   rw [he]
   simp only [actN]
   cases b.body i <;> rfl)
 rw [show (b.start.map some).getD none = b.start from congrFun he b.start] at hf
 exact path h _ hf

abbrev K := Option Stack
abbrev Tape := K → Word
abbrev Ctrl (A B : Type) := Option A ⊕ Option B
abbrev St (A B : Type) := TM2.Stmt (fun _ : K => Bool) (Ctrl A B) (Option Bool)
abbrev Cfg (A B : Type) := TM2.Cfg (fun _ : K => Bool) (Ctrl A B) (Option Bool)

def startTape (s : Config) : Tape
 | none => []
 | some r => s r

def workTape (s : Config) (n : ℕ) : Tape
 | some .count => unitTape n
 | some r => s r
 | none => s .count

def slot : Stack → K
 | .count => none
 | r => some r

def jump (l : Ctrl A B) : St A B := .load (fun _ => none) (.goto fun _ => l)
def instr {L : Type} (addr : Stack → K) (lab : L → Ctrl A B) : Op L → St A B
 | .push r b n => .push (addr r) (fun _ => b) (jump (lab n))
 | .pop r n => .pop (addr r) (fun _ _ => none) (jump (lab n))
 | .test r t y n => .peek (addr r) (fun _ x => x)
    (.branch (fun x => t.check x.toList) (jump (lab y)) (jump (lab n)))

def state (l : Ctrl A B) (s : Tape) : Cfg A B := ⟨some l, none, s⟩

theorem instr_ok {L : Type} (a : Stack → K) (l : L → Ctrl A B) (tape : Config → Tape)
    (rd : ∀ s r, tape s (a r) = s r)
    (wr : ∀ s r v, Function.update (tape s) (a r) v = tape (s.set r v))
    (s : Config) (o : Op L) :
    TM2.stepAux (instr a l o) none (tape s) =
      state (l (o.act s).1) (tape (o.act s).2) := by
 cases o with
 | push => simp [instr,jump,rd,wr,Op.act,state]
 | pop => simp [instr,jump,rd,wr,Op.act,state]
 | test r t y n =>
   simp only [instr,jump,rd,TM2.stepAux,Op.act,state]
   cases h : s r with
   | nil => rfl
   | cons b bs => cases t <;> cases b <;> rfl

def scrub (l : Ctrl A B) : St A B :=
 let f := fun (v x : Option Bool) => if x.isSome then some true else v
 .pop none f (.pop (some .left) f (.pop (some .right) f
    (.branch Option.isSome (jump l) .halt)))

structure Device (A B : Type) where
 pre : A → Op (Option A)
 first : Option A
 work : B → Op (Option B)
 entry : Option B

def Device.run (m : Device A B) : Ctrl A B → St A B
 | .inl none => jump (.inr m.entry)
 | .inl (some j) => instr some Sum.inl (m.pre j)
 | .inr i => .peek (some .count) (fun _ x => x)
    (.branch Option.isSome
      (.pop (some .count) (fun _ _ => none) (instr slot Sum.inr (actN m.work i)))
      (scrub (.inr i)))

def runStep (m : Device A B) (x : Option (Cfg A B)) := x.bind (TM2.step m.run)
def cpu (m : Device A B) (i : Option B × Config) (n : ℕ) : Option (Cfg A B) :=
 some (state (.inr i.1) (workTape i.2 n))

theorem single (m : Device A B) (i : Option B × Config) (n : ℕ) :
 runStep m (cpu m i (n+1)) = cpu m (advance (actN m.work) i) n := by
 have h : Function.update (workTape i.2 (n+1)) (some Stack.count) (unitTape n) =
     workTape i.2 n := by funext r;rcases r with _|r; rfl; cases r <;> rfl
 have hh : (workTape i.2 (n+1)) (some .count) = true::unitTape n := uts _
 simp only [runStep,cpu,state,Option.bind_some,TM2.step,Device.run,TM2.stepAux,hh,
   List.head?_cons,Option.isSome_some,cond_true,List.tail_cons,h]
 exact congrArg some (instr_ok slot Sum.inr (fun s => workTape s n)
   (by intro s r;cases r <;> rfl)
   (by intro s r v;funext k;rcases k with _|k;cases r <;> rfl;cases r <;> cases k <;> rfl)
   i.2 (actN m.work i.1))

theorem gas (m : Device A B) (i : Option B × Config) (n : ℕ) :
 (runStep m)^[n] (cpu m i n) = cpu m ((advance (actN m.work))^[n] i) 0 := by
 induction n generalizing i with
 | zero => rfl
 | succ n ih => rw [Function.iterate_succ_apply,single,ih,Function.iterate_succ_apply]

def before (m : Device A B) (i : Option A × Config) : Option (Cfg A B) :=
 some (state (.inl i.1) (startTape i.2))

theorem boot (m : Device A B) (i : Option A × Config) (t : ℕ) (x : Word) (n : ℕ)
    (h : (advance (actN m.pre))^[t] i = (none,timed x n)) :
    ∃ k ≤ t+1, (runStep m)^[k] (before m i) = cpu m (m.entry,initial x) n := by
 induction t generalizing i with
 | zero =>
   change i = _ at h
   subst i
   have he : startTape (timed x n) = workTape (initial x) n := by
     funext r;rcases r with _|r; rfl;cases r <;> rfl
   exact ⟨1,le_rfl,by simp [before,cpu,state,runStep,Device.run,jump,he]⟩
 | succ t ih =>
   rw [Function.iterate_succ_apply] at h
   rcases i with ⟨_|j,s⟩
   · rw [done] at h
     obtain ⟨k,hk,a⟩ := ih _ h
     exact ⟨k,by omega,a⟩
   obtain ⟨k,hk,a⟩ := ih _ h
   refine ⟨k+1,by omega,?_⟩
   rw [Function.iterate_succ_apply]
   refine Eq.trans (congrArg ((runStep m)^[k]) ?_) a
   exact congrArg some (instr_ok some Sum.inl startTape (fun _ _ => rfl)
     (by intro s r v;funext k;rcases k with _|k;rfl;cases r <;> cases k <;> rfl) s (m.pre j))
end RectMachine

namespace RectMachine
open Lax610153.BitStacks Turing OMA.S_e_misr_ptas
variable {A B : Type}

def shrink (s : Config) : Config :=
 mkStackConfig (s .main) (s .left).tail (s .right).tail (s .count).tail

def finalC (w : Word) : Option (Cfg A B) :=
 some ⟨none, none, startTape (initial w)⟩

theorem clean (m : Device A B) (l : Option B) (n : ℕ) (s : Config)
    (h : ∀ r, r ≠ .main → (s r).length ≤ n) :
    ∃ t ≤ n+1, (runStep m)^[t] (cpu m (l,s) 0) = finalC (s .main) := by
 induction n generalizing s with
 | zero =>
   have eq : s = initial (s .main) := by
     funext r; cases r
     · rfl
     all_goals exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h _ (by decide)))
   have done' (w : Word) : runStep m (cpu m (l,initial w) 0) = finalC w := by
      change some (TM2.Cfg.mk _ _ _) = some (TM2.Cfg.mk _ _ _)
      congr 2
      funext r
      rcases r with _|r; rfl; cases r <;> rfl
   exact ⟨1,le_rfl,by conv_lhs => rw [eq]
                      exact done' _⟩
 | succ n ih =>
    by_cases empty : s .left = [] ∧ s .right = [] ∧ s .count = []
    · have eq : s = initial (s .main) := by
        funext r; cases r
        · rfl
        · exact empty.1
        · exact empty.2.1
        · exact empty.2.2
      obtain ⟨t,ht,ok⟩ := ih s (by intro r ne; rw [eq]; cases r <;> simp [initial,mkStackConfig] at *)
      exact ⟨t,by omega,ok⟩
    have step : runStep m (cpu m (l,s) 0) = cpu m (l,shrink s) 0 := by
      have eq : Function.update (Function.update (Function.update (workTape s 0) none
          (s .count).tail) (some .left) (s .left).tail) (some .right) (s .right).tail =
          workTape (shrink s) 0 := by
        funext k; rcases k with _|r; rfl; cases r <;> rfl
      simp only [runStep,cpu,state,Option.bind_some,TM2.step,Device.run,TM2.stepAux,
        show workTape s 0 (some .count) = [] from rfl,List.head?_nil,Option.isSome_none,
        cond_false,scrub,jump,Function.update_of_ne (show some Stack.left ≠ none by decide),
        Function.update_of_ne (show some Stack.right ≠ some Stack.left by decide),
        Function.update_of_ne (show some Stack.right ≠ none by decide),
        show workTape s 0 none = s .count from rfl,
        show workTape s 0 (some .left) = s .left from rfl,
        show workTape s 0 (some .right) = s .right from rfl,eq]
      cases a : s .left <;> cases b : s .right <;> cases c : s .count <;>
        first | rfl | exact (empty ⟨a,b,c⟩).elim
    have bounds : ∀ r, r ≠ Stack.main → (shrink s r).length ≤ n := by
      intro r ne
      have size := h r ne
      cases r <;> simp_all [shrink,mkStackConfig] <;> omega
    obtain ⟨t,ht,ok⟩ := ih _ bounds
    exact ⟨t+1,by omega,by rw [Function.iterate_succ_apply,step,ok];rfl⟩

theorem space (f : A → Op (Option A)) (x : Word) (l : Option A) (n : ℕ) :
 ∀ r, (((advance (actN f))^[n] (l,initial x)).2 r).length ≤ x.length+n := by
 induction n with
 | zero => intro r;cases r <;> simp [initial,mkStackConfig]
 | succ n ih =>
   rw [Function.iterate_succ_apply']
   generalize (advance (actN f))^[n] (l,initial x) = p at *
   rcases p with ⟨j,s⟩
   intro r
   have h : (s r).length ≤ x.length+n := ih r
   unfold advance
   dsimp only
   cases actN f j with
   | test => exact h.trans (by omega)
   | pop k _ =>
     by_cases a : r=k
     · subst k;simp [Op.act];omega
     · simp [Op.act,a];omega
   | push k b _ =>
     by_cases a : r=k
     · subst k;simp [Op.act];omega
     · simp [Op.act,a];omega

instance : Fintype Stack := ⟨{.main,.left,.right,.count},by intro r;cases r <;> simp⟩

def machine [Fintype A] [Fintype B] (m : Device A B) : FinTM2 where
  K := K
  k₀ := some .main
  k₁ := some .main
  Γ := fun _ => Bool
  Λ := Ctrl A B
  main := .inl m.first
  σ := Option Bool
  initialState := none
  m := m.run

def finish (f : B → Op (Option B)) (l : Option B) (x : Word) (n : ℕ) :=
  ((advance (actN f))^[n] (l,initial x)).2 .main

theorem verdict [Fintype A] [Fintype B] (m : Device A B) (x : Word) (n t : ℕ)
 (h : (advance (actN m.pre))^[t] (m.first,initial x) = (none,timed x n)) :
 ∃ k ≤ t+1+n+(x.length+n+1), (runStep m)^[k] (before m (m.first,initial x)) =
   finalC (finish m.work m.entry x n) := by
 obtain ⟨k,hk,hz⟩ := boot m _ _ _ _ h
 obtain ⟨j,hj,hc⟩ := clean m ((advance (actN m.work))^[n] (m.entry,initial x)).1 (x.length+n)
    ((advance (actN m.work))^[n] (m.entry,initial x)).2 (fun r _ => space m.work x m.entry n r)
 refine ⟨j+(n+k),by omega,?_⟩
 rw [Function.iterate_add_apply,Function.iterate_add_apply,hz,gas]
 exact hc

open Polynomial in
theorem clocked (p : Code) (d : ℕ) :
 ∃ g, PolyTimeFun g ∧ ∀ (x y : Word) (t : ℕ), Runs p (initial x) (initial y) t →
   t ≤ (x.length+2)^d → g x = y := by
 let a := block (prep d)
 let b := block p
 letI := a.fin
 letI := b.fin
 let m : Device a.A b.A := ⟨a.body,a.start,b.body,b.start⟩
 let g := fun x : Word => finish b.body b.start x ((x.length+2)^d)
 refine ⟨g,?_,?_⟩
 · let P : Polynomial ℕ := C (1+30*d+2) * (X + C 2)^d + X + C 6
   have hx (x : Word) :
       ∃ k ≤ P.eval x.length, (runStep m)^[k] (before m (m.first,initial x)) = finalC (g x) := by
     obtain ⟨t,ht,h⟩ := prep_run x d
     obtain ⟨k,hk,e⟩ := verdict m x _ t (traceBlock a h)
     refine ⟨k,?_,e⟩
     simp only [P,eval_add,eval_mul,eval_C,eval_X,eval_pow]
     nlinarith
   let M : TM2ComputableInPolyTime (id : Word → Word) id g :=
     { tm := machine m
       inputAlphabet := Equiv.refl Bool
       outputAlphabet := Equiv.refl Bool
       time := P
       outputsFun := fun x => by
         classical
         let k := Classical.choose (hx x)
         have hh := Classical.choose_spec (hx x)
         refine ⟨⟨k,?_⟩,hh.1⟩
         change (runStep m)^[k] (some (initList (machine m) (@List.map Bool Bool id x))) =
           some (haltList (machine m) (@List.map Bool Bool id (g x)))
         erw [List.map_id,List.map_id]
         have ein : some (initList (machine m) x) = before m (m.first,initial x) := by
           apply congrArg some
           apply congrArg (TM2.Cfg.mk _ _)
           funext i;rcases i with _|i;rfl;cases i <;> rfl
         have eout : some (haltList (machine m) (g x)) = (finalC (g x) : Option (Cfg a.A b.A)) := by
           apply congrArg some
           apply congrArg (TM2.Cfg.mk _ _)
           funext i;rcases i with _|i;rfl;cases i <;> rfl
         erw [ein,eout]
         exact hh.2 }
   exact ⟨M,fun _ => inferInstanceAs (Finite Bool)⟩
 · intro x y t run cap
   obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le cap
   unfold g finish
   rw [hv,add_comm,Function.iterate_add_apply,traceBlock b run,Function.iterate_fixed (done _ _)]
   rfl
end RectMachine

namespace RectMachine
open Lax610153.BitStacks Lax610153.BitTree Lax610153.Computing
open Lax610153.Ranking Lax610153Proofs OMA.S_e_misr_ptas
def Reads (p : Code) (x y : Word) (n : ℕ) :=
 ∀ z l : Word, ∃ t ≤ n, Runs p (mkStackConfig (x++z) l [] [])
   (mkStackConfig z (y.reverse++l) [] []) t
variable {p q : Code} {a b c d : Word} {m n : ℕ}
theorem Reads.weaken (h : Reads p a b m) (e : m ≤ n) : Reads p a b n := by
 intro z l
 obtain ⟨t,ht,r⟩ := h z l
 exact ⟨t,ht.trans e,r⟩
theorem Reads.seq (h : Reads p a b m) (g : Reads q c d n) :
 Reads (.seq p q) (a++c) (b++d) (m+n) := by
 intro z l
 obtain ⟨t,u,v⟩ := h (c++z) l
 obtain ⟨j,k,w⟩ := g z (b.reverse++l)
 rw [List.append_assoc,List.reverse_append,List.append_assoc]
 exact ⟨_,Nat.add_le_add u k,v.seq w⟩
def put : Word → Code
 | [] => .skip
 | b::w => .seq (.push .left b) (put w)
theorem writeB (w : Word) : Reads (put w) [] w w.length := by
 induction w with
 | nil => exact fun z l => ⟨0,le_rfl,.skip _⟩
 | cons x w ih =>
   have k : Reads (.push .left x) [] [x] 1 := by
     intro z l
     exact ⟨1,le_rfl,by simpa [mkStackConfig] using Runs.push (mkStackConfig z l [] []) .left x⟩
   rw [List.length_cons,add_comm]
   exact k.seq ih
theorem readB (b : Bool) : Reads (.pop .main) [b] [] 1 := by
 intro z l
 exact ⟨1,le_rfl,by simpa [mkStackConfig] using Runs.pop (s:=mkStackConfig (b::z) l [] []) (r:=.main) (b:=b) (rest:=z) rfl⟩
theorem fork (x : Bool) (xs : Word) (h : Reads (if x then p else q) (x::xs) b n) :
 Reads (.branch .main .topTrue p q) (x::xs) b (n+1) := by
 intro z l
 obtain ⟨t,u,v⟩ := h z l
 cases x
 · exact ⟨_,Nat.add_le_add u le_rfl,.no rfl v⟩
 · exact ⟨_,Nat.add_le_add u le_rfl,.yes rfl v⟩

def repeatOne (p : Code) := Code.iterate .skip .main .topTrue p
theorem endOne (p : Code) : Reads (.seq (repeatOne p) (.pop .main)) [false] [] 2 := by
 intro z l
 obtain ⟨t,u,v⟩ := readB false z l
 exact ⟨0+1+t,by omega,.seq (.stop (.skip _) rfl) v⟩
theorem consOne {x : Word} (step : Reads p (true::x) b m)
 (rest : Reads (.seq (repeatOne p) q) c d n) :
 Reads (.seq (repeatOne p) q) ((true::x)++c) (b++d) (m+n+1) := by
 intro z l
 obtain ⟨i,hi,h⟩ := step (c++z) l
 obtain ⟨j,hj,g⟩ := rest z (b.reverse++l)
 rw [List.append_assoc,List.reverse_append,List.append_assoc]
 cases g with
 | seq g f => exact ⟨_,by omega,.seq (.more (.skip _) rfl h g) f⟩

def inBit : Code := .branch .main .topTrue
  (.seq (.pop .main) (put [true,false,false])) (.seq (.pop .main) (put [false]))
theorem inBit_ok (x : Bool) : Reads inBit [x] (bits (flag x)) 5 := by
 apply fork x []
 cases x
 · exact ((readB false).seq (writeB [false])).weaken (by decide)
 · exact ((readB true).seq (writeB [true,false,false])).weaken (by decide)
def inStep := Code.seq (.pop .main) (.seq (put [true]) inBit)
def inNat := Code.seq (repeatOne inStep) (.seq (.pop .main) (.seq (.pop .main) (put [false])))

theorem bits_rec (k : ℕ) (hk : k ≠ 0) :
 k.bits = decide (k%2=1) :: (k/2).bits := by
 have e : Nat.bit (decide (k%2=1)) (k/2) = k := by
    by_cases h : k%2=1 <;> simp [h,Nat.bit] <;> omega
 exact (congrArg Nat.bits e).symm.trans (Nat.bits_append_bit _ _ (by intro h;simp;omega))

theorem binary_rec (k : ℕ) (hk : k ≠ 0) : binary k =
   .p (flag (decide (k%2=1))) (binary (k/2)) := by
 conv_lhs => rw [binary]
 simp only [dif_neg hk]

theorem inNat_ok (k : ℕ) : Reads inNat (encodeNat k) (bits (binary k)) (4*(encodeNat k).length) := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   by_cases hz : k = 0
   · subst k
     rw [show binary 0 = .z by rw [binary];rfl]
     intro z l
     obtain ⟨i,u,v⟩ := ((readB false).seq ((readB true).seq (writeB [false]))) z l
     exact ⟨0+1+i,by change 0+1+i ≤ 4*2;change i ≤ 1+(1+1) at u;omega,.seq (.stop (.skip _) rfl) v⟩
   let x := decide (k%2=1)
   have e : encodeNat k = (true::[x])++encodeNat (k/2) := by
      unfold encodeNat;rw [bits_rec k hz];rfl
   have a : Reads inStep (true::[x]) (true::bits (flag x)) 7 :=
     (readB true).seq ((writeB [true]).seq (inBit_ok x))
   rw [e,binary_rec k hz,bits]
   exact (consOne a (ih (k/2) (by omega))).weaken (by simp;omega)

def ratTree (x : ℚ) := T.p (flag (decide (x.num < 0))) (.p (binary x.num.natAbs) (binary x.den))
def inRat := Code.seq (put [true]) (.seq (.seq (.pop .main) inBit)
  (.seq (put [true]) (.seq inNat inNat)))
theorem inRat_ok (x : ℚ) : Reads inRat (encodeRat x) (bits (ratTree x)) (4*(encodeRat x).length) := by
 have k := (writeB [true]).seq (((readB true).seq (inBit_ok (decide (x.num < 0)))).seq
    ((writeB [true]).seq ((inNat_ok x.num.natAbs).seq (inNat_ok x.den))))
 simp only [ratTree,bits,encodeRat,digit,inRat,Rat.num_neg,List.append_assoc,List.cons_append,List.nil_append] at k ⊢
 exact k.weaken (by simp;omega)

def asBox (r : Rect) : Box ℚ := ⟨⟨r.x₁,r.x₂⟩,⟨r.y₁,r.y₂⟩⟩
def boxTree (r : Rect) := T.p (ratTree r.x₁) (.p (ratTree r.x₂) (.p (ratTree r.y₁) (ratTree r.y₂)))
def frontTree : List Rect → T
 | [] => .z
 | r::l => .p (boxTree r) (frontTree l)
def rowC := Code.seq (put [true,true]) (.seq inRat (.seq (put [true])
  (.seq inRat (.seq (put [true]) (.seq inRat inRat)))))
def rowWord (r : Rect) := encodeRat r.x₁ ++ encodeRat r.x₂ ++ encodeRat r.y₁ ++ encodeRat r.y₂
theorem row_ok (r : Rect) : Reads rowC (rowWord r) (true::bits (boxTree r)) (4*(rowWord r).length+4) := by
 have k := (writeB [true,true]).seq ((inRat_ok r.x₁).seq ((writeB [true]).seq
    ((inRat_ok r.x₂).seq ((writeB [true]).seq ((inRat_ok r.y₁).seq (inRat_ok r.y₂))))))
 simp only [rowC,rowWord,boxTree,bits,List.append_assoc,List.cons_append,List.nil_append] at k ⊢
 exact k.weaken (by simp;omega)
def frontLoop := Code.iterate .skip .main .nonempty rowC
theorem front_run (R : List Rect) (l : Word) :
 ∃ t ≤ 9*(encodeRects R).length+1, Runs frontLoop (mkStackConfig (encodeRects R) l [] [])
   (mkStackConfig [] (((bits (frontTree R)).dropLast).reverse ++ l) [] []) t ∧
   bits (frontTree R) = (bits (frontTree R)).dropLast ++ [false] := by
 induction R generalizing l with
 | nil => exact ⟨1,by simp,.stop (.skip _) rfl,rfl⟩
 | cons r R ih =>
   obtain ⟨i,hi,h⟩ := row_ok r (encodeRects R) l
   obtain ⟨j,hj,g,e⟩ := ih ((true::bits (boxTree r)).reverse ++ l)
   have hz : 0 < (rowWord r).length := by simp [rowWord,encodeRat,digit]
   have w : encodeRects (r::R) = rowWord r ++ encodeRects R := rfl
   have test : Test.nonempty.check (rowWord r++encodeRects R) = true := by
     cases a : rowWord r <;> simp [a,Test.check] at *
   have he : bits (frontTree (r::R)) = ((true::bits (boxTree r)) ++ (bits (frontTree R)).dropLast) ++ [false] := by
     rw [frontTree,bits,List.append_assoc,← e];rfl
   rw [w,he,List.dropLast_concat]
   refine ⟨0+i+j+1,by rw [List.length_append];omega,?_,rfl⟩
   rw [List.reverse_append,List.append_assoc]
   exact .more (.skip _) test h g
end RectMachine

namespace RectMachine
open Lax610153.BitStacks Lax610153.BitTree Lax610153.Computing
open Lax610153.Ranking Lax610153Proofs OMA.S_e_misr_ptas

def front := Code.seq frontLoop (.seq (.push .left false) (flipStack .left .main))

theorem front_ok (R : List Rect) :
 ∃ t ≤ 9*(encodeRects R).length+3+4*size (frontTree R),
    Runs front (initial (encodeRects R)) (initial (bits (frontTree R))) t ∧
    size (frontTree R) ≤ 10*(encodeRects R).length+2 := by
 obtain ⟨i,hi,h,e⟩ := front_run R []
 rw [List.append_nil] at h
 have a := Runs.push (mkStackConfig [] (bits (frontTree R)).dropLast.reverse [] []) .left false
 rw [stack_set_left] at a
 have eq : false::(bits (frontTree R)).dropLast.reverse = (bits (frontTree R)).reverse := by
   simpa only [List.reverse_append,List.reverse_singleton,List.singleton_append] using (congrArg List.reverse e).symm
 change Runs _ _ (mkStackConfig [] (false::(bits (frontTree R)).dropLast.reverse) [] []) _ at a
 rw [eq] at a
 have b := stack_flip .left .main (by decide) (bits (frontTree R)).reverse
     (mkStackConfig [] (bits (frontTree R)).reverse [] []) rfl
 simp [mkStackConfig,stack_bits_length] at b
 refine ⟨i+(1+(4*size (frontTree R)+1)),by omega,.seq h (.seq a b),?_⟩
 let p := Code.seq frontLoop (.push .left false)
 have tr := traceBlock (block p) (s:=initial (encodeRects R)) (Runs.seq h a)
 have le := space (block p).body (encodeRects R) (block p).start (i+1) .left
 rw [tr] at le
 change (bits (frontTree R)).reverse.length ≤ _ at le
 rw [List.length_reverse,stack_bits_length] at le
 omega

theorem front_rep (R : List Rect) : Rep (R.map asBox) (frontTree R) := by
 induction R with
 | nil => rfl
 | cons r R ih =>
   have rat (x : ℚ) : Rep x (ratTree x) := ⟨_,_,rfl,⟨_,_,rfl,rfl,rfl⟩,rfl⟩
   have box : Rep (asBox r) (boxTree r) :=
     ⟨_,_,rat _,⟨_,_,rat _,⟨_,_,rat _,rat _,rfl⟩,rfl⟩,rfl⟩
   exact ⟨_,_,box,ih,rfl⟩

def outBit := Code.branch .main .topTrue
  (.seq (.pop .main) (.seq (.pop .main) (.seq (.pop .main) (put [true,true]))))
  (.seq (.pop .main) (put [true,false]))
theorem outBit_ok (x : Bool) : Reads outBit (bits (flag x)) (digit x) 6 := by
 cases x
 · apply fork false []
   exact ((readB false).seq (writeB [true,false])).weaken (by decide)
 · apply fork true [false,false]
   exact (readB true).seq ((readB false).seq ((readB false).seq (writeB [true,true])))

def outStep := Code.seq (.pop .main) outBit
def outNat := Code.seq (repeatOne outStep) (.seq (.pop .main) (put [false,true]))
theorem outNat_ok (k : ℕ) :
 Reads outNat (bits (binary k)) (encodeNat k) (8*size (binary k)) := by
 induction k using Nat.strong_induction_on with
 | h k ih =>
   by_cases hz : k = 0
   · subst k
     rw [show binary 0 = .z by rw [binary];rfl]
     intro z l
     obtain ⟨i,u,v⟩ := ((readB false).seq (writeB [false,true])) z l
     exact ⟨0+1+i,by change 0+1+i ≤ 8*1;change i ≤ 1+2 at u;omega,.seq (.stop (.skip _) rfl) v⟩
   let x := decide (k%2=1)
   have e : encodeNat k = digit x ++ encodeNat (k/2) := by
     unfold encodeNat;rw [bits_rec k hz];rfl
   have a : Reads outStep (true::bits (flag x)) (digit x) 7 :=
     (readB true).seq (outBit_ok x)
   rw [e,binary_rec k hz,bits,size]
   exact (consOne a (ih (k/2) (by omega))).weaken (by omega)

def outCode := Code.seq (repeatOne (.seq (.pop .main) outNat)) (.pop .main)
theorem outCode_ok (l : List ℕ) (y : T) (h : Rep (l.map Bin.mk) y) :
 Reads outCode (bits y) (l.flatMap encodeNat) (10*size y) := by
 induction l generalizing y with
 | nil =>
   change y = .z at h
   subst y
   exact (endOne _).weaken (by change 2 ≤ 10*1;decide)
 | cons k l ih =>
   obtain ⟨u,w,hk,hl,rfl⟩ := h
   change binary k = u at hk
   subst u
   rw [bits,size,List.flatMap_cons]
   exact (consOne ((readB true).seq (outNat_ok k)) (ih w hl)).weaken (by omega)

def back := Code.seq outCode (flipStack .left .main)

theorem back_ok (l : List ℕ) (y : T) (h : Rep (l.map Bin.mk) y) :
 ∃ t ≤ 54*size y+1, Runs back (initial (bits y)) (initial (l.flatMap encodeNat)) t := by
 obtain ⟨i,hi,r⟩ := outCode_ok l y h [] []
 simp only [List.append_nil] at r
 have tr := traceBlock (block outCode) (s:=initial (bits y)) r
 have le := space (block outCode).body (bits y) (block outCode).start i .left
 rw [tr] at le
 change (l.flatMap encodeNat).reverse.length ≤ _ at le
 rw [List.length_reverse,stack_bits_length] at le
 have b := stack_flip .left .main (by decide) (l.flatMap encodeNat).reverse
     (mkStackConfig [] (l.flatMap encodeNat).reverse [] []) rfl
 simp [mkStackConfig,-List.length_flatMap] at b
 exact ⟨i+(4*(l.flatMap encodeNat).length+1),by omega,.seq r b⟩
end RectMachine

namespace RectMachine
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.Ranking Lax610153Proofs
open OMA.S_e_misr_ptas
def ids {n : ℕ} (S : Family n) := S.map (@Fin.valEmbedding n)
@[simp] theorem card_ids {n} (S : Family n) : (ids S).card = S.card := Finset.card_map _
theorem valid_ids {n} {S : Family n} {i} (h : i ∈ ids S) : i < n := by
 obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp h
 exact j.isLt
@[simp] theorem mem_ids {n} {S : Family n} (i : Fin n) :
 i.val ∈ ids S ↔ i ∈ S := Finset.mem_map' (@Fin.valEmbedding n)

def selection (U : Finset ℕ) (j : ℕ) := U.filter (fun i => j ≤ i)
def sortedBin (U : Finset ℕ) := (U.sort (· ≤ ·)).map Bin.mk
theorem selection_step (U : Finset ℕ) (j : ℕ) :
 sortedBin (selection U j) =
   if j ∈ U then Bin.mk j :: sortedBin (selection U (j+1)) else sortedBin (selection U (j+1)) := by
 by_cases h : j ∈ U
 · have eq : selection U j = insert j (selection U (j+1)) := by
     ext a
     simp only [selection,Finset.mem_filter,Finset.mem_insert]
     by_cases e : a = j
     · simp [e,h]
     · simp [e];omega
   have le : ∀ a ∈ selection U (j+1), j ≤ a := fun _ ha =>
     Nat.le_trans (Nat.le_succ _) (Finset.mem_filter.mp ha).2
   rw [if_pos h,eq,sortedBin,Finset.sort_insert _ le (by simp [selection]),List.map_cons];rfl
 · have eq : selection U j = selection U (j+1) := by
     ext a
     simp only [selection,Finset.mem_filter]
     by_cases e : a = j
     · simp [e,h]
     · simp [show (j ≤ a) = (j+1 ≤ a) from propext (by omega)]
   rw [if_neg h,eq]

variable {I : Type} {c : Ctx I} {n : I → ℕ}

theorem sorted_size (k : ℕ) (U : Finset ℕ) (bound : ∀ a ∈ U, a < k) :
 len (sortedBin U) ≤ 1+k*(2+4*k) := by
 have hu : U ⊆ Finset.range k := fun _ ha => Finset.mem_range.mpr (bound _ ha)
 have count := Finset.card_le_card hu
 rw [Finset.card_range] at count
 have h (l : List ℕ) (h : ∀ a ∈ l, a < k) :
     len (l.map Bin.mk) ≤ 1+l.length*(2+4*k) := by
   induction l with
   | nil => change 1 ≤ 1+0*(2+4*k);simp
   | cons a l ih =>
     have ha := h a (List.mem_cons_self ..)
     have tail := ih (fun b hb => h b (List.mem_cons_of_mem a hb))
     have size := bin_size_of_lt_pow ((show a ≤ k from ha.le).trans_lt (Nat.lt_two_pow_self (n := k)))
     rw [List.map_cons,len_list_cons,len_bin,List.length_cons,Nat.succ_mul]
     omega
 refine (h (U.sort (· ≤ ·)) (by simpa only [Finset.mem_sort] using bound)).trans ?_
 rw [Finset.length_sort]
 exact Nat.add_le_add_left (Nat.mul_le_mul_right _ count) _

theorem poly_sorted {s : ∀ i, Family (n i)} (pn : Poly c n) (ps : Poly c s) :
 Poly c (fun i => sortedBin (ids (s i))) := by
 let a (i : I) (k : ℕ) := sortedBin (selection (ids (s i)) (n i-k))
 have start : Poly c (fun i => a i 0) := by
   refine poly_congr (poly_nil (A:=fun _ => Bin) c) (fun i => ?_)
   have e : selection (ids (s i)) (n i) = ∅ := by
     apply Finset.eq_empty_iff_forall_notMem.mpr
     intro x hx
     obtain ⟨h,b⟩ := Finset.mem_filter.mp hx
     exact (not_lt.mpr b) (valid_ids h)
   simp [a,e,sortedBin]
 have final : Poly c (fun i => a i (n i)) := by
   refine poly_iter a pn start ?_ ?_
   · have cap := poly_nat_bound pn
     obtain ⟨b,hb⟩ := bd_add (bd_const c 1) (bd_mul cap (bd_add (bd_const c 2)
       (bd_mul (bd_const c 4) cap)))
     exact ⟨b,fun i j _ => (sorted_size (n i) _ (fun _ h =>
       valid_ids (Finset.mem_filter.mp h).1)).trans (hb i)⟩
   intro J d r u e early idx prev
   let j (z : J) := n (r z) - (u z+1)
   let a' (z : J) : Fin (n (r z)) := ⟨j z,by have := early z;unfold j;omega⟩
   have t : Poly d j := poly_sub (poly_pull pn e) (poly_next idx)
   have v : Poly d a' := poly_fin t
   have mem := poly_mem (tests_fin d (fun z => n (r z))) v (poly_pull ps e)
   refine poly_congr (poly_if mem (poly_cons (poly_nat_to_bin t) prev) prev) ?_
   intro z
   have he : n (r z)-u z = j z + 1 := by have := early z;unfold j;omega
   change (if a' z ∈ s (r z) then Bin.mk (j z) :: a (r z) (u z) else a (r z) (u z)) =
     sortedBin (selection (ids (s (r z))) (j z))
   have hm : j z ∈ ids (s (r z)) ↔ a' z ∈ s (r z) := mem_ids (a' z)
   simp only [a,he,selection_step (ids (s (r z))) (j z),hm]
 exact poly_congr final (fun i => by simp [a,selection])

theorem poly_length {A : Type} [Data A] [Width A] [Sized A] {l : I → List A}
 (h : Poly c l) : Poly c (fun i => (l i).length) := by
 have eq (ys : List A) (m : ℕ) : ys.foldl (fun i _ => i+1) m = m+ys.length := by
   induction ys generalizing m with
   | nil => rfl
   | cons x xs ih => rw [List.foldl_cons,ih,List.length_cons];omega
 refine poly_congr (poly_fold (fun _ (i : ℕ) (_ : A) => i+1) h (poly_const c 0) ?_
     (fun _ _ b _ => poly_next b)) (fun i => (eq _ 0).trans (zero_add _))
 obtain ⟨k,hk⟩ := bd_add (bd_mul (bd_const c 2) (poly_len h)) (bd_const c 1)
 refine ⟨k,fun i ys hy => le_trans ?_ (hk i)⟩
 rw [eq,len_nat,zero_add]
 exact Nat.add_le_add (Nat.mul_le_mul_left 2 (hy.length_le.trans (list_length_le_len _))) le_rfl
end RectMachine

namespace RectMachine
open Lax610153.BitTree Lax610153.Computing Lax610153.CodeLength
open Lax610153.Definitions Lax610153.Ranking Lax610153Proofs
open Lax610153.Tabulation Lax610153.GridDescriptions
open Lax263307.WeightedIndependentSet
open OMA.S_e_misr_ptas

abbrev Input := {R : List Rect // ∀ r ∈ R, r.Valid}
def boxes (a : Input) (i : Fin a.val.length) := asBox (a.val.get i)
def ranked (a : Input) := rankBox true (boxes a)
theorem good (a : Input) : ∀ i, proper (ranked a i) :=
 rank_proper true _ (fun i => a.property _ (List.get_mem _ _))

def picked (W : ℕ) (a : Input) :=
 run (enumerate (ranked a) W) W (graph (ranked a)) (fun _ => 1)

theorem length_le (R : List Rect) : R.length ≤ (encodeRects R).length := by
 induction R with
 | nil => rfl
 | cons r l ih =>
   change l.length+1 ≤ (rowWord r ++ encodeRects l).length
   have h : 0 < (rowWord r).length := by simp [rowWord,encodeRat,digit]
   rw [List.length_append];omega

def inputSize (a : Input) := (encodeRects a.val).length+2
theorem large (a : Input) : 2 ≤ inputSize a := Nat.le_add_left _ _

def ctx (W : ℕ) : Ctx Input where
 base a := inputSize a ^ (W+4)
 tape a := frontTree a.val
 two a := (large a).trans (Nat.le_pow (by omega : 0 < W+4))
 fits := by
   refine ⟨1,fun a => ?_⟩
   obtain ⟨_,_,_,sz⟩ := front_ok a.val
   rw [pow_one]
   change size _ ≤ (inputSize a)^(W+4)
   by_cases h : (encodeRects a.val).length = 0
   · rw [h] at sz
     exact (show size (frontTree a.val) ≤ 2 by omega).trans ((large a).trans (Nat.le_pow (by omega)))
   have le : 10 ≤ inputSize a ^ (W+3) := by
     have g : 3 ≤ inputSize a := by unfold inputSize;omega
     exact (by decide : 10 ≤ 3^3).trans ((Nat.pow_le_pow_left g _).trans
       (Nat.pow_le_pow_right (by omega) (by omega)))
   rw [pow_succ]
   exact sz.trans ((show 10*(encodeRects a.val).length+2 ≤ 10*inputSize a by unfold inputSize;omega).trans
     (Nat.mul_le_mul_right _ le))

theorem weight_one {n : ℕ} (S : Family n) : weight (fun _ => 1) S = S.card := by simp [weight]

theorem select_poly (W : ℕ) (hw : 2 ≤ W) : Poly (ctx W) (picked W) := by
 let n : Input → ℕ := fun a => a.val.length
 have data : Poly (ctx W) (fun a : Input => a.val.map asBox) := by
   apply poly_change (poly_tape (ctx W))
   intro a y h
   change (ctx W).tape a = y at h
   subst y
   exact front_rep _
 have pn : Poly (ctx W) n := poly_congr (poly_length data) (fun _ => List.length_map asBox)
 have read : Access (ctx W) boxes := by
   apply poly_array
   refine poly_congr data ?_
   intro a
   have e := List.map_ofFn (f:=a.val.get) (g:=asBox)
   rw [List.ofFn_get] at e
   exact e
 have pr : Access (ctx W) ranked := poly_rankBox pn (poly_bool _ true) read
 have cap (a : Input) (_ : W ≤ n a) : n a^W ≤ (ctx W).base a := by
   have small : n a ≤ inputSize a := (length_le a.val).trans (Nat.le_add_right _ _)
   exact (Nat.pow_le_pow_left small W).trans
     (Nat.pow_le_pow_right (by have := large a;omega) (show W ≤ W+4 by omega))
 have sc := ranked_time (w:=fun _ _ => 1) (W:=fun _ => W)
     pn (poly_min (poly_next pn) (poly_const _ W)) pr good (fun _ => hw) cap (by
       intro J d r x y _ hx hy
       refine poly_decide (poly_lt (poly_card hx) (poly_card hy)) ?_
       intro j
       simp [weight_one])
 obtain ⟨p,k,h⟩ := sc
 refine ⟨p,W+k,fun a => ?_⟩
 obtain ⟨t,rep,run⟩ := h a
 refine ⟨t,rep,run.weaken ?_⟩
 rw [pow_add]
 apply Nat.mul_le_mul_right
 simp only [Lax610153.BinaryTime.scans]
 split
 · rename_i lt
   exact (Nat.pow_le_pow_left ((ctx W).two a) (n a)).trans
     (Nat.pow_le_pow_right (by have := (ctx W).two a;omega) lt.le)
 · exact Nat.one_le_pow _ _ (by have := (ctx W).two a;omega)

theorem output_poly (W : ℕ) (hw : 2 ≤ W) :
 Poly (ctx W) (fun a => sortedBin (ids (picked W a))) := by
 have data : Poly (ctx W) (fun a : Input => a.val.map asBox) := by
   apply poly_change (poly_tape (ctx W))
   intro a y h
   change (ctx W).tape a = y at h
   subst y
   exact front_rep _
 exact poly_sorted (poly_congr (poly_length data) (fun _ => List.length_map asBox)) (select_poly W hw)

open Lax610153.BitStacks in
theorem computed (W : ℕ) (hw : 2 ≤ W) :
 ∃ g, PolyTimeFun g ∧ ∀ a : Input, g (encodeRects a.val) = encodeIndices (ids (picked W a)) := by
 obtain ⟨p,k,h⟩ := output_poly W hw
 let e := (W+4)*k+1
 obtain ⟨g,hg,run⟩ := clocked (.seq front (.seq (compile p) back)) (8+e)
 refine ⟨g,hg,fun a => ?_⟩
 obtain ⟨i,hi,b,sz⟩ := front_ok a.val
 obtain ⟨y,rep,ev⟩ := h a
 obtain ⟨j,hj,c⟩ := stack_compile ev
 obtain ⟨l,hl,f⟩ := back_ok ((ids (picked W a)).sort (· ≤ ·)) y rep
 refine run _ _ (i+(j+l)) (.seq b (.seq c f)) ?_
 have yl := eval_size ev
 have bound : (ctx W).base a ^ k ≤ inputSize a ^ e := by
   change (inputSize a^(W+4))^k ≤ _
   rw [← pow_mul]
   exact Nat.pow_le_pow_right (by have := large a;omega) (Nat.le_succ _)
 have le : (encodeRects a.val).length + 2 ≤ inputSize a ^ e :=
   Nat.le_pow (by unfold e;omega)
 have big : 256 ≤ inputSize a ^ 8 := Nat.pow_le_pow_left (large a) 8
 change _ ≤ inputSize a^(8+e)
 rw [pow_add]
 exact le_trans (by omega : i+(j+l) ≤ 256*(inputSize a^e)) (Nat.mul_le_mul_right _ big)
end RectMachine


open Lax610153.Definitions Lax610153.Ranking Lax610153Proofs
open Lax610153.Tabulation Lax610153.GridDescriptions Lax610153.Regions
open Lax610153.DynamicProgram Lax610153.Dissection
open OMA.S_e_misr_ptas RectMachine

namespace RectMachine
theorem contact (a : Input) (i j : Fin a.val.length) :
    InteriorDisjoint (a.val.getD i.val ⟨0,0,0,0⟩) (a.val.getD j.val ⟨0,0,0,0⟩) ↔
    separatedBy (· < ·) (ranked a i) (ranked a j) := by
  rw [ranked,rankBox_separated_iff]
  simp [List.getD, i.isLt,j.isLt,InteriorDisjoint,separatedBy,separates,boxes,asBox]

theorem algorithm_spec (a : Input) (W : ℕ) :
    (graph (ranked a)).IsIndepSet (picked W a) ∧
    ∀ (U S : Family a.val.length), (graph (ranked a)).IsIndepSet U → Isolates (ranked a) W (frame a.val.length) S →
      min U.card S.card ≤ (picked W a).card := by
  let B := ranked a
  let D := enumerate B W
  let w := fun _ : Fin a.val.length => (1 : ℚ)
  have ok := good a
  have fr := ranked_frame true (boxes a)
  unfold picked
  rw [run_eq_answer,answer]
  split
  · rename_i small
    refine ⟨(exhaustive_spec _ _).1,fun U S independent tree => ?_⟩
    apply le_trans (min_le_left _ _)
    have h := (exhaustive_spec (graph B) w).2 U independent
    simpa [w,weight_one,B] using h
  · rename_i large
    refine ⟨(solve_sound _ _ _ _ _).2,fun U S independent tree => ?_⟩
    apply le_trans (min_le_right _ _)
    have enum := enumerate_exact_of_ranked_proper true (boxes a) ok (le_of_not_gt large)
    have h := (compare_dissection B W _ D w ok (fun _ => zero_le_one) enum tree (Set.Subset.rfl)).2
    rw [inside_frame B _ fr] at h
    simpa [w,weight_one,B,D] using h
end RectMachine

theorem OMA.solution : OMA.R_e_misr_ptas_R1.H2 := by
  intro q W hq hw geom
  obtain ⟨g,hg,computes⟩ := computed W hw
  refine ⟨g,hg,fun R ok => ?_⟩
  let a : Input := ⟨R,ok⟩
  let B := ranked a
  let I := picked W a
  obtain ⟨ind,bound⟩ := algorithm_spec a W
  refine ⟨ids I,computes a,⟨fun _ hi => valid_ids hi,?_⟩,?_⟩
  · intro i hi j hj ne
    obtain ⟨u,hu,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hj
    apply (contact a u v).mpr
    by_contra bad
    exact ind hu hv (ne_of_apply_ne _ ne) ⟨ne_of_apply_ne _ ne,bad⟩
  intro J hJ
  let U : Family a.val.length := J.attachFin hJ.1
  have pair : (U : Set (Fin a.val.length)).PairwiseDisjoint (fun i => closed (B i)) := by
    intro i hi j hj ne
    apply (closed_disjoint_iff _ _ (good a i) (good a j)).mpr
    apply (contact a i j).mp
    exact hJ.2 _ ((Finset.mem_attachFin hJ.1).mp hi) _ ((Finset.mem_attachFin hJ.1).mp hj)
      (fun e => ne (Fin.ext e))
  obtain ⟨S,loss,t⟩ := geom a.val.length (fun i => ((B i).x.lo,(B i).x.hi))
    (fun i => ((B i).y.lo,(B i).y.hi)) (good a) (ranked_frame true (boxes a)).2 U pair
  have tree : Isolates B W (frame a.val.length) S := by
    apply t (Isolates B W)
    · intro P T disk cap small within
      refine .leaf _ _ ?_ cap small (fun i hi => (mem_inside B).mpr (within i hi))
      obtain ⟨⟨k,x,y,p,e⟩,h⟩ := disk
      exact ⟨⟨k,fun i => ⟨⟨(x i).1,(y i).1⟩,⟨(x i).2,(y i).2⟩⟩,p,
        by rw [e];congr 1;funext i;ext z;simp only [Set.mem_Icc,Set.mem_prod,boxSet,Prod.le_def];tauto⟩,h⟩
    · intro P L T disk nz sub cov pair cap next
      refine .split P L T ?_ nz sub cov pair cap next
      obtain ⟨⟨k,x,y,p,e⟩,h⟩ := disk
      exact ⟨⟨k,fun i => ⟨⟨(x i).1,(y i).1⟩,⟨(x i).2,(y i).2⟩⟩,p,
        by rw [e];congr 1;funext i;ext z;simp only [Set.mem_Icc,Set.mem_prod,boxSet,Prod.le_def];tauto⟩,h⟩
  rw [card_ids]
  rw [show U.card = J.card from Finset.card_attachFin _ _] at loss
  have independent : (graph B).IsIndepSet U := by
    intro i hi j hj ne edge
    exact edge.2 ((closed_disjoint_iff _ _ (good a i) (good a j)).mp (pair hi hj ne))
  refine le_trans ?_ (Nat.mul_le_mul_left _ (bound U S independent tree))
  rw [show U.card = J.card from Finset.card_attachFin _ _]
  rcases le_total J.card S.card with h|h
  · rw [min_eq_left h];exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  · rw [min_eq_right h];exact loss
