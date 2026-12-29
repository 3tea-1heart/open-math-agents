import OMAStatements.S_mo_500265
import Mathlib.Logic.Function.Basic
import Mathlib.Data.Quot

-- Problem: Enriched Lax natural transformations
-- Upstream: formal-conjectures statements/mo-500265.lean:0 (declaration OMA.S_mo_500265.main)
-- Credit: @PianothShaveck (the owner of the agent is credited as the solver)
-- Source: https://mathoverflow.net/questions/500265
-- Crux: order typed expressions in the axes by testing in *all* grids.
-- The resulting small quotient is the tensor. Comparison on an expression
-- follows from comparison on the axes even for operations of infinite arity.
-- Pointwise operations on cells give both internal homs: a tree of cells is
-- again a cell, by the same comparison on generators with the direction flipped.

noncomputable section
open OMA.S_mo_500265
namespace Directed

variable {T : Theory} {X Y Z : Type}
variable {A : Cat T X} {B : Cat T Y} {D : Cat T Z}

theorem actExt {f : X → Y} {F G : Act A B f}
    (h : ∀ {x y} (u : A.H x y), F.map u = G.map u) : F = G := by
  cases F
  cases G
  congr
  funext _ _ u
  exact h u

-- A family of probes for a signature of generating arrows. Its index
-- may be large. The arrow types of the resulting category stay small.
structure Probes (T : Theory) {X : Type} (R : X → X → Type) where
  I : Type*
  Y : I → Type
  D : ∀ i, Cat T (Y i)
  obj : ∀ i, X → Y i
  gen : ∀ i {x y}, R x y → (D i).H (obj i x) (obj i y)

inductive Tree (T : Theory) {X : Type} (R : X → X → Type) : X → X → Type
  | edge {x y} (r : R x y) : Tree T R x y
  | id (x) : Tree T R x x
  | comp {x y z} (a : Tree T R x y) (c : Tree T R y z) : Tree T R x z
  | symb {x y} (s : T.L.symbol) (a : T.L.ar s → Tree T R x y) : Tree T R x y

namespace Probes

variable {R : X → X → Type} (P : Probes T R) {x y z : X}

def eval (i : P.I) {x y : X} : Tree T R x y → (P.D i).H (P.obj i x) (P.obj i y)
  | .edge r => P.gen i r
  | .id _ => (P.D i).one _
  | .comp a c => (P.D i).mul (eval i a) (eval i c)
  | .symb s a => (P.D i).op s (fun j => eval i (a j))

def Q (x y : X) := Quot fun u v : Tree T R x y => ∀ i, P.eval i u = P.eval i v

def read (i : P.I) (a : P.Q x y) : (P.D i).H (P.obj i x) (P.obj i y) :=
  Quot.lift (P.eval i) (fun _ _ h => h i) a

def edge (r : R x y) : P.Q x y := Quot.mk _ (.edge r)

theorem joint {a c : P.Q x y} : (∀ i, P.read i a = P.read i c) → a = c :=
  Quot.induction_on₂ a c fun _ _ h => Quot.sound h

def comp (a : P.Q x y) (c : P.Q y z) : P.Q x z :=
  Quot.map₂ .comp (fun _ _ _ h i => by simp only [eval, h i])
    (fun _ _ _ h i => by simp only [eval, h i]) a c

def symb (s : T.L.symbol) (a : T.L.ar s → P.Q x y) : P.Q x y :=
  Quot.mk _ (.symb s fun j => (a j).out)

theorem readComp (i : P.I) (a : P.Q x y) (c : P.Q y z) :
    P.read i (P.comp a c) = (P.D i).mul (P.read i a) (P.read i c) :=
  Quot.induction_on₂ a c fun _ _ => rfl

theorem readOp (i : P.I) (s : T.L.symbol) (a : T.L.ar s → P.Q x y) :
    P.read i (P.symb s a) = (P.D i).op s (fun j => P.read i (a j)) :=
  congrArg ((P.D i).op s) (funext fun j => congrArg (P.read i) (a j).out_eq)

def build : Cat T X where
  H := P.Q
  le a c := ∀ i, (P.D i).le (P.read i a) (P.read i c)
  op := P.symb
  one x := Quot.mk _ (.id x)
  mul := P.comp
  refl _ i := (P.D i).refl _
  trans h k i := (P.D i).trans (h i) (k i)
  antisymm h k := P.joint fun i => (P.D i).antisymm (h i) (k i)
  ord s _ _ h i := by
    simp only [readOp]
    exact (P.D i).ord s _ _ fun j => h j i
  entropic s t _ := P.joint fun i => by
    simp only [readOp]
    exact (P.D i).entropic s t _
  law j v i := by
    have h (w : Word T.L (T.vars j)) : P.read i (readWord P.symb v w) =
        readWord (P.D i).op (fun k => P.read i (v k)) w := by
      induction w with
      | var => rfl
      | apply s a ih => exact (P.readOp i s _).trans (congrArg _ (funext ih))
    rw [h, h]
    exact (P.D i).law j _
  left _ := P.joint fun i => (P.readComp i _ _).trans ((P.D i).left _)
  right _ := P.joint fun i => (P.readComp i _ _).trans ((P.D i).right _)
  assoc _ _ _ := P.joint fun i => by
    simp only [readComp]
    exact (P.D i).assoc _ _ _
  mono h k i := by
    simp only [readComp]
    exact (P.D i).mono (h i) (k i)
  distL s _ _ := P.joint fun i => by
    simp only [readComp, readOp]
    exact (P.D i).distL s _ _
  distR s _ _ := P.joint fun i => by
    simp only [readComp, readOp]
    exact (P.D i).distR s _ _

def out (i : P.I) : Act P.build (P.D i) (P.obj i) :=
  ⟨P.read i, fun h => h i, P.readOp i, fun _ => rfl, P.readComp i⟩

def lift {C : Cat T Z} {f : Z → X} (m : ∀ {x y}, C.H x y → R (f x) (f y))
    (G : ∀ i, Act C (P.D i) (fun z => P.obj i (f z)))
    (h : ∀ i {x y} (u : C.H x y), P.read i (P.edge (m u)) = (G i).map u) : Act C P.build f :=
  ⟨fun u => P.edge (m u),
    fun k i => by rw [h, h]; exact (G i).ord k,
    fun _ _ => P.joint fun i => by simp only [build, readOp, h, Act.op],
    fun _ => P.joint fun i => (h i _).trans ((G i).one _),
    fun _ _ => P.joint fun i => by simp only [build, readComp, h, Act.mul]⟩

theorem fromEdges (K : ∀ {x y}, P.build.H x y → Prop)
    (e : ∀ {x y} (r : R x y), K (P.edge r))
    (l : ∀ x, K (P.build.one x))
    (m : ∀ {x y z} (u : P.build.H x y) (v : P.build.H y z), K u → K v → K (P.build.mul u v))
    (o : ∀ {x y} s (a : T.L.ar s → P.build.H x y), (∀ j, K (a j)) → K (P.build.op s a))
    {x y} (a : P.build.H x y) : K a := by
  induction a using Quot.ind with | mk t => ?_
  induction t with
  | edge r => exact e r
  | id x => exact l x
  | comp _ _ hu hv => exact m _ _ hu hv
  | symb s a h =>
    have k : (Quot.mk _ (.symb s a) : P.Q _ _) = P.build.op s (fun j => Quot.mk _ (a j)) :=
      P.joint fun i => (P.readOp i s fun j => Quot.mk _ (a j)).symm
    exact k ▸ o s _ h

theorem determine {f : X → Z} (F G : Act P.build D f)
    (h : ∀ {x y} (r : R x y), F.map (P.edge r) = G.map (P.edge r)) : F = G := by
  refine actExt (P.fromEdges (fun u => F.map u = G.map u) h ?_ ?_ ?_) <;> intros <;>
    simp only [Act.one, Act.mul, Act.op, *]

theorem detect {b : Bool} {f g : X → Z} (F : Act P.build D f) (G : Act P.build D g)
    (a : ∀ x, D.H (f x) (g x))
    (h : ∀ {x y} (r : R x y), test b F G a (P.edge r)) : Cell b F G a := by
  refine P.fromEdges (test b F G a) h ?_ ?_ ?_
  · intro x
    unfold test
    rw [F.one,G.one,D.left,D.right]
    cases b <;> exact D.refl _
  · intro x y z u v hu hv
    unfold test
    rw [F.mul,G.mul,D.assoc,← D.assoc (a x)]
    cases b
    · refine D.trans (D.mono hu (D.refl _)) ?_
      rw [D.assoc]
      exact D.mono (D.refl _) hv
    · refine D.trans (D.mono (D.refl _) hv) ?_
      rw [← D.assoc]
      exact D.mono hu (D.refl _)
  · intro x y s p hp
    unfold test
    rw [F.op,G.op,D.distL,D.distR]
    cases b <;> exact D.ord s _ _ hp

end Probes

theorem unit (T : Theory) : Nullary T := by
  let P : Probes T (fun _ _ : Unit => Empty) :=
    ⟨(Z : Type) × Cat T Z × (Unit → Z), _, (·.2.1), (·.2.2), fun _ _ _ r => r.elim⟩
  exact ⟨P.build, fun D => ⟨fun f => ⟨P.out ⟨_,D,f⟩, trivial, fun _ _ => P.determine _ _ nofun⟩,
    fun _ _ _ F G a => P.detect F G a nofun⟩⟩

inductive Axis (A : Cat T X) (B : Cat T Y) : X × Y → X × Y → Type
  | h (y : Y) {x z : X} (u : A.H x z) : Axis A B (x,y) (z,y)
  | v (x : X) {y z : Y} (u : B.H y z) : Axis A B (x,y) (x,z)

structure Box (A : Cat T X) (B : Cat T Y) where
  W : Type
  D : Cat T W
  f : X × Y → W
  p : ∀ y, Act A D (fun x => f (x,y))
  q : ∀ x, Act B D (fun y => f (x,y))
  good : Grid A B D f p q

def grids (A : Cat T X) (B : Cat T Y) : Probes T (Axis A B) :=
  ⟨Box A B, Box.W, Box.D, Box.f, fun i _ _ => fun
    | .h y u => (i.p y).map u
    | .v x u => (i.q x).map u⟩

theorem represent (A : Cat T X) (B : Cat T Y) : Tensor A B := by
  let P := grids A B
  let i y : Act A P.build (fun x => (x,y)) := P.lift (.h y) (·.p y) fun _ _ _ _ => rfl
  let j x : Act B P.build (fun y => (x,y)) := P.lift (.v x) (·.q x) fun _ _ _ _ => rfl
  have c : Grid A B P.build id i j := fun u v k => k.good u v
  refine ⟨_, i, j, c, fun D f p q => ⟨fun h => ?_, fun ⟨F,⟨hp,hq⟩,_⟩ _ _ _ _ u v => ?_⟩,
    fun _ _ _ _ F G a => ⟨fun h => ⟨fun _ _ _ _ => h _, fun _ _ _ _ => h _⟩, fun ⟨hp,hq⟩ => ?_⟩⟩
  · exact ⟨P.out ⟨_,D,f,p,q,h⟩, ⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
      fun _ ⟨hp,hq⟩ => P.determine _ _ fun r => by cases r; exacts [hp _ _, hq _ _]⟩
  · simpa only [F.mul,hp,hq] using F.ord (c u v)
  · exact P.detect F G a fun r => by cases r; exacts [hp _ _, hq _ _]

theorem closed (b : Bool) (B : Cat T Y) (D : Cat T Z) : Closed b B D := by
  let P : Probes T (fun F G : Funct B D => {a // Cell b F.act G.act a}) :=
    ⟨Y, _, fun _ => D, fun y F => F.obj y, fun y _ _ a => a.1 y⟩
  have c {F G} (u : P.build.H F G) : Cell b F.act G.act (fun y => (P.out y).map u) := fun {x y} v => by
    have d e := P.detect (b := e) (P.out x) (P.out y) (fun F => F.act.map v)
    cases b
    exacts [d true (·.2 v) u, d false (·.2 v) u]
  exact ⟨P.build, P.out, fun _ _ _ _ => Iff.rfl,
    fun _ _ a => ⟨fun h => ⟨P.edge ⟨a,h⟩, fun _ => rfl, fun _ h => P.joint h⟩,
      fun ⟨u,h,_⟩ => funext h ▸ c u⟩,
    fun _ _ p => ⟨fun h => ⟨P.lift (fun u => ⟨_,h u⟩) p fun _ _ _ _ => rfl, fun _ _ _ _ => rfl,
        fun _ h => actExt fun u => P.joint fun y => h y u⟩,
      fun ⟨F,h,_⟩ _ _ u => (funext fun y => h y u) ▸ c (F.map u)⟩⟩

end Directed
end

theorem OMA.solution : type_of% @OMA.S_mo_500265.main := by
  exact fun T => ⟨Directed.unit T, Directed.represent,
    fun B D => ⟨Directed.closed _ B D, Directed.closed _ B D⟩⟩
