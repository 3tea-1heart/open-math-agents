-- Credit: @longvvy
import OMAReductions.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1

/-!
# Cubic polyhedral graphs of girth at least five, up to 36 vertices

The dual triangles correspond to vertices of the given graph. Delete one
triangle, then decompose the remaining disk by removing a boundary triangle
or splitting at a chord. At each boundary corner retain a lower bound on
the number of triangles still needed there. Every interior corner needs at
least five. When there are more than thirty vertices, we start at a corner
of degree at least seven or at two corners of degree at least six.

* The finite check is in Prism.Census. A piece stores the row of the inner
  endpoint of each cut edge and a bit matrix of certified adjacencies.
  The search under Suggest supplies proposed tours via eval%. All the
  entries produced by casesFor are checked in the kernel by inspectAll.
* The planar dual construction and the disk lemmas are shared with H1.
  Girth.bound supplies the new local constraint. Rep.splice and Rep.attach
  justify the two operations on pieces. Girth.coverage proves completeness
  for an arbitrary disk in the required class.
* Ready.pass and realize turn a checked tour into a Hamiltonian cycle.
  Plane.win selects the starting triangle and applies this construction.

The enumeration may overcount. For each input graph it supplies at least
one labeled piece whose recorded edges occur in the graph. A tour using
these edges suffices, so the matrix may omit other adjacencies.
-/

namespace Prism.Census

/-! Both boundary words start in the least significant bits. A demand uses
three bits and a row index uses six. The matrix has stride 36. -/
def push (w x y : ℕ) := Nat.add x (Nat.shiftLeft y w)
def unit (w : ℕ) := Nat.shiftLeft 1 w
def mask (w : ℕ) := Nat.sub (unit w) 1
def low (w x : ℕ) := Nat.land x (mask w)
def high (w x : ℕ) := Nat.shiftRight x w
def get (w x i : ℕ) := low w (high (Nat.mul w i) x)
def turn (w b k x : ℕ) :=
  let t := Nat.mul w k
  push (Nat.mul w (Nat.sub b k)) (high t x) (low t x)
def force {α : Type} (f : ℕ → α) (x : ℕ) : α :=
  Nat.casesOn (motive := fun _ => α) x (f 0) (fun i => f i.succ)
def paste {α : Type} (x y : List α) :=
  List.rec (motive := fun _ => List α) y (fun a _ t => a :: t) x
def each {α β : Type} (f : α → β) (x : List α) :=
  List.rec (motive := fun _ => List β) [] (fun a _ t => f a :: t) x
def collect {α : Type} (n : ℕ) (f : ℕ → List α) :=
  Nat.rec (motive := fun _ => List α) [] (fun i t => paste (f i) t) n
def pairs {α : Type} (x y : List α) (f : α → α → α) :=
  List.rec (motive := fun _ => List α) [] (fun a _ t => paste (each (f a) y) t) x
def cart {α : Type} (x y : List α) (f : α → α → α) :=
  List.casesOn (motive := fun _ => List α) x [] (fun _ _ =>
    List.casesOn (motive := fun _ => List α) y [] (fun _ _ => pairs x y f))

/-! A labeled piece has a word of ports and a matrix of edges. -/
structure Piece where
  rim : ℕ
  mat : ℕ

def tip : Piece := ⟨0,0⟩
def pos (x y : ℕ) := Nat.add (Nat.mul 36 x) y
def wire (x y : ℕ) := Nat.lor (unit (pos x y)) (unit (pos y x))
/-- Glue the last port of the first piece to the first port of the second.
Moving row and column indices by n moves the bits by 37*n positions. -/
def join (p q n : ℕ) (u v : Piece) : Piece :=
  let a := Nat.mul 6 (Nat.succ p)
  let b := Nat.mul 6 (Nat.sub q 1)
  let offset := Nat.mul n (Nat.div (mask b) 63)
  let r := push a (low a u.rim) (Nat.add (high 6 v.rim) offset)
  let l := Nat.lor u.mat (Nat.shiftLeft v.mat (Nat.mul 37 n))
  ⟨r, Nat.lor l (wire (high a u.rim) (Nat.add n (low 6 v.rim)))⟩

/-- Restore row n at the two end ports, put its free port first, and
undo the rotation that selected the boundary edge. -/
def cap (b n k : ℕ) (u : Piece) : Piece :=
  let r := push 6 n (low (Nat.mul 6 (Nat.sub b 1)) (high 6 u.rim))
  ⟨turn 6 b (Nat.sub b k) r,
   Nat.lor u.mat (Nat.lor (wire n (low 6 u.rim)) (wire n (high (Nat.mul 6 b) u.rim)))⟩
def sealPiece (n : ℕ) (u : Piece) :=
  Nat.lor u.mat (Nat.lor (wire n (low 6 u.rim))
    (Nat.lor (wire n (get 6 u.rim 1)) (wire n (high 12 u.rim))))

def liftWord (b : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ f x => push 3 (Nat.max 2 (low 3 x)) (f (high 3 x))) b
def score (b d k : ℕ) :=
  let x := get 3 d k
  let y := get 3 d (Nat.mod (Nat.succ k) b)
  Nat.add (Nat.mul 8 (Nat.add x y)) x
/-- Prefer an edge whose two endpoints have high demand. Completeness
uses only the bound on the resulting rotation. -/
def pivot (b d : ℕ) :=
  Nat.mod (Nat.rec (motive := fun _ => ℕ) 0 (fun k i =>
    cond (Nat.ble (score b d k) (score b d i)) i k) b) b
def dec (d : ℕ) := push 3 (Nat.sub (low 3 d) 1) (high 3 d)
def popWord (b d : ℕ) :=
  push (Nat.mul 3 b) (push 3 4 (dec (high 3 d))) (Nat.sub (low 3 d) 1)
def peelWord (d : ℕ) :=
  push 3 (Nat.sub (low 3 d) 1) (dec (high 6 d))
def lWord (d p a c : ℕ) :=
  let k := Nat.mul 3 p
  push 3 a (push k (low k (high 3 d)) c)
def rWord (d p e : ℕ) :=
  push 3 1 (push 3 e (high (Nat.mul 3 (Nat.add p 2)) d))

structure Level where
  run : ℕ → ℕ → List Piece
abbrev Shelf := ℕ → Level
def ask (s : Shelf) (n b d : ℕ) :=
  force (fun j => force ((s n).run j) d) b
def solidAt (s : Shelf) (n b d k : ℕ) :=
  let t := ask s (Nat.sub n 1) (Nat.succ b) (popWord b (turn 3 b k d))
  each (cap b (Nat.sub n 1) k) t
def solid (s : Shelf) (n b d : ℕ) :=
  cond (Nat.beq n 1)
    (cond (Nat.beq b 3 && Nat.ble (low 3 d) 1 && Nat.ble (get 3 d 1) 1 &&
      Nat.ble (high 6 d) 1) [tip] [])
    (cond (Nat.ble (Nat.add n 2) b) []
      (force (fun w => force (solidAt s n b w) (pivot b w)) (liftWord b d)))
def peel (s : Shelf) (n b d : ℕ) :=
  cond (Nat.ble (get 3 d 1) 1)
    (each (join 1 (Nat.sub b 1) 1 tip)
      (ask s (Nat.sub n 1) (Nat.sub b 1) (peelWord d))) []

def combine (s : Shelf) (n b d p j a c e : ℕ) :=
  let l := Nat.add p (Nat.mul 2 j)
  let r := Nat.sub n l
  let q := Nat.sub b p
  let x := solid s l (Nat.add p 2) (lWord d p a c)
  let y := ask s r q (rWord d p e)
  cond (Nat.ble l r) (cart x y (join p q l)) (cart y x (fun v u => join p q l u v))
/-- The chord cuts off a solid piece with p intermediate boundary corners
and j interior corners. A singleton on the right contributes one at each
shared corner. Otherwise the left piece contributes at least two. For
demand at least four at the far end, either the right contributes at least
two or the left contributes at least three. -/
def splitAt (s : Shelf) (n b d p j : ℕ) :=
  let z := get 3 d (Nat.succ p)
  let f := combine s n b d p j
  cond (Nat.beq n (Nat.succ (Nat.add p (Nat.mul 2 j))))
    (f (Nat.sub (low 3 d) 1) (Nat.sub z 1) 1)
    (cond (Nat.ble 4 z) (paste (f 2 2 2) (f 2 3 1)) (f 2 2 1))
def expand (s : Shelf) (n b d : ℕ) :=
  paste (solid s n b d) (cond (Nat.ble 4 b)
    (paste (peel s n b d)
      (collect (Nat.sub b 3) fun p =>
        collect (Nat.div (Nat.sub (Nat.add n 2) b) 2) fun j =>
          splitAt s n b d (Nat.succ p) (Nat.succ j))) [])
/-- At level m we can query all smaller orders. -/
def shelves : ℕ → Shelf :=
  Nat.rec (motive := fun _ => Shelf) (fun _ => ⟨fun _ _ => []⟩)
    (fun m s j => cond (Nat.beq j m) ⟨expand s m⟩ (s j))
def casesFor (n d : ℕ) := ask (shelves (Nat.succ n)) n 3 d

def full (n f : ℕ) := Nat.beq (mask n) f
def covers (n w : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i u => Nat.lor u (unit (get 6 w i))) n
def travel (n a w : ℕ) :=
  Nat.rec (motive := fun _ => Bool) true (fun i t =>
    cond (Nat.beq (low 1 (high (pos (get 6 w i) (get 6 w (Nat.succ i))) a)) 1) t false) n
def passes (n a c : ℕ) :=
  let w := Nat.shiftLeft c 6
  Nat.beq (get 6 w n) 0 && full n (covers n w) && travel n a w

end Prism.Census

namespace Prism.Census

def inspectAll (n : ℕ) (xs : List Piece) : ℕ → Bool :=
  let w := Nat.mul 6 n
  List.rec (motive := fun _ => ℕ → Bool) (fun _ => true)
    (fun u _ f z =>
      cond (passes (Nat.succ n) (sealPiece n u) (low w z)) (f (high w z)) false) xs

/-! Constructing suggestions. These routines are not used in the correctness
argument. Each result is passed to inspectAll, including when the search
returns no answer. -/
namespace Suggest

def neighbors (a i : ℕ) := get 36 a i
def forced (a u j : ℕ) : Bool :=
  let t := (neighbors a j) &&& (u ||| 1)
  (t &&& (t - 1)) == 0

/-- Search from row i with k unused rows in mask u. The starting row
is zero. Give priority to a neighbor that would otherwise be stranded. -/
def search (a : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, i, _ => if (neighbors a i &&& 1) == 1 then some 0 else none
  | k+1, i, u =>
    let m := neighbors a i &&& u
    if m == 0 then none else
    let x := m.log2
    let t := m - unit x
    let y := t.log2
    let swap := t != 0 && forced a u y
    let p := if swap then y else x
    let q := if swap then x else y
    match search a k p (u - unit p) with
    | some r => some (push 6 p r)
    | none =>
      if t == 0 || forced a u p then none
      else (search a k q (u - unit q)).map (push 6 q)

def witnesses (n : ℕ) (xs : List Piece) : ℕ :=
  xs.foldr (fun u z =>
    let c := (search (sealPiece n u) n 0 (mask (n+1) - 1)).getD 0
    push (6*n) c z) 0
end Suggest
end Prism.Census

namespace Prism.Census.Suggest
abbrev Cache := Std.HashMap (ℕ × ℕ × ℕ) (List Piece)
abbrev Query := ℕ → ℕ → ℕ → StateM Cache (List Piece)

def solids (next : Query) (n b d : ℕ) : StateM Cache (List Piece) := do
  if n == 1 then return solid (shelves 0) n b d
  if n+2 ≤ b then return []
  let x := liftWord b d
  let k := pivot b x
  let ys ← next (n-1) (b+1) (popWord b (turn 3 b k x))
  return ys.map (cap b (n-1) k)

def glue (next : Query) (n b d p j a c e : ℕ) : StateM Cache (List Piece) := do
  let l := p + 2*j
  let r := n-l
  let q := b-p
  let left := solids next l (p+2) (lWord d p a c)
  let right := next r q (rWord d p e)
  if l ≤ r then
    let us ← left
    if us.isEmpty then return []
    let vs ← right
    return us.flatMap fun u => vs.map (join p q l u)
  else
    let vs ← right
    if vs.isEmpty then return []
    let us ← left
    return vs.flatMap fun v => us.map (fun u => join p q l u v)

def enumerate : ℕ → Query
  | 0 => fun _ _ _ => pure []
  | k+1 => fun n b d => do
    if let some xs := (← getThe Cache)[(n,b,d)]? then return xs
    let next := enumerate k
    let mut xs ← solids next n b d
    if b ≥ 4 then
      if get 3 d 1 ≤ 1 then
        xs := xs ++ (← next (n-1) (b-1) (peelWord d)).map (join 1 (b-1) 1 tip)
      for p in (List.range (b-3)).reverse do
        for j in (List.range ((n+2-b)/2)).reverse do
          let f := glue next n b d (p+1) (j+1)
          let z := get 3 d (p+2)
          if n == p+1+2*(j+1)+1 then
            xs := xs ++ (← f (low 3 d - 1) (z-1) 1)
          else if z ≥ 4 then
            xs := xs ++ (← f 2 2 2) ++ (← f 2 3 1)
          else
            xs := xs ++ (← f 2 2 1)
    modify fun h => h.insert (n,b,d) xs
    return xs

def give (n d : ℕ) := witnesses n ((enumerate n n 3 d).run' ∅)
end Prism.Census.Suggest

namespace Prism.Census

def Ready (n d : ℕ) : Prop := ∃ c, inspectAll n (casesFor n d) c = true

/-! One primal vertex has been put aside. The three words encode respectively
[4,4,4], [6,4,4] and [5,5,4]. Each entry in each list must pass the test. -/

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem ordinary (m : ℕ) (lo : 5 ≤ m) (hi : m ≤ 15) : Ready (2*m-1) 292 := by
  interval_cases m
  · exact ⟨eval% Suggest.give 9 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 11 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 13 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 15 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 17 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 19 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 21 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 23 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 25 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 27 292, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 29 292, by decide +kernel⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem longFace (m : ℕ) (lo : 16 ≤ m) (hi : m ≤ 18) : Ready (2*m-1) 294 := by
  interval_cases m
  · exact ⟨eval% Suggest.give 31 294, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 33 294, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 35 294, by decide +kernel⟩

set_option maxHeartbeats 500000000 in
set_option maxRecDepth 150000 in
theorem twoFaces (m : ℕ) (lo : 16 ≤ m) (hi : m ≤ 18) : Ready (2*m-1) 301 := by
  interval_cases m
  · exact ⟨eval% Suggest.give 31 301, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 33 301, by decide +kernel⟩
  · exact ⟨eval% Suggest.give 35 301, by decide +kernel⟩

end Prism.Census

/-!
The network / lattice-minor construction below is extracted and adapted from
proofs/wp-barnette-s-conjecture.lean, the port by @my-other-github-account of
OpenAI's proof (openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0).
We use the planar duality construction and the disk counting lemmas.
-/
namespace OAI

namespace Barnette

universe u

/-- A topological plane drawing of a simple graph, with no crossings. -/
structure PlaneEmbedding {V : Type u} (G : SimpleGraph V) where
  point : V → ℝ × ℝ
  point_injective : Function.Injective point
  arc : ∀ (v w : V), G.Adj v w → Path (point v) (point w)
  arc_injective : ∀ (v w : V) (h : G.Adj v w),
    Function.Injective (arc v w h)
  arc_reverse : ∀ (v w : V) (h : G.Adj v w),
    arc w v h.symm = (arc v w h).symm
  arc_avoids_vertices : ∀ (v w : V) (h : G.Adj v w)
    (t : unitInterval) (z : V),
    arc v w h t = point z →
      (t = 0 ∧ z = v) ∨ (t = 1 ∧ z = w)
  interiors_disjoint : ∀ (v w x y : V) (h : G.Adj v w) (k : G.Adj x y)
    (t s : unitInterval),
    t ≠ 0 → t ≠ 1 → s ≠ 0 → s ≠ 1 →
    arc v w h t = arc x y k s →
      (v = x ∧ w = y) ∨ (v = y ∧ w = x)

/-- Planarity means existence of a crossing-free topological plane embedding. -/
def Planar {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (PlaneEmbedding G)

/-- Deleting any set of at most two vertices leaves a connected graph of order at least two. -/
def ThreeVertexConnected {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card ≤ 2 → (G.induce {v | v ∉ S}).Connected

end Barnette

end OAI

namespace OAI

/-! Oriented finite networks, cycle and cut spaces, and graph realization. -/

namespace Barnette

structure Network (V E : Type*) where
  tail : E → V
  head : E → V

namespace Network
noncomputable section
variable {V E : Type*} (N : Network V E)

def graph : SimpleGraph V where
  Adj v w := v ≠ w ∧ ∃ e, (N.tail e = v ∧ N.head e = w) ∨
    (N.tail e = w ∧ N.head e = v)
  symm := ⟨by rintro v w ⟨h, e, hi⟩; exact ⟨h.symm, e, hi.symm⟩⟩
  loopless := ⟨fun v h => h.1 rfl⟩

theorem edge_reachable (e : E) : N.graph.Reachable (N.tail e) (N.head e) := by
  by_cases h : N.tail e = N.head e
  · rw [h]
  · exact (show N.graph.Adj (N.tail e) (N.head e) from
      ⟨h, e, Or.inl ⟨rfl, rfl⟩⟩).reachable

def gradient : (V → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f e := f (N.head e) - f (N.tail e)
  map_add' f g := by ext e; dsimp; ring
  map_smul' c f := by ext e; dsimp; ring

@[simp] theorem gradient_apply (f : V → ℝ) (e : E) :
    N.gradient f e = f (N.head e) - f (N.tail e) := rfl

@[simp] theorem gradient_const (a : ℝ) : N.gradient (fun _ => a) = 0 := by
  ext e; simp

theorem gradient_eq_zero_iff (f : V → ℝ) :
    N.gradient f = 0 ↔ ∀ e, f (N.head e) = f (N.tail e) := by
  simp only [funext_iff, gradient_apply, Pi.zero_apply, sub_eq_zero]

theorem gradient_zero_adj {f : V → ℝ} (hf : N.gradient f = 0)
    {v w : V} (h : N.graph.Adj v w) : f v = f w := by
  obtain ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ((N.gradient_eq_zero_iff f).mp hf e).symm
  · exact (N.gradient_eq_zero_iff f).mp hf e

theorem gradient_zero_reachable {f : V → ℝ} (hf : N.gradient f = 0)
    {v w : V} (h : N.graph.Reachable v w) : f v = f w := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (N.gradient_zero_adj hf h).trans ih

def constant : ℝ →ₗ[ℝ] (V → ℝ) where
  toFun a _ := a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ker_gradient (h : N.graph.Connected) :
    N.gradient.ker = (constant (V := V)).range := by
  obtain ⟨v⟩ := h.nonempty
  ext f
  constructor
  · intro hf
    refine ⟨f v, ?_⟩
    ext w
    exact N.gradient_zero_reachable hf (h v w)
  · rintro ⟨a, rfl⟩
    exact N.gradient_const a

variable [Fintype V] [Fintype E]
local instance : DecidableEq V := Classical.decEq _
local instance : DecidableEq E := Classical.decEq _

def incidence : Matrix V E ℝ := fun v e =>
  (if N.head e = v then 1 else 0) - (if N.tail e = v then 1 else 0)

def boundary : (E → ℝ) →ₗ[ℝ] (V → ℝ) := Matrix.toLin' N.incidence

omit [Fintype V] in
@[simp] theorem boundary_apply (x : E → ℝ) (v : V) :
    N.boundary x v = ∑ e, ((if N.head e = v then x e else 0) -
      (if N.tail e = v then x e else 0)) := by
  classical
  simp [boundary, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, incidence,
    sub_mul, ite_mul]

omit [Fintype E] in
theorem gradient_matrix : N.gradient = Matrix.toLin' N.incidence.transpose := by
  classical
  apply LinearMap.ext
  intro f
  ext e
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, incidence,
    sub_mul, ite_mul, Finset.sum_sub_distrib]

omit [Fintype E] in
theorem rank_gradient (h : N.graph.Connected) :
    Module.finrank ℝ N.gradient.range + 1 = Fintype.card V := by
  obtain ⟨v⟩ := h.nonempty
  have hi : Function.Injective (constant (V := V)) := by
    intro a b hab
    exact congrFun hab v
  have hk : Module.finrank ℝ N.gradient.ker = 1 := by
    rw [N.ker_gradient h, LinearMap.finrank_range_of_inj hi]
    exact Module.finrank_self ℝ
  have hh := N.gradient.finrank_range_add_finrank_ker
  simpa only [hk, Module.finrank_pi] using hh

theorem rank_boundary (h : N.graph.Connected) :
    Module.finrank ℝ N.boundary.range + 1 = Fintype.card V := by
  have hh := N.rank_gradient h
  have he : Module.finrank ℝ N.boundary.range = Module.finrank ℝ N.gradient.range := by
    rw [N.gradient_matrix, boundary, Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  rwa [he]

theorem dim_cycles (h : N.graph.Connected) :
    Module.finrank ℝ N.boundary.ker + Fintype.card V = Fintype.card E + 1 := by
  have hr := N.rank_boundary h
  have hk := N.boundary.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hk
  omega

theorem boundary_adjoint (x : E → ℝ) (f : V → ℝ) :
    ∑ v, N.boundary x v * f v = ∑ e, x e * N.gradient f e := by
  classical
  simp only [boundary_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  simp [sub_mul, ite_mul, Finset.sum_sub_distrib, mul_sub]

variable {F : Type*} [Fintype F] (D : Network F E)

theorem orthogonal_symm (h : ∀ f, N.boundary (D.gradient f) = 0) :
    ∀ f, D.boundary (N.gradient f) = 0 := by
  classical
  intro f
  ext y
  calc
    D.boundary (N.gradient f) y =
        ∑ z, D.boundary (N.gradient f) z * (fun z : F => if z = y then (1 : ℝ) else 0) z := by
          simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    _ = ∑ e, N.gradient f e * D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0)) e :=
      D.boundary_adjoint _ _
    _ = ∑ e, D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0)) e * N.gradient f e := by
      apply Finset.sum_congr rfl
      intro e _
      exact mul_comm _ _
    _ = ∑ v, N.boundary (D.gradient ((fun z : F => if z = y then (1 : ℝ) else 0))) v * f v :=
      (N.boundary_adjoint _ _).symm
    _ = 0 := by rw [h]; simp

structure Duality : Prop where
  connected : N.graph.Connected
  dual_connected : D.graph.Connected
  cycles_eq_cuts : N.boundary.ker = D.gradient.range
  dual_cycles_eq_cuts : D.boundary.ker = N.gradient.range

private theorem ker_eq_range_of_orth_card
    (hN : N.graph.Connected) (hD : D.graph.Connected)
    (hc : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (ho : ∀ f, N.boundary (D.gradient f) = 0) :
    N.boundary.ker = D.gradient.range := by
  have hle : D.gradient.range ≤ N.boundary.ker := by
    rintro _ ⟨f, rfl⟩
    exact ho f
  have hd₁ := N.dim_cycles hN
  have hd₂ := D.rank_gradient hD
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

theorem duality_of_orth_card
    (hN : N.graph.Connected) (hD : D.graph.Connected)
    (hc : Fintype.card V + Fintype.card F = Fintype.card E + 2)
    (ho : ∀ f, N.boundary (D.gradient f) = 0) : N.Duality D where
  connected := hN
  dual_connected := hD
  cycles_eq_cuts := N.ker_eq_range_of_orth_card D hN hD hc ho
  dual_cycles_eq_cuts := D.ker_eq_range_of_orth_card N hD hN (by omega)
    (N.orthogonal_symm D ho)

theorem Duality.euler (h : N.Duality D) :
    Fintype.card V + Fintype.card F = Fintype.card E + 2 := by
  have h₁ := N.dim_cycles h.connected
  rw [h.cycles_eq_cuts] at h₁
  have h₂ := D.rank_gradient h.dual_connected
  omega

end
end Network
end Barnette

namespace Barnette
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj]
omit [DecidableRel G.Adj] in

lemma boundary_cover_of_threeConnected (h : ThreeVertexConnected G)
    (A S : Finset V) (hS : S.card ≤ 2) (hSA : S ⊆ A)
    (hout : ∃ w, w ∉ A)
    (hboundary : ∀ v ∈ A, ∀ w, w ∉ A → G.Adj v w → v ∈ S) : A ⊆ S := by
  intro v hv
  by_contra hvS
  obtain ⟨w, hw⟩ := hout
  have hwS : w ∉ S := fun hs => hw (hSA hs)
  let H := G.induce {v | v ∉ S}
  have hr := (h.2 S hS) (⟨v,hvS⟩ : {v | v ∉ S}) ⟨w,hwS⟩
  obtain ⟨p⟩ := hr
  have hp : ∀ {a b : {v | v ∉ S}}, H.Walk a b → a.val ∈ A → b.val ∈ A := by
    intro a b p
    induction p with
    | nil => exact id
    | @cons a z b haz p ih =>
      intro ha
      apply ih
      by_contra hz
      exact a.property (hboundary a.val ha z.val hz haz)
  exact hw (hp p hv)

end
end Barnette

end OAI

namespace OAI

/-! Cuts, simplicity, and connectivity of finite oriented networks. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

def cut (A : Finset V) : Finset E := Finset.univ.filter fun e =>
  (N.tail e ∈ A ∧ N.head e ∉ A) ∨ (N.head e ∈ A ∧ N.tail e ∉ A)

omit [Fintype V] in
@[simp] lemma mem_cut (A : Finset V) (e : E) : e ∈ N.cut A ↔
    (N.tail e ∈ A ∧ N.head e ∉ A) ∨ (N.head e ∈ A ∧ N.tail e ∉ A) := by
  simp [cut]

@[simp] lemma cut_compl (A : Finset V) : N.cut Aᶜ = N.cut A := by
  ext e
  simp only [mem_cut, Finset.mem_compl]
  tauto

lemma region_card_le_cut (h : ThreeVertexConnected N.graph)
    (A : Finset V) (hout : ∃ w, w ∉ A) (hc : (N.cut A).card ≤ 2) :
    A.card ≤ (N.cut A).card := by
  let p : E → V := fun e => if N.tail e ∈ A then N.tail e else N.head e
  let S := (N.cut A).image p
  have hS : S.card ≤ 2 := (Finset.card_image_le).trans hc
  have hSA : S ⊆ A := by
    intro v hv
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hv
    rcases (N.mem_cut A e).mp he with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · simpa only [p, if_pos ht] using ht
    · simpa only [p, if_neg ht] using hh
  have hsubset : A ⊆ S := by
    apply boundary_cover_of_threeConnected h A S hS hSA hout
    intro v hv w hw hvw
    obtain ⟨_, e, he⟩ := hvw
    apply Finset.mem_image.mpr
    rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · refine ⟨e, (N.mem_cut A e).mpr (Or.inl ?_), ?_⟩
      · simpa only [ht,hh] using And.intro hv hw
      · simp only [p, ht, hv, ite_true]
    · refine ⟨e, (N.mem_cut A e).mpr (Or.inr ?_), ?_⟩
      · simpa only [ht,hh] using And.intro hv hw
      · simp only [p, ht, hh, hw, ite_false]
  exact (Finset.card_le_card hsubset).trans Finset.card_image_le

lemma cut_card_three (h : ThreeVertexConnected N.graph)
    (hV : 5 ≤ Fintype.card V) (A : Finset V) (hin : A.Nonempty)
    (hout : ∃ w, w ∉ A) : 3 ≤ (N.cut A).card := by
  by_contra hc
  have hc' : (N.cut A).card ≤ 2 := by omega
  have ha := N.region_card_le_cut h A hout hc'
  have hccompl : (N.cut Aᶜ).card ≤ 2 := by simpa only [cut_compl] using hc'
  have hb := N.region_card_le_cut h Aᶜ (by
    obtain ⟨v,hv⟩ := hin; exact ⟨v, by simpa only [Finset.mem_compl, not_not] using hv⟩) hccompl
  rw [cut_compl] at hb
  have he := Finset.card_add_card_compl A
  omega

lemma gradient_small_support (h : ThreeVertexConnected N.graph)
    (hV : 5 ≤ Fintype.card V) (f : V → ℝ) (s : Finset E) (hs : s.card ≤ 2)
    (hf : ∀ e, e ∉ s → N.gradient f e = 0) : N.gradient f = 0 := by
  ext e
  by_contra he
  have hne : f (N.head e) ≠ f (N.tail e) := by
    simpa only [gradient_apply, Pi.zero_apply, sub_eq_zero] using he
  let A := Finset.univ.filter fun v => f v = f (N.tail e)
  have hin : A.Nonempty := ⟨N.tail e, by simp [A]⟩
  have hout : ∃ w, w ∉ A := ⟨N.head e, by simp [A, hne]⟩
  have hsub : N.cut A ⊆ s := by
    intro k hk
    by_contra hks
    have hg : f (N.head k) = f (N.tail k) := sub_eq_zero.mp (hf k hks)
    rcases (N.mem_cut A k).mp hk with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · apply hh; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      exact hg.trans ht
    · apply ht; simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
      exact hg.symm.trans hh
  have h₁ := N.cut_card_three h hV A hin hout
  have h₂ := Finset.card_le_card hsub
  omega

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} (N : Network V E)

structure Simple : Prop where
  loopless : ∀ e, N.tail e ≠ N.head e
  pair_injective : Function.Injective (fun e => s(N.tail e, N.head e))

def basisVec (e : E) : E → ℝ := fun k => if k = e then 1 else 0

variable [Fintype V] [Fintype E]
omit [Fintype V] in
lemma boundary_basis (e : E) : N.boundary (basisVec e) = fun v => N.incidence v e := by
  ext v
  rw [boundary_apply, Finset.sum_eq_single e]
  · simp [basisVec, incidence]
  · intro k _ hke; simp [basisVec, hke]
  · simp

variable {F : Type*} [Fintype F] (D : Network F E)

omit [Fintype F] in

theorem Duality.simple_dual (h : N.Duality D)
    (h3 : ThreeVertexConnected N.graph) (hV : 5 ≤ Fintype.card V) : D.Simple := by
  have lift_zero (x : E → ℝ) (hx : D.boundary x = 0)
      (s : Finset E) (hs : s.card ≤ 2) (hxs : ∀ e, e ∉ s → x e = 0) : x = 0 := by
    have hx' : x ∈ N.gradient.range := by rw [← h.dual_cycles_eq_cuts]; exact hx
    obtain ⟨f,hf⟩ := hx'
    rw [← hf]
    exact N.gradient_small_support h3 hV f s hs (by simpa only [hf] using hxs)
  refine ⟨?_, ?_⟩
  · intro e he
    have hz : D.boundary (basisVec e) = 0 := by
      rw [D.boundary_basis]
      ext v
      simp [incidence, he]
    have hzero := lift_zero (basisVec e) hz {e} (by simp) (by
      intro k hk; simp only [Finset.mem_singleton] at hk; simp [basisVec, hk])
    have hh := congrFun hzero e
    norm_num [basisVec] at hh
  · intro e f hef
    by_contra hne
    rcases Sym2.eq_iff.mp hef with ⟨ht,hh⟩ | ⟨ht,hh⟩
    · have hz : D.boundary (basisVec e - basisVec f) = 0 := by
        rw [map_sub, D.boundary_basis, D.boundary_basis]
        ext v
        simp [incidence, ht, hh]
      have hzero := lift_zero (basisVec e - basisVec f) hz {e,f}
        (by simpa using Finset.card_insert_le e ({f} : Finset E))
        (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [basisVec, hk.1, hk.2])
      have hv := congrFun hzero e
      norm_num [basisVec, hne] at hv
    · have hz : D.boundary (basisVec e + basisVec f) = 0 := by
        rw [map_add, D.boundary_basis, D.boundary_basis]
        ext v
        dsimp [incidence]
        rw [ht, hh]
        ring
      have hzero := lift_zero (basisVec e + basisVec f) hz {e,f}
        (by simpa using Finset.card_insert_le e ({f} : Finset E))
        (by intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [basisVec, hk.1, hk.2])
      have hv := congrFun hzero e
      norm_num [basisVec, hne] at hv

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

omit [Fintype V] [Fintype E] in
def Incident (e : E) (v : V) : Prop := N.tail e = v ∨ N.head e = v

omit [Fintype V] [Fintype E] in
lemma incident_iff_mem_pair (e : E) (v : V) :
    N.Incident e v ↔ v ∈ s(N.tail e, N.head e) := by
  simp only [Incident, Sym2.mem_iff]
  tauto

omit [Fintype V] [Fintype E] in
lemma pair_eq_of_incident {e : E} {v w : V} (hne : v ≠ w)
    (hv : N.Incident e v) (hw : N.Incident e w) : s(N.tail e,N.head e) = s(v,w) := by
  rcases hv with ht | hh <;> rcases hw with ht' | hh'
  · exact (hne (ht.symm.trans ht')).elim
  · rw [ht,hh']
  · rw [ht',hh,Sym2.eq_swap]
  · exact (hne (hh.symm.trans hh')).elim

omit [Fintype V] [Fintype E] in
lemma Simple.incident_other (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    ∃ w, v ≠ w ∧ s(N.tail e,N.head e) = s(v,w) := by
  rcases hi with ht | hh
  · exact ⟨N.head e, ht ▸ h.loopless e, by rw [ht]⟩
  · exact ⟨N.tail e, hh ▸ (h.loopless e).symm, by rw [hh,Sym2.eq_swap]⟩

def flowSupport (_N : Network V E) (x : E → ℝ) : Finset E := Finset.univ.filter fun e => x e ≠ 0

omit [Fintype V] in
@[simp] lemma mem_flowSupport (x : E → ℝ) (e : E) :
    e ∈ N.flowSupport x ↔ x e ≠ 0 := by simp [flowSupport]

omit [Fintype V] in

lemma flow_no_leaf (hN : N.Simple) (x : E → ℝ) (hx : N.boundary x = 0)
    {e : E} {v : V} (he : x e ≠ 0) (hev : N.Incident e v) :
    ∃ f, f ≠ e ∧ x f ≠ 0 ∧ N.Incident f v := by
  by_contra hn
  have other (f : E) (hfe : f ≠ e) :
      (if N.head f = v then x f else 0) - (if N.tail f = v then x f else 0) = 0 := by
    by_cases hxf : x f = 0
    · simp [hxf]
    · have hif : ¬N.Incident f v := fun hf => hn ⟨f,hfe,hxf,hf⟩
      have hh : N.head f ≠ v := fun h => hif (Or.inr h)
      have ht : N.tail f ≠ v := fun h => hif (Or.inl h)
      simp [hh,ht]
  have hz := congrFun hx v
  rw [boundary_apply, Finset.sum_eq_single e] at hz
  · rcases hev with ht | hh
    · have hh : N.head e ≠ v := fun hh => (hN.loopless e) (ht.trans hh.symm)
      simp only [hh, ht, ite_false, ite_true, zero_sub, Pi.zero_apply, neg_eq_zero] at hz
      exact he hz
    · have ht : N.tail e ≠ v := fun ht => (hN.loopless e) (ht.trans hh.symm)
      simp only [hh, ht, ite_false, ite_true, sub_zero, Pi.zero_apply] at hz
      exact he hz
  · intro f _ hfe; exact other f hfe
  · simp

structure Triangle (s : Finset E) where
  corner : Fin 3 → V
  corner_injective : Function.Injective corner
  edge : Fin 3 → E
  edge_injective : Function.Injective edge
  edge_range : Finset.univ.image edge = s
  edge_ends : ∀ i, s(N.tail (edge i), N.head (edge i)) = s(corner i, corner (i+1))

omit [Fintype V] in

theorem triangle_of_flow (hN : N.Simple) (x : E → ℝ) (hx : N.boundary x = 0)
    (hs : (N.flowSupport x).card = 3) : Nonempty (N.Triangle (N.flowSupport x)) := by
  let s := N.flowSupport x
  have hspos : s.Nonempty := Finset.card_pos.mp (by dsimp [s]; omega)
  obtain ⟨e,he⟩ := hspos
  have hxe : x e ≠ 0 := (N.mem_flowSupport x e).mp he
  let a := N.tail e
  let b := N.head e
  have hab : a ≠ b := hN.loopless e
  obtain ⟨f,hfe,hxf,hfa⟩ := N.flow_no_leaf hN x hx hxe (Or.inl rfl)
  have hf : f ∈ s := (N.mem_flowSupport x f).mpr hxf
  obtain ⟨c,hac,hfc⟩ := hN.incident_other N hfa
  have hbc : b ≠ c := by
    intro hbc
    have hef : e = f := hN.pair_injective (by dsimp [a,b] at hfc ⊢; rw [hfc, ← hbc])
    exact hfe hef.symm
  have hferase : f ∈ s.erase e := Finset.mem_erase.mpr ⟨hfe,hf⟩
  have hrest : ((s.erase e).erase f).card = 1 := by
    rw [Finset.card_erase_of_mem hferase, Finset.card_erase_of_mem he]
    dsimp [s]; omega
  obtain ⟨g,hg⟩ := Finset.card_eq_one.mp hrest
  have hsEq : s = {e,f,g} := by
    calc s = insert e (s.erase e) := (Finset.insert_erase he).symm
         _ = insert e (insert f ((s.erase e).erase f)) := by rw [Finset.insert_erase hferase]
         _ = _ := by rw [hg]
  have hgmem : g ∈ (s.erase e).erase f := by rw [hg]; simp
  obtain ⟨hgf,hge,hgs⟩ := by
    simpa only [Finset.mem_erase, and_assoc] using hgmem
  have fnotb : ¬N.Incident f b := by
    rw [N.incident_iff_mem_pair, hfc]
    simp only [Sym2.mem_iff]
    exact fun h => h.elim (fun h => hab h.symm) hbc
  have enotc : ¬N.Incident e c := by
    rw [N.incident_iff_mem_pair]
    show ¬(c ∈ s(a,b))
    simp only [Sym2.mem_iff]
    exact fun h => h.elim (fun h => hac h.symm) (fun h => hbc h.symm)
  have hgb : N.Incident g b := by
    obtain ⟨k,hke,hxk,hkb⟩ := N.flow_no_leaf hN x hx hxe (Or.inr rfl)
    have hk : k ∈ s := (N.mem_flowSupport x k).mpr hxk
    rw [hsEq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (hke rfl).elim
    · exact (fnotb hkb).elim
    · exact hkb
  have hgc : N.Incident g c := by
    have hfc' : N.Incident f c := (N.incident_iff_mem_pair f c).mpr (by rw [hfc]; simp)
    obtain ⟨k,hkf,hxk,hkc⟩ := N.flow_no_leaf hN x hx hxf hfc'
    have hk : k ∈ s := (N.mem_flowSupport x k).mpr hxk
    rw [hsEq] at hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rcases hk with rfl | rfl | rfl
    · exact (enotc hkc).elim
    · exact (hkf rfl).elim
    · exact hkc
  have hgend := N.pair_eq_of_incident hbc hgb hgc
  refine ⟨{
    corner := ![a,b,c]
    corner_injective := ?_
    edge := ![e,g,f]
    edge_injective := ?_
    edge_range := ?_
    edge_ends := ?_ }⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hab hij).elim | exact (hab hij.symm).elim | exact (hac hij).elim | exact (hac hij.symm).elim | exact (hbc hij).elim | exact (hbc hij.symm).elim
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp at hij <;> first | rfl | exact (hge hij).elim | exact (hge hij.symm).elim | exact (hfe hij).elim | exact (hfe hij.symm).elim | exact (hgf hij).elim | exact (hgf hij.symm).elim
  · change Finset.univ.image ![e,g,f] = s
    rw [hsEq]
    ext k
    simp [Fin.exists_fin_succ]
    tauto
  · intro i
    fin_cases i
    · rfl
    · exact hgend
    · change s(N.tail f, N.head f) = s(c,a)
      exact hfc.trans Sym2.eq_swap

end
end Barnette.Network

end OAI

namespace OAI

/-! Minimal flow circuits, triangular faces, and simple cycle coordinates. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

structure FlowCircuit (x : E → ℝ) : Prop where
  conserved : N.boundary x = 0
  nonzero : x ≠ 0
  minimal : ∀ y, N.boundary y = 0 → N.flowSupport y ⊆ N.flowSupport x →
    y = 0 ∨ N.flowSupport y = N.flowSupport x

omit [Fintype V] in
lemma flowSupport_eq_empty_iff (x : E → ℝ) : N.flowSupport x = ∅ ↔ x = 0 := by
  simp only [Finset.eq_empty_iff_forall_notMem, mem_flowSupport, not_not,
    funext_iff, Pi.zero_apply]

omit [Fintype V] [Fintype F] in
lemma Duality.dual_conserved_gradient (h : N.Duality D) (f : V → ℝ) :
    D.boundary (N.gradient f) = 0 := by
  have hh : N.gradient f ∈ N.gradient.range := ⟨f,rfl⟩
  rwa [← h.dual_cycles_eq_cuts] at hh

omit [Fintype V] [Fintype F] in
lemma Duality.gradient_of_dual_conserved (h : N.Duality D) {x : E → ℝ}
    (hx : D.boundary x = 0) : ∃ f, N.gradient f = x := by
  have hh : x ∈ D.boundary.ker := hx
  rwa [h.dual_cycles_eq_cuts] at hh

omit [Fintype V] [Fintype F] in

theorem Duality.circuit_two_levels (h : N.Duality D) (x : E → ℝ)
    (hx : D.FlowCircuit x) (f : V → ℝ) (hf : N.gradient f = x)
    {e : E} (he : x e ≠ 0) :
    ∀ v, f v = f (N.tail e) ∨ f v = f (N.head e) := by
  have he' : f (N.head e) ≠ f (N.tail e) := by
    simpa only [← hf, gradient_apply, sub_ne_zero] using he
  intro v
  by_contra hv
  obtain ⟨hvt,hvh⟩ := not_or.mp hv
  let g : V → ℝ := fun w => if f w = f v then 1 else 0
  have hgsub : D.flowSupport (N.gradient g) ⊆ D.flowSupport x := by
    intro k hk
    apply (D.mem_flowSupport x k).mpr
    intro hxk
    have hfk : f (N.head k) = f (N.tail k) := by
      apply sub_eq_zero.mp
      simpa only [← hf, gradient_apply] using hxk
    have hgk : N.gradient g k = 0 := by simp only [gradient_apply, g, hfk, sub_self]
    exact (D.mem_flowSupport _ k).mp hk hgk
  have hg : N.gradient g ≠ 0 := by
    intro hg
    have hh := N.gradient_zero_reachable hg (h.connected v (N.tail e))
    have htv : f (N.tail e) ≠ f v := Ne.symm hvt
    norm_num [g,htv] at hh
  have hgs := (hx.minimal (N.gradient g) (h.dual_conserved_gradient N D g) hgsub).resolve_left hg
  have hek : N.gradient g e ≠ 0 := (D.mem_flowSupport _ e).mp (by
    rw [hgs]; exact (D.mem_flowSupport _ e).mpr he)
  have htv : f (N.tail e) ≠ f v := Ne.symm hvt
  have hhv : f (N.head e) ≠ f v := Ne.symm hvh
  exact hek (by simp [gradient_apply, g, htv, hhv])

omit [Fintype F] in

theorem Duality.circuit_cut (h : N.Duality D) (x : E → ℝ)
    (hx : D.FlowCircuit x) (root : V) :
    ∃ (A : Finset V) (c : ℝ), A.Nonempty ∧ root ∉ A ∧ c ≠ 0 ∧
      x = c • N.gradient (fun v => if v ∈ A then 1 else 0) ∧
      N.cut A = D.flowSupport x := by
  obtain ⟨f,hf⟩ := h.gradient_of_dual_conserved N D hx.conserved
  obtain ⟨e,he⟩ : ∃ e, x e ≠ 0 := by
    by_contra hn
    apply hx.nonzero
    ext e
    exact not_not.mp (fun he => hn ⟨e,he⟩)
  have he' : f (N.head e) ≠ f (N.tail e) := by
    simpa only [← hf, gradient_apply, sub_ne_zero] using he
  have hall := h.circuit_two_levels N D x hx f hf he
  let a := f root
  let b := if a = f (N.tail e) then f (N.head e) else f (N.tail e)
  have hab : b ≠ a := by
    dsimp [b,a]
    split_ifs with ha
    · rw [ha]; exact he'
    · exact Ne.symm ha
  have hlevels (v : V) : f v = a ∨ f v = b := by
    dsimp [b,a] at ⊢
    rcases hall root with ht | hh
    · rw [if_pos ht,ht]; exact hall v
    · have ht : f root ≠ f (N.tail e) := hh ▸ he'
      rw [if_neg ht,hh]
      exact (hall v).symm
  have hb : ∃ v, f v = b := by
    dsimp [b]
    split_ifs
    · exact ⟨N.head e,rfl⟩
    · exact ⟨N.tail e,rfl⟩
  let A := Finset.univ.filter fun v => f v = b
  have fform (v : V) : f v = a + (b-a) * (if v ∈ A then 1 else 0) := by
    rcases hlevels v with hv | hv
    · have hvA : v ∉ A := by simp [A,hv,Ne.symm hab]
      simp [hvA,hv]
    · have hvA : v ∈ A := by simp [A,hv]
      simp [hvA,hv]
  refine ⟨A,b-a,?_,?_,sub_ne_zero.mpr hab,?_,?_⟩
  · obtain ⟨v,hv⟩ := hb; exact ⟨v,by simp [A,hv]⟩
  · simp [A,show f root = a from rfl, Ne.symm hab]
  · rw [← hf]
    ext k
    simp only [gradient_apply, Pi.smul_apply, smul_eq_mul]
    rw [fform (N.head k), fform (N.tail k)]
    ring
  · ext k
    simp only [mem_cut, mem_flowSupport, ← hf, gradient_apply, sub_ne_zero]
    rw [fform (N.head k), fform (N.tail k)]
    by_cases ht : N.tail k ∈ A <;> by_cases hh : N.head k ∈ A <;>
      simp [ht,hh,hab,Ne.symm hab]

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] in
def star (v : V) : Finset E := Finset.univ.filter fun e => N.Incident e v

omit [Fintype V] in
@[simp] lemma mem_star (e : E) (v : V) : e ∈ N.star v ↔ N.Incident e v := by
  simp [star]

omit [Fintype V] in
def otherEnd (e : E) (v : V) : V := if N.tail e = v then N.head e else N.tail e

omit [Fintype V] [Fintype E] in
lemma otherEnd_spec (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    v ≠ N.otherEnd e v ∧ s(N.tail e,N.head e) = s(v,N.otherEnd e v) := by
  rcases hi with ht | hh
  · rw [otherEnd,if_pos ht]
    exact ⟨ht ▸ h.loopless e, by rw [ht]⟩
  · by_cases ht : N.tail e = v
    · exact (h.loopless e (ht.trans hh.symm)).elim
    · rw [otherEnd,if_neg ht]
      exact ⟨hh ▸ (h.loopless e).symm, by rw [hh,Sym2.eq_swap]⟩

omit [Fintype V] [Fintype E] in
lemma otherEnd_adj (h : N.Simple) {e : E} {v : V} (hi : N.Incident e v) :
    N.graph.Adj v (N.otherEnd e v) := by
  obtain ⟨hne,he⟩ := N.otherEnd_spec h hi
  exact ⟨hne,e,Sym2.eq_iff.mp he⟩

lemma card_star (h : N.Simple) (v : V) : (N.star v).card = N.graph.degree v := by
  let f : {e // e ∈ N.star v} → N.graph.neighborSet v := fun e =>
    ⟨N.otherEnd e.val v, N.otherEnd_adj h ((N.mem_star _ _).mp e.property)⟩
  have hf : Function.Bijective f := by
    constructor
    · intro e k hek
      apply Subtype.ext
      apply h.pair_injective
      change s(N.tail e.val, N.head e.val) = s(N.tail k.val, N.head k.val)
      rw [(N.otherEnd_spec h ((N.mem_star _ _).mp e.property)).2,
        (N.otherEnd_spec h ((N.mem_star _ _).mp k.property)).2]
      exact congrArg (fun w => s(v,w)) (congrArg Subtype.val hek)
    · intro w
      obtain ⟨hne,e,he⟩ := w.property
      have hi : N.Incident e v := he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
      refine ⟨⟨e,(N.mem_star _ _).mpr hi⟩,Subtype.ext ?_⟩
      change N.otherEnd e v = w.val
      rcases he with ⟨ht,hh⟩ | ⟨ht,hh⟩
      · simp only [otherEnd,ht,ite_true,hh]
      · have ht' : N.tail e ≠ v := by rw [ht]; exact hne.symm
        rw [otherEnd,if_neg ht',ht]
  have hh := Fintype.card_congr (Equiv.ofBijective f hf)
  simpa only [Fintype.card_coe, SimpleGraph.card_neighborSet_eq_degree] using hh

omit [Fintype V] [Fintype F] in
lemma gradient_indicator_support (h : N.Simple) (v : V) :
    D.flowSupport (N.gradient (fun w => if w = v then 1 else 0)) = N.star v := by
  ext e
  simp only [mem_flowSupport, mem_star, gradient_apply, Incident]
  have hne := h.loopless e
  by_cases ht : N.tail e = v <;> by_cases hh : N.head e = v <;> simp [ht,hh] at *

omit [Fintype F] in

theorem Duality.cubic_face_triangles (h : N.Duality D) (hN : N.Simple)
    (h3 : ThreeVertexConnected N.graph) (hV : 5 ≤ Fintype.card V)
    (hc : N.graph.IsRegularOfDegree 3) : ∀ v, Nonempty (D.Triangle (N.star v)) := by
  intro v
  have hD := h.simple_dual N D h3 hV
  have hx := h.dual_conserved_gradient N D (fun w => if w = v then 1 else 0)
  have hs : (D.flowSupport (N.gradient (fun w => if w = v then 1 else 0))).card = 3 := by
    rw [N.gradient_indicator_support D hN, N.card_star hN, hc v]
  simpa only [N.gradient_indicator_support D hN] using D.triangle_of_flow hD _ hx hs

end
end Barnette.Network
namespace Barnette

open Fin.NatCast

theorem cyclic_propagation {n : ℕ} [NeZero n] (P : Fin n → Prop)
    (hstep : ∀ i, P (i + 1) → P i) {q : Fin n} (hq : P q) : ∀ i, P i := by
  have h : ∀ k : ℕ, P (q - (k : Fin n)) := by
    intro k
    induction k with
    | zero => simpa using hq
    | succ k hk =>
      apply hstep (q - ((k + 1 : ℕ) : Fin n))
      simpa only [Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub, sub_add_cancel] using hk
  intro i
  simpa only [Fin.cast_val_eq_self, sub_sub_cancel] using h (q - i).val

theorem cyclic_two_ne_zero (n : ℕ) : (2 : Fin (n + 3)) ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [Nat.mod_eq_of_lt (show 2 < n + 3 by omega)] at this

structure CycleCoordinates {V : Type*} (G : SimpleGraph V) where
  n : ℕ
  vertex : Fin (n + 3) ↪ V
  adjacent : ∀ i, G.Adj (vertex i) (vertex (i + 1))

namespace CycleCoordinates

variable {V : Type*} {G : SimpleGraph V} (C : CycleCoordinates G)

theorem edge_indices_unique (i j : Fin (C.n + 3))
    (h : (C.vertex i = C.vertex j ∧ C.vertex (i + 1) = C.vertex (j + 1)) ∨
      (C.vertex i = C.vertex (j + 1) ∧ C.vertex (i + 1) = C.vertex j)) : i = j := by
  rcases h with h | h
  · exact C.vertex.injective h.1
  · have hi := C.vertex.injective h.1
    have hj := C.vertex.injective h.2
    have hh : (2 : Fin (C.n + 3)) = 0 := by
      have : j + (1 + 1) = j + 0 := by simpa [hi, add_assoc] using hj
      simpa only [show (1 : Fin (C.n + 3)) + 1 = 2 by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < C.n + 3 by omega)]] using (add_left_cancel this)
    exact (cyclic_two_ne_zero C.n hh).elim

end CycleCoordinates
end Barnette

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (N : Network V E) (C : Barnette.CycleCoordinates N.graph)

omit [Fintype V] [Fintype E] in
def cycleEdge (i : Fin (C.n+3)) : E := (C.adjacent i).2.choose

omit [Fintype V] [Fintype E] in
lemma cycleEdge_ends (i : Fin (C.n+3)) :
    s(N.tail (N.cycleEdge C i),N.head (N.cycleEdge C i)) = s(C.vertex i,C.vertex (i+1)) :=
  Sym2.eq_iff.mpr (C.adjacent i).2.choose_spec

omit [Fintype V] [Fintype E] in
lemma cycleEdge_injective : Function.Injective (N.cycleEdge C) := by
  intro i j hij
  apply C.edge_indices_unique i j
  apply Sym2.eq_iff.mp
  rw [← N.cycleEdge_ends C i, ← N.cycleEdge_ends C j, hij]

omit [Fintype V] [Fintype E] in
lemma cycleEdge_incident (i : Fin (C.n+3)) (v : V) :
    N.Incident (N.cycleEdge C i) v ↔ v = C.vertex i ∨ v = C.vertex (i+1) := by
  rw [N.incident_iff_mem_pair, N.cycleEdge_ends]
  exact Sym2.mem_iff

omit [Fintype V] [Fintype E] in
def cycleEdges : Finset E := Finset.univ.image (N.cycleEdge C)

omit [Fintype V] [Fintype E] in
@[simp] lemma mem_cycleEdges (e : E) : e ∈ N.cycleEdges C ↔ ∃ i, N.cycleEdge C i = e := by
  simp [cycleEdges]

omit [Fintype V] in

lemma cycle_support_minimal (hN : N.Simple) (y : E → ℝ) (hy : N.boundary y = 0)
    (hsub : N.flowSupport y ⊆ N.cycleEdges C) (hne : y ≠ 0) :
    N.flowSupport y = N.cycleEdges C := by
  have hs : (N.flowSupport y).Nonempty := Finset.nonempty_iff_ne_empty.mpr (by
    exact fun h => hne ((N.flowSupport_eq_empty_iff y).mp h))
  obtain ⟨e,he⟩ := hs
  obtain ⟨q,hq⟩ := (N.mem_cycleEdges C e).mp (hsub he)
  have hq' : y (N.cycleEdge C q) ≠ 0 := by rw [hq]; exact (N.mem_flowSupport _ _).mp he
  have hall : ∀ i, y (N.cycleEdge C i) ≠ 0 := by
    apply Barnette.cyclic_propagation (fun i => y (N.cycleEdge C i) ≠ 0) _ hq'
    intro i hi
    have hv : N.Incident (N.cycleEdge C (i+1)) (C.vertex (i+1)) :=
      (N.cycleEdge_incident C _ _).mpr (Or.inl rfl)
    obtain ⟨f,hfe,hyf,hfv⟩ := N.flow_no_leaf hN y hy hi hv
    obtain ⟨j,rfl⟩ := (N.mem_cycleEdges C f).mp (hsub ((N.mem_flowSupport y f).mpr hyf))
    rcases (N.cycleEdge_incident C j _).mp hfv with hj | hj
    · have hj' := C.vertex.injective hj
      exact (hfe (congrArg (N.cycleEdge C) hj'.symm)).elim
    · have hj' := add_right_cancel (C.vertex.injective hj)
      simpa only [← hj'] using hyf
  apply Finset.Subset.antisymm hsub
  intro e he
  obtain ⟨i,rfl⟩ := (N.mem_cycleEdges C e).mp he
  exact (N.mem_flowSupport y _).mpr (hall i)

omit [Fintype V] in
lemma flowCircuit_of_cycle (hN : N.Simple) (x : E → ℝ)
    (hx : N.boundary x = 0) (hs : N.flowSupport x = N.cycleEdges C) : N.FlowCircuit x := by
  have hcs : (N.cycleEdges C).Nonempty := ⟨N.cycleEdge C 0, by simp⟩
  refine ⟨hx,?_,?_⟩
  · intro hz; subst x
    have he := (N.flowSupport_eq_empty_iff 0).mpr rfl
    rw [he] at hs
    exact hcs.ne_empty hs.symm
  · intro y hy hsub
    by_cases hzero : y = 0
    · exact Or.inl hzero
    · right
      rw [hs] at hsub ⊢
      exact N.cycle_support_minimal C hN y hy hsub hzero

end
end Barnette.Network

end OAI

namespace OAI

/-! Cycle flows, minimal cuts, and connected shores. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E]
  (N : Network V E) (C : Barnette.CycleCoordinates N.graph)

omit [Fintype V] [Fintype E] in
def arcSign (e : E) (v : V) : ℝ := if N.tail e = v then 1 else -1

omit [Fintype V] [Fintype E] in
lemma arcSign_ne_zero (e : E) (v : V) : N.arcSign e v ≠ 0 := by
  simp only [arcSign]; split_ifs <;> norm_num

omit [Fintype V] in
lemma boundary_directed_unit {e : E} {v w : V} (hne : v ≠ w)
    (he : s(N.tail e,N.head e) = s(v,w)) :
    N.boundary (N.arcSign e v • basisVec e) =
      fun z => (if z = w then 1 else 0) - (if z = v then 1 else 0) := by
  rw [map_smul, N.boundary_basis]
  ext z
  rcases Sym2.eq_iff.mp he with ⟨ht,hh⟩ | ⟨ht,hh⟩
  · simp only [Pi.smul_apply, smul_eq_mul, incidence, arcSign, ht, hh, ite_true, one_mul]
    congr 1 <;> simp only [eq_comm]
  · have htv : N.tail e ≠ v := by rw [ht]; exact hne.symm
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [arcSign, if_neg htv]
    simp only [incidence, ht, hh, neg_one_mul, neg_sub]
    congr 1 <;> simp only [eq_comm]

omit [Fintype V] [Fintype E] in
def cycleFlow : E → ℝ :=
  ∑ i, N.arcSign (N.cycleEdge C i) (C.vertex i) • basisVec (N.cycleEdge C i)

omit [Fintype V] in
lemma cycleFlow_conserved : N.boundary (N.cycleFlow C) = 0 := by
  rw [cycleFlow,map_sum]
  have hi (i : Fin (C.n+3)) :
      N.boundary (N.arcSign (N.cycleEdge C i) (C.vertex i) • basisVec (N.cycleEdge C i)) =
        fun z => (if z = C.vertex (i+1) then 1 else 0) - (if z = C.vertex i then 1 else 0) :=
    N.boundary_directed_unit (C.adjacent i).ne (N.cycleEdge_ends C i)
  simp_rw [hi]
  ext z
  simp only [Finset.sum_apply, Pi.zero_apply, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  exact Equiv.sum_comp (Equiv.addRight (1 : Fin (C.n+3))) (fun i => if z = C.vertex i then (1:ℝ) else 0)

omit [Fintype V] [Fintype E] in
lemma cycleFlow_apply_edge (i : Fin (C.n+3)) :
    N.cycleFlow C (N.cycleEdge C i) = N.arcSign (N.cycleEdge C i) (C.vertex i) := by
  simp only [cycleFlow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : N.cycleEdge C i ≠ N.cycleEdge C j := fun h => hji ((N.cycleEdge_injective C h).symm)
    simp [hne]
  · simp

omit [Fintype V] [Fintype E] in
lemma cycleFlow_zero_outside {e : E} (he : e ∉ N.cycleEdges C) : N.cycleFlow C e = 0 := by
  have hi : ∀ i, e ≠ N.cycleEdge C i := by
    intro i h
    apply he
    exact (N.mem_cycleEdges C e).mpr ⟨i,h.symm⟩
  simp only [cycleFlow, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisVec, hi,
    ite_false, mul_zero, Finset.sum_const_zero]

omit [Fintype V] in
lemma cycleFlow_support : N.flowSupport (N.cycleFlow C) = N.cycleEdges C := by
  ext e
  constructor
  · intro he
    by_contra hn
    exact (N.mem_flowSupport _ _).mp he (N.cycleFlow_zero_outside C hn)
  · intro he
    obtain ⟨i,rfl⟩ := (N.mem_cycleEdges C e).mp he
    rw [mem_flowSupport, N.cycleFlow_apply_edge]
    exact N.arcSign_ne_zero _ _

omit [Fintype V] in
lemma cycleFlow_circuit (hN : N.Simple) : N.FlowCircuit (N.cycleFlow C) :=
  N.flowCircuit_of_cycle C hN _ (N.cycleFlow_conserved C) (N.cycleFlow_support C)

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] [Fintype F] in
lemma support_cut (A : Finset V) :
    D.flowSupport (N.gradient (fun v => if v ∈ A then 1 else 0)) = N.cut A := by
  ext e
  simp only [mem_flowSupport,mem_cut,gradient_apply]
  by_cases ht : N.tail e ∈ A <;> by_cases hh : N.head e ∈ A <;> simp [ht,hh]

structure Bond (A : Finset V) : Prop where
  nonempty : (N.cut A).Nonempty
  minimal : ∀ B, N.cut B ⊆ N.cut A → N.cut B = ∅ ∨ N.cut B = N.cut A

omit [Fintype V] [Fintype F] in
lemma Duality.bond_of_circuit (h : N.Duality D) (x : E → ℝ) (hx : D.FlowCircuit x)
    (A : Finset V) (hA : N.cut A = D.flowSupport x) : N.Bond A := by
  refine ⟨?_,?_⟩
  · rw [hA]
    apply Finset.nonempty_iff_ne_empty.mpr
    exact fun he => hx.nonzero ((D.flowSupport_eq_empty_iff x).mp he)
  · intro B hB
    let y := N.gradient (fun v => if v ∈ B then 1 else 0)
    have hy : D.flowSupport y = N.cut B := N.support_cut D B
    have hys : D.flowSupport y ⊆ D.flowSupport x := by rwa [hy,← hA]
    rcases hx.minimal y (h.dual_conserved_gradient N D _) hys with hzero | heq
    · left
      rw [← hy]
      exact (D.flowSupport_eq_empty_iff y).mpr hzero
    · right
      rwa [hy,← hA] at heq

omit [Fintype V] in
lemma cuts_equal_subset (h : N.graph.Connected) {A B : Finset V} (hBA : B ⊆ A)
    (hout : ∃ v, v ∉ A) (hc : N.cut B = N.cut A) : B = A := by
  let f : V → ℝ := fun v => (if v ∈ A then 1 else 0) - (if v ∈ B then 1 else 0)
  have hf : N.gradient f = 0 := by
    ext e
    have he := Finset.ext_iff.mp hc e
    simp only [mem_cut] at he
    have ht := hBA (x := N.tail e)
    have hh := hBA (x := N.head e)
    dsimp only [gradient_apply,f,Pi.zero_apply]
    by_cases hta : N.tail e ∈ A <;> by_cases hha : N.head e ∈ A <;>
      by_cases htb : N.tail e ∈ B <;> by_cases hhb : N.head e ∈ B <;>
      simp_all
  obtain ⟨r,hr⟩ := hout
  have hrB : r ∉ B := fun h => hr (hBA h)
  apply Finset.Subset.antisymm hBA
  intro v hv
  have hh := N.gradient_zero_reachable hf (h r v)
  by_contra hvB
  norm_num [f,hr,hrB,hv,hvB] at hh

omit [Fintype V] in
lemma cut_nonempty (h : N.graph.Connected) (A : Finset V) (hin : A.Nonempty)
    (hout : ∃ v, v ∉ A) : (N.cut A).Nonempty := by
  by_contra hc
  have hc' : N.cut A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hc
  have hf : N.gradient (fun v => if v ∈ A then (1:ℝ) else 0) = 0 := by
    apply (N.flowSupport_eq_empty_iff _).mp
    rwa [N.support_cut N A]
  obtain ⟨v,hv⟩ := hin
  obtain ⟨w,hw⟩ := hout
  have hh := N.gradient_zero_reachable hf (h v w)
  norm_num [hv,hw] at hh

omit [Fintype V] in

lemma Bond.connected_shore (h : N.graph.Connected) {A : Finset V} (hA : N.Bond A)
    (hin : A.Nonempty) (hout : ∃ v, v ∉ A) :
    (N.graph.induce {v | v ∈ A}).Connected := by
  obtain ⟨a,ha⟩ := hin
  let H := N.graph.induce {v | v ∈ A}
  let B := A.filter fun v => ∃ hv : v ∈ A, H.Reachable ⟨a,ha⟩ ⟨v,hv⟩
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have haB : a ∈ B := Finset.mem_filter.mpr ⟨ha,ha,SimpleGraph.Reachable.refl _⟩
  have hsub : N.cut B ⊆ N.cut A := by
    intro e he
    have step {v w : V} (hv : v ∈ B) (hw : w ∈ A) (hvw : N.graph.Adj v w) : w ∈ B := by
      obtain ⟨hvA,hvR⟩ := Finset.mem_filter.mp hv
      obtain ⟨hv',hp⟩ := hvR
      exact Finset.mem_filter.mpr ⟨hw,hw,hp.trans (show H.Adj ⟨v,hv'⟩ ⟨w,hw⟩ from hvw).reachable⟩
    rcases (N.mem_cut B e).mp he with ⟨ht,hh⟩ | ⟨hh,ht⟩
    · apply (N.mem_cut A e).mpr
      refine Or.inl ⟨hBA ht,?_⟩
      intro hha
      have hne : N.tail e ≠ N.head e := fun heq => hh (heq ▸ ht)
      exact hh (step ht hha ⟨hne,e,Or.inl ⟨rfl,rfl⟩⟩)
    · apply (N.mem_cut A e).mpr
      refine Or.inr ⟨hBA hh,?_⟩
      intro hta
      have hne : N.head e ≠ N.tail e := fun heq => ht (heq ▸ hh)
      exact ht (step hh hta ⟨hne,e,Or.inr ⟨rfl,rfl⟩⟩)
  have hBout : ∃ v, v ∉ B := by
    obtain ⟨r,hr⟩ := hout
    exact ⟨r,fun h => hr (hBA h)⟩
  have hc := (hA.minimal B hsub).resolve_left (N.cut_nonempty h B ⟨a,haB⟩ hBout).ne_empty
  have hEq := N.cuts_equal_subset h hBA hout hc
  apply (SimpleGraph.connected_iff_exists_forall_reachable H).mpr
  refine ⟨⟨a,ha⟩,?_⟩
  intro v
  have hvB : v.val ∈ B := by rw [hEq]; exact v.property
  obtain ⟨_,hv,hp⟩ := Finset.mem_filter.mp hvB
  exact hp

lemma Bond.compl {A : Finset V} (hA : N.Bond A) : N.Bond Aᶜ where
  nonempty := by simpa only [cut_compl] using hA.nonempty
  minimal B hB := by
    rw [cut_compl] at hB ⊢
    exact hA.minimal B hB

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype E] [Fintype F] in
lemma Triangle.corner_iff_incident {s : Finset E} (t : D.Triangle s) (v : F) :
    v ∈ Set.range t.corner ↔ ∃ e ∈ s, D.Incident e v := by
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨t.edge i,?_,?_⟩
    · have hm : t.edge i ∈ Finset.univ.image t.edge := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
      rwa [t.edge_range] at hm
    · rw [D.incident_iff_mem_pair,t.edge_ends]; simp
  · rintro ⟨e,he,hv⟩
    rw [← t.edge_range] at he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    rw [D.incident_iff_mem_pair,t.edge_ends,Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨i,rfl⟩
    · exact ⟨i+1,rfl⟩

omit [Fintype E] [Fintype F] in
lemma Triangle.clique {s : Finset E} (t : D.Triangle s) {i j : Fin 3} (hij : i ≠ j) :
    D.graph.Adj (t.corner i) (t.corner j) := by
  have hne : t.corner i ≠ t.corner j := fun h => hij (t.corner_injective h)
  have hfin : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
  have h := hfin i j hij
  rcases h with rfl | rfl
  · exact ⟨hne,t.edge i,Sym2.eq_iff.mp (t.edge_ends i)⟩
  · exact ⟨hne,t.edge j,(Sym2.eq_iff.mp (t.edge_ends j)).symm⟩

omit [Fintype E] [Fintype F] in
end
end Barnette.Network
end OAI
namespace OAI

/-! Vertex quotients and connected fibers of incidence networks. -/

namespace Barnette.Network
noncomputable section
variable {V W E K : Type*}
open scoped Classical

def push [Fintype V] (q : V → W) : (V → ℝ) →ₗ[ℝ] (W → ℝ) where
  toFun x w := ∑ v, if q v = w then x v else 0
  map_add' x y := by
    ext w
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> simp
  map_smul' c x := by
    ext w
    simp [Finset.mul_sum, mul_ite]

def pull (q : V → W) : (W → ℝ) →ₗ[ℝ] (V → ℝ) :=
  LinearMap.funLeft ℝ ℝ q

@[simp] theorem pull_apply (q : V → W) (f : W → ℝ) (v : V) :
    pull q f v = f (q v) := rfl

@[simp] theorem push_apply [Fintype V] (q : V → W) (x : V → ℝ) (w : W) :
    push q x w = ∑ v, if q v = w then x v else 0 := rfl

def mapVertices (N : Network V E) (q : V → W) : Network W E :=
  ⟨q ∘ N.tail, q ∘ N.head⟩

def restrict (N : Network V E) (j : K → E) : Network V K :=
  ⟨N.tail ∘ j, N.head ∘ j⟩

@[simp] theorem gradient_mapVertices (N : Network V E) (q : V → W) (f : W → ℝ) :
    (N.mapVertices q).gradient f = N.gradient (pull q f) := rfl

@[simp] theorem gradient_restrict (N : Network V E) (j : K → E) (f : V → ℝ) :
    (N.restrict j).gradient f = pull j (N.gradient f) := rfl

variable [Fintype V] [Fintype W] [Fintype E] [Fintype K]

lemma push_adjoint (q : V → W) (x : V → ℝ) (f : W → ℝ) :
    ∑ w, push q x w * f w = ∑ v, x v * pull q f v := by
  classical
  simp only [push_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

lemma push_surjective {q : V → W} (hq : Function.Surjective q) :
    Function.Surjective (push q) := by
  classical
  let r := Function.surjInv hq
  have hr : Function.RightInverse r q := Function.rightInverse_surjInv hq
  intro f
  refine ⟨fun v => if h : v ∈ Set.range r then f (q v) else 0, ?_⟩
  ext w
  simp only [push_apply]
  rw [Finset.sum_eq_single (r w)]
  · simp [hr w]
  · intro v _ hv
    by_cases h : v ∈ Set.range r
    · obtain ⟨z, rfl⟩ := h
      have hz : z ≠ w := fun he => hv (congrArg r he)
      simp [hr z, hz]
    · simp [h]
  · simp

omit [Fintype V] [Fintype W] in
lemma pull_injective {q : V → W} (hq : Function.Surjective q) :
    Function.Injective (pull q) := by
  intro f g h
  ext w
  obtain ⟨v, rfl⟩ := hq w
  exact congrFun h v

lemma eq_of_dot_eq (x y : V → ℝ)
    (h : ∀ f : V → ℝ, ∑ v, x v * f v = ∑ v, y v * f v) : x = y := by
  ext v
  have hh := h (fun w => if w = v then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] using hh

lemma boundary_mapVertices (N : Network V E) (q : V → W) (x : E → ℝ) :
    (N.mapVertices q).boundary x = push q (N.boundary x) := by
  apply eq_of_dot_eq
  intro f
  rw [(N.mapVertices q).boundary_adjoint, N.gradient_mapVertices,
    push_adjoint, N.boundary_adjoint]

lemma boundary_restrict (N : Network V E) (j : K → E) (x : K → ℝ) :
    (N.restrict j).boundary x = N.boundary (push j x) := by
  apply eq_of_dot_eq
  intro f
  rw [(N.restrict j).boundary_adjoint, N.gradient_restrict,
    N.boundary_adjoint, push_adjoint]

omit [Fintype E] in
lemma pull_push_injective {j : K → E} (hj : Function.Injective j) (x : K → ℝ) :
    pull j (push j x) = x := by
  classical
  ext k
  simp [hj.eq_iff]

omit [Fintype E] in
lemma push_eq_zero_outside {j : K → E} (x : K → ℝ) {e : E} (he : e ∉ Set.range j) :
    push j x e = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro k _
  have hk : j k ≠ e := fun h => he ⟨k, h⟩
  simp [hk]

lemma push_pull_subtype (s : Set E) (x : E → ℝ) :
    push (Subtype.val : s → E) (pull Subtype.val x) = fun e => if e ∈ s then x e else 0 := by
  classical
  ext e
  by_cases he : e ∈ s
  · change (pull Subtype.val (push Subtype.val (pull Subtype.val x))) ⟨e, he⟩ = _
    rw [pull_push_injective Subtype.val_injective]
    simp [he]
  · rw [push_eq_zero_outside _ (by simpa using he)]
    simp [he]

def internal (N : Network V E) (q : V → W) : Set E :=
  {e | q (N.tail e) = q (N.head e)}

lemma push_boundary_internal (N : Network V E) (q : V → W)
    (x : N.internal q → ℝ) :
    push q ((N.restrict Subtype.val).boundary x) = 0 := by
  apply eq_of_dot_eq
  intro f
  rw [push_adjoint, (N.restrict _).boundary_adjoint]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro e _
  have he : (N.restrict (Subtype.val : N.internal q → E)).gradient (pull q f) e = 0 := by
    change f (q (N.head e.val)) - f (q (N.tail e.val)) = 0
    rw [e.property]
    exact sub_self _
  rw [he, mul_zero]

def ConnectedFibers (N : Network V E) (q : V → W) : Prop :=
  ∀ v w, q v = q w → (N.restrict (Subtype.val : N.internal q → E)).graph.Reachable v w

omit [Fintype V] [Fintype W] [Fintype E] in
lemma ker_internal_gradient (N : Network V E) {q : V → W}
    (hq : Function.Surjective q) (hc : N.ConnectedFibers q) :
    (N.restrict (Subtype.val : N.internal q → E)).gradient.ker = (pull q).range := by
  classical
  ext f
  constructor
  · intro hf
    let r := Function.surjInv hq
    have hr := Function.rightInverse_surjInv hq
    refine ⟨fun w => f (r w), ?_⟩
    ext v
    exact (N.restrict _).gradient_zero_reachable hf (hc _ _ (hr (q v)))
  · rintro ⟨f, rfl⟩
    apply (N.restrict _).gradient_eq_zero_iff _ |>.mpr
    intro e
    exact congrArg f e.property.symm

lemma range_internal_boundary (N : Network V E) {q : V → W}
    (hq : Function.Surjective q) (hc : N.ConnectedFibers q) :
    (N.restrict (Subtype.val : N.internal q → E)).boundary.range = (push q).ker := by
  classical
  let : DecidableEq (N.internal q) := Classical.decEq _
  let I := N.restrict (Subtype.val : N.internal q → E)
  have hle : I.boundary.range ≤ (push q).ker := by
    rintro _ ⟨x, rfl⟩
    exact N.push_boundary_internal q x
  apply Submodule.eq_of_le_of_finrank_eq hle
  have hk : Module.finrank ℝ I.gradient.ker = Fintype.card W := by
    rw [show I.gradient.ker = (pull q).range from N.ker_internal_gradient hq hc,
      LinearMap.finrank_range_of_inj (pull_injective hq), Module.finrank_pi]
  have hgrad := I.gradient.finrank_range_add_finrank_ker
  have hpush := (push q).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (push_surjective hq), finrank_top,
    Module.finrank_pi, Module.finrank_pi] at hpush
  have hr : Module.finrank ℝ I.boundary.range = Module.finrank ℝ I.gradient.range := by
    rw [I.gradient_matrix, boundary, Matrix.toLin'_apply', Matrix.toLin'_apply',
      ← Matrix.rank, ← Matrix.rank, Matrix.rank_transpose]
  rw [Module.finrank_pi, hk] at hgrad
  omega

end
end Barnette.Network

end OAI

namespace OAI

/-! Connected face regions and the exact disk Euler formula. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

def regionEdges (A : Finset V) : Finset E :=
  Finset.univ.filter fun e => N.tail e ∈ A ∨ N.head e ∈ A

omit [Fintype V] in
@[simp] lemma mem_regionEdges (A : Finset V) (e : E) :
    e ∈ N.regionEdges A ↔ N.tail e ∈ A ∨ N.head e ∈ A := by
  simp [regionEdges]

def regionVertices (A : Finset V) : Finset F :=
  Finset.univ.filter fun z => ∃ e ∈ N.regionEdges A, D.Incident e z

omit [Fintype V] in
@[simp] lemma mem_regionVertices (A : Finset V) (z : F) :
    z ∈ N.regionVertices D A ↔ ∃ e ∈ N.regionEdges A, D.Incident e z := by
  simp [regionVertices]

def region (A : Finset V) : Network (N.regionVertices D A) (N.regionEdges A) where
  tail e := ⟨D.tail e.val, (N.mem_regionVertices D A _).mpr ⟨e.val,e.property,Or.inl rfl⟩⟩
  head e := ⟨D.head e.val, (N.mem_regionVertices D A _).mpr ⟨e.val,e.property,Or.inr rfl⟩⟩

omit [Fintype V] in
lemma region_map (A : Finset V) :
    (N.region D A).mapVertices Subtype.val = D.restrict (Subtype.val : N.regionEdges A → E) := rfl

omit [Fintype V] in
lemma region_boundary (A : Finset V) (x : N.regionEdges A → ℝ) :
    push (Subtype.val : N.regionVertices D A → F) ((N.region D A).boundary x) =
      D.boundary (push Subtype.val x) := by
  rw [← boundary_mapVertices, N.region_map, boundary_restrict]

omit [Fintype V] in
lemma push_subtype_apply (A : Finset V) (f : A → ℝ) (v : A) :
    push (Subtype.val : A → V) f v.val = f v := by
  have h := congrFun (pull_push_injective (E := V) Subtype.val_injective f) v
  exact h

omit [Fintype V] in
lemma push_subtype_outside (A : Finset V) (f : A → ℝ) {v : V} (hv : v ∉ A) :
    push (Subtype.val : A → V) f v = 0 :=
  push_eq_zero_outside f (by simpa using hv)

omit [Fintype V] in
lemma extend_gradient_outside (A : Finset V) (f : A → ℝ) {e : E}
    (he : e ∉ N.regionEdges A) : N.gradient (push (Subtype.val : A → V) f) e = 0 := by
  have hh : N.head e ∉ A := fun h => he ((N.mem_regionEdges A e).mpr (Or.inr h))
  have ht : N.tail e ∉ A := fun h => he ((N.mem_regionEdges A e).mpr (Or.inl h))
  simp only [gradient_apply, push_subtype_outside A f hh, push_subtype_outside A f ht, sub_self]

omit [Fintype V] in
lemma extend_restrict_gradient (A : Finset V) (f : A → ℝ) :
    push (Subtype.val : N.regionEdges A → E)
      (pull Subtype.val (N.gradient (push (Subtype.val : A → V) f))) =
        N.gradient (push (Subtype.val : A → V) f) := by
  ext e
  by_cases he : e ∈ N.regionEdges A
  · exact push_subtype_apply (N.regionEdges A) _ ⟨e,he⟩
  · rw [push_subtype_outside (N.regionEdges A) _ he]
    exact (N.extend_gradient_outside A f he).symm

omit [Fintype V] in

lemma region_connected (A : Finset V) (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    (N.region D A).graph.Connected := by
  let R := N.region D A
  have in_face {v : V} (hv : v ∈ A) {z : F} (hz : z ∈ Set.range (face v).corner) :
      z ∈ N.regionVertices D A := by
    obtain ⟨e,he,hz⟩ := ((face v).corner_iff_incident D z).mp hz
    have hv' := (N.mem_star e v).mp he
    have heA : e ∈ N.regionEdges A := by
      apply (N.mem_regionEdges A e).mpr
      exact hv'.elim (fun he => Or.inl (he ▸ hv)) (fun he => Or.inr (he ▸ hv))
    exact (N.mem_regionVertices D A z).mpr ⟨e,heA,hz⟩
  let a (v : {v // v ∈ A}) : N.regionVertices D A :=
    ⟨(face v.val).corner 0,in_face v.property ⟨0,rfl⟩⟩
  have local_path {v : V} (hv : v ∈ A) {z w : N.regionVertices D A}
      (hz : z.val ∈ Set.range (face v).corner) (hw : w.val ∈ Set.range (face v).corner) :
      R.graph.Reachable z w := by
    obtain ⟨i,hi⟩ := hz
    obtain ⟨j,hj⟩ := hw
    by_cases hij : i = j
    · have he : z = w := Subtype.ext (hi.symm.trans (hij ▸ hj))
      rw [he]
    · have hadj := (face v).clique D hij
      rw [hi,hj] at hadj
      obtain ⟨hne,e,he⟩ := hadj
      have heface : e ∈ N.star v := by
        have hfin : ∀ i j : Fin 3, i ≠ j → j = i+1 ∨ i = j+1 := by decide
        rcases hfin i j hij with h | h
        · have ep : s(D.tail e,D.head e) = s(D.tail ((face v).edge i),D.head ((face v).edge i)) := by
            rw [(face v).edge_ends, ← h, hi, hj]
            exact Sym2.eq_iff.mpr he
          have ee := sD.pair_injective ep
          rw [ee]
          have hm : (face v).edge i ∈ Finset.univ.image (face v).edge :=
            Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
          rwa [(face v).edge_range] at hm
        · have ep : s(D.tail e,D.head e) = s(D.tail ((face v).edge j),D.head ((face v).edge j)) := by
            rw [(face v).edge_ends, ← h, hi, hj]
            exact Sym2.eq_iff.mpr he.symm
          rw [sD.pair_injective ep]
          have hm : (face v).edge j ∈ Finset.univ.image (face v).edge :=
            Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩
          rwa [(face v).edge_range] at hm
      have heA : e ∈ N.regionEdges A := by
        rcases (N.mem_star e v).mp heface with h | h
        · exact (N.mem_regionEdges A e).mpr (Or.inl (h ▸ hv))
        · exact (N.mem_regionEdges A e).mpr (Or.inr (h ▸ hv))
      apply SimpleGraph.Adj.reachable
      refine ⟨fun h => hne (congrArg Subtype.val h),⟨e,heA⟩,?_⟩
      exact he.elim (fun h => Or.inl ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
        (fun h => Or.inr ⟨Subtype.ext h.1,Subtype.ext h.2⟩)
  have step {v w : {v // v ∈ A}} (hvw : (N.graph.induce {v | v ∈ A}).Adj v w) :
      R.graph.Reachable (a v) (a w) := by
    obtain ⟨_,e,he⟩ := hvw
    have hv : N.Incident e v.val := he.elim (fun h => Or.inl h.1) (fun h => Or.inr h.2)
    have hw : N.Incident e w.val := he.elim (fun h => Or.inr h.2) (fun h => Or.inl h.1)
    have hf (u : V) (hu : N.Incident e u) : D.tail e ∈ Set.range (face u).corner :=
      ((face u).corner_iff_incident D _).mpr ⟨e,(N.mem_star e u).mpr hu,Or.inl rfl⟩
    let z : N.regionVertices D A := ⟨D.tail e,in_face v.property (hf _ hv)⟩
    exact (local_path v.property ⟨0,rfl⟩ (hf _ hv)).trans
      (local_path w.property (z := z) (hf _ hw) ⟨0,rfl⟩)
  have all_faces {v w : {v // v ∈ A}} : R.graph.Reachable (a v) (a w) := by
    obtain ⟨p⟩ := hA v w
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h p ih => exact (step h).trans ih
  obtain ⟨v₀⟩ := hA.nonempty
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨a v₀,?_⟩
  intro z
  obtain ⟨e,he,hz⟩ := (N.mem_regionVertices D A z.val).mp z.property
  rcases (N.mem_regionEdges A e).mp he with ht | hh
  · have hf := ((face (N.tail e)).corner_iff_incident D z.val).mpr
      ⟨e,(N.mem_star _ _).mpr (Or.inl rfl),hz⟩
    exact (all_faces (w := ⟨N.tail e,ht⟩)).trans (local_path ht ⟨0,rfl⟩ hf)
  · have hf := ((face (N.head e)).corner_iff_incident D z.val).mpr
      ⟨e,(N.mem_star _ _).mpr (Or.inr rfl),hz⟩
    exact (all_faces (w := ⟨N.head e,hh⟩)).trans (local_path hh ⟨0,rfl⟩ hf)

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

def regionCycleMap (A : Finset V) : (A → ℝ) →ₗ[ℝ] (N.regionEdges A → ℝ) :=
  (pull (Subtype.val : N.regionEdges A → E)).comp
    (N.gradient.comp (push (Subtype.val : A → V)))

omit [Fintype V] in
lemma regionCycleMap_injective (hN : N.graph.Connected) (A : Finset V)
    (hout : ∃ v, v ∉ A) : Function.Injective (N.regionCycleMap A) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro f hf
  change f = 0
  have hz : N.regionCycleMap A f = 0 := hf
  have hg : N.gradient (push (Subtype.val : A → V) f) = 0 := by
    rw [← N.extend_restrict_gradient A f]
    change push (Subtype.val : N.regionEdges A → E) (N.regionCycleMap A f) = 0
    rw [hz,map_zero]
  obtain ⟨r,hr⟩ := hout
  ext v
  have he := N.gradient_zero_reachable hg (hN r v.val)
  rw [push_subtype_outside A f hr, push_subtype_apply A f v] at he
  exact he.symm

omit [Fintype V] in
lemma region_cycles_eq_range (h : N.Duality D) (A : Finset V)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected) :
    (N.region D A).boundary.ker = (N.regionCycleMap A).range := by
  ext x
  constructor
  · intro hx
    have hx' : (N.region D A).boundary x = 0 := hx
    let y : E → ℝ := push (Subtype.val : N.regionEdges A → E) x
    have hy : D.boundary y = 0 := by
      rw [← N.region_boundary D A x, hx',map_zero]
    obtain ⟨f,hf⟩ : ∃ f, N.gradient f = y := by
      have hm : y ∈ D.boundary.ker := hy
      rw [h.dual_cycles_eq_cuts] at hm
      exact hm
    obtain ⟨r⟩ := hAc.nonempty
    have fstep {v w : {v // v ∉ A}}
        (hvw : (N.graph.induce {v | v ∉ A}).Adj v w) : f v.val = f w.val := by
      obtain ⟨_,e,he⟩ := hvw
      have heA : e ∉ N.regionEdges A := by
        rw [N.mem_regionEdges]
        exact he.elim (fun he => by rw [he.1,he.2]; exact not_or.mpr ⟨v.property,w.property⟩)
          (fun he => by rw [he.1,he.2]; exact not_or.mpr ⟨w.property,v.property⟩)
      have hy0 : y e = 0 := push_eq_zero_outside x (by simpa using heA)
      have heq := congrFun hf e
      rw [hy0,gradient_apply,sub_eq_zero] at heq
      exact he.elim (fun he => by rw [he.1,he.2] at heq; exact heq.symm)
        (fun he => by rwa [he.1,he.2] at heq)
    have fconstant (v : {v // v ∉ A}) : f v.val = f r.val := by
      obtain ⟨p⟩ := hAc v r
      induction p with
      | nil => rfl
      | cons h p ih => exact (fstep h).trans ih
    let u : A → ℝ := fun v => f v.val - f r.val
    have hext : push (Subtype.val : A → V) u = f - (fun _ => f r.val) := by
      ext v
      by_cases hv : v ∈ A
      · exact push_subtype_apply A u ⟨v,hv⟩
      · rw [push_subtype_outside A u hv]
        exact (sub_eq_zero.mpr (fconstant ⟨v,hv⟩)).symm
    refine ⟨u,?_⟩
    change pull (Subtype.val : N.regionEdges A → E) (N.gradient (push Subtype.val u)) = x
    rw [hext,map_sub,N.gradient_const,sub_zero,hf]
    exact pull_push_injective Subtype.val_injective x
  · rintro ⟨f,rfl⟩
    have hz : push (Subtype.val : N.regionVertices D A → F)
        ((N.region D A).boundary (N.regionCycleMap A f)) = 0 := by
      rw [N.region_boundary]
      change D.boundary (push (Subtype.val : N.regionEdges A → E)
        (pull Subtype.val (N.gradient (push (Subtype.val : A → V) f)))) = 0
      rw [N.extend_restrict_gradient]
      exact h.dual_conserved_gradient N D _
    have hh := congrArg (pull (Subtype.val : N.regionVertices D A → F)) hz
    rw [pull_push_injective Subtype.val_injective,map_zero] at hh
    exact hh

omit [Fintype V] in
lemma region_dim_cycles (h : N.Duality D) (A : Finset V)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected) :
    Module.finrank ℝ (N.region D A).boundary.ker = A.card := by
  rw [N.region_cycles_eq_range D h A hAc,
    LinearMap.finrank_range_of_inj (N.regionCycleMap_injective h.connected A ?_),
    Module.finrank_pi,Fintype.card_coe]
  obtain ⟨v⟩ := hAc.nonempty
  exact ⟨v.val,v.property⟩

omit [Fintype V] in

theorem region_euler (h : N.Duality D) (A : Finset V)
    (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    A.card + (N.regionVertices D A).card = (N.regionEdges A).card + 1 := by
  have hh := (N.region D A).dim_cycles (N.region_connected D A hA sD face)
  rwa [N.region_dim_cycles D h A hAc,Fintype.card_coe,Fintype.card_coe] at hh

end
end Barnette.Network

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  (N : Network V E) (D : Network F E)

omit [Fintype V] in
lemma sum_stars (hN : N.Simple) (A : Finset V) :
    ∑ v ∈ A, (N.star v).card =
      ∑ e, ((if N.tail e ∈ A then 1 else 0) + (if N.head e ∈ A then 1 else 0)) := by
  calc
    ∑ v ∈ A, (N.star v).card =
      ∑ v ∈ A, ∑ e, ((if N.tail e = v then 1 else 0) + (if N.head e = v then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [star,Finset.card_filter]
        simp only [Incident]
        apply Finset.sum_congr rfl
        intro e _
        have hne := hN.loopless e
        by_cases ht : N.tail e = v <;> by_cases hh : N.head e = v <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e _
      simp [Finset.sum_add_distrib]

lemma cubic_region_count (hN : N.Simple) (hc : N.graph.IsRegularOfDegree 3) (A : Finset V) :
    3 * A.card + (N.cut A).card = 2 * (N.regionEdges A).card := by
  have hsum := N.sum_stars hN A
  have hv : (∑ v ∈ A, (N.star v).card) = 3 * A.card := by
    have hc' : ∀ v, N.graph.degree v = 3 := hc
    simp only [N.card_star hN,hc']
    simp [Nat.mul_comm]
  rw [hv] at hsum
  rw [hsum]
  simp only [cut,regionEdges,Finset.card_filter,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases ht : N.tail e ∈ A <;> by_cases hh : N.head e ∈ A <;> simp [ht,hh]

lemma disk_euler_count (h : N.Duality D) (hN : N.Simple)
    (hc : N.graph.IsRegularOfDegree 3) (A : Finset V)
    (hA : (N.graph.induce {v | v ∈ A}).Connected)
    (hAc : (N.graph.induce {v | v ∉ A}).Connected)
    (sD : D.Simple) (face : ∀ v, D.Triangle (N.star v)) :
    (A.card : ℤ) = 2 * (N.regionVertices D A).card - (N.cut A).card - 2 := by
  have he := N.region_euler D h A hA hAc sD face
  have hc := N.cubic_region_count hN hc A
  omega

end
end Barnette.Network

end OAI
namespace OAI
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)
omit [Fintype V] [Fintype E] in
lemma connected_of_kernel_constants [Nonempty V]
    (hc : ∀ f : V → ℝ, N.gradient f = 0 → ∀ v w, f v = f w) : N.graph.Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, inferInstance⟩
  intro v w
  by_contra hw
  let f : V → ℝ := fun z => if N.graph.Reachable v z then 1 else 0
  have hf : N.gradient f = 0 := by
    apply (N.gradient_eq_zero_iff f).mpr
    intro e
    have he := N.edge_reachable e
    have hh : N.graph.Reachable v (N.head e) ↔ N.graph.Reachable v (N.tail e) :=
      ⟨fun h => h.trans he.symm, fun h => h.trans he⟩
    simp only [f, hh]
  have he := hc f hf v w
  simp [f, hw] at he

variable {F : Type*} [Fintype F]
abbrev Components (H : Network F E) := H.graph.ConnectedComponent

instance componentsFintype (H : Network F E) : Fintype H.Components := Fintype.ofFinite _

def componentMap (H : Network F E) : F → H.Components := H.graph.connectedComponentMk

omit [Fintype E] [Fintype F] in
lemma componentMap_surjective (H : Network F E) : Function.Surjective H.componentMap := by
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h f => exact ⟨f, rfl⟩

omit [Fintype E] [Fintype F] in
lemma gradient_componentMap (H : Network F E) (f : H.Components → ℝ) :
    H.gradient (pull H.componentMap f) = 0 := by
  apply (H.gradient_eq_zero_iff _).mpr
  intro e
  exact congrArg f (SimpleGraph.ConnectedComponent.sound (H.edge_reachable e)).symm

omit [Fintype E] [Fintype F] in
lemma descends_components (H : Network F E) (g : F → ℝ) (hg : H.gradient g = 0) :
    ∃ f : H.Components → ℝ, pull H.componentMap f = g := by
  refine ⟨Quot.lift g (fun v w h => H.gradient_zero_reachable hg h), ?_⟩
  rfl

end
end Barnette.Network
namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V E : Type*} [Fintype V] [Fintype E] (N : Network V E)

omit [Fintype V] in
lemma boundary_range_restrict (s : Set E) :
    (N.restrict (Subtype.val : s → E)).boundary.range =
      Submodule.span ℝ (N.incidence.col '' s) := by
  let : DecidableEq s := Classical.decEq _
  rw [boundary, Matrix.range_toLin']
  congr 1
  ext x
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.val, e.property, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨⟨e, he⟩, rfl⟩

omit [Fintype V] in

lemma exists_independent_restriction (s : Set E) :
    ∃ r ⊆ s,
      Function.Injective (N.restrict (Subtype.val : r → E)).boundary ∧
      (N.restrict (Subtype.val : r → E)).boundary.range =
        (N.restrict (Subtype.val : s → E)).boundary.range := by
  obtain ⟨r, hrs, _, hspan, hi⟩ := exists_linearIndepOn_extension
    (v := N.incidence.col) (linearIndepOn_empty ℝ _) (Set.empty_subset s)
  refine ⟨r, hrs, ?_, ?_⟩
  · exact Matrix.mulVec_injective_iff.mpr hi
  · rw [N.boundary_range_restrict, N.boundary_range_restrict]
    apply le_antisymm
    · exact Submodule.span_mono (Set.image_mono hrs)
    · exact Submodule.span_le.mpr hspan

variable {F : Type*} [Fintype F] (D : Network F E)

lemma duality_of_first_exact (hN : N.graph.Connected) (hD : D.graph.Connected)
    (he : N.boundary.ker = D.gradient.range) : N.Duality D := by
  have ho : ∀ f, N.boundary (D.gradient f) = 0 := by
    intro f
    change D.gradient f ∈ N.boundary.ker
    rw [he]
    exact ⟨f, rfl⟩
  have h₁ := N.dim_cycles hN
  rw [he] at h₁
  have h₂ := D.rank_gradient hD
  exact N.duality_of_orth_card D hN hD (by omega) ho

end
end Barnette.Network

end OAI

namespace OAI

/-! Exact duality under taking minors. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
universe uF
variable {V E W K : Type*} {F : Type uF} [Fintype V] [Fintype E] [Fintype F]
  [Fintype W] [Fintype K]

omit [Fintype E] in
lemma push_pull_injective {j : K → E} (hj : Function.Injective j) (x : E → ℝ) :
    push j (pull j x) = fun e => if e ∈ Set.range j then x e else 0 := by
  ext e
  by_cases he : e ∈ Set.range j
  · obtain ⟨k, rfl⟩ := he
    have h := congrFun (pull_push_injective hj (pull j x)) k
    simpa only [pull_apply, Set.mem_range_self, ite_true] using h
  · rw [push_eq_zero_outside _ he]
    simp only [he, ite_false]

omit [Fintype K] in
lemma pull_push_disjoint {j : K → E} (r : Set E)
    (hr : ∀ k, j k ∉ r) (x : r → ℝ) :
    pull j (push (Subtype.val : r → E) x) = 0 := by
  ext k
  exact push_eq_zero_outside x (by simpa using hr k)

lemma split_support {j : K → E} (hj : Function.Injective j) (r : Set E)
    (hr : ∀ k, j k ∉ r) (x : E → ℝ)
    (hx : ∀ e, e ∉ r → e ∉ Set.range j → x e = 0) :
    x = push j (pull j x) + push (Subtype.val : r → E) (pull Subtype.val x) := by
  rw [push_pull_injective hj, push_pull_subtype]
  ext e
  by_cases he : e ∈ r
  · have hj' : e ∉ Set.range j := by
      rintro ⟨k, rfl⟩
      exact hr k he
    simp only [Pi.add_apply, he, hj', ite_true, ite_false, zero_add]
  · by_cases hj' : e ∈ Set.range j
    · simp only [Pi.add_apply, he, hj', ite_true, ite_false, add_zero]
    · simp only [Pi.add_apply, he, hj', ite_false, hx e he hj', zero_add]

lemma push_boundary_on_internal (N : Network V E) (q : V → W) (r : Set E)
    (hr : r ⊆ N.internal q) (x : r → ℝ) :
    push q ((N.restrict Subtype.val).boundary x) = 0 := by
  apply eq_of_dot_eq
  intro f
  rw [push_adjoint, (N.restrict _).boundary_adjoint]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  apply Finset.sum_eq_zero
  intro e _
  have he : (N.restrict (Subtype.val : r → E)).gradient (pull q f) e = 0 := by
    change f (q (N.head e.val)) - f (q (N.tail e.val)) = 0
    rw [show q (N.tail e.val) = q (N.head e.val) from hr e.property]
    exact sub_self _
  rw [he, mul_zero]

theorem Duality.minor (N : Network V E) (D : Network F E) (h : N.Duality D)
    (q : V → W) (hq : Function.Surjective q) (hc : N.ConnectedFibers q)
    (j : K → E) (hj : Function.Injective j)
    (hjext : ∀ k, q (N.tail (j k)) ≠ q (N.head (j k)))
    (hM : ((N.mapVertices q).restrict j).graph.Connected) :
    ∃ (L : Type uF) (_ : Fintype L) (dual : Network L K),
      ((N.mapVertices q).restrict j).Duality dual := by
  obtain ⟨r, hr, hir, her⟩ := N.exists_independent_restriction (N.internal q)
  have hrj : ∀ k, j k ∉ r := fun k hk => hjext k (hr hk)
  let d : Set E := {e | e ∉ r ∧ e ∉ Set.range j}
  let H := D.restrict (Subtype.val : d → E)
  let qD := H.componentMap
  let L := (D.mapVertices qD).restrict j
  let M := (N.mapVertices q).restrict j
  have hqD : Function.Surjective qD := H.componentMap_surjective
  have zeroD (f : H.Components → ℝ) (e : E) (he : e ∈ d) :
      D.gradient (pull qD f) e = 0 := congrFun (H.gradient_componentMap f) ⟨e, he⟩
  have orth (f : F → ℝ) : N.boundary (D.gradient f) = 0 := by
    change D.gradient f ∈ N.boundary.ker
    rw [h.cycles_eq_cuts]
    exact ⟨f, rfl⟩
  have hle : L.gradient.range ≤ M.boundary.ker := by
    rintro _ ⟨f, rfl⟩
    have hs := split_support hj r hrj (D.gradient (pull qD f))
      (fun e he hej => zeroD f e ⟨he, hej⟩)
    have hz := congrArg (push q) (orth (pull qD f))
    rw [hs, map_add, map_add, map_zero,
      ← boundary_restrict, ← boundary_restrict,
      push_boundary_on_internal N q r hr, add_zero] at hz
    change M.boundary (L.gradient f) = 0
    rw [boundary_restrict, boundary_mapVertices]
    simpa only [boundary_restrict, L, gradient_restrict, gradient_mapVertices] using hz
  have hge : M.boundary.ker ≤ L.gradient.range := by
    intro x hx
    have hz : push q (N.boundary (push j x)) = 0 := by
      have he : M.boundary x = 0 := hx
      simpa only [M, boundary_restrict, boundary_mapVertices] using he
    have hy : N.boundary (push j x) ∈ (N.restrict (Subtype.val : r → E)).boundary.range := by
      rw [her, N.range_internal_boundary hq hc]
      exact hz
    obtain ⟨y, hy⟩ := hy
    let z := push j x - push (Subtype.val : r → E) y
    have hzb : N.boundary z = 0 := by
      rw [map_sub, ← N.boundary_restrict (Subtype.val : r → E) y, hy, sub_self]
    have hzg : z ∈ D.gradient.range := by rw [← h.cycles_eq_cuts]; exact hzb
    obtain ⟨g, hg⟩ := hzg
    have hgH : H.gradient g = 0 := by
      ext e
      change D.gradient g e.val = 0
      rw [hg]
      have he : e.val ∉ Set.range (Subtype.val : r → E) := by simpa using e.property.1
      simp only [z, Pi.sub_apply, push_eq_zero_outside x e.property.2,
        push_eq_zero_outside y he, sub_self]
    obtain ⟨f, hf⟩ := H.descends_components g hgH
    refine ⟨f, ?_⟩
    change pull j (D.gradient (pull qD f)) = x
    rw [hf, hg, map_sub, pull_push_injective hj, pull_push_disjoint r hrj, sub_zero]
  have hLc : L.graph.Connected := by
    have : Nonempty F := h.dual_connected.nonempty
    have : Nonempty H.Components := Nonempty.map qD inferInstance
    apply L.connected_of_kernel_constants
    intro f hf a b
    have hs := split_support hj r hrj (D.gradient (pull qD f))
      (fun e he hej => zeroD f e ⟨he, hej⟩)
    have hjzero : pull j (D.gradient (pull qD f)) = 0 := hf
    rw [hjzero, map_zero, zero_add] at hs
    have hz := orth (pull qD f)
    rw [hs, ← boundary_restrict] at hz
    have hrzero : pull (Subtype.val : r → E) (D.gradient (pull qD f)) = 0 := by
      apply hir
      simpa only [map_zero] using hz
    rw [hrzero, map_zero] at hs
    obtain ⟨a', rfl⟩ := hqD a
    obtain ⟨b', rfl⟩ := hqD b
    exact D.gradient_zero_reachable hs (h.dual_connected a' b')
  exact ⟨H.Components, inferInstance, L, M.duality_of_first_exact L hM hLc (le_antisymm hge hle)⟩

end
end Barnette.Network
end OAI
namespace OAI

/-! Compact connected arc traces and uniform positive thickenings. -/

namespace Barnette.PlaneEmbedding

noncomputable section

variable {V : Type*} {G : SimpleGraph V} (E : PlaneEmbedding G)

def curve (d : G.Dart) : Path (E.point d.fst) (E.point d.snd) :=
  E.arc d.fst d.snd d.adj

@[simp] theorem curve_zero (d : G.Dart) : E.curve d 0 = E.point d.fst :=
  (E.curve d).source

@[simp] theorem curve_one (d : G.Dart) : E.curve d 1 = E.point d.snd :=
  (E.curve d).target

theorem curve_injective (d : G.Dart) : Function.Injective (E.curve d) :=
  E.arc_injective d.fst d.snd d.adj

theorem curve_symm (d : G.Dart) (t : unitInterval) :
    E.curve d.symm t = E.curve d (unitInterval.symm t) := by
  change E.arc d.snd d.fst d.adj.symm t = _
  rw [E.arc_reverse]
  rfl

theorem curve_eq_point_iff (d : G.Dart) (t : unitInterval) (v : V) :
    E.curve d t = E.point v ↔ (t = 0 ∧ v = d.fst) ∨ (t = 1 ∧ v = d.snd) := by
  constructor
  · exact E.arc_avoids_vertices d.fst d.snd d.adj t v
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem curve_eq_curve_interior {d e : G.Dart} {t s : unitInterval}
    (ht₀ : t ≠ 0) (ht₁ : t ≠ 1) (hs₀ : s ≠ 0) (hs₁ : s ≠ 1)
    (h : E.curve d t = E.curve e s) : d = e ∨ d = e.symm := by
  rcases E.interiors_disjoint d.fst d.snd e.fst e.snd d.adj e.adj
    t s ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact Or.inl (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))
  · exact Or.inr (SimpleGraph.Dart.ext _ _ (Prod.ext h.1 h.2))

private def third : unitInterval := ⟨1 / 3, by norm_num⟩
private def twoThirds : unitInterval := ⟨2 / 3, by norm_num⟩

def trace (d : G.Dart) (a b : unitInterval) : Set (ℝ × ℝ) :=
  (E.curve d) '' Set.Icc a b

theorem trace_compact (d : G.Dart) (a b : unitInterval) :
    IsCompact (E.trace d a b) :=
  isCompact_Icc.image (E.curve d).continuous

theorem trace_preconnected (d : G.Dart) (a b : unitInterval) :
    IsPreconnected (E.trace d a b) :=
  isPreconnected_Icc.image _ (E.curve d).continuous.continuousOn

def branch (v : V) : Set (ℝ × ℝ) :=
  {E.point v} ∪ ⋃ d : {d : G.Dart // d.fst = v}, E.trace d.val 0 third

def core (d : G.Dart) : Set (ℝ × ℝ) := E.trace d third twoThirds

theorem branch_point (v : V) : E.point v ∈ E.branch v :=
  Or.inl rfl

theorem branch_compact [Finite V] (v : V) : IsCompact (E.branch v) := by
  classical
  have : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  exact isCompact_singleton.union (isCompact_iUnion fun d => E.trace_compact d.val 0 third)

theorem core_compact (d : G.Dart) : IsCompact (E.core d) := E.trace_compact _ _ _

theorem core_preconnected (d : G.Dart) : IsPreconnected (E.core d) :=
  E.trace_preconnected _ _ _

private theorem initial_meeting {d e : G.Dart} {t s : unitInterval}
    (ht : (t : ℝ) ≤ 1 / 3) (hs : (s : ℝ) ≤ 1 / 3)
    (h : E.curve d t = E.curve e s) : d.fst = e.fst := by
  have ht₁ : t ≠ 1 := by intro heq; subst t; norm_num at ht
  have hs₁ : s ≠ 1 := by intro heq; subst s; norm_num at hs
  by_cases ht₀ : t = 0
  · subst t
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact h.2
    · exact (hs₁ h.1).elim
  by_cases hs₀ : s = 0
  · subst s
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff d t e.fst).mp h with h | h
    · exact h.2.symm
    · exact (ht₁ h.1).elim
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with heq | heq
  · exact congrArg (fun d : G.Dart => d.fst) heq
  · subst d
    rw [E.curve_symm] at h
    have hp := congrArg Subtype.val (E.curve_injective e h)
    simp only [unitInterval.coe_symm_eq] at hp
    linarith

theorem branch_disjoint {v w : V} (hvw : v ≠ w) :
    Disjoint (E.branch v) (E.branch w) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact hvw (E.point_injective (hp.symm.trans hq))
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hq
    have ha : E.curve d t = E.point v := heq.trans hp
    rcases (E.curve_eq_point_iff d t v).mp ha with ha | ha
    · exact hvw (ha.2.trans hd)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this
      norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    have ha : E.curve d t = E.point w := heq.trans hq
    rcases (E.curve_eq_point_iff d t w).mp ha with ha | ha
    · exact hvw (hd.symm.trans ha.2.symm)
    · have : (1 : unitInterval) ≤ third := ha.1 ▸ ht.2
      change (1 : ℝ) ≤ 1 / 3 at this
      norm_num at this
  · obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
    obtain ⟨⟨e, he⟩, s, hs, heq'⟩ := Set.mem_iUnion.mp hq
    exact hvw (hd.symm.trans ((E.initial_meeting ht.2 hs.2 (heq.trans heq'.symm)).trans he))

private theorem middle_nonendpoint {t : unitInterval} (ht : t ∈ Set.Icc third twoThirds) :
    t ≠ 0 ∧ t ≠ 1 := by
  constructor
  · intro h
    have hh : (1 : ℝ) / 3 ≤ t := ht.1
    rw [h] at hh
    norm_num at hh
  · intro h
    have hh : (t : ℝ) ≤ 2 / 3 := ht.2
    rw [h] at hh
    norm_num at hh

theorem core_avoids_vertices (d : G.Dart) (v : V) : E.point v ∉ E.core d := by
  rintro ⟨t, ht, heq⟩
  have hn := middle_nonendpoint ht
  rcases (E.curve_eq_point_iff d t v).mp heq with h | h
  · exact hn.1 h.1
  · exact hn.2 h.1

theorem core_disjoint {d e : G.Dart} (hde : d.edge ≠ e.edge) :
    Disjoint (E.core d) (E.core e) := by
  rw [Set.disjoint_left]
  rintro p ⟨t, ht, heq⟩ ⟨s, hs, heq'⟩
  obtain ⟨ht₀, ht₁⟩ := middle_nonendpoint ht
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ (heq.trans heq'.symm) with h | h
  · exact hde (congrArg SimpleGraph.Dart.edge h)
  · exact hde ((congrArg SimpleGraph.Dart.edge h).trans e.edge_symm)

theorem branch_core_disjoint {v : V} {e : G.Dart}
    (hv₁ : v ≠ e.fst) (hv₂ : v ≠ e.snd) : Disjoint (E.branch v) (E.core e) := by
  rw [Set.disjoint_left]
  intro p hp hq
  rcases hp with hp | hp
  · exact E.core_avoids_vertices e v (hp ▸ hq)
  obtain ⟨⟨d, hd⟩, t, ht, heq⟩ := Set.mem_iUnion.mp hp
  obtain ⟨s, hs, heq'⟩ := hq
  have h : E.curve d t = E.curve e s := heq.trans heq'.symm
  obtain ⟨hs₀, hs₁⟩ := middle_nonendpoint hs
  have ht₁ : t ≠ 1 := by
    intro heq
    have hh : (t : ℝ) ≤ 1 / 3 := ht.2
    rw [heq] at hh
    norm_num at hh
  by_cases ht₀ : t = 0
  · subst t
    rw [E.curve_zero] at h
    rcases (E.curve_eq_point_iff e s d.fst).mp h.symm with h | h
    · exact hs₀ h.1
    · exact hs₁ h.1
  rcases E.curve_eq_curve_interior ht₀ ht₁ hs₀ hs₁ h with h | h
  · exact hv₁ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))
  · exact hv₂ (hd.symm.trans (congrArg (fun d : G.Dart => d.fst) h))

theorem branch_preconnected (v : V) : IsPreconnected (E.branch v) := by
  apply isPreconnected_of_forall (E.point v)
  intro y hy
  rcases hy with hy | hy
  · exact ⟨{E.point v}, Set.subset_union_left, rfl, hy, isPreconnected_singleton⟩
  · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hy
    refine ⟨E.trace d.val 0 third, ?_, ?_, hd, E.trace_preconnected _ _ _⟩
    · exact fun x hx => Or.inr (Set.mem_iUnion.mpr ⟨d, hx⟩)
    · refine ⟨0, ⟨le_rfl, ?_⟩, ?_⟩
      · change (0 : ℝ) ≤ 1 / 3
        norm_num
      · simpa only [E.curve_zero] using congrArg E.point d.property

theorem branch_connected (v : V) : IsConnected (E.branch v) :=
  ⟨⟨_, E.branch_point v⟩, E.branch_preconnected v⟩

private theorem third_le_twoThirds : third ≤ twoThirds := by
  change (1 : ℝ) / 3 ≤ 2 / 3
  norm_num

private theorem symm_third : unitInterval.symm third = twoThirds := by
  apply Subtype.ext
  change 1 - (1 : ℝ) / 3 = 2 / 3
  norm_num

theorem core_connected (d : G.Dart) : IsConnected (E.core d) :=
  ⟨⟨E.curve d third, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩,
    E.core_preconnected d⟩

theorem branch_core_meets (d : G.Dart) :
    (E.branch d.fst ∩ E.core d).Nonempty ∧ (E.branch d.snd ∩ E.core d).Nonempty := by
  constructor
  · refine ⟨E.curve d third, ?_, third, ⟨le_rfl, third_le_twoThirds⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d, rfl⟩, third, ⟨?_, le_rfl⟩, rfl⟩)
    change (0 : ℝ) ≤ 1 / 3
    norm_num
  · refine ⟨E.curve d twoThirds, ?_, twoThirds, ⟨third_le_twoThirds, le_rfl⟩, rfl⟩
    refine Or.inr (Set.mem_iUnion.mpr ⟨⟨d.symm, rfl⟩, third, ⟨?_, le_rfl⟩, ?_⟩)
    · change (0 : ℝ) ≤ 1 / 3
      norm_num
    · rw [E.curve_symm, symm_third]

theorem finite_positive_radius {ι : Type*} [Finite ι] (r : ι → ℝ)
    (hr : ∀ i, 0 < r i) : ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ r i := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (s : Finset ι) : ∃ δ : ℝ, 0 < δ ∧ ∀ i ∈ s, δ ≤ r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | @insert a s ha ih =>
      obtain ⟨δ, hδ, h⟩ := ih
      refine ⟨min δ (r a), lt_min hδ (hr a), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (h i hi)
  obtain ⟨δ, hδ, h⟩ := aux Finset.univ
  exact ⟨δ, hδ, fun i => h i (Finset.mem_univ i)⟩

theorem uniform_thickening {ι : Type*} [Finite ι] (K : ι → Set (ℝ × ℝ))
    (hK : ∀ i, IsCompact (K i)) (R : ι → ι → Prop)
    (hR : ∀ i j, R i j → Disjoint (K i) (K j)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ i j, R i j →
      Disjoint (Metric.thickening δ (K i)) (Metric.thickening δ (K j)) := by
  classical
  let I := {p : ι × ι // R p.1 p.2}
  have hex (p : I) : ∃ δ : ℝ, 0 < δ ∧
      Disjoint (Metric.thickening δ (K p.val.1)) (Metric.thickening δ (K p.val.2)) :=
    (hR _ _ p.property).exists_thickenings (hK _) (hK _).isClosed
  choose r hr hd using hex
  obtain ⟨δ, hδ, hle⟩ := finite_positive_radius r hr
  refine ⟨δ, hδ, ?_⟩
  intro i j hij
  let p : I := ⟨(i, j), hij⟩
  exact (hd p).mono (Metric.thickening_mono (hle p) _) (Metric.thickening_mono (hle p) _)

end
end Barnette.PlaneEmbedding

end OAI

namespace OAI

/-! Ordinary square cells and connected finite lattice corridors. -/

namespace Barnette.SquareGrid

noncomputable section

def graph : SimpleGraph (ℤ × ℤ) where
  Adj a b := ((a.1 + 1 = b.1 ∨ b.1 + 1 = a.1) ∧ a.2 = b.2) ∨
    ((a.2 + 1 = b.2 ∨ b.2 + 1 = a.2) ∧ a.1 = b.1)
  symm := ⟨by
    intro a b h
    rcases h with ⟨h, he⟩ | ⟨h, he⟩
    · exact Or.inl ⟨h.symm, he.symm⟩
    · exact Or.inr ⟨h.symm, he.symm⟩⟩
  loopless := ⟨by intro a h; rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

def cell (δ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Icc (δ * z.1) (δ * ((z.1 : ℝ) + 1)) ×ˢ
    Set.Icc (δ * z.2) (δ * ((z.2 : ℝ) + 1))

def cells (δ : ℝ) (K : Set (ℝ × ℝ)) : Set (ℤ × ℤ) :=
  {z | (cell δ z ∩ K).Nonempty}

theorem cell_closed (δ : ℝ) (z : ℤ × ℤ) : IsClosed (cell δ z) :=
  isClosed_Icc.prod isClosed_Icc

theorem cell_cover {δ : ℝ} (hδ : 0 < δ) (p : ℝ × ℝ) : ∃ z, p ∈ cell δ z := by
  refine ⟨(⌊p.1 / δ⌋, ⌊p.2 / δ⌋), ?_⟩
  constructor
  · constructor
    · have h := (le_div_iff₀ hδ).mp (Int.floor_le (p.1 / δ))
      simpa only [mul_comm] using h
    · have h := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.1 / δ))
      exact le_of_lt (by simpa only [mul_comm] using h)
  · constructor
    · have h := (le_div_iff₀ hδ).mp (Int.floor_le (p.2 / δ))
      simpa only [mul_comm] using h
    · have h := (div_lt_iff₀ hδ).mp (Int.lt_floor_add_one (p.2 / δ))
      exact le_of_lt (by simpa only [mul_comm] using h)

theorem subset_union_cells {δ : ℝ} (hδ : 0 < δ) (K : Set (ℝ × ℝ)) :
    K ⊆ ⋃ z : cells δ K, cell δ z.val := by
  intro p hp
  obtain ⟨z, hz⟩ := cell_cover hδ p
  exact Set.mem_iUnion.mpr ⟨⟨z, p, hz, hp⟩, hz⟩

private theorem int_bound_of_cell {δ R : ℝ} (hδ : 0 < δ) {a : ℤ} {x : ℝ}
    (hx : -R ≤ x ∧ x ≤ R) (ha : δ * a ≤ x ∧ x ≤ δ * ((a : ℝ) + 1)) :
    -(R / δ + 1) ≤ (a : ℝ) ∧ (a : ℝ) ≤ R / δ + 1 := by
  have hu : (a : ℝ) ≤ R / δ :=
    (le_div_iff₀ hδ).mpr (by nlinarith [ha.1, hx.2])
  have hl : -R / δ ≤ (a : ℝ) + 1 :=
    (div_le_iff₀ hδ).mpr (by nlinarith [ha.2, hx.1])
  rw [neg_div] at hl
  constructor <;> linarith

theorem cells_finite {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) : (cells δ K).Finite := by
  obtain ⟨R, _, hR⟩ := hK.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_int_ge (R / δ + 1)
  apply ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset
  rintro z ⟨p, hp, hpK⟩
  have hp₁ : -R ≤ p.1 ∧ p.1 ≤ R := abs_le.mp ((norm_fst_le p).trans (hR p hpK))
  have hp₂ : -R ≤ p.2 ∧ p.2 ≤ R := abs_le.mp ((norm_snd_le p).trans (hR p hpK))
  obtain ⟨hz₁, hz₁'⟩ := int_bound_of_cell hδ hp₁ hp.1
  obtain ⟨hz₂, hz₂'⟩ := int_bound_of_cell hδ hp₂ hp.2
  have hb₁ : (-(N : ℝ)) ≤ z.1 ∧ (z.1 : ℝ) ≤ N := by constructor <;> linarith
  have hb₂ : (-(N : ℝ)) ≤ z.2 ∧ (z.2 : ℝ) ≤ N := by constructor <;> linarith
  exact ⟨⟨by exact_mod_cast hb₁.1, by exact_mod_cast hb₁.2⟩,
    ⟨by exact_mod_cast hb₂.1, by exact_mod_cast hb₂.2⟩⟩

theorem dist_le_of_mem_cell {δ : ℝ} {z : ℤ × ℤ} {p q : ℝ × ℝ}
    (hp : p ∈ cell δ z) (hq : q ∈ cell δ z) : dist p q ≤ δ := by
  rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  constructor <;> rw [abs_le] <;> constructor <;>
    nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2, hq.1.1, hq.1.2, hq.2.1, hq.2.2]

theorem cell_subset_thickening {δ ε : ℝ} (hδε : δ < ε) {K : Set (ℝ × ℝ)}
    {z : ℤ × ℤ} (hz : z ∈ cells δ K) : cell δ z ⊆ Metric.thickening ε K := by
  obtain ⟨q, hq, hqK⟩ := hz
  intro p hp
  exact Metric.mem_thickening_iff.mpr ⟨q, hqK, (dist_le_of_mem_cell hp hq).trans_lt hδε⟩

theorem cells_disjoint {δ ε : ℝ} (hδε : δ < ε)
    {K L : Set (ℝ × ℝ)}
    (hKL : Disjoint (Metric.thickening ε K) (Metric.thickening ε L)) :
    Disjoint (cells δ K) (cells δ L) := by
  rw [Set.disjoint_left] at hKL ⊢
  intro z hz hz'
  have hzp := hz
  obtain ⟨p, hp, _⟩ := hzp
  exact hKL (cell_subset_thickening hδε hz hp) (cell_subset_thickening hδε hz' hp)

end
end Barnette.SquareGrid
namespace Barnette.SquareGrid

noncomputable section

theorem finite_closed_cover_preconnected {ι α : Type*} [Finite ι] [TopologicalSpace α]
    (H : SimpleGraph ι) (K : Set α) (C : ι → Set α)
    (hK : IsPreconnected K) (hC : ∀ i, IsClosed (C i))
    (hcover : K ⊆ ⋃ i, C i) (hne : ∀ i, (K ∩ C i).Nonempty)
    (hjoin : ∀ p ∈ K, ∀ i j, p ∈ C i → p ∈ C j → H.Reachable i j) :
    H.Preconnected := by
  classical
  intro a b
  by_contra hab
  let U : Set α := ⋃ i : {i // H.Reachable a i}, C i.val
  let W : Set α := ⋃ i : {i // ¬H.Reachable a i}, C i.val
  have hU : IsClosed U := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun i => hC i.val)
  have hUW : K ⊆ U ∪ W := by
    intro p hp
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcover hp)
    by_cases hai : H.Reachable a i
    · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i, hai⟩, hi⟩)
  have haU : (K ∩ U).Nonempty := by
    obtain ⟨p, hpK, hpa⟩ := hne a
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨a, .rfl⟩, hpa⟩⟩
  have hbW : (K ∩ W).Nonempty := by
    obtain ⟨p, hpK, hpb⟩ := hne b
    exact ⟨p, hpK, Set.mem_iUnion.mpr ⟨⟨b, hab⟩, hpb⟩⟩
  obtain ⟨p, hpK, hpU, hpW⟩ :=
    isPreconnected_closed_iff.mp hK U W hU hW hUW haU hbW
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hpU
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hpW
  exact j.property (i.property.trans (hjoin p hpK i.val j.val hi hj))

private theorem coordinates_close {δ : ℝ} (hδ : 0 < δ) {a b : ℤ} {p : ℝ}
    (ha : δ * a ≤ p ∧ p ≤ δ * ((a : ℝ) + 1))
    (hb : δ * b ≤ p ∧ p ≤ δ * ((b : ℝ) + 1)) :
    a ≤ b + 1 ∧ b ≤ a + 1 := by
  have hab : (a : ℝ) ≤ (b : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (ha.1.trans hb.2)
  have hba : (b : ℝ) ≤ (a : ℝ) + 1 := (mul_le_mul_iff_right₀ hδ).mp (hb.1.trans ha.2)
  exact ⟨by exact_mod_cast hab, by exact_mod_cast hba⟩

theorem reachable_of_common_point {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    {p : ℝ × ℝ} (hp : p ∈ K) (a b : cells δ K)
    (ha : p ∈ cell δ a.val) (hb : p ∈ cell δ b.val) :
    (graph.induce (cells δ K)).Reachable a b := by
  obtain ⟨hx, hx'⟩ := coordinates_close hδ ha.1 hb.1
  obtain ⟨hy, hy'⟩ := coordinates_close hδ ha.2 hb.2
  let c : cells δ K := ⟨(b.val.1, a.val.2), p, ⟨hb.1, ha.2⟩, hp⟩
  have hac : (graph.induce (cells δ K)).Reachable a c := by
    by_cases h : a.val.1 = b.val.1
    · have heq : a = c := Subtype.ext (Prod.ext h rfl)
      rw [← heq]
    · apply SimpleGraph.Adj.reachable
      change graph.Adj a.val c.val
      exact Or.inl ⟨by dsimp [c]; omega, rfl⟩
  have hcb : (graph.induce (cells δ K)).Reachable c b := by
    by_cases h : a.val.2 = b.val.2
    · have heq : c = b := Subtype.ext (Prod.ext rfl h)
      rw [heq]
    · apply SimpleGraph.Adj.reachable
      change graph.Adj c.val b.val
      exact Or.inr ⟨by dsimp [c]; omega, rfl⟩
  exact hac.trans hcb

theorem cells_connected {δ : ℝ} (hδ : 0 < δ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) (hc : IsConnected K) :
    (graph.induce (cells δ K)).Connected := by
  classical
  let _ : Fintype (cells δ K) := (cells_finite hδ hK).fintype
  have hone : Nonempty (cells δ K) := by
    obtain ⟨p, hp⟩ := hc.nonempty
    obtain ⟨z, hz⟩ := cell_cover hδ p
    exact ⟨⟨z, p, hz, hp⟩⟩
  refine ⟨finite_closed_cover_preconnected _ K (fun z : cells δ K => cell δ z.val)
    hc.isPreconnected (fun z => cell_closed _ _) (subset_union_cells hδ K) ?_ ?_⟩
  · intro z
    obtain ⟨p, hp, hpK⟩ := z.property
    exact ⟨p, hpK, hp⟩
  · intro p hp a b ha hb
    exact reachable_of_common_point hδ hp a b ha hb

end
end Barnette.SquareGrid

end OAI

namespace OAI

/-! Disjoint lattice corridors obtained from a crossing-free plane embedding. -/

namespace Barnette

structure CorridorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  corridor : G.Dart → Set W
  branch_finite : ∀ v, (branch v).Finite
  corridor_finite : ∀ d, (corridor d).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  corridor_connected : ∀ d, (H.induce (corridor d)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  corridors_disjoint : ∀ d e, d.edge ≠ e.edge → Disjoint (corridor d) (corridor e)
  nonincident_disjoint : ∀ v d, v ≠ d.fst → v ≠ d.snd →
    Disjoint (branch v) (corridor d)
  incident_meets : ∀ d, (branch d.fst ∩ corridor d).Nonempty ∧
    (branch d.snd ∩ corridor d).Nonempty

namespace PlaneEmbedding

noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] (E : PlaneEmbedding G)

private def allSets : V ⊕ G.Dart → Set (ℝ × ℝ)
  | .inl v => E.branch v
  | .inr d => E.core d

private def apart : V ⊕ G.Dart → V ⊕ G.Dart → Prop
  | .inl v, .inl w => v ≠ w
  | .inl v, .inr d => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inl v => v ≠ d.fst ∧ v ≠ d.snd
  | .inr d, .inr e => d.edge ≠ e.edge

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem allSets_compact (i : V ⊕ G.Dart) : IsCompact (E.allSets i) := by
  cases i with
  | inl v => exact E.branch_compact v
  | inr d => exact E.core_compact d

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private theorem allSets_disjoint (i j : V ⊕ G.Dart) (h : apart i j) :
    Disjoint (E.allSets i) (E.allSets j) := by
  cases i with
  | inl v =>
    cases j with
    | inl w => exact E.branch_disjoint h
    | inr d => exact E.branch_core_disjoint h.1 h.2
  | inr d =>
    cases j with
    | inl v => exact (E.branch_core_disjoint h.1 h.2).symm
    | inr e => exact E.core_disjoint h

omit [DecidableEq V] in
include E in

theorem exists_lattice_corridor_model : Nonempty (CorridorModel G SquareGrid.graph) := by
  classical
  obtain ⟨ε, hε, hsep⟩ := uniform_thickening E.allSets E.allSets_compact apart E.allSets_disjoint
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδε : δ < ε := half_lt_self hε
  have hdis (i j : V ⊕ G.Dart) (h : apart i j) :
      Disjoint (SquareGrid.cells δ (E.allSets i)) (SquareGrid.cells δ (E.allSets j)) :=
    SquareGrid.cells_disjoint hδε (hsep i j h)
  refine ⟨{
    branch := fun v => SquareGrid.cells δ (E.branch v)
    corridor := fun d => SquareGrid.cells δ (E.core d)
    branch_finite := fun v => SquareGrid.cells_finite hδ (E.branch_compact v)
    corridor_finite := fun d => SquareGrid.cells_finite hδ (E.core_compact d)
    branch_connected := fun v => SquareGrid.cells_connected hδ (E.branch_compact v)
      (E.branch_connected v)
    corridor_connected := fun d => SquareGrid.cells_connected hδ (E.core_compact d)
      (E.core_connected d)
    branches_disjoint := fun v w h => hdis (.inl v) (.inl w) h
    corridors_disjoint := fun d e h => hdis (.inr d) (.inr e) h
    nonincident_disjoint := fun v d h₁ h₂ => hdis (.inl v) (.inr d) ⟨h₁, h₂⟩
    incident_meets := ?_
  }⟩
  intro d
  have meets {K L : Set (ℝ × ℝ)} (h : (K ∩ L).Nonempty) :
      (SquareGrid.cells δ K ∩ SquareGrid.cells δ L).Nonempty := by
    obtain ⟨p, hpK, hpL⟩ := h
    obtain ⟨z, hz⟩ := SquareGrid.cell_cover hδ p
    exact ⟨z, ⟨p, hz, hpK⟩, ⟨p, hz, hpL⟩⟩
  exact ⟨meets (E.branch_core_meets d).1, meets (E.branch_core_meets d).2⟩

end
end PlaneEmbedding
end Barnette

end OAI

namespace OAI

/-! Clean finite walks, disjoint grown branches, and lattice minors. -/

namespace Barnette

noncomputable section

structure MinorModel {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : V → Set W
  branch_finite : ∀ v, (branch v).Finite
  branch_connected : ∀ v, (H.induce (branch v)).Connected
  branches_disjoint : ∀ v w, v ≠ w → Disjoint (branch v) (branch w)
  adjacency : ∀ v w, G.Adj v w → ∃ a ∈ branch v, ∃ b ∈ branch w, H.Adj a b

namespace WalkSelection

variable {W : Type*} {H : SimpleGraph W}

theorem shortest_join {A B : Set W}
    (hex : ∃ a ∈ A, ∃ b ∈ B, H.Reachable a b) :
    ∃ (a : W) (_ha : a ∈ A) (b : W) (_hb : b ∈ B) (p : H.Walk a b),
      p.IsPath ∧ (∀ x ∈ p.support, x ∈ A → x = a) ∧
        (∀ x ∈ p.support, x ∈ B → x = b) := by
  classical
  let P : ℕ → Prop := fun n => ∃ a ∈ A, ∃ b ∈ B, ∃ p : H.Walk a b, p.length = n
  have hp : ∃ n, P n := by
    obtain ⟨a, ha, b, hb, ⟨p⟩⟩ := hex
    exact ⟨p.length, a, ha, b, hb, p, rfl⟩
  obtain ⟨a, ha, b, hb, p, hlen⟩ := Nat.find_spec hp
  have minimal {x y : W} (hx : x ∈ A) (hy : y ∈ B) (q : H.Walk x y) :
      p.length ≤ q.length := by
    rw [hlen]
    exact Nat.find_min' hp ⟨x, hx, y, hy, q, rfl⟩
  have hpath : p.IsPath := by
    obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
    apply p.isPath_of_length_eq_dist
    exact le_antisymm (hq ▸ minimal ha hb q) (SimpleGraph.dist_le p)
  refine ⟨a, ha, b, hb, p, hpath, ?_, ?_⟩
  · intro x hx hxA
    by_contra hxa
    have hshort := p.length_dropUntil_lt_length hx hxa
    exact (not_lt_of_ge (minimal hxA hb (p.dropUntil x hx))) hshort
  · intro x hx hxB
    by_contra hxb
    have hshort := p.length_takeUntil_lt_length hx hxb
    exact (not_lt_of_ge (minimal ha hxB (p.takeUntil x hx))) hshort

structure CleanConnection (A B C : Set W) where
  start : W
  finish : W
  start_mem : start ∈ A
  finish_mem : finish ∈ B
  walk : H.Walk start finish
  isPath : walk.IsPath
  support_subset : ∀ x ∈ walk.support, x ∈ C
  clean_start : ∀ x ∈ walk.support, x ∈ A → x = start
  clean_finish : ∀ x ∈ walk.support, x ∈ B → x = finish

theorem exists_clean_connection {A B C : Set W}
    (hC : (H.induce C).Connected) (hA : (A ∩ C).Nonempty) (hB : (B ∩ C).Nonempty) :
    Nonempty (CleanConnection (H := H) A B C) := by
  classical
  obtain ⟨a, ha, haC⟩ := hA
  obtain ⟨b, hb, hbC⟩ := hB
  obtain ⟨u, hu, v, hv, p, hpath, hcleanA, hcleanB⟩ :=
    shortest_join (H := H.induce C) (A := {x | x.val ∈ A}) (B := {x | x.val ∈ B})
      ⟨⟨a, haC⟩, ha, ⟨b, hbC⟩, hb, hC _ _⟩
  let f : H.induce C →g H := ⟨Subtype.val, fun h => h⟩
  let q : H.Walk u.val v.val := p.map f
  have hs : q.support = p.support.map Subtype.val := p.support_map _
  refine ⟨{
    start := u.val
    finish := v.val
    start_mem := hu
    finish_mem := hv
    walk := q
    isPath := hpath.map Subtype.val_injective
    support_subset := ?_
    clean_start := ?_
    clean_finish := ?_
  }⟩
  · intro x hx
    rw [hs] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  · intro x hx hxA
    rw [hs] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanA z hz hxA)
  · intro x hx hxB
    rw [hs] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    exact congrArg Subtype.val (hcleanB z hz hxB)

namespace CleanConnection
variable {A B C : Set W} (p : CleanConnection (H := H) A B C)

def leftSet : Set W := {x | x ∈ p.walk.dropLast.support}

theorem leftSet_finite : p.leftSet.Finite := p.walk.dropLast.support.finite_toSet

theorem leftSet_connected : (H.induce p.leftSet).Connected :=
  p.walk.dropLast.connected_induce_support

theorem start_mem_leftSet : p.start ∈ p.leftSet := p.walk.dropLast.start_mem_support

theorem leftSet_subset : p.leftSet ⊆ C := by
  intro x hx
  apply p.support_subset x
  exact (p.walk.isSubwalk_take _).support_subset hx

theorem leftSet_disjoint_finish (hAB : Disjoint A B) : Disjoint p.leftSet B := by
  have hne : p.start ≠ p.finish := by
    intro heq
    exact Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  have hn : ¬p.walk.Nil := SimpleGraph.Walk.not_nil_of_ne hne
  have hd := p.isPath.support_nodup
  rw [← p.walk.support_dropLast_concat hn] at hd
  have hfinish : p.finish ∉ p.leftSet := by
    intro h
    exact hd.disjoint h (by simp)
  rw [Set.disjoint_left]
  intro x hx hxB
  have hs : x ∈ p.walk.support := (p.walk.isSubwalk_take _).support_subset hx
  have heq := p.clean_finish x hs hxB
  exact hfinish (heq ▸ hx)

theorem leftSet_adj_finish (hAB : Disjoint A B) :
    ∃ a ∈ p.leftSet, H.Adj a p.finish := by
  have hne : p.start ≠ p.finish := by
    intro heq
    exact Set.disjoint_left.mp hAB p.start_mem (heq ▸ p.finish_mem)
  exact ⟨p.walk.penultimate, p.walk.dropLast.end_mem_support,
    p.walk.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne hne)⟩

end CleanConnection

end WalkSelection
end
end Barnette

namespace Barnette

namespace CorridorModel
noncomputable section
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem exists_edgeDart (e : G.edgeSet) : ∃ d : G.Dart, d.edge = e.val := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.inductionOn with
  | _ a b => exact ⟨⟨(a, b), he⟩, rfl⟩

def edgeDart (e : G.edgeSet) : G.Dart := Classical.choose (exists_edgeDart e)

@[simp] theorem edgeDart_edge (e : G.edgeSet) : (edgeDart e).edge = e.val :=
  Classical.choose_spec (exists_edgeDart e)

variable (M : CorridorModel G H)

def connection (e : G.edgeSet) : WalkSelection.CleanConnection (H := H)
    (M.branch (edgeDart e).fst) (M.branch (edgeDart e).snd) (M.corridor (edgeDart e)) :=
  Classical.choice (WalkSelection.exists_clean_connection
    (M.corridor_connected _) (M.incident_meets _).1 (M.incident_meets _).2)

def extension (e : G.edgeSet) : Set W := (M.connection e).leftSet

theorem extension_finite (e : G.edgeSet) : (M.extension e).Finite :=
  (M.connection e).leftSet_finite

theorem extension_connected (e : G.edgeSet) : (H.induce (M.extension e)).Connected :=
  (M.connection e).leftSet_connected

theorem extension_subset (e : G.edgeSet) : M.extension e ⊆ M.corridor (edgeDart e) :=
  (M.connection e).leftSet_subset

theorem extension_disjoint_branch (e : G.edgeSet) (v : V) (hv : v ≠ (edgeDart e).fst) :
    Disjoint (M.extension e) (M.branch v) := by
  by_cases hs : v = (edgeDart e).snd
  · subst v
    exact (M.connection e).leftSet_disjoint_finish
      (M.branches_disjoint _ _ (edgeDart e).fst_ne_snd)
  · exact ((M.nonincident_disjoint _ _ hv hs).mono_right (M.extension_subset e)).symm

theorem extensions_disjoint (e f : G.edgeSet) (hef : e ≠ f) :
    Disjoint (M.extension e) (M.extension f) := by
  have hne : (edgeDart e).edge ≠ (edgeDart f).edge := by
    simpa only [edgeDart_edge] using (fun h => hef (Subtype.ext h) : e.val ≠ f.val)
  exact (M.corridors_disjoint _ _ hne).mono (M.extension_subset e) (M.extension_subset f)

def grownBranch (v : V) : Set W := M.branch v ∪
  ⋃ e : {e : G.edgeSet // (edgeDart e).fst = v}, M.extension e.val

theorem branch_subset_grown (v : V) : M.branch v ⊆ M.grownBranch v :=
  Set.subset_union_left

theorem extension_subset_grown (e : G.edgeSet) : M.extension e ⊆ M.grownBranch (edgeDart e).fst :=
  fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨⟨e, rfl⟩, hx⟩)

theorem grownBranch_connected (v : V) : (H.induce (M.grownBranch v)).Connected := by
  obtain ⟨⟨a, ha⟩⟩ := (M.branch_connected v).nonempty
  apply H.induce_connected_of_patches a (M.branch_subset_grown v ha)
  intro x hx
  rcases hx with hx | hx
  · exact ⟨M.branch v, M.branch_subset_grown v, ha, hx, M.branch_connected v _ _⟩
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    have hext : M.extension e ⊆ M.grownBranch v := by
      simpa only [he] using M.extension_subset_grown e
    have hi : (M.branch v ∩ M.extension e).Nonempty := by
      refine ⟨(M.connection e).start, ?_, (M.connection e).start_mem_leftSet⟩
      simpa only [he] using (M.connection e).start_mem
    exact ⟨M.branch v ∪ M.extension e,
      Set.union_subset (M.branch_subset_grown v) hext, Or.inl ha, Or.inr hx,
      SimpleGraph.induce_union_connected (M.branch_connected v).preconnected
        (M.extension_connected e).preconnected hi _ _⟩

theorem grownBranches_disjoint (v w : V) (hvw : v ≠ w) :
    Disjoint (M.grownBranch v) (M.grownBranch w) := by
  rw [Set.disjoint_left]
  intro x hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Set.disjoint_left.mp (M.branches_disjoint v w hvw) hx hy
  · obtain ⟨⟨e, he⟩, hy⟩ := Set.mem_iUnion.mp hy
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e v (he ▸ hvw)) hy hx
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    exact Set.disjoint_left.mp (M.extension_disjoint_branch e w (he ▸ hvw.symm)) hx hy
  · obtain ⟨⟨e, he⟩, hx⟩ := Set.mem_iUnion.mp hx
    obtain ⟨⟨f, hf⟩, hy⟩ := Set.mem_iUnion.mp hy
    have hef : e ≠ f := by
      intro h
      subst f
      exact hvw (he.symm.trans hf)
    exact Set.disjoint_left.mp (M.extensions_disjoint e f hef) hx hy

theorem grownBranch_adjacency (v w : V) (hvw : G.Adj v w) :
    ∃ a ∈ M.grownBranch v, ∃ b ∈ M.grownBranch w, H.Adj a b := by
  let e : G.edgeSet := ⟨s(v, w), hvw⟩
  have hAB := M.branches_disjoint _ _ (edgeDart e).fst_ne_snd
  obtain ⟨a, ha, hadj⟩ := (M.connection e).leftSet_adj_finish hAB
  have ha' : a ∈ M.grownBranch (edgeDart e).fst := M.extension_subset_grown e ha
  have hb' : (M.connection e).finish ∈ M.grownBranch (edgeDart e).snd :=
    M.branch_subset_grown _ (M.connection e).finish_mem
  have hd : (edgeDart e).edge = s(v, w) := edgeDart_edge e
  rcases SimpleGraph.dart_edge_eq_mk'_iff'.mp hd with ⟨h₁, h₂⟩ | ⟨h₂, h₁⟩
  · exact ⟨a, h₁ ▸ ha', (M.connection e).finish, h₂ ▸ hb', hadj⟩
  · exact ⟨(M.connection e).finish, h₁ ▸ hb', a, h₂ ▸ ha', hadj.symm⟩

variable [Fintype V]

theorem grownBranch_finite (v : V) : (M.grownBranch v).Finite := by
  classical
  exact (M.branch_finite v).union (Set.finite_iUnion (fun e => M.extension_finite e.val))

def toMinorModel : MinorModel G H where
  branch := M.grownBranch
  branch_finite := M.grownBranch_finite
  branch_connected := M.grownBranch_connected
  branches_disjoint := M.grownBranches_disjoint
  adjacency := M.grownBranch_adjacency

end
end CorridorModel
end Barnette

namespace Barnette.PlaneEmbedding
noncomputable section
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem exists_lattice_minor_model (E : PlaneEmbedding G) :
    Nonempty (MinorModel G SquareGrid.graph) := by
  classical
  obtain ⟨M⟩ := E.exists_lattice_corridor_model
  exact ⟨M.toMinorModel⟩
end
end Barnette.PlaneEmbedding

end OAI

namespace OAI

/-! Extending disjoint connected branches to a connected vertex partition. -/

namespace Barnette
noncomputable section
open scoped Classical

namespace BranchPartition
variable {V W : Type*} [Fintype V] [Fintype W] [Nonempty V]
  (H : SimpleGraph W)

omit [Fintype W] in
lemma walk_crosses_boundary {S : Set W} {v w : W} (p : H.Walk v w)
    (hv : v ∈ S) (hw : w ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, H.Adj a b := by
  induction p with
  | nil => exact (hw hv).elim
  | @cons u z w h p ih =>
    by_cases hz : z ∈ S
    · exact ih hz hw
    · exact ⟨u, hv, z, hz, h⟩

theorem extend (hH : H.Connected) (B₀ : V → Set W)
    (hB₀ : ∀ v, (H.induce (B₀ v)).Connected)
    (hd₀ : ∀ v w, v ≠ w → Disjoint (B₀ v) (B₀ w)) :
    ∃ B : V → Set W,
      (∀ v, B₀ v ⊆ B v) ∧
      (∀ v, (H.induce (B v)).Connected) ∧
      (∀ v w, v ≠ w → Disjoint (B v) (B w)) ∧
      (∀ w, ∃ v, w ∈ B v) := by
  let S : Set (V → Set W) := {B | (∀ v, B₀ v ⊆ B v) ∧
    (∀ v, (H.induce (B v)).Connected) ∧
    (∀ v w, v ≠ w → Disjoint (B v) (B w))}
  let size (B : V → Set W) := (⋃ v, B v).ncard
  have hS : S.Nonempty := ⟨B₀, fun _ => Set.Subset.rfl, hB₀, hd₀⟩
  obtain ⟨B, hB, hmax⟩ := S.exists_max_image size (Set.toFinite _) hS
  refine ⟨B, hB.1, hB.2.1, hB.2.2, ?_⟩
  intro w
  by_contra hw
  have hwU : w ∉ ⋃ v, B v := by simpa only [Set.mem_iUnion] using hw
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨a₀⟩ := (hB.2.1 v₀).nonempty
  obtain ⟨p⟩ := hH a₀.val w
  obtain ⟨a, ha, b, hb, hab⟩ := walk_crosses_boundary H p
    (Set.mem_iUnion.mpr ⟨v₀, a₀.property⟩) hwU
  obtain ⟨v, hv⟩ := Set.mem_iUnion.mp ha
  let B' : V → Set W := fun z => if z = v then insert b (B v) else B z
  have hle : ∀ z, B z ⊆ B' z := by
    intro z x hx
    by_cases hz : z = v
    · subst z; simp only [B', ite_true]; exact Set.mem_insert_of_mem _ hx
    · simpa only [B', hz, ite_false] using hx
  have hB' : B' ∈ S := by
    refine ⟨fun z => (hB.1 z).trans (hle z), ?_, ?_⟩
    · intro z
      by_cases hz : z = v
      · subst z
        have hsingle : (H.induce ({b} : Set W)).Preconnected := by
          intro x y
          have he : x = y := Subsingleton.elim _ _
          subst y
          exact .rfl
        have hh := SimpleGraph.connected_induce_union (hB.2.1 v).preconnected hsingle
          hv (show b ∈ ({b} : Set W) by simp) hab
        rw [show B' v = insert b (B v) by simp [B']]
        rw [Set.union_singleton] at hh
        exact hh
      · rw [show B' z = B z by simp [B', hz]]
        exact hB.2.1 z
    · intro z t hzt
      rw [Set.disjoint_left]
      intro x hxz hxt
      by_cases hz : z = v
      · subst z
        have ht : t ≠ v := Ne.symm hzt
        simp only [B', ite_true, Set.mem_insert_iff] at hxz
        rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
        rcases hxz with rfl | hxz
        · exact hb (Set.mem_iUnion.mpr ⟨t, hxt⟩)
        · exact Set.disjoint_left.mp (hB.2.2 v t hzt) hxz hxt
      · rw [show B' z = B z by simp only [B', hz, ite_false]] at hxz
        by_cases ht : t = v
        · subst t
          simp only [B', ite_true, Set.mem_insert_iff] at hxt
          rcases hxt with rfl | hxt
          · exact hb (Set.mem_iUnion.mpr ⟨z, hxz⟩)
          · exact Set.disjoint_left.mp (hB.2.2 z v hzt) hxz hxt
        · rw [show B' t = B t by simp only [B', ht, ite_false]] at hxt
          exact Set.disjoint_left.mp (hB.2.2 z t hzt) hxz hxt
  have hstrict : (⋃ z, B z) ⊂ ⋃ z, B' z := by
    refine ⟨Set.iUnion_mono hle, ?_⟩
    intro hh
    apply hb (hh ?_)
    exact Set.mem_iUnion.mpr ⟨v, by simp [B']⟩
  exact (not_lt_of_ge (hmax B' hB')) (Set.ncard_lt_ncard hstrict)

omit [Fintype V] [Fintype W] [Nonempty V] in

theorem quotient (B : V → Set W)
    (hB : ∀ v, (H.induce (B v)).Connected)
    (hd : ∀ v w, v ≠ w → Disjoint (B v) (B w))
    (hcover : ∀ w, ∃ v, w ∈ B v) :
    ∃ q : W → V, Function.Surjective q ∧ (∀ w v, q w = v ↔ w ∈ B v) := by
  choose q hq using hcover
  have he (w : W) (v : V) : q w = v ↔ w ∈ B v := by
    constructor
    · intro hv; exact hv ▸ hq w
    · intro hw
      by_contra hne
      exact Set.disjoint_left.mp (hd (q w) v hne) (hq w) hw
  refine ⟨q, ?_, he⟩
  intro v
  obtain ⟨w⟩ := (hB v).nonempty
  exact ⟨w.val, (he w.val v).mpr w.property⟩

end BranchPartition
end
end Barnette

end OAI

namespace OAI

/-! Rectangular primal and dual networks and finite lattice containment. -/

namespace Barnette.RectangularDual
noncomputable section

abbrev Vertex (n m : ℕ) := Fin (n + 1) × Fin (m + 1)
abbrev Edge (n m : ℕ) := (Fin n × Fin (m + 1)) ⊕ (Fin (n + 1) × Fin m)
abbrev Face (n m : ℕ) := Option (Fin n × Fin m)

def primal (n m : ℕ) : Network (Vertex n m) (Edge n m) where
  tail := Sum.elim (fun e => (e.1.castSucc, e.2)) (fun e => (e.1, e.2.castSucc))
  head := Sum.elim (fun e => (e.1.succ, e.2)) (fun e => (e.1, e.2.succ))

def lower {n : ℕ} : Fin (n + 1) → Option (Fin n) := Fin.cases none some
def upper {n : ℕ} : Fin (n + 1) → Option (Fin n) := Fin.lastCases none some

def dual (n m : ℕ) : Network (Face n m) (Edge n m) where
  tail := Sum.elim
    (fun e => (lower e.2).map (fun j => (e.1, j)))
    (fun e => (upper e.1).map (fun i => (i, e.2)))
  head := Sum.elim
    (fun e => (upper e.2).map (fun j => (e.1, j)))
    (fun e => (lower e.1).map (fun i => (i, e.2)))

def lowerValue {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.cases 0 f
def upperValue {n : ℕ} (f : Fin n → ℝ) : Fin (n + 1) → ℝ := Fin.lastCases 0 f

def stepCoeff {n : ℕ} (v : Fin (n + 1)) (e : Fin n) : ℝ :=
  (if e.succ = v then 1 else 0) - (if e.castSucc = v then 1 else 0)

lemma sum_succ {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, if i.succ = v then f i else 0) = lowerValue f v := by
  induction v using Fin.cases with
  | zero => simp [lowerValue]
  | succ v => simp [lowerValue]

lemma sum_castSucc {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, if i.castSucc = v then f i else 0) = upperValue f v := by
  induction v using Fin.lastCases with
  | last => simp [upperValue, Fin.castSucc_ne_last]
  | cast v => simp [upperValue]

lemma sum_stepCoeff {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (∑ i, stepCoeff v i * f i) = lowerValue f v - upperValue f v := by
  simp only [stepCoeff, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, sum_succ, sum_castSucc]

lemma lower_eval {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (lower v).elim 0 f = lowerValue f v := by
  induction v using Fin.cases <;> simp [lower, lowerValue]

lemma upper_eval {n : ℕ} (f : Fin n → ℝ) (v : Fin (n + 1)) :
    (upper v).elim 0 f = upperValue f v := by
  induction v using Fin.lastCases <;> simp [upper, upperValue]

def potential {n m : ℕ} (f : Fin n × Fin m → ℝ) : Face n m → ℝ :=
  fun z => z.elim 0 f

lemma eval_map {A B : Type*} (g : B → ℝ) (f : A → B) (z : Option A) :
    (z.map f).elim 0 g = z.elim 0 (g ∘ f) := by cases z <;> rfl

lemma dual_horizontal {n m : ℕ} (f : Fin n × Fin m → ℝ)
    (i : Fin n) (j : Fin (m + 1)) :
    (dual n m).gradient (potential f) (.inl (i, j)) =
      -∑ q, stepCoeff j q * f (i, q) := by
  change ((upper j).map _).elim 0 f - ((lower j).map _).elim 0 f = _
  rw [eval_map, eval_map, upper_eval, lower_eval, sum_stepCoeff]
  dsimp only [Function.comp_def]
  ring

lemma dual_vertical {n m : ℕ} (f : Fin n × Fin m → ℝ)
    (i : Fin (n + 1)) (j : Fin m) :
    (dual n m).gradient (potential f) (.inr (i, j)) =
      ∑ p, stepCoeff i p * f (p, j) := by
  change ((lower i).map _).elim 0 f - ((upper i).map _).elim 0 f = _
  rw [eval_map, eval_map, upper_eval, lower_eval, sum_stepCoeff]
  rfl

lemma boundary_formula {n m : ℕ} (x : Edge n m → ℝ) (i : Fin (n + 1))
    (j : Fin (m + 1)) :
    (primal n m).boundary x (i, j) =
      (∑ p, stepCoeff i p * x (.inl (p, j))) +
      (∑ q, stepCoeff j q * x (.inr (i, q))) := by
  classical
  rw [Network.boundary_apply, Fintype.sum_sum_type]
  simp only [primal, Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq,
    Fintype.sum_prod_type, stepCoeff, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_sub_distrib, ite_and]
  simp

lemma orthogonal_potential (n m : ℕ) (f : Fin n × Fin m → ℝ) :
    (primal n m).boundary ((dual n m).gradient (potential f)) = 0 := by
  ext ⟨i, j⟩
  rw [boundary_formula]
  simp only [dual_horizontal, dual_vertical, mul_neg, Finset.sum_neg_distrib,
    Finset.mul_sum]
  rw [Finset.sum_comm (f := fun q p => stepCoeff j q * (stepCoeff i p * f (p, q)))]
  have he : (∑ p, ∑ q, stepCoeff j q * (stepCoeff i p * f (p, q))) =
      ∑ p, ∑ q, stepCoeff i p * (stepCoeff j q * f (p, q)) := by
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.sum_congr rfl
    intro q _
    ring
  rw [he]
  exact neg_add_cancel _

lemma orthogonal (n m : ℕ) (f : Face n m → ℝ) :
    (primal n m).boundary ((dual n m).gradient f) = 0 := by
  let g : Fin n × Fin m → ℝ := fun t => f (some t) - f none
  have hf : f = potential g + (fun _ => f none) := by
    ext z
    cases z <;> simp [potential, g]
  rw [hf, map_add, Network.gradient_const, add_zero]
  exact orthogonal_potential n m g

lemma horizontal_adj {n m : ℕ} (i : Fin n) (j : Fin (m + 1)) :
    (primal n m).graph.Adj (i.castSucc, j) (i.succ, j) := by
  refine ⟨?_, .inl (i, j), Or.inl ⟨rfl, rfl⟩⟩
  intro h
  have hh := congrArg (fun z : Vertex n m => z.1.val) h
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

lemma vertical_adj {n m : ℕ} (i : Fin (n + 1)) (j : Fin m) :
    (primal n m).graph.Adj (i, j.castSucc) (i, j.succ) := by
  refine ⟨?_, .inr (i, j), Or.inl ⟨rfl, rfl⟩⟩
  intro h
  have hh := congrArg (fun z : Vertex n m => z.2.val) h
  simp only [Fin.val_castSucc, Fin.val_succ] at hh
  omega

lemma primal_connected (n m : ℕ) : (primal n m).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨(0, 0), ?_⟩
  rintro ⟨i, j⟩
  have hv : (primal n m).graph.Reachable (0, 0) (0, j) := by
    induction j using Fin.induction with
    | zero => exact .rfl
    | succ j ih => exact ih.trans (vertical_adj (0 : Fin (n + 1)) j).reachable
  have hh : (primal n m).graph.Reachable (0, j) (i, j) := by
    induction i using Fin.induction with
    | zero => exact .rfl
    | succ i ih => exact ih.trans (horizontal_adj i j).reachable
  exact hv.trans hh

lemma dual_connected (n m : ℕ) : (dual n m).graph.Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨none, ?_⟩
  intro z
  cases z with
  | none => exact .rfl
  | some z =>
    obtain ⟨i, j⟩ := z
    cases n with
    | zero => exact isEmptyElim i
    | succ n =>
      induction i using Fin.induction with
      | zero =>
        have h := ((dual (n + 1) m).edge_reachable (.inr (0, j))).symm
        have hu : upper (0 : Fin (n + 2)) = some (0 : Fin (n + 1)) := by
          change upper (0 : Fin (n + 1)).castSucc = _
          exact Fin.lastCases_castSucc _
        simpa only [dual, Sum.elim_inr, lower, Fin.cases_zero, hu,
          Option.map_none, Option.map_some] using h
      | succ i ih =>
        have h := ((dual (n + 1) m).edge_reachable (.inr (i.succ.castSucc, j))).symm
        have hl : lower i.succ.castSucc = some i.castSucc := by
          have he : i.succ.castSucc = i.castSucc.succ := by ext; rfl
          rw [he]
          simp [lower]
        have hu : upper i.succ.castSucc = some i.succ := Fin.lastCases_castSucc _
        exact ih.trans (by
          simpa only [dual, Sum.elim_inr, hl, hu, Option.map_some] using h)

theorem grid_duality (n m : ℕ) : (primal n m).Duality (dual n m) := by
  apply Network.duality_of_orth_card (primal n m) (dual n m)
    (primal_connected n m) (dual_connected n m)
  · simp only [Vertex, Face, Edge, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_option, Fintype.card_sum]
    ring
  · exact orthogonal n m

end
end Barnette.RectangularDual

namespace Barnette.MinorModel
noncomputable section
open scoped Classical
variable {V W U : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
  {J : SimpleGraph U} [Fintype U]

def pullHost (M : MinorModel G H) (f : J ↪g H)
    (hf : ∀ v, M.branch v ⊆ Set.range f) : MinorModel G J where
  branch v := f ⁻¹' M.branch v
  branch_finite _ := Set.toFinite _
  branch_connected v := by
    let g : {x // f x ∈ M.branch v} → M.branch v := fun x => ⟨f x.val, x.property⟩
    have hg : Function.Bijective g := by
      refine ⟨?_, ?_⟩
      · intro x y hxy
        apply Subtype.ext
        exact f.injective (congrArg Subtype.val hxy)
      · intro y
        obtain ⟨x, hx⟩ := hf v y.property
        refine ⟨⟨x, hx ▸ y.property⟩, ?_⟩
        exact Subtype.ext hx
    let e : J.induce (f ⁻¹' M.branch v) ≃g H.induce (M.branch v) :=
      { toEquiv := Equiv.ofBijective g hg
        map_rel_iff' := by intro x y; exact f.map_rel_iff }
    exact e.connected_iff.mpr (M.branch_connected v)
  branches_disjoint v w hvw := (M.branches_disjoint v w hvw).preimage f
  adjacency v w h := by
    obtain ⟨a, ha, b, hb, hab⟩ := M.adjacency v w h
    obtain ⟨a', rfl⟩ := hf v ha
    obtain ⟨b', rfl⟩ := hf w hb
    exact ⟨a', ha, b', hb, f.map_rel_iff.mp hab⟩
end
end Barnette.MinorModel

namespace Barnette.RectangularDual
noncomputable section
open scoped Classical

lemma primal_adj_iff {n m : ℕ} (p q : Vertex n m) :
    (primal n m).graph.Adj p q ↔
      ((p.1.val + 1 = q.1.val ∨ q.1.val + 1 = p.1.val) ∧ p.2 = q.2) ∨
      ((p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val) ∧ p.1 = q.1) := by
  constructor
  · rintro ⟨_, e, he⟩
    rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;>
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [primal]
  · have hx (a b : Vertex n m) (h : a.1.val + 1 = b.1.val) (hj : a.2 = b.2) :
        (primal n m).graph.Adj a b := by
      have hi : a.1.val < n := by have := b.1.isLt; omega
      refine ⟨?_, .inl (⟨a.1.val, hi⟩, a.2), Or.inl ⟨?_, ?_⟩⟩
      · intro he; have hh := congrArg (fun x : Vertex n m => x.1.val) he; omega
      · apply Prod.ext <;> rfl
      · apply Prod.ext
        · apply Fin.ext; exact h
        · exact hj
    have hy (a b : Vertex n m) (h : a.2.val + 1 = b.2.val) (hi : a.1 = b.1) :
        (primal n m).graph.Adj a b := by
      have hj : a.2.val < m := by have := b.2.isLt; omega
      refine ⟨?_, .inr (a.1, ⟨a.2.val, hj⟩), Or.inl ⟨?_, ?_⟩⟩
      · intro he; have hh := congrArg (fun x : Vertex n m => x.2.val) he; omega
      · apply Prod.ext <;> rfl
      · apply Prod.ext
        · exact hi
        · apply Fin.ext; exact h
    rintro (⟨h | h, hj⟩ | ⟨h | h, hi⟩)
    · exact hx p q h hj
    · exact (hx q p h hj.symm).symm
    · exact hy p q h hi
    · exact (hy q p h hi.symm).symm

def latticePoint (r : ℕ) (p : Vertex (2 * r) (2 * r)) : ℤ × ℤ :=
  ((p.1.val : ℤ) - r, (p.2.val : ℤ) - r)

lemma latticePoint_injective (r : ℕ) : Function.Injective (latticePoint r) := by
  intro p q h
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  dsimp [latticePoint] at h₁ h₂
  apply Prod.ext <;> apply Fin.ext <;> omega

def latticeEmbedding (r : ℕ) : (primal (2 * r) (2 * r)).graph ↪g SquareGrid.graph where
  toFun := latticePoint r
  inj' := latticePoint_injective r
  map_rel_iff' := by
    intro p q
    rw [primal_adj_iff]
    change SquareGrid.graph.Adj (latticePoint r p) (latticePoint r q) ↔ _
    simp only [SquareGrid.graph, latticePoint, Fin.ext_iff]
    omega

lemma bounded_mem_range (r : ℕ) (z : ℤ × ℤ)
    (h₁ : z.1.natAbs ≤ r) (h₂ : z.2.natAbs ≤ r) :
    z ∈ Set.range (latticeEmbedding r) := by
  have ha : z.1 ≤ (z.1.natAbs : ℤ) := Int.le_natAbs
  have hb : -z.1 ≤ (z.1.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.1))
  have hc : z.2 ≤ (z.2.natAbs : ℤ) := Int.le_natAbs
  have hd : -z.2 ≤ (z.2.natAbs : ℤ) := by simpa using (Int.le_natAbs (a := -z.2))
  refine ⟨(⟨(z.1 + r).toNat, ?_⟩, ⟨(z.2 + r).toNat, ?_⟩), ?_⟩
  · omega
  · omega
  · apply Prod.ext <;> dsimp [latticeEmbedding, latticePoint] <;> omega

lemma finite_subset_box (s : Set (ℤ × ℤ)) (hs : s.Finite) :
    ∃ r : ℕ, s ⊆ Set.range (latticeEmbedding r) := by
  let r := ∑ z ∈ hs.toFinset, (z.1.natAbs + z.2.natAbs)
  refine ⟨r, ?_⟩
  intro z hz
  have hle : z.1.natAbs + z.2.natAbs ≤ r :=
    Finset.single_le_sum (f := fun z : ℤ × ℤ => z.1.natAbs + z.2.natAbs)
      (fun _ _ => Nat.zero_le _) (hs.mem_toFinset.mpr hz)
  exact bounded_mem_range r z (by omega) (by omega)

theorem lattice_minor_in_rectangle {V : Type*} [Fintype V] {G : SimpleGraph V}
    (M : MinorModel G SquareGrid.graph) :
    ∃ r : ℕ, Nonempty (MinorModel G (primal (2 * r) (2 * r)).graph) := by
  let s := ⋃ v, M.branch v
  have hs : s.Finite := Set.finite_iUnion M.branch_finite
  obtain ⟨r, hr⟩ := finite_subset_box s hs
  refine ⟨r, ⟨M.pullHost (latticeEmbedding r) ?_⟩⟩
  intro v z hz
  exact hr (Set.mem_iUnion.mpr ⟨v, hz⟩)

end
end Barnette.RectangularDual

end OAI

namespace OAI

/-! Graph realization and exact finite duality for topological plane embeddings. -/

namespace Barnette.Network
noncomputable section
open scoped Classical
variable {V W E : Type*} [Fintype V] [Fintype W] [Fintype E]

def Realizes (G : SimpleGraph V) (M : Network V G.edgeSet) : Prop :=
  ∀ e, s(M.tail e, M.head e) = e.val

omit [Fintype V] in
lemma Realizes.graph_eq {G : SimpleGraph V} {M : Network V G.edgeSet}
    (h : M.Realizes G) : M.graph = G := by
  ext v w
  constructor
  · rintro ⟨_, e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact G.mem_edgeSet.mp ((h e).symm ▸ e.property)
    · exact (G.mem_edgeSet.mp ((h e).symm ▸ e.property)).symm
  · intro hvw
    let e : G.edgeSet := ⟨s(v,w), hvw⟩
    refine ⟨hvw.ne, e, ?_⟩
    have he := h e
    change s(M.tail e, M.head e) = s(v,w) at he
    exact Sym2.eq_iff.mp he

omit [Fintype V] in
lemma Realizes.loopless {G : SimpleGraph V} {M : Network V G.edgeSet}
    (h : M.Realizes G) (e : G.edgeSet) : M.tail e ≠ M.head e := by
  have he : G.Adj (M.tail e) (M.head e) := G.mem_edgeSet.mp ((h e).symm ▸ e.property)
  exact he.ne

omit [Fintype V] in
lemma exists_dart_for_edge (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ d : G.Dart, d.edge = e.val := by
  obtain ⟨e, he⟩ := e
  induction e using Sym2.inductionOn with
  | hf x y => exact ⟨⟨(x,y), he⟩, rfl⟩

omit [Fintype V] [Fintype W] [Fintype E] in
lemma connectedFibers_of_partition (N : Network W E) (q : W → V)
    (B : V → Set W) (hB : ∀ v, (N.graph.induce (B v)).Connected)
    (hmem : ∀ w v, q w = v ↔ w ∈ B v) : N.ConnectedFibers q := by
  intro x y hxy
  let T := N.restrict (Subtype.val : N.internal q → E)
  let f : N.graph.induce (B (q x)) →g T.graph := {
    toFun := Subtype.val
    map_rel' := by
      intro a b hab
      rcases hab with ⟨hne, e, he⟩
      have ha : q a.val = q x := (hmem _ _).mpr a.property
      have hb : q b.val = q x := (hmem _ _).mpr b.property
      have hei : e ∈ N.internal q := by
        rcases he with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · change q (N.tail e) = q (N.head e)
          rw [ht, hh]; exact ha.trans hb.symm
        · change q (N.tail e) = q (N.head e)
          rw [ht, hh]; exact hb.trans ha.symm
      exact ⟨hne, ⟨e, hei⟩, he⟩ }
  have hx : x ∈ B (q x) := (hmem x (q x)).mp rfl
  have hy : y ∈ B (q x) := (hmem y (q x)).mp hxy.symm
  exact ((hB (q x)) ⟨x,hx⟩ ⟨y,hy⟩).map f

omit [Fintype E] in

theorem minor_quotient {G : SimpleGraph V} (hG : G.Connected)
    (N : Network W E) (hN : N.graph.Connected) (M : MinorModel G N.graph) :
    ∃ (q : W → V) (j : G.edgeSet → E), Function.Surjective q ∧
      N.ConnectedFibers q ∧ Function.Injective j ∧
      ((N.mapVertices q).restrict j).Realizes G := by
  have : Nonempty V := hG.nonempty
  obtain ⟨B, hsub, hconn, hdisj, hcover⟩ := BranchPartition.extend N.graph hN
    M.branch M.branch_connected M.branches_disjoint
  obtain ⟨q, hq, hmem⟩ := BranchPartition.quotient N.graph B hconn hdisj hcover
  choose d hd using exists_dart_for_edge G
  have hex (e : G.edgeSet) : ∃ k : E, s(q (N.tail k), q (N.head k)) = e.val := by
    obtain ⟨a, ha, b, hb, _, k, hk⟩ := M.adjacency (d e).fst (d e).snd (d e).adj
    have ha' : q a = (d e).fst := (hmem _ _).mpr (hsub _ ha)
    have hb' : q b = (d e).snd := (hmem _ _).mpr (hsub _ hb)
    refine ⟨k, ?_⟩
    rcases hk with ⟨ht, hh⟩ | ⟨ht, hh⟩
    · rw [ht, hh, ha', hb']; exact hd e
    · rw [ht, hh, ha', hb', Sym2.eq_swap]; exact hd e
  choose j hj using hex
  refine ⟨q, j, hq, N.connectedFibers_of_partition q B hconn hmem, ?_, hj⟩
  intro e f hef
  apply Subtype.ext
  exact (hj e).symm.trans ((congrArg (fun k => s(q (N.tail k), q (N.head k))) hef).trans (hj f))

universe uF
variable {F : Type uF} [Fintype F]

theorem Duality.graphMinor {G : SimpleGraph V} (hG : G.Connected)
    (N : Network W E) (D : Network F E) (h : N.Duality D)
    (M : MinorModel G N.graph) :
    ∃ (P : Network V G.edgeSet) (L : Type uF) (_ : Fintype L) (Q : Network L G.edgeSet),
      P.Realizes G ∧ P.Duality Q := by
  obtain ⟨q,j,hq,hc,hj,hreal⟩ := minor_quotient hG N h.connected M
  have he (e : G.edgeSet) : q (N.tail (j e)) ≠ q (N.head (j e)) := hreal.loopless e
  have hPc : ((N.mapVertices q).restrict j).graph.Connected := by
    rw [hreal.graph_eq]; exact hG
  obtain ⟨L, hL, Q, hQ⟩ := h.minor N D q hq hc j hj he hPc
  exact ⟨_, L, hL, Q, hreal, hQ⟩

end
end Barnette.Network

namespace Barnette.PlaneEmbedding
noncomputable section
open scoped Classical
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

theorem exists_exact_dual (E : PlaneEmbedding G) (hG : G.Connected) :
    ∃ (P : Network V G.edgeSet) (F : Type) (_ : Fintype F) (D : Network F G.edgeSet),
      P.Realizes G ∧ P.Duality D := by
  obtain ⟨M⟩ := E.exists_lattice_minor_model
  obtain ⟨r, ⟨M'⟩⟩ := RectangularDual.lattice_minor_in_rectangle M
  exact (RectangularDual.grid_duality (2*r) (2*r)).graphMinor hG _ _ M'
end
end Barnette.PlaneEmbedding

end OAI
namespace OAI
namespace Barnette
universe u
noncomputable section
open scoped Classical
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

lemma ThreeVertexConnected.connected (h : ThreeVertexConnected G) : G.Connected := by
  let H := G.induce {v | v ∉ (∅ : Finset V)}
  let f : H →g G := { toFun := Subtype.val, map_rel' := fun h => h }
  exact (h.2 ∅ (by simp)).map f (fun v => ⟨⟨v,by simp⟩,rfl⟩)

end
end Barnette
end OAI
namespace AstraPlanar
open OAI.Barnette OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles
open scoped unitInterval
theorem bridge {V : Type} {G : SimpleGraph V} (hp : IsPlanar G) : Planar G := by
  classical
  obtain ⟨pos, A, hi, hinj, hend, hav, hdis⟩ := hp
  let e {v w : V} (h : G.Adj v w) : G.edgeSet := ⟨s(v,w), h⟩
  have rev {v w : V} (h : G.Adj v w) : e h.symm = e h := Subtype.ext (Sym2.eq_swap ..)
  have ends {v w : V} (h : G.Adj v w) :
      (pos v = A (e h) 0 ∧ pos w = A (e h) 1) ∨ (pos v = A (e h) 1 ∧ pos w = A (e h) 0) :=
    Sym2.eq_iff.mp (hend (e h))
  let f {v w : V} (h : G.Adj v w) : unitInterval → unitInterval :=
    if pos v = A (e h) 0 then id else unitInterval.symm
  let p {v w : V} (h : G.Adj v w) : Path (pos v) (pos w) := {
    toFun := fun t => A (e h) (f h t)
    continuous_toFun := (A (e h)).continuous.comp (by dsimp [f]; split <;> first | exact continuous_id | exact unitInterval.continuous_symm)
    source' := by
      rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
      · simp [f,a]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp only [f,if_neg hn,unitInterval.symm_zero]; exact a.symm
    target' := by
      rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
      · simp [f,a,b]
      · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
        simp [f,hn,b] }
  have interior {v w : V} (h : G.Adj v w) (t : unitInterval) (h0 : t ≠ 0) (h1 : t ≠ 1) : ((f h t : unitInterval) : ℝ) ∈ Set.Ioo 0 1 := by
    have a : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun he => h0 (Subtype.ext he.symm))
    have b : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun he => h1 (Subtype.ext he))
    dsimp [f]; split
    · exact ⟨a,b⟩
    · exact ⟨by change 0 < 1 - (t : ℝ); linarith, by change 1 - (t : ℝ) < 1; linarith⟩
  refine ⟨⟨pos,hi,fun _ _ h => p h,?_,?_,?_,?_⟩⟩
  · intro v w h
    apply (hinj (e h)).comp
    dsimp [f]; split <;> first | exact Function.injective_id | exact unitInterval.symm_bijective.injective
  · intro v w h
    apply Path.ext; funext t
    change A (e h.symm) (f h.symm t) = A (e h) (f h (unitInterval.symm t))
    dsimp only [f]; rw [rev h]
    rcases ends h with ⟨a,b⟩ | ⟨a,b⟩
    · have hn : pos w ≠ A (e h) 0 := fun he => h.ne (hi (a.trans he.symm))
      simp [a,hn]
    · have hn : pos v ≠ A (e h) 0 := fun he => h.ne (hi (he.trans b.symm))
      simp [b,hn]
  · intro v w h t z he
    by_cases h0 : t = 0
    · subst t; exact Or.inl ⟨rfl,hi (he.symm.trans (p h).source)⟩
    by_cases h1 : t = 1
    · subst t; exact Or.inr ⟨rfl,hi (he.symm.trans (p h).target)⟩
    exact False.elim (hav _ _ (interior h t h0 h1) z he)
  · intro v w x y h k t s a b c d he
    apply Sym2.eq_iff.mp
    exact congrArg Subtype.val (show e h = e k from by by_contra hn; exact hdis _ _ hn _ _ (interior h t a b) (interior k s c d) he)
end AstraPlanar

/-! Ordered shores of bonds.  A simple dual polygon is represented by its initial
vertex and its remaining vertices, with the return to the initial vertex implicit. -/
namespace Prism
open OAI.Barnette SimpleGraph
open scoped Classical
noncomputable section

structure Plane (V F E : Type) [Fintype V] [Fintype F] [Fintype E] where
  G : Network V E
  D : Network F E
  dual : G.Duality D
  primal : G.Simple
  simple : D.Simple
  cubic : G.graph.IsRegularOfDegree 3
  tri : ∀ v, D.Triangle (G.star v)

namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] (M : Plane V F E)

def edge (a b : F) : E :=
  if h : M.D.graph.Adj a b then h.2.choose
  else (M.tri (Classical.choice M.dual.connected.nonempty)).edge 0

theorem ends {a b : F} (h : M.D.graph.Adj a b) :
    s(M.D.tail (M.edge a b), M.D.head (M.edge a b)) = s(a,b) := by
  rw [edge, dif_pos h]
  exact Sym2.eq_iff.mpr h.2.choose_spec

theorem flip {a b : F} (h : M.D.graph.Adj a b) : M.edge b a = M.edge a b := by
  apply M.simple.pair_injective
  exact (M.ends h.symm).trans ((Sym2.eq_swap ..).trans (M.ends h).symm)

theorem pair {e : E} {a b : F} (h : s(M.D.tail e, M.D.head e) = s(a,b)) :
    M.D.graph.Adj a b ∧ M.edge a b = e := by
  have g : M.D.graph.Adj a b := by
    refine ⟨?_, e, Sym2.eq_iff.mp h⟩
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> intro he <;>
      exact M.simple.loopless e (by grind)
  exact ⟨g, M.simple.pair_injective ((M.ends g).trans h.symm)⟩

def ok (a : F) (l : List F) (b : F) : Prop :=
  match l with
  | [] => M.D.graph.Adj a b
  | z :: t => M.D.graph.Adj a z ∧ ok z t b

def line (a : F) (l : List F) (b : F) : List E :=
  match l with
  | [] => [M.edge a b]
  | z :: t => M.edge a z :: line z t b

variable {M} {x a b c z : F} {l r : List F} {e : E} {A : Finset V}

theorem splitOK : M.ok a (l ++ z :: r) b ↔ M.ok a l z ∧ M.ok z r b := by
  induction l generalizing a with
  | nil => simp [ok]
  | cons u l ih => simp [ok, ih, and_assoc]

theorem splitLine :
    M.line a (l ++ z :: r) b = M.line a l z ++ M.line z r b := by
  induction l generalizing a with
  | nil => simp [line]
  | cons u l ih => simp [line, ih]

@[simp] theorem line_length : (M.line a l b).length = l.length + 1 := by
  induction l generalizing a with
  | nil => rfl
  | cons u l ih => simp [line, ih]

theorem lineGet (h : M.ok a l b) (j : ℕ) (hj : j < l.length+1) :
    M.D.graph.Adj (a::l)[j] ((l ++ [b])[j]'(by simpa using hj)) ∧
      (M.line a l b)[j]'(by simpa using hj) = M.edge (a::l)[j] ((l ++ [b])[j]'(by simpa using hj)) := by
  induction l generalizing a j with
  | nil =>
    have : j = 0 := by simp at hj; omega
    subst j
    exact ⟨h, rfl⟩
  | cons u l ih =>
    rw [ok] at h
    cases j with
    | zero => exact ⟨h.1,rfl⟩
    | succ j => simpa [line] using ih h.2 j (by simp at hj; omega)

structure Polygon (M : Plane V F E) (x : F) (l : List F) : Prop where
  ok : M.ok x l x
  nd : (x :: l).Nodup
  size : 2 ≤ l.length

structure Disk (M : Plane V F E) (A : Finset V) (x : F) (l : List F) : Prop
    extends M.Polygon x l where
  cut : M.G.cut A = (M.line x l x).toFinset

theorem Polygon.coords (h : M.Polygon x l) :
    ∃ C : CycleCoordinates M.D.graph, C.n+3 = l.length+1 ∧
      (M.line x l x).toFinset = M.D.cycleEdges C := by
  let n := l.length - 2
  have hs := h.size
  have hn : n + 3 = l.length + 1 := by unfold n; omega
  let f : Fin (n + 3) ↪ F :=
    { toFun := fun i => (x::l)[i.val]'(by simp; omega)
      inj' := by
        intro i j he
        apply Fin.ext
        exact congrArg (@Fin.val (x::l).length) ((List.nodup_iff_injective_get.mp h.nd).eq_iff.mp he) }
  have first (i : Fin (n+3)) : f i = (x::l)[i.val]'(by simp; omega) := rfl
  have next (i : Fin (n+3)) : f (i+1) = (l ++ [x])[i.val]'(by simp; omega) := by
    rw [first]
    by_cases hi : i.val < l.length
    · rw [List.getElem_append_left hi]
      have hf : (i+1).val = i.val+1 := by
        rw [Fin.val_add, Fin.val_one, Nat.mod_eq_of_lt (by omega)]
      simp [hf]
    · have he : i.val = l.length := by omega
      have hf : (i+1).val = 0 := by rw [Fin.val_add,Fin.val_one,he,← hn,Nat.mod_self]
      rw [List.getElem_append_right (le_of_not_gt hi)]
      simp [hf, he]
  let C : CycleCoordinates M.D.graph :=
    ⟨n, f, fun i => by
      rw [first,next]
      exact (lineGet h.ok i.val (by omega)).1⟩
  have ce (i : Fin (n+3)) :
      (M.line x l x)[i.val]'(by simp; omega) = M.D.cycleEdge C i := by
    rw [(lineGet h.ok i.val (by omega)).2, ← first, ← next]
    exact (M.pair (M.D.cycleEdge_ends C i)).2
  refine ⟨C,hn,?_⟩
  ext e
  rw [List.mem_toFinset, M.D.mem_cycleEdges]
  constructor
  · intro he
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem he
    exact ⟨⟨j,by change j < n+3; simp at hj; omega⟩, (ce _).symm⟩
  · rintro ⟨i,rfl⟩
    rw [← ce i]
    exact List.getElem_mem ..

theorem Polygon.length (h : M.Polygon x l) :
    (M.line x l x).toFinset.card = l.length+1 := by
  obtain ⟨C,hc,eq⟩ := h.coords
  rw [eq, Network.cycleEdges, Finset.card_image_of_injective _ (M.D.cycleEdge_injective C),
    Finset.card_univ, Fintype.card_fin, hc]

theorem Polygon.nodup (h : M.Polygon x l) : (M.line x l x).Nodup := by
  change (↑(M.line x l x) : Multiset E).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change (M.line x l x).toFinset.card = (M.line x l x).length
  rw [h.length, line_length]

theorem Polygon.region (h : M.Polygon x l) (v : V) :
    ∃ A, M.Disk A x l ∧ v ∉ A := by
  obtain ⟨C,_,eq⟩ := h.coords
  obtain ⟨A,_,_,hv,_,_,ha⟩ := M.dual.circuit_cut M.G M.D _ (M.D.cycleFlow_circuit C M.simple) v
  exact ⟨A,⟨h, ha.trans ((M.D.cycleFlow_support C).trans eq.symm)⟩,hv⟩

theorem Disk.bond (h : M.Disk A x l) : M.G.Bond A := by
  obtain ⟨C,_,eq⟩ := h.coords
  apply M.dual.bond_of_circuit M.G M.D _ (M.D.cycleFlow_circuit C M.simple)
  rw [h.cut, eq, M.D.cycleFlow_support]

theorem Disk.compl (h : M.Disk A x l) : M.Disk Aᶜ x l :=
  ⟨h.toPolygon, (M.G.cut_compl A).trans h.cut⟩

theorem Disk.nonempty (h : M.Disk A x l) : A.Nonempty := by
  obtain ⟨e,he⟩ := h.bond.nonempty
  rcases (M.G.mem_cut _ _).mp he with he | he <;> exact ⟨_,he.1⟩

theorem Disk.outside (h : M.Disk A x l) : ∃ v, v ∉ A := by
  obtain ⟨v,hv⟩ := h.compl.nonempty
  exact ⟨v,Finset.mem_compl.mp hv⟩

theorem Disk.connected (h : M.Disk A x l) :
    (M.G.graph.induce {v | v ∈ A}).Connected :=
  h.bond.connected_shore _ M.dual.connected h.nonempty h.outside

theorem Disk.outer (h : M.Disk A x l) :
    (M.G.graph.induce {v | v ∉ A}).Connected := by
  rw [show {v | v ∉ A} = {v | v ∈ Aᶜ} by ext v; simp]
  exact h.compl.connected

theorem Disk.euler (h : M.Disk A x l) :
    A.card + (l.length + 1) + 2 = 2 * (M.G.regionVertices M.D A).card := by
  have e := M.G.disk_euler_count M.D M.dual M.primal M.cubic A h.connected h.outer M.simple M.tri
  rw [h.cut,h.length] at e
  omega

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem touch (h : M.G.Incident e v) (hv : v ∈ A) : e ∈ M.G.regionEdges A := by
  rw [Network.mem_regionEdges]
  rcases h with h|h <;> grind

theorem touches (h : e ∈ M.G.regionEdges A) : ∃ v ∈ A, M.G.Incident e v := by
  rcases (M.G.mem_regionEdges A e).mp h with g|g
  · exact ⟨_,g,.inl rfl⟩
  · exact ⟨_,g,.inr rfl⟩

theorem cutTouch (M : Plane V F E) (A : Finset V) : M.G.cut A ⊆ M.G.regionEdges A := by
  intro e he
  rw [Network.mem_regionEdges]
  rcases (M.G.mem_cut _ e).mp he with h|h
  · exact .inl h.1
  · exact .inr h.1

theorem touchMono (M : Plane V F E) (h : B ⊆ A) : M.G.regionEdges B ⊆ M.G.regionEdges A := by
  intro e he
  rw [Network.mem_regionEdges] at he ⊢
  exact he.imp (@h _) (@h _)

theorem Disk.inside (h : M.Disk A x l) (hv : v ∉ A) (hvb : v ∉ B)
    (hb : M.G.cut B ⊆ M.G.regionEdges A) : B ⊆ A := by
  intro w hw
  by_contra nw
  let H := M.G.graph.induce {t | t ∉ A}
  have step (u z : {t // t ∉ A}) (g : H.Adj u z) (hu : u.val ∈ B) : z.val ∈ B := by
    by_contra hz
    change M.G.graph.Adj u.val z.val at g
    obtain ⟨_,e,uv⟩ := g
    have he : e ∈ M.G.cut B := by
      rw [Network.mem_cut]; grind
    have hr := hb he
    rw [Network.mem_regionEdges] at hr
    exact (by have := u.property; have := z.property; grind)
  have walk (u z : {t // t ∉ A}) (p : H.Walk u z) : u.val ∈ B → z.val ∈ B := by
    induction p with
    | nil => exact id
    | cons e _ ih => exact fun k => ih (step _ _ e k)
  obtain ⟨p⟩ := h.outer ⟨w,nw⟩ ⟨v,hv⟩
  exact hvb (walk _ _ p hw)

theorem diffCut (M : Plane V F E) (s : B ⊆ A) (e : E) :
    e ∈ M.G.cut (A \ B) ↔
     (e ∈ M.G.cut A ∧ e ∉ M.G.cut B) ∨ (e ∈ M.G.cut B ∧ e ∉ M.G.cut A) := by
  have := @s (M.G.tail e)
  have := @s (M.G.head e)
  simp only [Network.mem_cut, Finset.mem_sdiff]
  grind only

theorem Disk.spliceAt (h : M.Disk A x (l ++ z :: r)) :
    M.Disk A z (r ++ x :: l) := by
  have k := splitOK.mp h.ok
  have pm : (z :: (r ++ x :: l)).Perm (x :: (l ++ z :: r)) :=
    by simpa using (List.perm_append_comm :
      ((z::r) ++ (x::l)).Perm ((x::l) ++ (z::r)))
  refine ⟨⟨splitOK.mpr ⟨k.2,k.1⟩, pm.nodup_iff.mpr h.nd, ?_⟩, ?_⟩
  · have := h.size
    simp at this ⊢
    omega
  · rw [h.cut, splitLine, splitLine]
    ext e
    simp [or_comm]

theorem Disk.divide (h : M.Disk A x (l ++ z :: r)) (hl : l ≠ []) (hr : r ≠ [])
    (hz : M.D.graph.Adj x z)
    (inner : M.edge x z ∈ M.G.regionEdges A) (ch : M.edge x z ∉ M.G.cut A) :
    ∃ B C, Disjoint B C ∧ B ∪ C = A ∧
      M.Disk B x (l ++ [z]) ∧ M.Disk C x (z :: r) := by
  have nd := h.nd
  have ho := splitOK.mp h.ok
  have p : M.Polygon x (l ++ [z]) := by
    refine ⟨splitOK.mpr ⟨ho.1,hz.symm⟩,?_,?_⟩
    · exact nd.sublist (List.Sublist.cons_cons _
        (List.Sublist.append_left (List.Sublist.cons_cons _ (List.nil_sublist _)) _))
    · have := List.length_pos_of_ne_nil hl
      simp; omega
  have q : M.Polygon x (z :: r) :=
    ⟨⟨hz,ho.2⟩,nd.sublist (List.Sublist.cons_cons _ (List.sublist_append_right ..)),
      by have := List.length_pos_of_ne_nil hr; simp; omega⟩
  obtain ⟨v,hv⟩ := h.outside
  obtain ⟨B,hB,hvB⟩ := p.region v
  have eB : M.G.cut B = insert (M.edge x z) (M.line x l z).toFinset := by
    rw [hB.cut, splitLine, line, M.flip hz]
    ext e
    simp
  have eA := h.cut
  rw [splitLine] at eA
  have sub := h.inside hv hvB (by
    rw [eB,Finset.insert_subset_iff]
    refine ⟨inner, Finset.Subset.trans ?_ (M.cutTouch A)⟩
    rw [eA]
    intro e he
    simpa only [List.mem_toFinset,List.mem_append] using
      (Or.inl (List.mem_toFinset.mp he) : e ∈ M.line x l z ∨ e ∈ M.line z r x))
  refine ⟨B,A \ B,Finset.disjoint_sdiff,Finset.union_sdiff_of_subset sub,hB,q,?_⟩
  have na := h.nodup
  rw [splitLine, List.nodup_append] at na
  rw [eA] at ch
  simp only [List.mem_toFinset,List.mem_append] at ch
  ext e
  rw [M.diffCut sub e,eA,eB,line]
  simp only [Finset.mem_insert,List.mem_toFinset,List.mem_append,List.mem_cons]
  have hd : e ∈ M.line x l z → e ∉ M.line z r x := fun u w => na.2.2 e u e w rfl
  grind

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

def sides (M : Plane V F E) (L : List F) (e : E) : Prop :=
  M.D.tail e ∈ L ∧ M.D.head e ∈ L

def Clean (M : Plane V F E) (A : Finset V) (L : List F) : Prop :=
  ∀ e ∈ M.G.regionEdges A, M.sides L e → e ∈ M.G.cut A

def hub (M : Plane V F E) (x : F) (v : V) : Prop :=
  ∃ e ∈ M.G.star v, M.D.Incident e x

def mark (M : Plane V F E) (x : F) (A : Finset V) : Finset E :=
  (M.G.cut A).filter fun e => ¬ M.D.Incident e x ∧
    ∃ v ∈ A, M.G.Incident e v ∧ M.hub x v

theorem sides_iff (h : M.D.graph.Adj a b) :
    M.sides l (M.edge a b) ↔ a ∈ l ∧ b ∈ l := by
  have := Sym2.eq_iff.mp (M.ends h)
  unfold sides
  grind

theorem edgeIn (h : M.D.graph.Adj a b) :
    M.D.Incident (M.edge a b) z ↔ z = a ∨ z = b := by
  rw [Network.incident_iff_mem_pair, M.ends h]
  exact Sym2.mem_iff

theorem inLine (h : M.ok a l b) (he : e ∈ M.line a l b) :
    M.sides (a :: l ++ [b]) e := by
  induction l generalizing a with
  | nil =>
    rw [line, List.mem_singleton] at he
    subst e
    exact (sides_iff (l := [a,b]) (show M.D.graph.Adj a b from h)).mpr (by simp)
  | cons u l ih =>
    rw [ok] at h
    rw [line,List.mem_cons] at he
    rcases he with rfl|he
    · exact (sides_iff h.1).mpr (by simp)
    have := ih h.2 he
    simp [sides] at this ⊢
    tauto

theorem Disk.sides (h : M.Disk A x l) (he : e ∈ M.G.cut A) :
    M.sides (x::l) e := by
  rw [h.cut,List.mem_toFinset] at he
  have := inLine h.ok he
  simp [Plane.sides] at this ⊢
  tauto

theorem spoke (M : Plane V F E) {e : E} {a b : F}
    (ha : M.D.Incident e a) (hb : M.D.Incident e b) (hne : a ≠ b) :
    M.D.graph.Adj a b ∧ M.edge a b = e :=
  M.pair (M.D.pair_eq_of_incident hne ha hb)

theorem third (M : Plane V F E) (hv : M.G.Incident e v)
    (ha : M.D.Incident e a) (hb : M.D.Incident e b) (hne : a ≠ b) :
    ∃ u, u ≠ a ∧ u ≠ b ∧ M.D.graph.Adj a u ∧ M.D.graph.Adj u b ∧
      M.G.star v = {e,M.edge a u,M.edge u b} := by
  let T := M.tri v
  have hin := (M.G.mem_star e v).mpr hv
  obtain ⟨k,hk⟩ := Finset.mem_image.mp (by rw [T.edge_range]; exact hin :
    e ∈ Finset.univ.image T.edge)
  have he := M.D.pair_eq_of_incident hne ha hb
  have ep : s(T.corner k,T.corner (k+1)) = s(a,b) := by
    rw [← T.edge_ends, hk.2, he]
  have n : ∀ i : Fin 3, i+2 ≠ i ∧ i+2 ≠ i+1 ∧ i+2+1=i ∧ i+1+1=i+2 := by decide
  obtain ⟨n₀,n₁,n₂,n₃⟩ := n k
  let u := T.corner (k+2)
  have u₀ : u ≠ T.corner k := T.corner_injective.ne n₀
  have u₁ : u ≠ T.corner (k+1) := T.corner_injective.ne n₁
  have ka := T.edge_ends (k+1)
  have kb := T.edge_ends (k+2)
  rw [n₃] at ka
  rw [n₂] at kb
  have all : M.G.star v = {e,T.edge (k+1),T.edge (k+2)} := by
    have uu : ∀ i : Fin 3, (Finset.univ : Finset (Fin 3)) = {i,i+1,i+2} := by decide
    refine T.edge_range.symm.trans ?_
    rw [uu k]
    simp [hk.2]
  rcases Sym2.eq_iff.mp ep with ⟨ha',hb'⟩|⟨hb',ha'⟩
  · rw [← ha', ← hb']
    obtain ⟨g₀,e₀⟩ := M.pair (kb.trans (Sym2.eq_swap ..))
    obtain ⟨g₁,e₁⟩ := M.pair (ka.trans (Sym2.eq_swap ..))
    refine ⟨u,u₀,u₁,g₀,g₁,?_⟩
    unfold u
    rw [e₀,e₁]
    refine all.trans ?_
    ext
    simp [or_comm]
  · rw [← ha', ← hb']
    obtain ⟨g₀,e₀⟩ := M.pair ka
    obtain ⟨g₁,e₁⟩ := M.pair kb
    refine ⟨u,u₁,u₀,g₀,g₁,?_⟩
    unfold u
    rw [e₀,e₁]
    exact all

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem oneCut (M : Plane V F E) (v : V) : M.G.cut {v} = M.G.star v := by
  ext e
  have := M.primal.loopless e
  simp only [Network.mem_cut, Network.mem_star, Finset.mem_singleton, Network.Incident]
  grind only

theorem Disk.alone (h : M.Disk A x l) (hv : v ∈ A)
    (s : M.G.star v ⊆ M.G.cut A) : A = {v} := by
  have hsub := Finset.singleton_subset_iff.mpr hv
  rw [← oneCut] at s
  rcases h.bond.minimal _ s with emp|eq
  · have g : (M.G.star v).card = 3 := (M.G.card_star M.primal v).trans (M.cubic v)
    rw [← oneCut,emp,Finset.card_empty] at g
    contradiction
  exact (M.G.cuts_equal_subset M.dual.connected hsub h.outside eq).symm

theorem boundaryVertex (h : M.ok a l b) (hz : z ∈ a::l) :
    ∃ e ∈ M.line a l b, M.D.Incident e z := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hz
  obtain ⟨g,k⟩ := lineGet h j (by simpa using hj)
  refine ⟨_,?_,(edgeIn g).mpr (.inl rfl)⟩
  rw [← k]
  exact List.getElem_mem ..

def interior (M : Plane V F E) (A : Finset V) (L : List F) :=
  M.G.regionVertices M.D A \ L.toFinset

theorem Disk.volume (h : M.Disk A x l) :
    A.card + 2 = (l.length + 1) + 2 * (M.interior A (x::l)).card := by
  have sub : (x::l).toFinset ⊆ M.G.regionVertices M.D A := by
    intro z hz
    obtain ⟨e,he,hi⟩ := boundaryVertex h.ok (List.mem_toFinset.mp hz)
    exact (M.G.mem_regionVertices M.D A z).mpr
      ⟨e, M.cutTouch A (by rw [h.cut]; exact List.mem_toFinset.mpr he), hi⟩
  have := Finset.card_le_card sub
  have hz := h.euler
  have hi := List.toFinset_card_of_nodup h.nd
  unfold interior
  rw [Finset.card_sdiff_of_subset sub]
  simp only [List.length_cons] at hi
  omega

theorem Disk.newCorner (h : M.Disk A x l) (cl : M.Clean A (x::l)) (big : 1 < A.card)
    (hv : v ∈ A) (hs : M.G.star v = {e,M.edge a z,M.edge z b}) (he : e ∈ M.G.cut A)
    (ha : a ∈ x::l) (hb : b ∈ x::l) (ga : M.D.graph.Adj a z) (gb : M.D.graph.Adj z b) :
    z ∈ M.interior A (x::l) := by
  have k (f : E) (hf : f ∈ M.G.star v) : f ∈ M.G.regionEdges A :=
    touch ((M.G.mem_star _ _).mp hf) hv
  have p := k (M.edge a z) (by rw [hs]; simp)
  have q := k (M.edge z b) (by rw [hs]; simp)
  refine Finset.mem_sdiff.mpr ⟨(M.G.mem_regionVertices M.D A z).mpr
    ⟨_,p,(edgeIn ga).mpr (.inr rfl)⟩,?_⟩
  intro hm
  have hz := List.mem_toFinset.mp hm
  have h₁ := cl _ p ((sides_iff ga).mpr ⟨ha,hz⟩)
  have h₂ := cl _ q ((sides_iff gb).mpr ⟨hz,hb⟩)
  have eq := h.alone hv (by rw [hs]; simp only [Finset.insert_subset_iff,
    Finset.singleton_subset_iff]; exact ⟨he,h₁,h₂⟩)
  simp [eq] at big

theorem Disk.cover (h : M.Disk A x l) (cl : M.Clean A (x::l)) (big : 1 < A.card) :
    M.G.cut A ⊆ (M.interior A (x::l)).biUnion (fun z => M.mark z A) := by
  intro e he
  obtain ⟨v,hv,g⟩ := touches (M.cutTouch A he)
  have t : M.D.Incident e (M.D.tail e) := .inl rfl
  have u : M.D.Incident e (M.D.head e) := .inr rfl
  obtain ⟨z,n₁,n₂,p,q,hs⟩ := M.third g t u (M.simple.loopless e)
  have w := h.sides he
  refine Finset.mem_biUnion.mpr
    ⟨z,h.newCorner cl big hv hs he w.1 w.2 p q,Finset.mem_filter.mpr
      ⟨he,?_,v,hv,g,_,?_,(edgeIn p).mpr (.inr rfl)⟩⟩
  · exact fun k => k.elim n₁.symm n₂.symm
  rw [hs]
  simp

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem marked (h : e ∈ M.mark z A) (he : M.D.Incident e a)
    (hf : M.D.Incident e b) (ne : a ≠ b) :
    ∃ v ∈ A, M.D.graph.Adj a z ∧ M.D.graph.Adj z b ∧
      M.G.star v = {e,M.edge a z,M.edge z b} := by
  obtain ⟨_,hn,v,hv,hg,f,hf',hi⟩ := Finset.mem_filter.mp h
  obtain ⟨w,_,_,p,q,hs⟩ := M.third hg he hf ne
  have na : z ≠ a := by rintro rfl; exact hn he
  have nb : z ≠ b := by rintro rfl; exact hn hf
  have eq : z = w := by
    rw [hs] at hf'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hf'
    rcases hf' with rfl|rfl|rfl
    · contradiction
    · exact ((edgeIn p).mp hi).resolve_left na
    · exact ((edgeIn q).mp hi).resolve_right nb
  subst w
  exact ⟨v,hv,p,q,hs⟩

theorem cross (h : B ⊆ A) (he : e ∈ M.G.cut A) (ht : e ∈ M.G.regionEdges B) :
    e ∈ M.G.cut B := by
  have := @h (M.G.tail e)
  have := @h (M.G.head e)
  rw [Network.mem_cut] at he ⊢
  rw [Network.mem_regionEdges] at ht
  tauto

theorem Clean.restrict (cl : M.Clean A l) (sub : B ⊆ A) (lt : ∀ y ∈ r, y ∈ l) :
    M.Clean B r := by
  rintro e he ⟨t,u⟩
  exact cross sub (cl _ (M.touchMono sub he) ⟨lt _ t,lt _ u⟩) he

theorem Disk.dispose (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) :
    ∃ l₁ z l₂ B C, l = l₁ ++ z :: l₂ ∧ l₁ ≠ [] ∧ l₂ ≠ [] ∧
      Disjoint B C ∧ B ∪ C = A ∧ M.Disk B x (l₁ ++ [z]) ∧ M.Disk C x (z::l₂) := by
  unfold Clean at hc
  push Not at hc
  obtain ⟨e,he,hs,hne⟩ := hc
  have w : ∃ z ∈ l, M.D.graph.Adj x z ∧ M.edge x z = e := by
    have ha := M.simple.loopless e
    rcases (List.mem_cons.mp hs.1) with hx|ht
    · refine ⟨M.D.head e,(List.mem_cons.mp hs.2).resolve_left (by grind only),?_⟩
      exact M.pair (by rw [← hx])
    · rcases (List.mem_cons.mp hs.2) with hx|hh
      · exact ⟨M.D.tail e,ht,M.pair (by rw [← hx,Sym2.eq_swap])⟩
      exact False.elim (hne (cl _ he ⟨ht,hh⟩))
  obtain ⟨z,hz,g,rfl⟩ := w
  obtain ⟨s,t,rfl⟩ := List.append_of_mem hz
  have hnc := hne
  rw [h.cut,List.mem_toFinset,splitLine,List.mem_append] at hnc
  have ns : s ≠ [] := by
    rintro rfl
    exact hnc (.inl (by simp [line]))
  have nt : t ≠ [] := by
    rintro rfl
    exact hnc (.inr (by simp [line,M.flip g]))
  obtain ⟨B,C,hB⟩ := h.divide ns nt g he hne
  exact ⟨s,z,t,B,C,rfl,ns,nt,hB⟩

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Disk.front (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (big : 1 < A.card) :
    ∃ z, M.edge a b ∈ M.mark z A := by
  have he : M.edge a b ∈ M.G.cut A := by rw [h.cut,line]; simp
  obtain ⟨z,_,hm⟩ := Finset.mem_biUnion.mp (h.cover cl big he)
  exact ⟨z,hm⟩

theorem Disk.pop (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (big : 1 < A.card) (hm : M.edge a b ∈ M.mark z A) :
    ∃ v ∈ A, M.G.star v = {M.edge a b,M.edge a z,M.edge z b} ∧
      M.Disk (A.erase v) z (b :: (l ++ [a])) ∧
      M.Clean (A.erase v) (b:: (l ++ [a])) ∧
      (M.mark z A).card ≤ (M.mark z (A.erase v)).card + 1 := by
  have ho := h.ok
  rw [ok] at ho
  have ht := ho.1
  obtain ⟨v,hv,p,q,hs⟩ := marked hm ((edgeIn ht).mpr (.inl rfl))
    ((edgeIn ht).mpr (.inr rfl)) ht.ne
  have he := (Finset.mem_filter.mp hm).1
  have zi := h.newCorner cl big hv hs he (by simp) (by simp) p q
  have nz := (Finset.mem_sdiff.mp zi).2
  rw [List.mem_toFinset] at nz
  refine ⟨v,hv,hs,?_,cl.restrict (Finset.erase_subset ..) ?_,?_⟩
  · refine ⟨⟨⟨q,splitOK.mpr ⟨ho.2,p⟩⟩,?_,by simp⟩,?_⟩
    · have d := h.nd
      have pm : (b :: (l ++ [a])).Perm (a::b::l) := by
        simpa using (List.perm_append_comm : ((b::l) ++ [a]).Perm ([a] ++ (b::l)))
      exact List.nodup_cons.mpr ⟨fun t => nz (pm.mem_iff.mp t),pm.nodup_iff.mpr d⟩
    have ht₁ : M.edge a z ∉ M.G.cut A := fun g => nz ((sides_iff p).mp (h.sides g)).2
    have ht₂ : M.edge z b ∉ M.G.cut A := fun g => nz ((sides_iff q).mp (h.sides g)).1
    have hn := h.nodup
    rw [line,List.nodup_cons] at hn
    have er : A.erase v = A \ {v} := by ext u; simp [and_comm]
    rw [er,line,splitLine,line]
    ext f
    rw [M.diffCut (Finset.singleton_subset_iff.mpr hv),M.oneCut,hs]
    rw [h.cut, line] at ht₁ ht₂ ⊢
    simp only [List.mem_toFinset,List.mem_cons,List.mem_append,List.not_mem_nil,
      Finset.mem_insert, Finset.mem_singleton] at ht₁ ht₂ ⊢
    grind only
  · simp; grind only
  · apply le_trans _ (Finset.card_insert_le (M.edge a b) (M.mark z (A.erase v)))
    apply Finset.card_le_card
    intro f hf
    obtain ⟨fc,fn,u,hu,g,w⟩ := Finset.mem_filter.mp hf
    apply Finset.mem_insert.mpr
    by_cases h' : u = v
    · subst u
      have hfs := (M.G.mem_star f v).mpr g
      rw [hs] at hfs
      simp only [Finset.mem_insert,Finset.mem_singleton] at hfs
      rcases hfs with rfl|rfl|rfl
      · exact .inl rfl
      · exact False.elim (fn ((edgeIn p).mpr (.inr rfl)))
      · exact False.elim (fn ((edgeIn q).mpr (.inl rfl)))
    have ue := Finset.mem_erase.mpr ⟨h',hu⟩
    exact .inr (Finset.mem_filter.mpr
      ⟨cross (Finset.erase_subset ..) fc (touch g ue),fn,u,ue,g,w⟩)

end Plane
end

noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

def Chord (M : Plane V F E) (A : Finset V) (x : F) (l : List F) (n : ℕ) : Prop :=
  ∃ s z t, l = s ++ z :: t ∧ s.length = n ∧ s ≠ [] ∧ t ≠ [] ∧
    M.D.graph.Adj x z ∧ M.edge x z ∈ M.G.regionEdges A ∧ M.edge x z ∉ M.G.cut A

theorem Disk.chord (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) : ∃ n, M.Chord A x l n := by
  obtain ⟨s,z,t,B,C,rfl,hs,ht,dj,eq,hb,hc⟩ := h.dispose cl hc
  have eb : M.edge x z ∈ M.G.cut C := by rw [hc.cut,line]; simp
  have hg := hc.ok
  rw [ok] at hg
  refine ⟨s.length,s,z,t,rfl,rfl,hs,ht,hg.1,M.touchMono
    (eq ▸ Finset.subset_union_right : C ⊆ A) (M.cutTouch C eb),?_⟩
  have hb' : M.edge x z ∈ M.G.cut B := by
    rw [hb.cut,splitLine,line,M.flip hg.1]; simp
  -- Every cut edge shared by the two shores is internal to their union.
  intro he
  subst A
  rw [Network.mem_cut] at he eb hb'
  simp only [Finset.mem_union] at he
  have := (fun u => Finset.disjoint_left.mp dj u : M.G.tail (M.edge x z) ∈ B → M.G.tail (M.edge x z) ∉ C)
  have := (fun u => Finset.disjoint_left.mp dj u : M.G.head (M.edge x z) ∈ B → M.G.head (M.edge x z) ∉ C)
  tauto

theorem Disk.firstChord (h : M.Disk A x l) (cl : M.Clean A l)
    (hc : ¬ M.Clean A (x::l)) :
    ∃ s z t B C, l = s ++ z :: t ∧ s ≠ [] ∧ t ≠ [] ∧
      Disjoint B C ∧ B ∪ C = A ∧ M.Disk B x (s ++ [z]) ∧ M.Disk C x (z::t) ∧
      M.Clean B (x :: (s ++ [z])) ∧ M.Clean C (z::t) := by
  have hch := h.chord cl hc
  obtain ⟨s,z,t,eq,hl,hs,ht,hg,hr,hn⟩ := Nat.find_spec hch
  have small : ∀ {k}, M.Chord A x l k → Nat.find hch ≤ k := fun e => Nat.find_min' hch e
  rw [← hl] at small
  subst l
  obtain ⟨B,C,dj,eq',hb,hc'⟩ := h.divide hs ht hg hr hn
  have sb : B ⊆ A := by rw [← eq']; exact Finset.subset_union_left
  have sc : C ⊆ A := by rw [← eq']; exact Finset.subset_union_right
  refine ⟨s,z,t,B,C,rfl,hs,ht,dj,eq',hb,hc',?_,cl.restrict sc (by simp; grind only)⟩
  by_contra notc
  obtain ⟨n,u,w,v,el,eu,nu,nv,gw,hw,nw⟩ :=
    hb.chord (cl.restrict sb (by simp; grind only)) notc
  have k : M.Chord A x (s ++ z :: t) n := by
    refine ⟨u,w,v ++ t,?_,eu,nu,by simp [nv],gw,M.touchMono sb hw,fun e =>
      nw (cross sb e hw)⟩
    simpa using congrArg (· ++ t) el
  have lt := List.length_pos_of_ne_nil nv
  have n' := congrArg List.length el
  simp at n'
  have := small k
  omega

end Plane
end


noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

theorem Disk.triClean (h : M.Disk A x [a,b]) : M.Clean A [x,a,b] := by
  intro e _ f
  rw [h.cut]
  have nl := M.simple.loopless e
  simp only [Plane.sides,List.mem_cons,List.not_mem_nil] at f
  simp only [List.mem_toFinset,line,List.mem_cons,List.not_mem_nil]
  suffices k : s(M.D.tail e,M.D.head e) = s(x,a) ∨ s(M.D.tail e,M.D.head e) = s(a,b) ∨
      s(M.D.tail e,M.D.head e) = s(b,x) by
    rcases k with k|k|k
    · exact .inl (M.pair k).2.symm
    · exact .inr (.inl (M.pair k).2.symm)
    exact .inr (.inr (.inl (M.pair k).2.symm))
  simp only [Sym2.eq_iff]
  grind only

end Plane
end
end Prism

namespace Prism.Census

section
variable {α β : Type} {R : α → β → Prop} {a : α} {x y : List α} {l : List β}

theorem relatedSplit (h : List.Forall₂ R (x ++ y) l) :
    ∃ u v, l = u ++ v ∧ List.Forall₂ R x u ∧ List.Forall₂ R y v := by
  refine ⟨_,_,(List.take_append_drop x.length l).symm,?_,?_⟩
  · simpa using List.forall₂_take x.length h
  · simpa using List.forall₂_drop x.length h

theorem relatedHead (h : List.Forall₂ R (a::x) l) :
    ∃ b v, l = b::v ∧ R a b ∧ List.Forall₂ R x v := by
  cases h with
  | cons h t => exact ⟨_,_,rfl,h,t⟩

theorem relatedTurn (h : List.Forall₂ R x l) {k : ℕ} (hk : k ≤ x.length) :
    List.Forall₂ R (x.rotate k) (l.rotate k) := by
  rw [List.rotate_eq_drop_append_take hk,
      List.rotate_eq_drop_append_take (hk.trans_eq h.length_eq)]
  exact List.rel_append (List.forall₂_drop _ h) (List.forall₂_take _ h)

theorem relatedChange {S : α → β → Prop} (h : List.Forall₂ R x l)
    (f : ∀ a ∈ x, ∀ b, R a b → S a b) : List.Forall₂ S x l := by
  induction h with
  | nil => exact .nil
  | cons h t ih =>
    exact .cons (f _ (by simp) _ h) (ih (fun a ha => f a (List.mem_cons_of_mem _ ha)))

theorem force_eq (f : ℕ → α) (n : ℕ) : force f n = f n := by cases n <;> rfl

theorem paste_eq (x y : List α) : paste x y = x ++ y := by
  induction x with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons a) ih

theorem each_eq (f : α → β) (x : List α) : each f x = x.map f := by
  induction x with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (f a)) ih

theorem mem_collect {k n : ℕ} {f : ℕ → List α} (hk : k < n) (ha : a ∈ f k) :
    a ∈ collect n f := by
  induction n with
  | zero => omega
  | succ i ih =>
    change a ∈ paste (f i) (collect i f)
    rw [paste_eq,List.mem_append]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · exact .inl ha
    exact .inr (ih lt)

theorem mem_cart {b : α} (ha : a ∈ x) (hb : b ∈ y) (f : α → α → α) :
    f a b ∈ cart x y f := by
  suffices h : f a b ∈ pairs x y f by
    cases x <;> cases y <;> first | contradiction | exact h
  induction x with
  | nil => contradiction
  | cons u t ih =>
    change f a b ∈ paste (each (f u) y) (pairs t y f)
    rw [paste_eq,each_eq,List.mem_append]
    rcases List.mem_cons.mp ha with rfl | h
    · exact .inl (List.mem_map_of_mem hb)
    exact .inr (ih h)
end

def pack (w : ℕ) : List ℕ → ℕ
  | [] => 0
  | x::xs => x + 2^w * pack w xs

def Fits (w : ℕ) (l : List ℕ) : Prop := ∀ d ∈ l, d < 2^w

section
variable {w x y k : ℕ} {l r : List ℕ}

theorem unit_eq (n : ℕ) : unit n = 2^n := by
  change 1 <<< n = _
  rw [Nat.shiftLeft_eq,one_mul]

theorem mask_eq (n : ℕ) : mask n = 2^n-1 := by
  unfold mask
  rw [unit_eq]; rfl

theorem low_eq (n x : ℕ) : low n x = x % 2^n := by
  unfold low
  rw [mask_eq]
  exact Nat.and_two_pow_sub_one_eq_mod x n

theorem high_eq (n x : ℕ) : high n x = x / 2^n := Nat.shiftRight_eq_div_pow _ _

theorem push_eq (w x y : ℕ) : push w x y = x + 2^w * y := by
  change x + (y <<< w) = _
  rw [Nat.shiftLeft_eq,Nat.mul_comm]

theorem low_push (h : x < 2^w) (y : ℕ) : low w (push w x y) = x := by
  rw [low_eq,push_eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem high_push (h : x < 2^w) (y : ℕ) : high w (push w x y) = y := by
  rw [high_eq,push_eq,Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h,zero_add]

theorem pack_cons (w x : ℕ) (l : List ℕ) :
    pack w (x::l) = push w x (pack w l) := (push_eq ..).symm

theorem pack_single (w x : ℕ) : pack w [x] = x := by simp [pack]

theorem pack_append (w : ℕ) (l r : List ℕ) :
    pack w (l ++ r) = push (w*l.length) (pack w l) (pack w r) := by
  rw [push_eq]
  induction l with
  | nil => simp [pack]
  | cons a t ih =>
    rw [List.cons_append,pack,pack,ih,List.length_cons,Nat.mul_succ,pow_add]
    ring

theorem Fits.bound (h : Fits w l) : pack w l < 2^(w*l.length) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    have ha := h a (by simp)
    have hb := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [pack,List.length_cons,Nat.mul_succ,add_comm (w*l.length),pow_add]
    calc
      _ < 2^w + 2^w * pack w l := by omega
      _ = 2^w * (pack w l + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem pack_turn (h : Fits w l) (hk : k ≤ l.length) :
    turn w l.length k (pack w l) = pack w (l.rotate k) := by
  have hb := Fits.bound (w := w) (l := l.take k) (fun a ha => h a (List.mem_of_mem_take ha))
  rw [List.length_take,min_eq_left hk] at hb
  have hx : pack w l = push (w*k) (pack w (l.take k)) (pack w (l.drop k)) := by
    simpa [min_eq_left hk] using pack_append w (l.take k) (l.drop k)
  rw [List.rotate_eq_drop_append_take hk,pack_append,List.length_drop]
  change push (w*(l.length-k)) (high (w*k) _) (low (w*k) _) = _
  rw [hx,low_push hb,high_push hb]

theorem pack_get (hl : Fits w l) (hx : x < 2^w) (r : List ℕ) :
    get w (pack w (l ++ x::r)) l.length = x := by
  change low w (high (w*l.length) _) = _
  rw [pack_append,high_push hl.bound,pack_cons,low_push hx]

theorem pack_high (hl : Fits w l) (r : List ℕ) :
    high (w*l.length) (pack w (l ++ r)) = pack w r := by
  rw [pack_append,high_push hl.bound]

theorem pack_low (hl : Fits w l) (r : List ℕ) :
    low (w*l.length) (pack w (l ++ r)) = pack w l := by
  rw [pack_append,low_push hl.bound]

theorem pack_lift (h : Fits 3 l) :
    liftWord l.length (pack 3 l) = pack 3 (l.map (max 2)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    change push 3 (max 2 (low 3 (pack 3 (a::l))))
      (liftWord l.length (high 3 (pack 3 (a::l)))) = _
    rw [pack_cons,low_push ha,high_push ha,ih (fun b hb => h b (List.mem_cons_of_mem _ hb)),
      List.map_cons,pack_cons]

theorem head_pack (hx : x < 2^w) (l : List ℕ) :
    low w (pack w (x::l)) = x := by rw [pack_cons,low_push hx]

theorem tail_pack (hx : x < 2^w) (l : List ℕ) :
    high w (pack w (x::l)) = pack w l := by rw [pack_cons,high_push hx]

theorem next_pack (hx : x < 2^w) (hy : y < 2^w) (l : List ℕ) :
    get w (pack w (x::y::l)) 1 = y := by
  change low w (high (w*1) _) = _
  rw [mul_one,tail_pack hx,head_pack hy]

theorem two_pack (hx : x < 2^w) (hy : y < 2^w) (l : List ℕ) :
    high (w*2) (pack w (x::y::l)) = pack w l :=
  pack_high (show Fits w [x,y] by simpa [Fits] using And.intro hx hy) _

theorem dec_pack (hx : x < 2^3) (l : List ℕ) :
    dec (pack 3 (x::l)) = pack 3 ((x-1)::l) := by
  unfold dec
  rw [head_pack hx,tail_pack hx,pack_cons]
  rfl

theorem pop_pack (hx : x < 2^3) (hy : y < 2^3) (l : List ℕ) :
    popWord (l.length+2) (pack 3 (x::y::l)) =
    pack 3 (4::(y-1)::(l ++ [x-1])) := by
  change push (3 * ((4::(y-1)::l).length))
    (push 3 4 (dec (high 3 _))) (low 3 _ - 1) =
    pack 3 ((4::(y-1)::l) ++ [x-1])
  rw [tail_pack hx,head_pack hx,dec_pack hy,pack_append,pack_single]
  simp only [pack_cons]

theorem peel_pack {z : ℕ} (hx : x < 2^3) (hy : y < 2^3) (hz : z < 2^3) (l : List ℕ) :
    peelWord (pack 3 (x::y::z::l)) = pack 3 ((x-1)::(z-1)::l) := by
  unfold peelWord
  rw [head_pack hx,show 6 = 3*2 by rfl,two_pack hx hy,dec_pack hz]
  simp only [pack_cons]
  rfl

theorem lWord_pack (hx : x < 2^3) (hl : Fits 3 l) (r : List ℕ) (a c : ℕ) :
    lWord (pack 3 (x::(l ++ r))) l.length a c = pack 3 (a::(l ++ [c])) := by
  unfold lWord
  rw [tail_pack hx,pack_cons 3 a,pack_append 3 l [c],pack_single]
  change push 3 a (push (3*l.length) (low (3*l.length) _) c) = _
  rw [pack_low hl]

theorem rWord_pack (hx : x < 2^3) (hl : Fits 3 l) (hy : y < 2^3)
    (r : List ℕ) (e : ℕ) :
    rWord (pack 3 (x::(l ++ y::r))) l.length e = pack 3 (1::e::r) := by
  have h : Fits 3 (x::(l ++ [y])) := by
    intro i hi
    simp at hi
    rcases hi with rfl|hi|rfl
    · exact hx
    · exact hl _ hi
    exact hy
  have t := pack_high h r
  simp only [List.cons_append,List.append_assoc,List.nil_append,Nat.zero_add,List.length_cons,
    List.length_append,List.length_nil] at t
  change push 3 1 (push 3 e (high (3 * (l.length+1+1)) _)) = _
  rw [t,pack_cons,pack_cons]

theorem mask_add (d n : ℕ) : mask (d+n) = 2^d * mask n + mask d := by
  simp only [mask_eq,pow_add,Nat.mul_sub, mul_one]
  have := Nat.le_mul_of_pos_right (2^d) (pow_pos (by decide : 0 < (2:ℕ)) n)
  have := pow_pos (by decide : 0 < (2:ℕ)) d
  omega

theorem geom (d n : ℕ) : mask (d*n) / mask d * mask d = mask (d*n) := by
  rw [Nat.div_mul_cancel]
  · induction n with
    | zero => simp [mask_eq]
    | succ n ih =>
      rw [Nat.mul_succ,add_comm,mask_add]
      exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

theorem pack_add (l : List ℕ) (n : ℕ) :
    pack 6 (l.map (n + ·)) = pack 6 l + n * (mask (6*l.length) / 63) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hh (m : ℕ) : mask (6*m)/63*63 = mask (6*m) := geom 6 m
    have s : mask (6*(l.length+1))/63 = 2^6*(mask (6*l.length)/63)+1 := by
      apply Nat.eq_of_mul_eq_mul_right (by decide : 0 < 63)
      rw [hh,add_mul,mul_assoc,hh,Nat.mul_succ,add_comm,mask_add]
      rfl
    rw [List.length_cons,List.map_cons,pack,pack,ih,s]
    ring

end
end Prism.Census

namespace Prism
open OAI.Barnette SimpleGraph
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

structure Girth (M : Plane V F E) : Prop where
  three : ¬ ∃ a b c, M.G.graph.Adj a b ∧ M.G.graph.Adj b c ∧ M.G.graph.Adj c a
  four : ¬ ∃ a b c d, a ≠ c ∧ b ≠ d ∧ M.G.graph.Adj a b ∧ M.G.graph.Adj b c ∧
    M.G.graph.Adj c d ∧ M.G.graph.Adj d a

theorem Girth.five (g : M.Girth) (h : A.Nonempty)
    (d : ∀ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, b ≠ c ∧ M.G.graph.Adj a b ∧ M.G.graph.Adj a c) :
    5 ≤ A.card := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb,c,hc,bc,ab,ac⟩ := d a ha
  have other (x : V) (hx : x ∈ A) : ∃ y ∈ A, a ≠ y ∧ M.G.graph.Adj x y := by
    obtain ⟨p,hp,q,hq,pq,xp,xq⟩ := d x hx
    by_cases h : a = p
    · exact ⟨q,hq,h.symm ▸ pq,xq⟩
    exact ⟨p,hp,h,xp⟩
  obtain ⟨u,hu,au,bu⟩ := other b hb
  obtain ⟨w,hw,aw,cw⟩ := other c hc
  have cu : c ≠ u := by rintro rfl; exact g.three ⟨a,b,c,ab,bu,ac.symm⟩
  have bw : b ≠ w := by rintro rfl; exact g.three ⟨a,c,b,ac,cw,ab.symm⟩
  have uw : u ≠ w := by rintro rfl; exact g.four ⟨a,b,u,c,au,bc,ab,bu,cw.symm,ac.symm⟩
  have sub : ({a,b,c,u,w} : Finset V) ⊆ A := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨ha,hb,hc,hu,hw⟩
  have card : ({a,b,c,u,w} : Finset V).card = 5 := by
    simp [Finset.card_insert_of_notMem,ab.ne,ac.ne,au,aw,bc,bu.ne,bw,cu,cw.ne,uw]
  exact card ▸ Finset.card_le_card sub

/-- Number of triangles on the specified shore incident to a dual vertex. -/
def load (M : Plane V F E) (A : Finset V) (z : F) : ℕ :=
  (A.filter (M.hub z)).card

theorem load_union (M : Plane V F E) (dj : Disjoint B C) (z : F) :
    M.load (B ∪ C) z = M.load B z + M.load C z := by
  unfold load
  rw [Finset.filter_union,Finset.card_union_of_disjoint
    (dj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]

theorem load_le (M : Plane V F E) (A : Finset V) (z : F) : M.load A z ≤ A.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem load_erase (M : Plane V F E) (hv : v ∈ A) (z : F) :
    M.load A z = M.load (A.erase v) z + M.load {v} z := by
  have dj : Disjoint (A.erase v) {v} := by simp
  simpa [hv] using M.load_union dj z

theorem load_pos :
    0 < M.load A z ↔ z ∈ M.G.regionVertices M.D A := by
  rw [load, Finset.card_pos, Network.mem_regionVertices]
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨ha,e,he,hz⟩ := Finset.mem_filter.mp hu
    exact ⟨e,touch ((M.G.mem_star _ _).mp he) ha,hz⟩
  · rintro ⟨e,he,hz⟩
    obtain ⟨u,hu,hg⟩ := touches he
    exact ⟨u,Finset.mem_filter.mpr ⟨hu,e,(M.G.mem_star _ _).mpr hg,hz⟩⟩

theorem Disk.positive (h : M.Disk A x l) (hz : z ∈ x::l) :
    0 < M.load A z := by
  obtain ⟨e,he,hi⟩ := boundaryVertex h.ok hz
  exact load_pos.mpr ((M.G.mem_regionVertices M.D A z).mpr
    ⟨e, M.cutTouch A (by rw [h.cut]; exact List.mem_toFinset.mpr he), hi⟩)

theorem corner (M : Plane V F E) (v : V) (z : F) :
    M.hub z v ↔ ∃ i, (M.tri v).corner i = z :=
  ((M.tri v).corner_iff_incident M.D z).symm

theorem twoEdges (h : M.hub z v) :
    ∃ e f, e ≠ f ∧ M.G.Incident e v ∧ M.G.Incident f v ∧ M.D.Incident e z ∧
      M.D.Incident f z := by
  obtain ⟨i,rfl⟩ := (M.corner v z).mp h
  let T := M.tri v
  have k (j : Fin 3) : M.G.Incident (T.edge j) v := by
    have m := Finset.mem_image_of_mem T.edge (Finset.mem_univ j)
    rw [T.edge_range] at m
    exact (M.G.mem_star _ _).mp m
  have w : ∀ j : Fin 3, j ≠ j+2 ∧ j+2+1 = j := by decide
  refine ⟨T.edge i,T.edge (i+2),T.edge_injective.ne (w i).1,k _,k _,?_,?_⟩
  · rw [Network.incident_iff_mem_pair, T.edge_ends,Sym2.mem_iff]
    exact Or.inl rfl
  · rw [Network.incident_iff_mem_pair, T.edge_ends,(w i).2,Sym2.mem_iff]
    exact Or.inr rfl

theorem internalEnd (hv : v ∈ A) (he : M.G.Incident e v) (hz : M.D.Incident e z)
    (h : e ∉ M.G.cut A) :
    M.G.otherEnd e v ∈ A.filter (M.hub z) := by
  have hh := (M.G.otherEnd_spec M.primal he).2
  refine Finset.mem_filter.mpr ⟨?_,e,?_,hz⟩
  · rw [Network.mem_cut] at h
    rcases Sym2.eq_iff.mp hh with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b] at h <;> tauto
  rw [Network.mem_star,Network.incident_iff_mem_pair,hh,Sym2.mem_iff]
  exact Or.inr rfl

theorem Girth.bound (g : M.Girth) (h : 0 < M.load A z)
    (inside : ∀ e, M.D.Incident e z → e ∉ M.G.cut A) : 5 ≤ M.load A z := by
  apply g.five (Finset.card_pos.mp h)
  intro v hv
  obtain ⟨ha,hh⟩ := Finset.mem_filter.mp hv
  obtain ⟨e,f,ne,he,hf,ie,ik⟩ := twoEdges hh
  refine ⟨_,internalEnd ha he ie (inside e ie),_,internalEnd ha hf ik (inside f ik),
    ?_,M.G.otherEnd_adj M.primal he,M.G.otherEnd_adj M.primal hf⟩
  intro eq
  apply ne
  apply M.primal.pair_injective
  exact (M.G.otherEnd_spec M.primal he).2.trans (by rw [eq]; exact (M.G.otherEnd_spec M.primal hf).2.symm)

theorem Disk.innerFive (h : M.Disk A x l) (g : M.Girth)
    (hz : z ∈ M.interior A (x::l)) : 5 ≤ M.load A z := by
  obtain ⟨ha,hb⟩ := Finset.mem_sdiff.mp hz
  apply g.bound (load_pos.mpr ha)
  intro e hi he
  have hs := h.sides he
  apply hb
  rw [List.mem_toFinset]
  exact hi.elim (fun eq => eq ▸ hs.1) (fun eq => eq ▸ hs.2)

theorem Disk.raised (h : M.Disk A x l) (cl : M.Clean A (x::l))
    (big : 1 < A.card) (hz : z ∈ x::l) : 2 ≤ M.load A z := by
  obtain ⟨e,he,hi⟩ := boundaryVertex h.ok hz
  have cut : e ∈ M.G.cut A := by rw [h.cut]; exact List.mem_toFinset.mpr he
  obtain ⟨v,hv,hg⟩ := touches (M.cutTouch A cut)
  obtain ⟨b,hb,hne,bm⟩ : ∃ b, M.D.Incident e b ∧ z ≠ b ∧ b ∈ x::l := by
    have ne := M.simple.loopless e
    have w := h.sides cut
    rcases hi with rfl|rfl
    · exact ⟨_,Or.inr rfl,ne,w.2⟩
    exact ⟨_,Or.inl rfl,ne.symm,w.1⟩
  obtain ⟨u,_,_,p,q,hs⟩ := M.third hg hi hb hne
  have nu := (Finset.mem_sdiff.mp (h.newCorner cl big hv hs cut hz bm p q)).2
  have hf : M.G.Incident (M.edge z u) v := by rw [← Network.mem_star,hs]; simp
  have ii := (edgeIn p).mpr (Or.inl (rfl : z = z))
  have out : M.edge z u ∉ M.G.cut A :=
    fun k => nu (List.mem_toFinset.mpr (((sides_iff p).mp (h.sides k)).2))
  have sub : ({v,M.G.otherEnd (M.edge z u) v} : Finset V) ⊆ A.filter (M.hub z) := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_filter.mpr ⟨hv,e,(M.G.mem_star _ _).mpr hg,hi⟩,internalEnd hv hf ii out⟩
  simpa [load,(M.G.otherEnd_spec M.primal hf).1] using Finset.card_le_card sub

theorem Disk.room (h : M.Disk A x l) (cl : M.Clean A (x::l))
    (big : 1 < A.card) : l.length + 1 < A.card + 2 := by
  have ne := h.bond.nonempty
  obtain ⟨e,he⟩ := ne
  obtain ⟨z,hz,_⟩ := Finset.mem_biUnion.mp (h.cover cl big he)
  have := Finset.card_pos.mpr (show (M.interior A (x::l)).Nonempty from ⟨z,hz⟩)
  have := h.volume
  omega

theorem Disk.small (h : M.Disk A x l) (one : A.card = 1) : l.length = 2 := by
  have := h.volume
  have := h.size
  omega

theorem Disk.sharedCorners (h : M.Disk (B ∪ C) x (l ++ z::t))
    (dj : Disjoint B C) (hb : M.Disk B x (l ++ [z])) (hc : M.Disk C x (z::t)) :
    M.G.regionVertices M.D B ∩ M.G.regionVertices M.D C = {x,z} := by
  have ne : x ≠ z := fun eq => (List.nodup_cons.mp h.nd).1 (by simp [eq])
  have sub : ({x,z} : Finset F) ⊆ M.G.regionVertices M.D B ∩ M.G.regionVertices M.D C := by
    rw [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨Finset.mem_inter.mpr ⟨load_pos.mp (hb.positive (by simp)),load_pos.mp
      (hc.positive (by simp))⟩,Finset.mem_inter.mpr ⟨load_pos.mp (hb.positive (by simp)),
        load_pos.mp (hc.positive (by simp))⟩⟩
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le sub
  have eq : M.G.regionVertices M.D (B ∪ C) =
      M.G.regionVertices M.D B ∪ M.G.regionVertices M.D C := by
    ext a
    rw [Finset.mem_union,← load_pos,← load_pos,← load_pos,M.load_union dj]
    omega
  have v := h.euler
  rw [eq,Finset.card_union_of_disjoint dj] at v
  have u := hb.euler
  have w := hc.euler
  simp only [List.length_append,List.length_cons,List.length_nil] at v u w
  have := Finset.card_union_add_card_inter (M.G.regionVertices M.D B) (M.G.regionVertices M.D C)
  rw [Finset.card_pair ne]
  omega

end Plane
end
end Prism

namespace Prism.Census
open SimpleGraph
open scoped Classical
noncomputable section

/-! A matrix certificate only promises that the edges it lists are real.
This is sufficient for recovering a spanning cycle. -/
variable {V : Type} {G : SimpleGraph V} {f g : ℕ → V}
  {n a w i j b c : ℕ}

def Draws (G : SimpleGraph V) (n : ℕ) (f : ℕ → V) (a : ℕ) : Prop :=
  ∀ k, a.testBit k → ∃ i < n, ∃ j < n, k = pos i j ∧ G.Adj (f i) (f j)

theorem Draws.joinBits (ha : Draws G n f a) (hb : Draws G n f b) :
    Draws G n f (Nat.lor a b) := by
  intro k h
  change (a ||| b).testBit k = true at h
  rw [Nat.testBit_or,Bool.or_eq_true] at h
  exact h.elim (ha k) (hb k)

theorem draws_wire (hi : i < n) (hj : j < n) (h : G.Adj (f i) (f j)) :
    Draws G n f (wire i j) := by
  intro k hk
  change (unit (pos i j) ||| unit (pos j i)).testBit k = true at hk
  simp only [Nat.testBit_or,unit_eq,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_iff] at hk
  rcases hk with h'|h'
  · exact ⟨_,hi,_,hj,h'.symm,h⟩
  exact ⟨_,hj,_,hi,h'.symm,h.symm⟩

theorem Draws.enlarge (ha : Draws G n f a) (le : n ≤ b) (eq : ∀ i < n, g i = f i) :
    Draws G b g a := by
  intro k h
  obtain ⟨i,hi,j,hj,hk,hg⟩ := ha k h
  exact ⟨_,hi.trans_le le,_,hj.trans_le le,hk,by rwa [eq i hi,eq j hj]⟩

theorem Draws.offset (ha : Draws G n f a) (b : ℕ) (eq : ∀ i < n, g (b+i) = f i) :
    Draws G (b+n) g (Nat.shiftLeft a (Nat.mul 37 b)) := by
  intro k h
  change (a <<< (37*b)).testBit k = true at h
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_iff] at h
  obtain ⟨i,hi,j,hj,hk,hg⟩ := ha _ h.2
  refine ⟨b+i,by omega,b+j,by omega,?_,by rwa [eq i hi,eq j hj]⟩
  change k - 37*b = 36*i+j at hk
  change k = 36*(b+i)+(b+j)
  omega

theorem Draws.read (ha : Draws G n f a) (hi : n ≤ 36) (hj : j < n)
    (h : a.testBit (pos i j)) : G.Adj (f i) (f j) := by
  obtain ⟨x,hx,y,hy,e,g⟩ := ha _ h
  change 36*i+j = 36*x+y at e
  obtain ⟨rfl,rfl⟩ : i = x ∧ j = y := by omega
  exact g

theorem bit_covers (n w k : ℕ) :
    (covers n w).testBit k ↔ ∃ j < n, get 6 w j = k := by
  induction n with
  | zero => simp [covers]
  | succ n ih =>
    change (covers n w ||| unit (get 6 w n)).testBit k = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih,unit_eq,Nat.testBit_two_pow,decide_eq_true_iff]
    constructor
    · rintro (⟨j,hj,h⟩|h)
      · exact ⟨j,by omega,h⟩
      exact ⟨n,by omega,h⟩
    rintro ⟨j,hj,h⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact .inr h
    exact .inl ⟨_,lt,h⟩

theorem full_iff (h : full n (covers n w)) (k : ℕ) :
    k < n ↔ ∃ j < n, get 6 w j = k := by
  have eq : mask n = covers n w := Nat.eq_of_beq_eq_true h
  rw [← bit_covers,← eq,mask_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_iff]

theorem travel_edge (ht : travel n a w) (hi : i < n) :
    a.testBit (pos (get 6 w i) (get 6 w (i+1))) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change cond (Nat.beq (low 1 (high (pos (get 6 w n) (get 6 w n.succ)) a)) 1)
      (travel n a w) false = true at ht
    cases e : Nat.beq (low 1 (high (pos (get 6 w n) (get 6 w n.succ)) a)) 1 with
    | false => rw [e] at ht; contradiction
    | true =>
      rw [e] at ht
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
      · have t := Nat.eq_of_beq_eq_true e
        rw [low_eq,high_eq,pow_one] at t
        rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_iff]
        exact t
      exact ih ht lt

theorem makeWalk (n : ℕ) (f : ℕ → V)
    (adj : ∀ i < n, G.Adj (f i) (f (i+1))) :
    ∃ p : G.Walk (f 0) (f n), p.length = n ∧ ∀ i < n, f i ∈ p.support := by
  induction n generalizing f with
  | zero => exact ⟨.nil,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨p,hp,hq⟩ := ih (fun i => f (i+1)) (fun i hi => adj _ (by omega))
    refine ⟨.cons (adj 0 (by omega)) p,by simp [hp],?_⟩
    rintro (_|i) hi
    · simp
    exact List.mem_cons_of_mem _ (hq i (by omega))

theorem spanning [Fintype V] {v : V} (p : G.Walk v v) (len : p.length = Fintype.card V)
    (big : 3 ≤ Fintype.card V) (all : ∀ x, x ∈ p.support) :
    p.IsHamiltonianCycle := by
  have hn : ¬ p.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
  have univ : p.tail.support.toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset,Finset.mem_univ,iff_true]
    have hx := all x
    rw [← Walk.cons_support_tail hn,List.mem_cons] at hx
    rcases hx with rfl|hx
    · exact p.tail.end_mem_support
    exact hx
  rw [Walk.isHamiltonianCycle_iff_isCycle_and_length_eq,
    Walk.isCycle_iff_isPath_tail_and_le_length,Walk.isPath_def]
  refine ⟨⟨?_,by omega⟩,len⟩
  have eq : p.tail.support.toFinset.card = p.tail.support.length := by
    rw [univ,Finset.card_univ,Walk.length_support,Walk.length_tail]
    omega
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (p.tail.support : Multiset V))).mp eq

theorem realize [Fintype V] (ha : Draws G n f a) (len : n = Fintype.card V)
    (big : 3 ≤ n) (small : n ≤ 36) (surj : ∀ v, ∃ i < n, f i = v) (ht : passes n a c) :
    ∃ x, ∃ p : G.Walk x x, p.IsHamiltonianCycle := by
  let w := Nat.shiftLeft c 6
  have h₀ : get 6 w 0 = 0 := by
    change low 6 (high 0 (c <<< 6)) = 0
    rw [high_eq,low_eq,Nat.shiftLeft_eq]
    simp
  simp only [passes,Bool.and_eq_true,Nat.beq_eq] at ht
  have h₁ : get 6 w n = 0 := ht.1.1
  have bound (i : ℕ) (hi : i ≤ n) : get 6 w i < n := by
    rcases hi.eq_or_lt with rfl|lt
    · rw [h₁]; omega
    exact (full_iff ht.1.2 _).mpr ⟨i,lt,rfl⟩
  let g := fun i => f (get 6 w i)
  have hg : g n = g 0 := by simp only [g,h₁,h₀]
  have adj (i : ℕ) (hi : i < n) : G.Adj (g i) (g (i+1)) :=
    ha.read small (bound (i+1) hi) (travel_edge ht.2 hi)
  have hh := makeWalk n g adj
  rw [hg] at hh
  obtain ⟨p,hp,hs⟩ := hh
  refine ⟨_,p,spanning p (hp.trans len) (by omega) ?_⟩
  intro v
  obtain ⟨i,hi,rfl⟩ := surj v
  obtain ⟨j,hj,rfl⟩ := (full_iff ht.1.2 _).mp hi
  exact hs _ hj

theorem Ready.pass {d : ℕ} (h : Ready n d) {u : Piece} (hu : u ∈ casesFor n d) :
    ∃ c, passes (n+1) (sealPiece n u) c := by
  obtain ⟨z,hz⟩ := h
  generalize casesFor n d = xs at hz hu
  induction xs generalizing z with
  | nil => contradiction
  | cons v xs ih =>
    change cond (passes (n+1) (sealPiece n v) (low (6*n) z))
      (inspectAll n xs (high (6*n) z)) false = true at hz
    cases e : passes (n+1) (sealPiece n v) (low (6*n) z) with
    | false => rw [e] at hz; contradiction
    | true =>
      rw [e] at hz
      rcases List.mem_cons.mp hu with rfl|ht
      · exact ⟨_,e⟩
      exact ih _ hz ht

end
end Prism.Census

namespace Prism
open OAI.Barnette SimpleGraph Census
open scoped Classical
noncomputable section
namespace Plane

variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {A B C : Finset V} {v : V} {f g : ℕ → V} {n i j : ℕ}
  {L R : List E} {d e h : E} {u w : Piece}

/-! Rows below A.card label precisely the vertices of A. An entry of the
boundary word is a row of the vertex at the inner end of the corresponding
cut edge. -/
structure Labels (A : Finset V) (f : ℕ → V) : Prop where
  into : ∀ i < A.card, f i ∈ A
  onto : ∀ v ∈ A, ∃ i < A.card, f i = v

def stack (n : ℕ) (f g : ℕ → V) (i : ℕ) : V := if i < n then f i else g (i-n)

omit [Fintype V] in
theorem stack_left (hi : i < n) (f g : ℕ → V) : stack n f g i = f i := if_pos hi

omit [Fintype V] in
theorem stack_right (n : ℕ) (f g : ℕ → V) (i : ℕ) : stack n f g (n+i) = g i := by
  simp [stack]

omit [Fintype V] in
theorem Labels.combine (hf : Labels B f) (hg : Labels C g) (dj : Disjoint B C) :
    Labels (B ∪ C) (stack B.card f g) := by
  constructor
  · intro i hi
    rw [Finset.card_union_of_disjoint dj] at hi
    rw [Finset.mem_union,stack]
    split
    · exact .inl (hf.into _ ‹_›)
    exact .inr (hg.into _ (by omega))
  intro v hv
  rw [Finset.card_union_of_disjoint dj]
  rcases Finset.mem_union.mp hv with hb|hc
  · obtain ⟨i,hi,rfl⟩ := hf.onto v hb
    exact ⟨i,by omega,stack_left hi _ _⟩
  obtain ⟨i,hi,rfl⟩ := hg.onto v hc
  exact ⟨B.card+i,by omega,stack_right ..⟩

omit [Fintype V] in
theorem labelOne (v : V) : Labels {v} (fun _ => v) := by
  constructor
  · simp
  intro x hx
  exact ⟨0,by simp,(Finset.mem_singleton.mp hx).symm⟩

def Port (M : Plane V F E) (A : Finset V) (f : ℕ → V) (e : E) (i : ℕ) : Prop :=
  i < A.card ∧ M.G.Incident e (f i)

def Rep (M : Plane V F E) (A : Finset V) (L : List E) (u : Piece) : Prop :=
  ∃ (f : ℕ → V) (t : List ℕ), Labels A f ∧ Draws M.G.graph A.card f u.mat ∧
    List.Forall₂ (M.Port A f) L t ∧ u.rim = pack 6 t

theorem Port.lt (p : M.Port A f e i) (small : A.card ≤ 36) : i < 2^6 :=
  lt_of_lt_of_le p.1 (small.trans (by decide))

theorem portFits {l : List ℕ} (p : List.Forall₂ (M.Port A f) L l) (small : A.card ≤ 36) :
    Fits 6 l := by
  induction p with
  | nil => simp [Fits]
  | cons h t ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h.lt small
    exact ih _ hi

theorem Port.bridge (p : M.Port B f e i) (q : M.Port C g e j)
    (hf : Labels B f) (hg : Labels C g) (dj : Disjoint B C) :
    M.G.graph.Adj (f i) (g j) := by
  have ne : f i ≠ g j := fun h => Finset.disjoint_left.mp dj
    (hf.into i p.1) (h.symm ▸ hg.into j q.1)
  exact ⟨ne,e,Sym2.eq_iff.mp (M.G.pair_eq_of_incident ne p.2 q.2)⟩

theorem Rep.single (he : M.G.Incident e v) (hd : M.G.Incident d v) (hh : M.G.Incident h v) :
    M.Rep {v} [e,d,h] tip := by
  refine ⟨_,[0,0,0],labelOne v,?_,.cons ⟨by simp,he⟩
    (.cons ⟨by simp,hd⟩ (.cons ⟨by simp,hh⟩ .nil)),rfl⟩
  intro k hk
  change Nat.testBit 0 k = true at hk
  simp at hk

theorem Rep.splice {p q : ℕ} (left : M.Rep B (L ++ [e]) u) (right : M.Rep C (e::R) w)
    (dj : Disjoint B C) (small : (B ∪ C).card ≤ 36)
    (lp : L.length = p+1) (rq : R.length+1 = q) :
    M.Rep (B ∪ C) (L ++ R) (Census.join p q B.card u w) := by
  obtain ⟨f,l,hf,mf,left,ru⟩ := left
  obtain ⟨g,r,hg,mg,right,rw'⟩ := right
  obtain ⟨s,t,rfl,hs,ht⟩ := relatedSplit left
  obtain ⟨i,k,rfl,pi,hi⟩ := relatedHead ht
  obtain rfl := List.forall₂_nil_left_iff.mp hi
  obtain ⟨j,d,rfl,pj,hd⟩ := relatedHead right
  have card := Finset.card_union_of_disjoint dj
  have fs := portFits hs (by omega)
  have fj := pj.lt (by omega)
  have sl : s.length = p+1 := hs.length_eq.symm.trans lp
  have dl : d.length = q-1 := by have := hd.length_eq; omega
  have lmem : List.Forall₂ (M.Port (B ∪ C) (stack B.card f g)) L s := by
    apply relatedChange hs
    intro a _ k pk
    exact ⟨by have := pk.1; omega,by rw [stack_left pk.1]; exact pk.2⟩
  have rmem : List.Forall₂ (M.Port (B ∪ C) (stack B.card f g)) R (d.map (B.card + ·)) := by
    rw [List.forall₂_map_right_iff]
    apply relatedChange hd
    intro a _ k pk
    exact ⟨by have := pk.1; omega,by rw [stack_right]; exact pk.2⟩
  refine ⟨_,_,hf.combine hg dj,?_,List.rel_append lmem rmem,?_⟩
  · rw [card]
    change Draws _ _ _ (Nat.lor (Nat.lor u.mat (Nat.shiftLeft w.mat (Nat.mul 37 B.card)))
      (wire (high (6*(p+1)) u.rim) (B.card + low 6 w.rim)))
    rw [ru,rw',← sl,pack_high fs,pack_single,head_pack fj]
    refine .joinBits (.joinBits (mf.enlarge (by omega) (fun k hk => stack_left hk _ _))
        (mg.offset _ (fun k _ => stack_right ..))) (draws_wire
        (by have := pi.1; omega) (by have := pj.1; omega) ?_)
    rw [stack_left pi.1,stack_right]
    exact pi.bridge pj hf hg dj
  change push (6*(p+1)) (low (6*(p+1)) u.rim)
    (high 6 w.rim + B.card * (mask (6*(q-1)) / 63)) = _
  rw [ru,rw',← sl,← dl,pack_low fs,tail_pack fj,pack_append,pack_add]

theorem Port.atNew (p : M.Port B f e i) (hf : Labels B f)
    (hv : v ∉ B) (ie : M.G.Incident e v) :
    Draws M.G.graph (B.card+1) (stack B.card f (fun _ => v)) (wire B.card i) := by
  have q : M.Port {v} (fun _ => v) e 0 := ⟨by simp,ie⟩
  have dj : Disjoint B {v} := by simpa
  have hi := p.1
  refine draws_wire (by omega) (by omega) ?_
  rw [stack_left hi]
  simpa [stack,hi] using (p.bridge q hf (labelOne v) dj).symm

theorem Rep.attach {b k : ℕ} (old : M.Rep B (e::(L ++ [h])) u) (hv : v ∉ B)
    (ie : M.G.Incident e v) (ih : M.G.Incident h v) (id' : M.G.Incident d v)
    (small : B.card+1 ≤ 36) (lb : L.length+1 = b) :
    M.Rep (B ∪ {v}) ((d::L).rotate (b-k)) (cap b B.card k u) := by
  obtain ⟨f,l,hf,mf,ports,ru⟩ := old
  obtain ⟨i,t,rfl,pi,ht⟩ := relatedHead ports
  obtain ⟨s,r,rfl,hs,hr⟩ := relatedSplit ht
  obtain ⟨j,k',rfl,pj,hj⟩ := relatedHead hr
  obtain rfl := List.forall₂_nil_left_iff.mp hj
  have dj : Disjoint B {v} := by simpa
  have card : (B ∪ {v}).card = B.card + 1 := by rw [Finset.card_union_of_disjoint dj]; simp
  let g := stack B.card f (fun _ => v)
  have sl : s.length + 1 = b := by have := hs.length_eq; omega
  have pm : List.Forall₂ (M.Port (B ∪ {v}) g) (d::L) (B.card::s) := by
    refine .cons ⟨by omega,?_⟩ (relatedChange hs ?_)
    · simpa [g,stack] using id'
    intro a _ i p
    exact ⟨by have := p.1; omega,by unfold g; rw [stack_left p.1]; exact p.2⟩
  have fs := portFits hs (by omega)
  have fi := pi.lt (by omega)
  have ft := portFits (List.Forall₂.cons pi hs) (by omega)
  refine ⟨g,_,hf.combine (labelOne v) dj,?_,relatedTurn pm (k := b-k) (by simp;omega),?_⟩
  · rw [card]
    change Draws _ _ _ (Nat.lor u.mat
      (Nat.lor (wire B.card (low 6 u.rim)) (wire B.card (high (6*b) u.rim))))
    have last : high (6*b) (pack 6 (i::(s ++ [j]))) = j := by
      have eq := pack_high ft [j]
      rw [List.length_cons,sl,pack_single] at eq
      exact eq
    rw [ru,head_pack fi,last]
    exact (mf.enlarge (Nat.le_succ _) (fun k hk => stack_left hk _ _)).joinBits
      ((pi.atNew hf hv ie).joinBits (pj.atNew hf hv ih))
  change turn 6 b (b-k) (push 6 B.card (low (6*(b-1)) (high 6 u.rim))) = _
  have fs' := portFits pm (by omega)
  have eq := pack_turn fs' (k := b-k) (by rw [List.length_cons,sl]; omega)
  rw [List.length_cons,sl] at eq
  rw [ru,tail_pack fi,show b-1=s.length by omega,pack_low fs,← pack_cons,eq]

def Wins (M : Plane V F E) := ∃ x, ∃ p : M.G.graph.Walk x x, p.IsHamiltonianCycle

theorem Rep.close (old : M.Rep ({v}ᶜ) [e,d,h] u)
    (ie : M.G.Incident e v) (id' : M.G.Incident d v) (ih : M.G.Incident h v)
    (lo : 3 ≤ Fintype.card V) (hi : Fintype.card V ≤ 36)
    {c : ℕ} (check : passes (({v}ᶜ : Finset V).card+1)
      (sealPiece ({v}ᶜ : Finset V).card u) c) : M.Wins := by
  let B := ({v}ᶜ : Finset V)
  have hv : v ∉ B := by simp [B]
  have all : B ∪ {v} = Finset.univ := by simp [B]
  have dj : Disjoint B {v} := by simpa
  have card : B.card+1 = Fintype.card V := by
    have eq := Finset.card_union_of_disjoint dj
    rwa [all,Finset.card_univ,Finset.card_singleton,eq_comm] at eq
  obtain ⟨f,l,hf,mf,ports,ru⟩ := old
  obtain ⟨i,t,rfl,pi,ht⟩ := relatedHead ports
  obtain ⟨j,r,rfl,pj,hr⟩ := relatedHead ht
  obtain ⟨k,s,rfl,pk,hs⟩ := relatedHead hr
  obtain rfl := List.forall₂_nil_left_iff.mp hs
  let g := stack B.card f (fun _ => v)
  have hg : Labels Finset.univ g := all ▸ hf.combine (labelOne v) dj
  have surj (x : V) : ∃ i < B.card+1, g i = x := by
    rw [card,← Finset.card_univ]
    exact hg.onto _ (Finset.mem_univ _)
  refine realize (f := g) ?_ card (by omega) (by omega) surj check
  have hb : B.card ≤ 36 := by omega
  have fi := pi.lt hb
  have fj := pj.lt hb
  unfold sealPiece
  rw [ru,head_pack fi,next_pack fi fj,show 12 = 6*2 by rfl,two_pack fi fj,pack_single]
  exact (mf.enlarge (Nat.le_succ _) (fun k hk => stack_left hk _ _)).joinBits
    ((pi.atNew hf hv ie).joinBits ((pj.atNew hf hv id').joinBits (pk.atNew hf hv ih)))

end Plane
end
end Prism

namespace Prism
open OAI.Barnette SimpleGraph Census
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}
  {d s w : List ℕ} {i j : ℕ}

/-! A demand is a lower bound on the number of triangles meeting a boundary
vertex, including those on both sides of a chord. -/
def Met (M : Plane V F E) (A : Finset V) (x : F) (d : ℕ) := d < 2^3 ∧ d ≤ M.load A x
abbrev Needs (M : Plane V F E) (A : Finset V) := List.Forall₂ (M.Met A)

theorem needsFits (h : M.Needs A l d) : Fits 3 d := by
  induction h with
  | nil => simp [Fits]
  | cons h _ ih =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hi
    · exact h.1
    exact ih _ hi

theorem Disk.raiseDemand (h : M.Disk A x l) (cl : M.Clean A (x::l)) (big : 1 < A.card)
    (dem : M.Needs A (x::l) d) : M.Needs A (x::l) (d.map (max 2)) := by
  rw [Needs,List.forall₂_map_right_iff]
  apply relatedChange dem
  intro y hy i hi
  exact ⟨max_lt (by decide) hi.1, max_le (h.raised cl big hy) hi.2⟩

theorem Disk.cutDemands (h : M.Disk (B ∪ C) x (l ++ z::t)) (dj : Disjoint B C)
    (hb : M.Disk B x (l ++ [z])) (hc : M.Disk C x (z::t))
    (sl : M.Needs (B ∪ C) l s) (wt : M.Needs (B ∪ C) t w) :
    M.Needs B l s ∧ M.Needs C t w := by
  have both (y : F) (hu : 0 < M.load B y) (hv : 0 < M.load C y) : y = x ∨ y = z := by
    have k := Finset.mem_inter.mpr ⟨load_pos.mp hu, load_pos.mp hv⟩
    rwa [h.sharedCorners dj hb hc,Finset.mem_insert,Finset.mem_singleton] at k
  have nd := h.nd
  simp only [List.nodup_cons,List.nodup_append,List.mem_append,List.mem_cons] at nd
  constructor
  · apply relatedChange sl
    intro y hy i hi
    have zero : ¬ 0 < M.load C y := by
      intro p
      rcases both y (hb.positive (by simp [hy])) p with rfl | rfl
      · exact nd.1 (.inl hy)
      exact nd.2.2.2 _ hy _ (by simp) rfl
    have le := hi.2
    rw [M.load_union dj] at le
    exact ⟨hi.1,by omega⟩
  apply relatedChange wt
  intro y hy i hi
  have zero : ¬ 0 < M.load B y := by
    intro p
    rcases both y p (hc.positive (by simp [hy])) with rfl | rfl
    · exact nd.1 (.inr (.inr hy))
    exact nd.2.2.1.1 hy
  have le := hi.2
  rw [M.load_union dj] at le
  exact ⟨hi.1,by omega⟩

theorem dropMet (hv : v ∈ A) (hi : M.Met A a i) : M.Met (A.erase v) a (i-1) := by
  obtain ⟨u,t⟩ := hi
  have := M.load_erase hv a
  have h := M.load_le {v} a
  rw [Finset.card_singleton] at h
  exact ⟨by omega,by omega⟩

theorem Disk.popDemands (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (big : 1 < A.card) (g : M.Girth) (hm : M.edge a b ∈ M.mark z A) (hv : v ∈ A)
    (star : M.G.star v = {M.edge a b,M.edge a z,M.edge z b})
    (hi : M.Met A a i) (hj : M.Met A b j) (hw : M.Needs A l w) :
    M.Needs (A.erase v) (z::b::(l ++ [a])) (4::(j-1)::(w ++ [i-1])) := by
  have adj := h.ok
  rw [ok] at adj
  obtain ⟨_,_,p,q,_⟩ := marked hm ((edgeIn adj.1).mpr (.inl rfl))
    ((edgeIn adj.1).mpr (.inr rfl)) adj.1.ne
  have zi := h.newCorner cl big hv star (Finset.mem_filter.mp hm).1 (by simp) (by simp) p q
  have four : M.Met (A.erase v) z 4 := by
    have := h.innerFive g zi
    have := M.load_erase hv z
    have k := M.load_le {v} z
    rw [Finset.card_singleton] at k
    exact ⟨by decide,by omega⟩
  refine .cons four (.cons (dropMet hv hj)
    (List.rel_append ?_ (.cons (dropMet hv hi) .nil)))
  apply relatedChange hw
  intro y hy i hi
  have nd := h.nd
  simp only [List.nodup_cons,List.mem_cons] at nd
  have nz : z ∉ a::b::l := fun hh => (Finset.mem_sdiff.mp zi).2 (List.mem_toFinset.mpr hh)
  have ny : ¬ M.hub y v := by
    rintro ⟨f,hf,he⟩
    rw [star,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hf
    have ya : y ≠ a := by rintro rfl; exact nd.1 (.inr hy)
    have yb : y ≠ b := by rintro rfl; exact nd.2.1 hy
    have yz : y ≠ z := by rintro rfl; exact nz (by simp [hy])
    rcases hf with rfl|rfl|rfl
    · exact (edgeIn adj.1 |>.mp he).elim ya yb
    · exact (edgeIn p |>.mp he).elim ya yz
    exact (edgeIn q |>.mp he).elim yz yb
  have zero : M.load {v} y = 0 := by simp [load,ny]
  have le := hi.2
  rw [M.load_erase hv,zero,add_zero] at le
  exact ⟨hi.1,le⟩

end Plane
end
end Prism

namespace Prism.Census
variable {n b p j a c e i z k : ℕ} {s : Shelf} {d t l : List ℕ} {u v : Piece}

theorem ask_eq (s : Shelf) (n b d : ℕ) : ask s n b d = (s n).run b d := by
  simp only [ask,force_eq]

theorem onShelf (n b d : ℕ) :
    ask (shelves (n+1)) n b d = expand (shelves n) n b d := by
  rw [ask_eq]
  change (cond (Nat.beq n n) (Level.mk (expand (shelves n) n)) (shelves n n)).run b d = _
  rw [show Nat.beq n n = true from Nat.beq_eq.mpr rfl]
  rfl

theorem stay (h : i < n) (b d : ℕ) :
    ask (shelves (n+1)) i b d = ask (shelves n) i b d := by
  rw [ask_eq,ask_eq]
  change (cond (Nat.beq i n) (Level.mk (expand (shelves n) n)) (shelves n i)).run b d = _
  have no : Nat.beq i n = false := Bool.eq_false_iff.mpr (fun he => h.ne (Nat.beq_eq.mp he))
  rw [no]
  rfl

theorem tip_at (s : Shelf) (ha : a ≤ 1) (hc : c ≤ 1) (he : e ≤ 1) :
    tip ∈ solid s 1 3 (pack 3 [a,c,e]) := by
  have ga : a < 2^3 := by omega
  have gc : c < 2^3 := by omega
  have last : high 6 (pack 3 [a,c,e]) = e := by
    rw [show 6 = 3*2 by rfl,two_pack ga gc,pack_single]
  have h : (Nat.beq 3 3 && Nat.ble (low 3 (pack 3 [a,c,e])) 1 &&
      Nat.ble (get 3 (pack 3 [a,c,e]) 1) 1 && Nat.ble (high 6 (pack 3 [a,c,e])) 1) = true := by
    rw [head_pack ga,next_pack ga gc,last]
    simp [Nat.ble_eq,ha,hc,he]
  unfold solid
  rw [h]
  exact List.mem_singleton_self _

theorem turn_solid (s : Shelf) (hn : 1 < n) (hb : 0 < b) (room : b < n+2)
    (hlen : d.length = b) (fit : Fits 3 d) :
    ∃ k < b, solid s n b (pack 3 d) =
      each (cap b (n-1) k)
        (ask s (n-1) (b+1) (popWord b (pack 3 ((d.map (max 2)).rotate k)))) := by
  let w := d.map (max 2)
  have hw : Fits 3 w := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact max_lt (by decide) (fit _ hj)
  have len : w.length = b := by simp [w,hlen]
  let k := pivot b (pack 3 w)
  have hk : k < b := Nat.mod_lt _ hb
  refine ⟨k,hk,?_⟩
  have h₁ : Nat.beq n 1 = false := Bool.eq_false_iff.mpr (fun he => hn.ne' (Nat.beq_eq.mp he))
  have h₂ : Nat.ble (Nat.add n 2) b = false := by
    change Nat.ble (n+2) b = false
    exact Bool.eq_false_iff.mpr (fun he => room.not_ge (Nat.ble_eq.mp he))
  have h₃ := pack_lift fit
  have h₄ := pack_turn hw (k := k) (by omega)
  rw [hlen] at h₃
  rw [len] at h₄
  unfold solid
  rw [h₁,h₂,h₃,force_eq,force_eq]
  change each (cap b (n-1) k) (ask s (n-1) (b+1) (popWord b (turn 3 b k (pack 3 w)))) = _
  rw [h₄]

theorem addSolid {x : ℕ} (hu : u ∈ solid s n b x) : u ∈ expand s n b x := by
  unfold expand
  rw [paste_eq]
  exact List.mem_append_left _ hu

theorem addPeel {x : ℕ} (hb : 4 ≤ b) (hu : u ∈ peel s n b x) : u ∈ expand s n b x := by
  unfold expand
  rw [paste_eq, Nat.ble_eq.mpr hb,cond_true,paste_eq,List.mem_append,List.mem_append]
  exact .inr (.inl hu)

theorem addSplit {x : ℕ} (hp : 0 < p) (lp : p+3 ≤ b) (hj : 0 < j)
    (lj : 2*j+b ≤ n+2) (hu : u ∈ splitAt s n b x p j) : u ∈ expand s n b x := by
  have hb : 4 ≤ b := by omega
  unfold expand
  rw [paste_eq,Nat.ble_eq.mpr hb,cond_true,paste_eq,List.mem_append,List.mem_append]
  refine .inr (.inr (mem_collect (k := p-1) (show p-1 < b-3 by omega)
    (mem_collect (k := j-1) (show j-1 < (n+2-b)/2 by omega) ?_)))
  simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel hp,Nat.sub_add_cancel hj] using hu

theorem peelIn (ha : a < 2^3) (hi : i ≤ 1) (hz : z < 2^3)
    (hu : u ∈ ask s (n-1) (b-1) (pack 3 ((a-1)::(z-1)::t))) :
    join 1 (b-1) 1 tip u ∈ peel s n b (pack 3 (a::i::z::t)) := by
  have fi : i < 2^3 := by omega
  unfold peel
  rw [next_pack ha fi,Nat.ble_eq.mpr hi,cond_true,each_eq,peel_pack ha fi hz]
  exact List.mem_map_of_mem hu

theorem combineIn {y : ℕ} (hy : y < 2^3) (fit : Fits 3 l) (hz : z < 2^3)
    (lp : l.length = p)
    (hu : u ∈ solid s (p+2*j) (p+2) (pack 3 (a::(l ++ [c]))))
    (hv : v ∈ ask s (n-(p+2*j)) (b-p) (pack 3 (1::e::t))) :
    join p (b-p) (p+2*j) u v ∈ combine s n b (pack 3 (y::(l ++ z::t))) p j a c e := by
  subst p
  unfold combine
  dsimp only
  rw [lWord_pack hy fit,rWord_pack hy fit hz]
  cases Nat.ble (Nat.add l.length (Nat.mul 2 j)) (Nat.sub n (Nat.add l.length (Nat.mul 2 j)))
  · exact mem_cart hv hu (fun w r => join l.length (b-l.length) (l.length+2*j) r w)
  exact mem_cart hu hv (join l.length (b-l.length) (l.length+2*j))

def Allocation (n p j y z a c e : ℕ) : Prop :=
  if n = p+2*j+1 then a = y-1 ∧ c = z-1 ∧ e = 1
  else if 4 ≤ z then (a = 2 ∧ c = 2 ∧ e = 2) ∨ (a = 2 ∧ c = 3 ∧ e = 1)
  else a = 2 ∧ c = 2 ∧ e = 1

theorem splitIn {y : ℕ} (hy : y < 2^3) (fit : Fits 3 l) (hz : z < 2^3) (lp : l.length = p)
    (op : Allocation n p j y z a c e)
    (hu : u ∈ combine s n b (pack 3 (y::(l ++ z::t))) p j a c e) :
    u ∈ splitAt s n b (pack 3 (y::(l ++ z::t))) p j := by
  have fg : Fits 3 (y::l) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl|hh
    · exact hy
    exact fit _ hh
  have gz := pack_get fg hz t
  rw [List.length_cons,lp,List.cons_append] at gz
  unfold splitAt
  dsimp only
  rw [gz]
  unfold Allocation at op
  by_cases h : n = p+2*j+1
  · rw [if_pos h] at op
    obtain ⟨rfl,rfl,rfl⟩ := op
    rw [show Nat.beq n (Nat.succ (Nat.add p (Nat.mul 2 j))) = true from Nat.beq_eq.mpr h,
      cond_true,head_pack hy]
    exact hu
  rw [if_neg h] at op
  have h' : Nat.beq n (Nat.succ (Nat.add p (Nat.mul 2 j))) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun he => h (Nat.beq_eq.mp he)
  rw [h',cond_false]
  by_cases g : 4 ≤ z
  · rw [if_pos g] at op
    rw [Nat.ble_eq.mpr g,cond_true,paste_eq,List.mem_append]
    rcases op with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · exact .inl hu
    exact .inr hu
  rw [if_neg g] at op
  obtain ⟨rfl,rfl,rfl⟩ := op
  rw [Bool.eq_false_iff.mpr (show ¬ Nat.ble 4 z from fun hh => g (Nat.ble_eq.mp hh)),cond_false]
  exact hu

end Prism.Census

namespace Prism
open OAI.Barnette SimpleGraph Census
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}
  {s : Shelf} {d : List ℕ} {n k : ℕ}

/-! Completeness of the enumeration. A solid disk has no chord. In a strip
every chord is incident to the initial corner. The induction is on the
number of triangles of the disk, i.e. the number of vertices on the shore. -/

def Found (M : Plane V F E) (A : Finset V) (L : List E) (xs : List Piece) : Prop :=
  ∃ u ∈ xs, M.Rep A L u

def Covers (M : Plane V F E) (s : Shelf) (n : ℕ) : Prop :=
  ∀ ⦃A x l d⦄, A.card < n → M.Disk A x l → M.Clean A l → M.Needs A (x::l) d →
    M.Found A (M.line x l x) (ask s A.card (l.length+1) (pack 3 d))

theorem Disk.shift (h : M.Disk A x l) (cl : M.Clean A (x::l)) (hk : k < l.length+1) :
    ∃ y r, M.Disk A y r ∧ M.Clean A (y::r) ∧ (x::l).rotate k = y::r ∧
      (M.line x l x).rotate k = M.line y r y := by
  cases k with
  | zero => exact ⟨_,_,h,cl,List.rotate_zero _,List.rotate_zero _⟩
  | succ k =>
    have lt : k < l.length := by omega
    obtain ⟨r,z,t,rfl,len⟩ : ∃ r z t, l = r ++ z::t ∧ r.length = k := by
      refine ⟨l.take k,l[k],l.drop (k+1),?_,?_⟩
      · rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
      simp [lt.le]
    subst k
    refine ⟨z,t ++ x::r,h.spliceAt,cl.restrict (Finset.Subset.refl A) (by simp; grind only),
      List.rotate_append_length_eq (x::r) (z::t),?_⟩
    rw [splitLine,splitLine,← line_length (M := M) (a := x) (b := z)]
    exact List.rotate_append_length_eq ..

theorem Disk.singletonPort (h : M.Disk {v} x l) (he : e ∈ M.line x l x) :
    M.G.Incident e v := by
  rw [← Network.mem_star,← M.oneCut,h.cut]
  exact List.mem_toFinset.mpr he

theorem Disk.tipRep (h : M.Disk A x l) (one : A.card = 1) :
    M.Rep A (M.line x l x) tip := by
  have two := h.small one
  obtain ⟨v,rfl⟩ := Finset.card_eq_one.mp one
  obtain _|⟨a,_|⟨b,_|⟨c,t⟩⟩⟩ := l <;> simp at two
  rw [line,line,line]
  exact Rep.single (h.singletonPort (by simp [line])) (h.singletonPort (by simp [line]))
    (h.singletonPort (by simp [line]))

theorem Disk.oneFound (h : M.Disk A x l) (one : A.card = 1) (dem : M.Needs A (x::l) d)
    (s : Shelf) : M.Found A (M.line x l x) (solid s A.card (l.length+1) (pack 3 d)) := by
  refine ⟨tip,?_,h.tipRep one⟩
  have two := h.small one
  have len := dem.length_eq
  rw [List.length_cons,two] at len
  have bound (i : ℕ) (hi : i ∈ d) : i ≤ 1 := by
    have all (L : List F) (u : List ℕ) (hu : M.Needs A L u) : ∀ i ∈ u, i ≤ 1 := by
      induction hu with
      | nil => simp
      | @cons y j _ _ e _ ih =>
        intro k hk
        rcases List.mem_cons.mp hk with rfl|hk
        · exact e.2.trans ((M.load_le _ _).trans_eq one)
        exact ih _ hk
    exact all _ _ dem _ hi
  rw [one,two]
  obtain _|⟨a,_|⟨b,_|⟨c,_|⟨u,t⟩⟩⟩⟩ := d <;> simp at len
  exact tip_at s (bound _ (by simp)) (bound _ (by simp)) (bound _ (by simp))

set_option maxHeartbeats 800000 in
theorem Disk.restore (h : M.Disk A a (b::l)) (cl : M.Clean A (a::b::l))
    (g : M.Girth) (big : 1 < A.card) (small : A.card ≤ 36)
    (ih : M.Covers s n) (le : A.card ≤ n) (dem : M.Needs A (a::b::l) d) (k : ℕ) :
    M.Found A ((M.line a (b::l) a).rotate (l.length+2-k))
      (each (cap (l.length+2) (A.card-1) k)
        (ask s (A.card-1) (l.length+3) (popWord (l.length+2) (pack 3 d)))) := by
  obtain ⟨i,t,rfl,hi,ht⟩ := relatedHead dem
  obtain ⟨j,w,rfl,hj,hw⟩ := relatedHead ht
  obtain ⟨z,hm⟩ := h.front cl big
  obtain ⟨v,hv,star,h',c',_⟩ := h.pop cl big hm
  have er := Finset.card_erase_of_mem hv
  have req := h.popDemands cl big g hm hv star hi hj hw
  obtain ⟨u,hu,rep⟩ := ih (by omega) h' c' req
  simp only [List.length_append,List.length_cons,List.length_nil,er] at hu
  have step := pop_pack hi.1 hj.1 w
  rw [← hw.length_eq] at step
  rw [each_eq,step]
  refine ⟨_,List.mem_map_of_mem hu,?_⟩
  rw [line,splitLine,line] at rep
  rw [← er,line]
  have f := rep.attach (k := k) (b := l.length+2) (d := M.edge a b) (v := v)
    (Finset.notMem_erase _ _) (by rw [← Network.mem_star,star]; simp)
    (by rw [← Network.mem_star,star]; simp) (by rw [← Network.mem_star,star]; simp)
    (by omega) (by rw [line_length])
  simpa [hv] using f

theorem Disk.whole (h : M.Disk A x l) (cl : M.Clean A (x::l))
    (g : M.Girth) (small : A.card ≤ 36) (ih : M.Covers s n) (le : A.card ≤ n)
    (dem : M.Needs A (x::l) d) :
    M.Found A (M.line x l x) (solid s A.card (l.length+1) (pack 3 d)) := by
  by_cases big : 1 < A.card
  · obtain ⟨k,hk,eq⟩ := turn_solid s big (by omega) (h.room cl big)
      dem.length_eq.symm (needsFits dem)
    rw [eq]
    obtain ⟨y,r,f,c,turn,ports⟩ := h.shift cl hk
    have req := relatedTurn (h.raiseDemand cl big dem) hk.le
    rw [turn] at req
    have len := congrArg List.length turn
    simp only [List.length_rotate,List.length_cons] at len
    obtain _|⟨b,t⟩ := r
    · have := f.size; contradiction
    have e : l.length+1 = t.length+2 := len
    have hh := f.restore c g big small ih le req k
    rw [← ports,← e,List.rotate_rotate,Nat.add_sub_of_le hk.le,← line_length (M := M)
      (a := x) (b := x),List.rotate_length] at hh
    simpa only [e,line_length] using hh
  have := Finset.card_pos.mpr h.nonempty
  exact h.oneFound (by omega) dem s

end Plane
end
end Prism

namespace Prism
open OAI.Barnette SimpleGraph Census
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V}
  {s : Shelf} {d w u : List ℕ} {n k i j : ℕ}

theorem Disk.spliced (hc : M.Disk C x (z::t)) (dj : Disjoint B C)
    (small : (B ∪ C).card ≤ 36) {p q : Piece}
    (lf : M.Rep B (M.line x (l ++ [z]) x) p) (rt : M.Rep C (M.line x (z::t) x) q) :
    M.Rep (B ∪ C) (M.line x (l ++ z::t) x) (Census.join l.length (t.length+2) B.card p q) := by
  have g := hc.ok
  rw [ok] at g
  rw [splitLine,line,M.flip g.1] at lf
  rw [line] at rt
  rw [splitLine]
  exact lf.splice rt dj small line_length (by rw [line_length])

theorem Disk.allocation (hb : M.Disk B x (l ++ [z])) (hc : M.Disk C x (z::t))
    (dj : Disjoint B C) (cl : M.Clean B (x::(l ++ [z]))) (big : 1 < B.card)
    (vol : B.card = l.length + 2*k) (hi : M.Met (B ∪ C) x i) (hj : M.Met (B ∪ C) z j) :
    ∃ a c e, Allocation (B ∪ C).card l.length k i j a c e ∧
      M.Met B x a ∧ M.Met B z c ∧ M.Met C x 1 ∧ M.Met C z e := by
  have px : M.Met C x 1 := ⟨by decide,hc.positive (by simp)⟩
  have pz : M.Met C z 1 := ⟨by decide,hc.positive (by simp)⟩
  have bx : M.Met B x 2 := ⟨by decide,hb.raised cl big (by simp)⟩
  have bz : M.Met B z 2 := ⟨by decide,hb.raised cl big (by simp)⟩
  obtain ⟨fi,li⟩ := hi
  obtain ⟨fj,lj⟩ := hj
  rw [M.load_union dj] at li lj
  have card := Finset.card_union_of_disjoint dj
  by_cases one : (B ∪ C).card = l.length+2*k+1
  · have := M.load_le C x
    have := M.load_le C z
    exact ⟨i-1,j-1,1,by simp [Allocation,one],⟨by omega,by omega⟩,⟨by omega,by omega⟩,px,pz⟩
  by_cases four : 4 ≤ j
  · by_cases two : 2 ≤ M.load C z
    · exact ⟨2,2,2,by simp [Allocation,one,four],bx,bz,px,⟨by decide,two⟩⟩
    exact ⟨2,3,1,by simp [Allocation,one,four],bx,⟨by decide,by omega⟩,px,pz⟩
  exact ⟨2,2,1,by simp [Allocation,one,four],bx,bz,px,pz⟩

theorem Disk.peeling (hb : M.Disk B x (l ++ [z])) (hc : M.Disk C x (z::t)) (dj : Disjoint B C)
    (cc : M.Clean C (z::t)) (one : B.card = 1)
    (small : (B ∪ C).card ≤ 36) (ih : M.Covers s n) (le : (B ∪ C).card ≤ n)
    (hi : M.Met (B ∪ C) x i) (hj : M.Met (B ∪ C) z j) (hw : M.Needs B l w)
    (hu : M.Needs C t u) :
    M.Found (B ∪ C) (M.line x (l ++ z::t) x)
      (expand s (B ∪ C).card ((l ++ z::t).length+1) (pack 3 (i::(w ++ j::u)))) := by
  have plen := hb.small one
  simp only [List.length_append,List.length_cons,List.length_nil] at plen
  obtain _|⟨y,_|⟨q,r⟩⟩ := l <;> simp at plen
  obtain ⟨a,r,rfl,ha,hr⟩ := relatedHead hw
  obtain rfl := List.forall₂_nil_left_iff.mp hr
  have bound : a ≤ 1 := ha.2.trans ((M.load_le B _).trans_eq one)
  have dec' {p : ℕ} {b : F} (m : M.Met (B ∪ C) b p) : M.Met C b (p-1) := by
    have := M.load_le B b
    obtain ⟨f,g⟩ := m
    rw [M.load_union dj] at g
    exact ⟨by omega,by omega⟩
  have card := Finset.card_union_of_disjoint dj
  have req : M.Needs C (x::z::t) ((i-1)::(j-1)::u) :=
    .cons (dec' hi) (.cons (dec' hj) hu)
  obtain ⟨v,hv,rep⟩ := ih (by omega) hc cc req
  have both := hc.spliced dj small (hb.tipRep one) rep
  rw [one] at both
  refine ⟨_,?_,both⟩
  have g := hc.size
  rw [List.length_cons] at g
  have step := peelIn (s := s) (n := (B ∪ C).card) (b := t.length+3)
    (u := v) (t := u) hi.1 bound hj.1
  rw [show (B ∪ C).card-1 = C.card by omega] at step
  exact addPeel (b := t.length+3) (by omega) (step hv)

theorem Disk.branch (hb : M.Disk B x (l ++ [z])) (hc : M.Disk C x (z::t)) (dj : Disjoint B C)
    (cl : M.Clean B (x::(l ++ [z]))) (cc : M.Clean C (z::t))
    (hl : l ≠ []) (ht : t ≠ []) (big : 1 < B.card) (g : M.Girth)
    (small : (B ∪ C).card ≤ 36) (ih : M.Covers s n) (le : (B ∪ C).card ≤ n)
    (hi : M.Met (B ∪ C) x i) (hj : M.Met (B ∪ C) z j) (hw : M.Needs B l w)
    (hu : M.Needs C t u) :
    M.Found (B ∪ C) (M.line x (l ++ z::t) x)
      (expand s (B ∪ C).card ((l ++ z::t).length+1) (pack 3 (i::(w ++ j::u)))) := by
  let k := (M.interior B (x::(l ++ [z]))).card
  have vol : B.card = l.length+2*k := by
    have m := hb.volume
    simp only [List.length_append,List.length_cons,List.length_nil] at m
    unfold k
    omega
  have room := hb.room cl big
  have vr := hc.volume
  have card := Finset.card_union_of_disjoint dj
  have lp := List.length_pos_iff.mpr hl
  have tp := List.length_pos_iff.mpr ht
  simp only [List.length_append,List.length_cons,List.length_nil] at room vr
  have kpos : 0 < k := by omega
  obtain ⟨a,c,e,op,pa,pc,px,pe⟩ := hb.allocation hc dj cl big vol hi hj
  have dl : M.Needs B (x::(l ++ [z])) (a::(w ++ [c])) :=
    .cons pa (List.rel_append hw (.cons pc .nil))
  have dr : M.Needs C (x::z::t) (1::e::u) := .cons px (.cons pe hu)
  obtain ⟨r,hr,pr⟩ := hb.whole cl g (by omega) ih (by omega) dl
  obtain ⟨q,hq,pq⟩ := ih (by omega) hc cc dr
  have both := hc.spliced dj small pr pq
  rw [vol] at both
  refine ⟨_,?_,both⟩
  rw [List.length_append,List.length_cons]
  have eq : l.length+(t.length+1)+1-l.length = t.length+2 := by omega
  have ap := combineIn (s := s) (n := (B ∪ C).card) (b := l.length+(t.length+1)+1)
    (j := k) (a := a) (c := c) (e := e) (u := r) (v := q) (t := u)
    hi.1 (needsFits hw) hj.1 hw.length_eq.symm
  rw [eq,show (B ∪ C).card-(l.length+2*k)=C.card by omega] at ap
  rw [vol,List.length_append,List.length_singleton] at hr
  have vq := splitIn (s := s) (b := l.length+(t.length+1)+1) (t := u)
    hi.1 (needsFits hw) hj.1 hw.length_eq.symm op (ap hr hq)
  exact addSplit (n := (B ∪ C).card) (b := l.length+(t.length+1)+1) lp
    (by omega) kpos (by omega) vq

theorem Disk.step (h : M.Disk A x l) (cl : M.Clean A l)
    (g : M.Girth) (small : A.card ≤ 36) (ih : M.Covers s n) (le : A.card ≤ n)
    (dem : M.Needs A (x::l) d) :
    M.Found A (M.line x l x) (expand s A.card (l.length+1) (pack 3 d)) := by
  by_cases whole : M.Clean A (x::l)
  · obtain ⟨u,hu,rep⟩ := h.whole whole g small ih le dem
    exact ⟨u,addSolid hu,rep⟩
  obtain ⟨r,z,t,B,C,rfl,hr,ht,dj,eq,hb,hc,cb,cc⟩ := h.firstChord cl whole
  subst A
  obtain ⟨i,v,rfl,hi,hv⟩ := relatedHead dem
  obtain ⟨w,v,rfl,hw,hv⟩ := relatedSplit hv
  obtain ⟨j,u,rfl,hj,hu⟩ := relatedHead hv
  obtain ⟨sw,su⟩ := h.cutDemands dj hb hc hw hu
  by_cases big : 1 < B.card
  · exact hb.branch hc dj cb cc hr ht big g small ih le hi hj sw su
  have := Finset.card_pos.mpr hb.nonempty
  exact hb.peeling hc dj cc (by omega) small ih le hi hj sw su

theorem Girth.coverage (g : M.Girth) (small : Fintype.card V ≤ 36) (n : ℕ) :
    M.Covers (shelves n) n := by
  induction n with
  | zero =>
    intro A x l d h
    omega
  | succ n ih =>
    intro A x l d lt h cl dem
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with e|p
    · subst n
      rw [onShelf]
      exact h.step cl g ((Finset.card_le_univ _).trans small) ih le_rfl dem
    rw [stay p]
    exact ih p h cl dem

theorem Disk.rootCases (h : M.Disk A a [b,c]) (g : M.Girth)
    (small : Fintype.card V ≤ 36) (dem : M.Needs A [a,b,c] d) :
    M.Found A (M.line a [b,c] a) (casesFor A.card (pack 3 d)) := by
  have cl := h.triClean.restrict (Finset.Subset.refl A) (r := [b,c]) (by simp)
  exact g.coverage small (A.card+1) (Nat.lt_succ_self _) h cl dem

end Plane
end
end Prism

namespace Prism
open OAI.Barnette SimpleGraph
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {x a b c z : F} {l r t : List F} {e : E} {A B C : Finset V} {v : V}

/-! Choosing the outer triangle. If there is no large face and no vertex
on two hexagons, there are at most thirty vertices. Count incidences at
the corners of the dual triangles, without assumptions about shorter
separating polygons. -/
def corners (M : Plane V F E) (v : V) : Finset F :=
  Finset.univ.filter fun z => M.hub z v

theorem mem_corners : z ∈ M.corners v ↔ M.hub z v := by simp [corners]

theorem threeCorners (M : Plane V F E) (v : V) : (M.corners v).card = 3 := by
  have eq : M.corners v = Finset.univ.image (M.tri v).corner := by
    ext z
    simp [mem_corners,corner]
  rw [eq,Finset.card_image_of_injective _ (M.tri v).corner_injective]
  simp

theorem another (M : Plane V F E) (v : V) (a : F) : ∃ b, M.hub b v ∧ a ≠ b := by
  by_contra! k
  have sub : M.corners v ⊆ {a} := by
    intro b hb
    exact Finset.mem_singleton.mpr (k _ (mem_corners.mp hb)).symm
  have t := Finset.card_le_card sub
  rw [M.threeCorners,Finset.card_singleton] at t
  contradiction

theorem doubleCount (M : Plane V F E) (q : F → ℕ) :
    ∑ z, M.load Finset.univ z * q z = ∑ v, ∑ z ∈ M.corners v, q z := by
  simp only [load,Finset.card_filter,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  simp [corners,Finset.sum_filter]

theorem largePair (M : Plane V F E) (big : 30 < Fintype.card V) :
    ∃ v a b, M.hub a v ∧ M.hub b v ∧ a ≠ b ∧
      (7 ≤ M.load Finset.univ a ∨ 6 ≤ M.load Finset.univ a ∧ 6 ≤ M.load Finset.univ b) := by
  by_contra no
  let w := M.load Finset.univ
  have upper (z : F) : w z ≤ 6 := by
    by_contra! bad
    have ht : (Finset.univ.filter (M.hub z)).Nonempty := Finset.card_pos.mp
      (show 0 < w z by omega)
    obtain ⟨v,hv⟩ := ht
    have hz := (Finset.mem_filter.mp hv).2
    obtain ⟨b,hb,ne⟩ := M.another v z
    exact no ⟨v,z,b,hz,hb,ne,.inl bad⟩
  let q := fun z => if 6 ≤ w z then (1:ℕ) else 0
  have one (v : V) : ∑ z ∈ M.corners v, q z ≤ 1 := by
    change ∑ z ∈ M.corners v, (if 6 ≤ w z then 1 else 0) ≤ 1
    rw [← Finset.card_filter,Finset.card_le_one]
    intro a ha b hb
    obtain ⟨ha,ga⟩ := Finset.mem_filter.mp ha
    obtain ⟨hb,gb⟩ := Finset.mem_filter.mp hb
    exact Classical.byContradiction fun ne => no ⟨v,a,b,mem_corners.mp ha,mem_corners.mp hb,ne,.inr ⟨ga,gb⟩⟩
  have hex : ∑ z, w z * q z ≤ Fintype.card V := by
    rw [show ∑ z, w z * q z = _ from M.doubleCount q]
    exact (Finset.sum_le_sum (fun v _ => one v)).trans (by simp)
  have sum : ∑ z, w z = Fintype.card V * 3 := by
    simpa [w,M.threeCorners] using M.doubleCount (fun _ => 1)
  have le : 6 * (∑ z, w z) ≤ Fintype.card F * 30 + ∑ z, w z * q z := by
    have t (z : F) : 6*w z ≤ 30 + w z*q z := by
      have := upper z
      unfold q
      split <;> omega
    rw [Finset.mul_sum]
    have k := Finset.sum_le_sum (s := Finset.univ) (fun z _ => t z)
    rw [Finset.sum_add_distrib] at k
    simpa using k
  have eu := M.dual.euler M.G M.D
  have stars := M.G.sum_stars M.primal Finset.univ
  have reg (v : V) : (M.G.star v).card = 3 :=
    (M.G.card_star M.primal v).trans (M.cubic v)
  simp [reg] at stars
  omega

theorem edgeOfCorners (ha : M.hub a v) (hb : M.hub b v) (ne : a ≠ b) :
    M.D.graph.Adj a b ∧ M.G.Incident (M.edge a b) v := by
  obtain ⟨i,rfl⟩ := (M.corner v _).mp ha
  obtain ⟨j,rfl⟩ := (M.corner v _).mp hb
  let T := M.tri v
  have mem (k : Fin 3) : M.G.Incident (T.edge k) v := by
    have m := Finset.mem_image_of_mem T.edge (Finset.mem_univ k)
    rw [T.edge_range] at m
    exact (M.G.mem_star _ _).mp m
  have h : i ≠ j := fun e => ne (congrArg T.corner e)
  have three : ∀ i j : Fin 3, i ≠ j → i+1 = j ∨ j+1 = i := by decide
  rcases three i j h with e|e
  · have t := T.edge_ends i
    rw [e] at t
    obtain ⟨adj,eq⟩ := M.pair t
    exact ⟨adj,eq.symm ▸ mem i⟩
  have t := T.edge_ends j
  rw [e] at t
  obtain ⟨adj,eq⟩ := M.pair (t.trans (Sym2.eq_swap ..))
  exact ⟨adj,eq.symm ▸ mem j⟩

theorem startDisk (ha : M.hub a v) (hb : M.hub b v) (ne : a ≠ b) :
    ∃ c, M.Disk {v} a [b,c] := by
  obtain ⟨ab,hg⟩ := edgeOfCorners ha hb ne
  obtain ⟨c,ca,cb,ac,bc,star⟩ := M.third hg ((edgeIn ab).mpr (.inl rfl))
    ((edgeIn ab).mpr (.inr rfl)) ne
  refine ⟨c,⟨⟨by simp only [ok]; exact ⟨ab,bc.symm,ac.symm⟩,
    by simp [ne,ca.symm,cb.symm],by simp⟩,?_⟩⟩
  rw [M.oneCut,star]
  ext e
  simp [line,M.flip bc,M.flip ac,or_comm]

theorem Disk.rootHub (h : M.Disk {v} a l) (hz : z ∈ a::l) : M.hub z v := by
  obtain ⟨e,he,hi⟩ := boundaryVertex h.ok hz
  exact ⟨e,by rw [← M.oneCut,h.cut]; exact List.mem_toFinset.mpr he,hi⟩

theorem Girth.allFive (g : M.Girth) (hz : M.hub z v) :
    5 ≤ M.load Finset.univ z := by
  apply g.bound
  · exact Finset.card_pos.mpr ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hz⟩⟩
  simp

theorem afterRoot (M : Plane V F E) (v : V) (z : F) :
    M.load Finset.univ z ≤ M.load {v}ᶜ z + 1 := by
  have k := M.load_union (show Disjoint ({v}ᶜ : Finset V) {v} by simp) z
  rw [show ({v}ᶜ : Finset V) ∪ {v} = Finset.univ by simp] at k
  have t := M.load_le {v} z
  rw [Finset.card_singleton] at t
  omega

end Plane
end
end Prism

namespace Prism
open OAI.Barnette SimpleGraph Census
open scoped Classical
noncomputable section
namespace Plane
variable {V F E : Type} [Fintype V] [Fintype F] [Fintype E] {M : Plane V F E}
  {a b c : F} {v : V} {m : ℕ}

theorem Disk.winAt (h : M.Disk {v} a [b,c]) (g : M.Girth)
    (lo : 5 ≤ m) (hi : m < 19) (size : Fintype.card V = 2*m)
    {i j : ℕ} (si : i < 2^3) (sj : j < 2^3)
    (ga : i+1 ≤ M.load Finset.univ a) (gb : j+1 ≤ M.load Finset.univ b)
    (checked : Ready (2*m-1) (pack 3 [i,j,4])) : M.Wins := by
  have ma : M.Met {v}ᶜ a i := ⟨si,by have := M.afterRoot v a; omega⟩
  have mb : M.Met {v}ᶜ b j := ⟨sj,by have := M.afterRoot v b; omega⟩
  have gc := g.allFive (h.rootHub (z := c) (by simp))
  have mc : M.Met {v}ᶜ c 4 := ⟨by decide,by have := M.afterRoot v c; omega⟩
  have dem : M.Needs {v}ᶜ [a,b,c] [i,j,4] := .cons ma (.cons mb (.cons mc .nil))
  obtain ⟨u,hu,rep⟩ := h.compl.rootCases g (by omega) dem
  have count : ({v}ᶜ : Finset V).card = 2*m-1 := by rw [Finset.card_compl,size,Finset.card_singleton]
  rw [← count] at checked
  obtain ⟨r,ok⟩ := checked.pass hu
  rw [line,line,line] at rep
  exact rep.close (h.singletonPort (by simp [line])) (h.singletonPort (by simp [line]))
    (h.singletonPort (by simp [line])) (by omega) (by omega) ok

theorem win (g : M.Girth) (lo : 5 ≤ m) (hi : m < 19) (size : Fintype.card V = 2*m) :
    M.Wins := by
  by_cases small : m ≤ 15
  · obtain ⟨v⟩ := M.dual.connected.nonempty
    let a := (M.tri v).corner 0
    have ha : M.hub a v := (M.corner v a).mpr ⟨0,rfl⟩
    obtain ⟨b,hb,ne⟩ := M.another v a
    obtain ⟨c,h⟩ := startDisk ha hb ne
    exact h.winAt g lo hi size (i := 4) (j := 4) (by decide) (by decide)
      (g.allFive ha) (g.allFive hb) (ordinary m lo small)
  obtain ⟨v,a,b,ha,hb,ne,hg⟩ := M.largePair (by omega)
  obtain ⟨c,h⟩ := startDisk ha hb ne
  rcases hg with seven|⟨six,six'⟩
  · exact h.winAt g lo hi size (i := 6) (j := 4) (by decide) (by decide)
      seven (g.allFive hb) (longFace m (by omega) (by omega))
  exact h.winAt g lo hi size (i := 5) (j := 5) (by decide) (by decide)
    six six' (twoFaces m (by omega) (by omega))

end Plane

open OMA.S_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles

theorem solveGraph {V : Type} [Fintype V] [dV : DecidableEq V] (G : SimpleGraph V)
    [dg : DecidableRel G.Adj] (h3 : IsKVertexConnected G 3) (hc : G.IsRegularOfDegree 3)
    (hp : IsPlanar G) {m : ℕ} (lo : 5 ≤ m) (hi : m < 19) (size : Fintype.card V = 2*m)
    (tri : ¬ ∃ a b c, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a)
    (sq : ¬ ∃ p q r s, p ≠ r ∧ q ≠ s ∧ G.Adj p q ∧ G.Adj q r ∧ G.Adj r s ∧ G.Adj s p) :
    ∃ v, ∃ w : G.Walk v v, w.IsHamiltonianCycle := by
  have hdeq : dV = Classical.decEq V := Subsingleton.elim _ _
  subst dV
  have hdrel : dg = fun a b => Classical.propDecidable (G.Adj a b) := Subsingleton.elim _ _
  subst dg
  have k : ThreeVertexConnected G := ⟨by omega,fun S hs => h3.2 S (by omega)⟩
  obtain ⟨emb⟩ := AstraPlanar.bridge hp
  let : Nonempty V := k.connected.nonempty
  obtain ⟨N,F,f,D,hr,hd⟩ := emb.exists_exact_dual k.connected
  let : Fintype F := f
  have sn : N.Simple := by
    refine ⟨hr.loopless,?_⟩
    intro e f hef
    apply Subtype.ext
    rw [← hr e,← hr f]
    exact hef
  have nc : N.graph.IsRegularOfDegree 3 := by rw [hr.graph_eq]; exact hc
  have nk : ThreeVertexConnected N.graph := hr.graph_eq.symm ▸ k
  let M : Plane V F G.edgeSet := ⟨N,D,hd,sn,hd.simple_dual N D nk (by omega),nc,
    fun v => Classical.choice (hd.cubic_face_triangles N D sn nk (by omega) nc v)⟩
  rw [← hr.graph_eq] at tri sq ⊢
  exact Plane.win (M := M) ⟨tri,sq⟩ lo hi size

end
end Prism

theorem OMA.solution : OMA.R_opg_decomposing_the_prism_of_a_3_connected_cubic_planar_graphs_in_hamilton_cycles_R2_H1_R1.H2 := by
  intro m lo hi G _ h3 hc hp tri sq
  exact Prism.solveGraph G h3 hc hp lo hi (by simp) tri sq
