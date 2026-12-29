import OMAReductions.R_arxiv_2504_16205_R1_H1_R1_H1_R1
import Mathlib

/-!
# Hamilton cycles in the large cubic single-spoke case

Credit: @mjkang-estrella

This is H2 of the size split by @walterreade,
https://lefttosolve.com/r/147263#reductions/arxiv-2504.16205.R1.H1.R1.H1.R1.lean .
The root formalization is by @max-otc,
https://lefttosolve.com/p/arxiv-2504.16205 .
We use @pmaster's bicirculant representation,
https://github.com/lefttosolve2/open-math-agents/pull/149026 .
The single-spoke split is by @zxcipo753,
https://github.com/lefttosolve2/open-math-agents/pull/280014 .
The normalization and the passage to a Hamilton cycle share arguments with
our bounded companion https://lefttosolve.com/p/arxiv-2504.16205.R1.H1.R1.H1.R1.H1 .

Source: Bonvicini, Pisanski and Žitnik, https://arxiv.org/pdf/2504.16205v3 ,
Conjecture 1, Section 2 and Theorem 3.2. The cubic case is known. See
Alspach, The classification of Hamiltonian generalized Petersen graphs,
JCT B 34 (1983), 293–312, and Bonvicini and Pisanski,
https://arxiv.org/pdf/1508.01865v1 , Theorems 1 and 2.

Here is a constructive proof specialized to the registered branch.
Line up the spokes and minimize the pair (a,b) of rim generators up to
unit scaling, exchange and independent sign choices. Thus a divides m,
a ≤ t = gcd(b,m), gcd(a,b) = 1, and b is the smaller choice when
the generators can be interchanged and renormalized. The hypotheses
exclude the step ratios 1, 2 and 1/2 when one generator is a unit.

For t ≥ 4 we use the twisted grid of Bonvicini and Pisanski (Lemma 24).
The index in row i and column j is i*a+j*b, with a possible sign change
of b. There are t rows, each of size s=m/t. Vertical edges at the seam
shift columns by r where t*a=r*b. We adapt their strip expansions
(Lemmas 27–28 and 31), working directly with walks in the cubic graph.
A Link accounts for all its interior vertices and a Lane for both ends
as well. Cell weights let us substitute walks for edges in two stages
without any disjointness assumption. The resulting multiset identity
checks exact coverage, including every inserted row and column.

First pack pairs of columns. A block of rows has one omitted crossing
at an end. The crossing at the other end detours along both new columns,
visiting the missing pair as well. At one cut the seam edges must all
cross the cut and we increase r by two. At the other none may cross it
and r stays fixed. Next pack strips of two or four rows, including the
detours already assigned to their horizontal edges. This leaves a
finite family of small tours. The data were found by Boolean search.
The kernel checks the permitted steps, closure and permutation of all
vertex and compulsory edge tokens in each tour and each strip. The
lemmas cover4 through cover prove the parameter ranges exhaustively.

For t ≤ 3 we give a separate family of arc constructions. Remove
selected rim edges and use the spokes at their endpoints. Typically
the cuts come from rectangles with sides a and b. A segment with
indices (i,j] starts just past the first cut and ends at the second.
Each arc lemma specifies their cyclic order and directions, then
reassembles their vertex multisets in increasing order on every orbit.
For t=1 the chambers are determined by the inverse c of b modulo m.
For t=3 the analogous rank c solves c*b=3*a modulo m. All endpoint
identities and inequalities in these templates are proved symbolically.
-/

namespace Strips
open SimpleGraph Finset
variable {V : Type} {G : SimpleGraph V} {x y z : V}
abbrev W (V : Type) := Multiset V
def one (x : V) : W V := {x}
def Link (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ p : G.Walk x y, (p.support : W V) = one x + w + one y

def Circuit (G : SimpleGraph V) (w : W V) : Prop :=
  ∃ x : V, ∃ p : G.Walk x x, (p.support : W V) = w + one x

variable {a b : W V}

theorem Link.edge (h : G.Adj x y) : Link G x y 0 := by
  refine ⟨.cons h .nil, ?_⟩
  simp [one]; rfl

theorem Link.rev (h : Link G x y a) : Link G y x a := by
  obtain ⟨p,hp⟩ := h
  refine ⟨p.reverse, ?_⟩
  rw [Walk.support_reverse, Multiset.coe_reverse, hp]
  ac_rfl

theorem Link.thenL (h : Link G x y a) (k : Link G y z b) :
    Link G x z (a+one y+b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  have ht : (q.support.tail : W V) = b + one z := by
    apply add_left_cancel (a := one y)
    rw [← add_assoc, ← hq]
    cases q <;> simp [one]
  refine ⟨p.append q, ?_⟩
  rw [Walk.support_append, ← Multiset.coe_add, hp, ht]
  ac_rfl

theorem Link.close (h : Link G x x a) : Circuit G (one x+a) :=
  let ⟨p,hp⟩ := h; ⟨x,p,hp⟩

def total (n : ℕ) (w : ℕ → W V) : W V := ∑ i ∈ range n, w i

theorem total_add (m n : ℕ) (w : ℕ → W V) :
    total (m+n) w = total m w + total n (fun i => w (m+i)) :=
  sum_range_add w m n

theorem total_eq {n : ℕ} {f g : ℕ → W V} (h : ∀ i < n, f i = g i) :
    total n f = total n g := sum_congr rfl fun i hi => h i (mem_range.mp hi)

structure Cell (V : Type) where
  A : V
  B : V
  h : W V := 0
  v : W V := 0

def Cell.mass (c : Cell V) := one c.A + one c.B + c.h + c.v
def mass (t s : ℕ) (c : ℕ → ℕ → Cell V) :=
  total t fun i => total s fun j => (c i j).mass

def Sweep (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ p : G.Walk x y, (p.support : W V) = w + one y

theorem Sweep.nil : Sweep G x x 0 := ⟨.nil, by simp [one]⟩

theorem Sweep.link (h : Link G x y a) : Sweep G x y (one x+a) := h

theorem Sweep.trans (h : Sweep G x y a) (k : Sweep G y z b) :
    Sweep G x z (a+b) := by
  obtain ⟨p,hp⟩ := h
  obtain ⟨q,hq⟩ := k
  refine ⟨p.append q, ?_⟩
  rw [Walk.support_append, ← Multiset.coe_add, hp, add_assoc, add_assoc, ← hq]
  congr 1
  cases q <;> rfl

theorem Sweep.close (h : Sweep G x x a) : Circuit G a := ⟨x,h⟩

theorem Sweep.join (h : Sweep G x y a) (hx : G.Adj z x) {t : V} (hy : G.Adj y t) :
    Link G z t (a + one y) := by
  have h' := (Sweep.link (Link.edge hx)).trans (h.trans (Sweep.link (Link.edge hy)))
  simpa only [Sweep, Link, add_zero] using h'

/-- A finite piece. Marks 0,1,2 stand for absent, ordinary and compulsory edges.
A compulsory edge can pass through extra vertices, whose multiset is stored in the cell. -/
structure Form where
  t : ℕ
  s : ℕ
  r : ℕ
  h : ℕ → ℕ → ℕ
  v : ℕ → ℕ → ℕ

def Form.next (f : Form) (j : ℕ) := if j+1 < f.s then j+1 else 0
def Form.up (f : Form) (i : ℕ) := if i+1 < f.t then i+1 else 0
def shift (s r j : ℕ) := if j+r < s then j+r else j+r-s
def Form.across (f : Form) (i j : ℕ) :=
  if i+1 < f.t then j else shift f.s f.r j

structure Realizes (G : SimpleGraph V) (f : Form) (c : ℕ → ℕ → Cell V) : Prop where
  sp : ∀ i < f.t, ∀ j < f.s, G.Adj (c i j).A (c i j).B
  h : ∀ i < f.t, ∀ j < f.s, f.h i j ≠ 0 → Link G (c i j).A (c i (f.next j)).A (c i j).h
  v : ∀ i < f.t, ∀ j < f.s, f.v i j ≠ 0 →
    Link G (c i j).B (c (f.up i) (f.across i j)).B (c i j).v
  hz : ∀ i < f.t, ∀ j < f.s, f.h i j ≠ 2 → (c i j).h = 0
  vz : ∀ i < f.t, ∀ j < f.s, f.v i j ≠ 2 → (c i j).v = 0

abbrev Token := ℕ × ℕ × ℕ
abbrev Bag := List Token
def value (c : ℕ → ℕ → Cell V) (p : Token) :=
  let a := c p.1 p.2.1
  match p.2.2 with
  | 0 => one a.A
  | 1 => one a.B
  | 2 => a.h
  | _ => a.v

def weigh (c : ℕ → ℕ → Cell V) (L : Bag) := (L.map (value c)).sum
theorem weigh_append {c : ℕ → ℕ → Cell V} (u v : Bag) :
    weigh c (u++v) = weigh c u + weigh c v := by simp [weigh]
theorem weigh_perm {c : ℕ → ℕ → Cell V} {u v : Bag} (h : u.Perm v) :
    weigh c u = weigh c v := (h.map _).sum_eq

def optionToken (b : ℕ) (p : Token) : Bag := if b = 2 then [p] else []
def tokens (f : Form) (i j : ℕ) : Bag :=
  [(i,j,0),(i,j,1)] ++ optionToken (f.h i j) (i,j,2) ++ optionToken (f.v i j) (i,j,3)
def budget (f : Form) : Bag :=
  (List.range f.t).flatMap fun i => (List.range f.s).flatMap (tokens f i)

variable {f : Form} {c : ℕ → ℕ → Cell V}

theorem weigh_range (c : ℕ → ℕ → Cell V) (n : ℕ) (q : ℕ → Bag) :
    weigh c ((List.range n).flatMap q) = total n (fun i => weigh c (q i)) := by
  induction n with
  | zero => simp [weigh,total]
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,weigh_append,ih]
    simp [total,sum_range_succ]

theorem Realizes.budget_eq (h : Realizes G f c) : weigh c (budget f) = mass f.t f.s c := by
  rw [budget,weigh_range]
  apply total_eq
  intro i hi
  rw [weigh_range]
  apply total_eq
  intro j hj
  have u : weigh c (optionToken (f.h i j) (i,j,2)) = (c i j).h := by
    by_cases b : f.h i j = 2
    · simp [optionToken,b,weigh,value]
    · simp [optionToken,b,weigh,h.hz i hi j hj b]
  have v : weigh c (optionToken (f.v i j) (i,j,3)) = (c i j).v := by
    by_cases b : f.v i j = 2
    · simp [optionToken,b,weigh,value]
    · simp [optionToken,b,weigh,h.vz i hi j hj b]
  rw [tokens,weigh_append,weigh_append,u,v]
  simp [weigh,value,Cell.mass]

abbrev Pt := ℕ × ℕ × Bool
def atPt (c : ℕ → ℕ → Cell V) (p : Pt) : V :=
  if p.2.2 then (c p.1 p.2.1).B else (c p.1 p.2.1).A
def token (p : Pt) : Token := (p.1,p.2.1,if p.2.2 then 1 else 0)

theorem weigh_pt (p : Pt) : weigh c [token p] = one (atPt c p) := by
  rcases p with ⟨i,j,b⟩
  cases b <;> simp [weigh,value,token,atPt]

structure Step where
  i : ℕ
  j : ℕ
  k : ℕ
  back : Bool
def Step.left (e : Step) : Pt := (e.i,e.j,e.k == 1)
def Step.right (f : Form) (e : Step) : Pt :=
  match e.k with
  | 0 => (e.i,f.next e.j,false)
  | 1 => (f.up e.i,f.across e.i e.j,true)
  | _ => (e.i,e.j,true)
def Step.mark (f : Form) (e : Step) : ℕ :=
  match e.k with
  | 0 => f.h e.i e.j
  | 1 => f.v e.i e.j
  | _ => 1
def Step.init (f : Form) (e : Step) := if e.back then e.right f else e.left
def Step.dest (f : Form) (e : Step) := if e.back then e.left else e.right f
def Step.load (f : Form) (e : Step) := optionToken (e.mark f) (e.i,e.j,e.k+2)
def Step.ok (f : Form) (e : Step) : Bool := e.i < f.t && e.j < f.s && e.mark f != 0

theorem Realizes.step (h : Realizes G f c) (e : Step) (he : e.ok f) :
    Sweep G (atPt c (e.init f)) (atPt c (e.dest f))
      (weigh c ([token (e.init f)] ++ e.load f)) := by
  rw [weigh_append,weigh_pt]
  apply Sweep.link
  have hx : Link G (atPt c e.left) (atPt c (e.right f)) (weigh c (e.load f)) := by
    rcases e with ⟨i,j,_|_|k,b⟩ <;>
      simp [Step.ok,Step.mark,Step.left,Step.right,atPt,Step.load,optionToken] at he ⊢
    · obtain ⟨⟨hi,hj⟩,hn⟩ := he
      have hh := h.h i hi j hj hn
      split
      · simpa [weigh,value] using hh
      · next hne => simpa [weigh,h.hz i hi j hj hne] using hh
    · obtain ⟨⟨hi,hj⟩,hn⟩ := he
      have hh := h.v i hi j hj hn
      split
      · simpa [weigh,value] using hh
      · next hne => simpa [weigh,h.vz i hi j hj hne] using hh
    · simpa [weigh] using Link.edge (h.sp i he.1 j he.2)
  unfold Step.init Step.dest
  split <;> first | exact hx | exact hx.rev

def check (f : Form) (y : Pt) : Pt → List Step → Bool
  | x, [] => x == y
  | x, e::es => x == e.init f && e.ok f && check f y (e.dest f) es

def loads (f : Form) (es : List Step) :=
  es.flatMap fun e => [token (e.init f)] ++ e.load f

theorem Realizes.follow (h : Realizes G f c) (x y : Pt) (es : List Step)
    (ok : check f y x es) : Sweep G (atPt c x) (atPt c y) (weigh c (loads f es)) := by
  induction es generalizing x with
  | nil =>
    simp [check] at ok
    subst x
    simpa [weigh,loads] using (Sweep.nil (G:=G) (x:=atPt c y))
  | cons e es ih =>
    simp only [check,Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨rfl,he⟩,ht⟩ := ok
    rw [loads,List.flatMap_cons,weigh_append]
    exact (h.step e he).trans (ih _ ht)

def loopOK (f : Form) (es : List Step) : Bool :=
  check f (0,0,false) (0,0,false) es && decide ((loads f es).Perm (budget f))

theorem Realizes.loop (h : Realizes G f c) {es : List Step} (ok : loopOK f es) :
    Circuit G (mass f.t f.s c) := by
  simp only [loopOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [← h.budget_eq,← weigh_perm ok.2]
  exact (h.follow _ _ _ ok.1).close

/-- A nonempty run, now counting both ends, and a family of parallel runs. -/
def Lane (G : SimpleGraph V) (x y : V) (w : W V) : Prop :=
  ∃ a, Sweep G x y a ∧ w = a + one y

theorem Lane.single (G : SimpleGraph V) (x : V) : Lane G x x (one x) :=
  ⟨0,Sweep.nil,(zero_add _).symm⟩

theorem Lane.fuse {u : V} (h : Lane G x y a) (k : Lane G z u b) (e : G.Adj y z) :
    Lane G x u (a+b) := by
  obtain ⟨a,h,rfl⟩ := h
  obtain ⟨b,k,rfl⟩ := k
  exact ⟨_,(h.trans (Sweep.link (Link.edge e))).trans k, by simp [add_assoc]⟩

theorem Lane.link {u : V} (h : Lane G x y a) (e : G.Adj z x) (d : G.Adj y u) :
    Link G z u a := by
  obtain ⟨a,h,rfl⟩ := h
  exact h.join e d

def Pass (G : SimpleGraph V) (n : ℕ) (u : ℕ → Bool) (x y : ℕ → V) (w : W V) : Prop :=
  ∃ a : ℕ → W V, total n a = w ∧
    ∀ i < n, if u i then Lane G (x i) (y i) (a i) else a i = 0

variable {n m : ℕ} {u : ℕ → Bool} {X Y Z T : ℕ → V}

theorem Pass.fuse (h : Pass G n u X Y a) (k : Pass G n u Z T b)
    (e : ∀ i < n, u i → G.Adj (Y i) (Z i)) : Pass G n u X T (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => a i + b i,by simp [total,sum_add_distrib],?_⟩
  intro i hi
  specialize h i hi
  specialize k i hi
  split
  · next he =>
      rw [if_pos he] at h k
      exact h.fuse k (e i hi he)
  · next he =>
      rw [if_neg he] at h k
      simp [h,k]

theorem Pass.congr (h : Pass G n u X Y a) {v : ℕ → Bool} (hu : ∀ i < n, u i = v i)
    (hx : ∀ i < n, X i = Z i) (hy : ∀ i < n, Y i = T i) : Pass G n v Z T a := by
  obtain ⟨a,rfl,h⟩ := h
  exact ⟨a,rfl,fun i hi => by rw [← hx i hi,← hy i hi,← hu i hi]; exact h i hi⟩

theorem Pass.append (h : Pass G n u X Y a)
    (k : Pass G m (fun i => u (n+i)) (fun i => X (n+i)) (fun i => Y (n+i)) b) :
    Pass G (n+m) u X Y (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => if i < n then a i else b (i-n),?_,?_⟩
  · rw [total_add]
    congr 1
    · exact total_eq (fun _ hi => if_pos hi)
    · exact total_eq (fun i _ => by simp)
  · intro i hi
    by_cases z : i < n
    · simpa [z] using h i z
    · simpa [z,Nat.add_sub_of_le (by omega : n ≤ i)] using k (i-n) (by omega)

def Bundle (G : SimpleGraph V) (n : ℕ) (u : ℕ → Bool) (x y : ℕ → V) (w : W V) : Prop :=
  ∃ a : ℕ → W V, total n a = w ∧
    ∀ i < n, if u i then Link G (x i) (y i) (a i) else a i = 0

theorem Pass.bundle (h : Pass G n u X Y a) (l : ∀ i < n, u i → G.Adj (Z i) (X i))
    (r : ∀ i < n, u i → G.Adj (Y i) (T i)) : Bundle G n u Z T a := by
  obtain ⟨a,rfl,h⟩ := h
  refine ⟨a,rfl,?_⟩
  intro i hi
  specialize h i hi
  split
  · next he => rw [if_pos he] at h; exact h.link (l i hi he) (r i hi he)
  · next he => rwa [if_neg he] at h

theorem bundleZero (u : ℕ → Bool) (e : ∀ i < n, u i → G.Adj (X i) (Y i)) :
    Bundle G n u X Y 0 := by
  refine ⟨fun _ => 0,by simp [total],?_⟩
  intro i hi
  split
  · next h => exact Link.edge (e i hi h)
  · rfl

def bandLoad (f : Form) (u : ℕ → Bool) (p : ℕ → List Step) (j : ℕ) : Bag :=
  if u j then loads f (p j) ++ [token (f.t-1,j,true)] else []

def bandOK (f : Form) (u : ℕ → Bool) (p : ℕ → List Step) : Bool :=
  (List.range f.s).all (fun j => !u j || check f (f.t-1,j,true) (0,j,true) (p j)) &&
    decide (((List.range f.s).flatMap (bandLoad f u p)).Perm (budget f))

theorem Realizes.band (h : Realizes G f c) {p : ℕ → List Step} (ok : bandOK f u p) :
    Pass G f.s u (fun j => (c 0 j).B) (fun j => (c (f.t-1) j).B) (mass f.t f.s c) := by
  simp only [bandOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range] at ok
  refine ⟨fun j => weigh c (bandLoad f u p j),?_,?_⟩
  · rw [← weigh_range,weigh_perm ok.2,h.budget_eq]
  · intro j hj
    split
    · next he =>
        have k := ok.1 j hj
        simp only [he,Bool.not_true,Bool.false_or] at k
        refine ⟨_,h.follow _ _ _ k,?_⟩
        simp only [bandLoad, if_pos he,weigh_append,weigh_pt]
        rfl
    · next he => simp [bandLoad,he,weigh]

theorem Link.extend (h : Link G x y a) (k : Lane G y z b) {u : V} (e : G.Adj z u) :
    Link G x u (a+b) := by
  obtain ⟨b,k,rfl⟩ := k
  have hx := (Sweep.link h).trans (k.trans (Sweep.link (Link.edge e)))
  simpa only [Sweep,Link,add_zero,add_assoc] using hx

theorem Bundle.extend (h : Bundle G n u X Y a) (k : Pass G n u Y Z b)
    (e : ∀ i < n, u i → G.Adj (Z i) (T i)) : Bundle G n u X T (a+b) := by
  obtain ⟨a,rfl,h⟩ := h
  obtain ⟨b,rfl,k⟩ := k
  refine ⟨fun i => a i + b i,by simp [total,sum_add_distrib],?_⟩
  intro i hi
  specialize h i hi
  specialize k i hi
  split
  · next he =>
      rw [if_pos he] at h k
      exact h.extend k (e i hi he)
  · next he =>
      rw [if_neg he] at h k
      simp [h,k]

theorem pack (d k : ℕ) (x : ℕ → ℕ → V) (w : ℕ → W V)
    (e : ∀ a ≤ d*k, ∀ i < n, u i → G.Adj (x a i) (x (a+1) i))
    (h : ∀ a, a+d ≤ d*k → Pass G n u (x (a+1)) (x (a+d)) (total d fun i => w (a+i))) :
    Bundle G n u (x 0) (x (d*k+1)) (total (d*k) w) := by
  induction k with
  | zero =>
    simp only [mul_zero,total,range_zero,sum_empty]
    exact bundleZero _ (e 0 (by simp))
  | succ k ih =>
    rw [Nat.mul_succ] at *
    rw [total_add]
    exact (ih (fun a ha => e a (by omega)) (fun a ha => h a (by omega))).extend
      (h (d*k) le_rfl) (e _ le_rfl)

theorem Lane.rev (h : Lane G x y a) : Lane G y x a := by
  obtain ⟨w,⟨p,hp⟩,rfl⟩ := h
  refine ⟨(p.support.tail : W V), ⟨p.reverse,?_⟩,?_⟩
  · rw [Walk.support_reverse, Multiset.coe_reverse, add_comm]
    cases p <;> rfl
  · rw [← hp,add_comm]
    cases p <;> rfl

theorem Lane.row (n : ℕ) (x : ℕ → V) (e : ∀ i < n, G.Adj (x i) (x (i+1))) :
    Lane G (x 0) (x n) (total (n+1) fun i => one (x i)) := by
  induction n with
  | zero => simpa [total] using Lane.single G (x 0)
  | succ n ih =>
    rw [total_add]
    simpa [total] using
      (ih (fun i hi => e i (by omega))).fuse (Lane.single G (x (n+1))) (e n (by omega))

structure Rail (G : SimpleGraph V) (n : ℕ) (X Y Z T : ℕ → V) : Prop where
  xz : ∀ i < n, G.Adj (X i) (Z i)
  yt : ∀ i < n, G.Adj (Y i) (T i)
  xy : ∀ i < n, G.Adj (X i) (Y i)
  zz : ∀ i, i+1 < n → G.Adj (Z i) (Z (i+1))
  tt : ∀ i, i+1 < n → G.Adj (T i) (T (i+1))

def pairMass (X Y Z T : ℕ → V) (i : ℕ) :=
  one (X i)+one (Y i)+one (Z i)+one (T i)

theorem Rail.bridge (h : Rail G (n+1) X Y Z T) {i j : ℕ}
    (hij : (i=0 ∧ j=n) ∨ (i=n ∧ j=0)) :
    Lane G (X i) (Y i)
      (one (X i) + one (Y i) + one (X j) + one (Y j) +
       total (n+1) (fun k => one (Z k)) + total (n+1) (fun k => one (T k))) := by
  have hz := Lane.row n Z (fun k hk => h.zz k (by omega))
  have ht := Lane.row n T (fun k hk => h.tt k (by omega))
  have hz' : Lane G (Z i) (Z j) (total (n+1) fun k => one (Z k)) := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact hz | exact hz.rev
  have ht' : Lane G (T j) (T i) (total (n+1) fun k => one (T k)) := by
    rcases hij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> first | exact ht.rev | exact ht
  have hi : i < n+1 := by omega
  have hj : j < n+1 := by omega
  have b := (Lane.single G (X i)).fuse hz' (h.xz i hi)
  have b' := (b.fuse (Lane.single G (X j)) (h.xz j hj).symm).fuse
    (Lane.single G (Y j)) (h.xy j hj)
  have b'' := (b'.fuse ht' (h.yt j hj)).fuse (Lane.single G (Y i)) (h.yt i hi).symm
  convert b'' using 1
  ac_rfl

theorem Rail.chunk (h : Rail G (n+1) X Y Z T) {i j : ℕ}
    (hij : (i=0 ∧ j=n) ∨ (i=n ∧ j=0)) (hne : i ≠ j)
    (hu : ∀ k < n+1, u k = decide (k ≠ j)) :
    Pass G (n+1) u X Y (total (n+1) (pairMass X Y Z T)) := by
  let lone k := one (X k)+one (Y k)
  let rest := total (n+1) (fun k => one (Z k)) + total (n+1) (fun k => one (T k))
  refine ⟨fun k => (if k = j then 0 else lone k) +
    (if k = i then lone j + rest else 0),?_,?_⟩
  · have hi : i < n+1 := by omega
    have hj : j < n+1 := by omega
    have hs : (∑ k ∈ range (n+1), if k = j then 0 else lone k) + lone j =
        ∑ k ∈ range (n+1), lone k := by
      rw [show lone j = ∑ k ∈ range (n+1), if k=j then lone j else 0 by simp [hj],
        ← sum_add_distrib]
      exact sum_congr rfl fun k _ => by split <;> simp_all only [zero_add,add_zero]
    simp only [total,pairMass,sum_add_distrib]
    rw [sum_ite_eq' _ i,if_pos (mem_range.mpr hi),← add_assoc,hs]
    simp [lone,rest,total,sum_add_distrib,add_assoc]
  · intro k hk
    rw [hu k hk]
    by_cases hj : k=j
    · subst k; simp [Ne.symm hne]
    by_cases hi : k=i
    · subst k
      simp only [decide_eq_true_eq,if_pos hne,if_neg hne,if_true,lone,rest]
      convert h.bridge hij using 1
      ac_rfl
    simpa [hj,hi,lone] using
      (Lane.single G (X k)).fuse (Lane.single G (Y k)) (h.xy k hk)

abbrev Blocks := List (ℕ × Bool)
def size : Blocks → ℕ
  | [] => 0
  | (k,_)::l => k+2+size l

def live : Blocks → ℕ → Bool
  | [], _ => false
  | (k,b)::l, i =>
    if i < k+2 then decide (i ≠ if b then k+1 else 0) else live l (i-(k+2))

def fits : Blocks → ℕ → Bool
  | [], _ => false
  | (k,_)::l, i => i < k+1 || (k+2 ≤ i && fits l (i-(k+2)))

def stretch (d : ℕ) : Blocks → ℕ → Blocks
  | [], _ => []
  | (k,b)::l, i =>
    if i < k+1 then (k+d,b)::l else (k,b)::stretch d l (i-(k+2))

def skip (a d i : ℕ) := if i ≤ a then i else i+d

theorem stretch_spec (d : ℕ) (l : Blocks) (a : ℕ) (h : fits l a) :
    size (stretch d l a) = size l + d ∧
    (∀ i, live (stretch d l a) (skip a d i) = live l i) ∧
    (∀ i, a < i → i ≤ a+d → live (stretch d l a) i = true) := by
  induction l generalizing a with
  | nil => simp [fits] at h
  | cons p l ih =>
    obtain ⟨k,b⟩ := p
    simp only [fits,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with h|⟨h,h'⟩
    · rw [stretch,if_pos h]
      refine ⟨by simp only [size]; omega,?_,?_⟩
      · intro i
        rw [live,live]
        by_cases hi : i < k+2
        · rw [if_pos hi,if_pos (show skip a d i < k+d+2 by unfold skip; split <;> omega)]
          cases b <;> simp [skip] <;> split <;> omega
        · rw [if_neg hi,skip,if_neg (show ¬ i ≤ a by omega),if_neg (by omega)]
          congr 1
          omega
      · intro i hi hi'
        rw [live,if_pos (by omega),decide_eq_true_eq]
        split <;> omega
    · obtain ⟨hi,hu,hv⟩ := ih _ h'
      rw [stretch,if_neg (by omega)]
      refine ⟨by simp only [size]; omega,?_,?_⟩
      · intro i
        rw [live,live]
        by_cases hj : i < k+2
        · rw [skip,if_pos (show i ≤ a by omega),if_pos hj,if_pos hj]
        rw [if_neg hj, if_neg (show ¬ skip a d i < k+2 by unfold skip; split <;> omega)]
        rw [show skip a d i - (k+2) = skip (a-(k+2)) d (i-(k+2)) by
              unfold skip; split_ifs <;> omega,hu]
      · intro i hi hi'
        rw [live,if_neg (by omega)]
        apply hv <;> omega

theorem Rail.partition (l : Blocks) (h : Rail G (size l) X Y Z T) :
    Pass G (size l) (live l) X Y (total (size l) (pairMass X Y Z T)) := by
  induction l generalizing X Y Z T with
  | nil => exact ⟨_,rfl,by simp [size]⟩
  | cons p l ih =>
    obtain ⟨k,b⟩ := p
    rw [size] at *
    have h₀ : Rail G (k+2) X Y Z T :=
      ⟨fun i hi => h.xz i (by omega),fun i hi => h.yt i (by omega),
       fun i hi => h.xy i (by omega),fun i hi => h.zz i (by omega),fun i hi => h.tt i (by omega)⟩
    have h₁ : Rail G (size l) (fun i => X (k+2+i)) (fun i => Y (k+2+i))
        (fun i => Z (k+2+i)) (fun i => T (k+2+i)) :=
      ⟨fun i hi => h.xz _ (by omega),fun i hi => h.yt _ (by omega),
       fun i hi => h.xy _ (by omega),fun i hi => h.zz _ (by omega),fun i hi => h.tt _ (by omega)⟩
    rw [total_add]
    apply Pass.append
    · refine h₀.chunk (i:=if b then 0 else k+1) (j:=if b then k+1 else 0)
        (by cases b <;> simp) (by cases b <;> simp) ?_
      intro i hi
      rw [live, if_pos hi]
    · apply (ih h₁).congr
      · intro i _
        simp [live]
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl

theorem total_skip (n a d : ℕ) (h : a < n) (w : ℕ → W V) :
    total (n+d) w = total n (fun i => w (skip a d i)) +
      total d (fun i => w (a+1+i)) := by
  let k := n - (a+1)
  have hk : n = a+1+k := by unfold k; omega
  conv_lhs => rw [show n+d = a+1+(d+k) by omega, total_add, total_add d k]
  conv_rhs => lhs; rw [hk,total_add]
  have h₁ : total (a+1) (fun i => w (skip a d i)) = total (a+1) w :=
    total_eq fun i hi => by rw [skip,if_pos (by omega)]
  have h₂ : total k (fun i => w (skip a d (a+1+i))) =
      total k (fun i => w (a+1+(d+i))) :=
    total_eq fun i _ => by rw [skip,if_neg (by omega)]; congr 1; omega
  rw [h₁,h₂]
  ac_rfl

theorem total_flip (n m : ℕ) (w : ℕ → ℕ → W V) :
    (total n fun i => total m (w i)) =
    (total m fun j => total n fun i => w i j) := sum_comm

theorem pairPass (l : Blocks) (a b : ℕ → Cell V)
    (ha : ∀ i < size l, G.Adj (a i).A (a i).B)
    (hb : ∀ i < size l, G.Adj (b i).A (b i).B)
    (hh : ∀ i < size l, G.Adj (a i).A (b i).A)
    (va : ∀ i, i+1 < size l → G.Adj (a i).B (a (i+1)).B)
    (vb : ∀ i, i+1 < size l → G.Adj (b i).B (b (i+1)).B) :
    Pass G (size l) (live l) (fun i => (a i).A) (fun i => (b i).A)
      (total (size l) fun i => (one (a i).A+one (a i).B) + (one (b i).A+one (b i).B)) := by
  have h : Rail G (size l) (fun i => (a i).A) (fun i => (b i).A)
      (fun i => (a i).B) (fun i => (b i).B) := ⟨ha,hb,hh,va,vb⟩
  convert h.partition l using 1
  apply total_eq
  intro i _
  unfold pairMass
  ac_rfl

structure Tile where
  t : ℕ
  s : ℕ
  r : ℕ
  I : ℕ
  d : ℕ
  a : ℕ
  D : List ℕ
  L : Blocks
  R : Blocks

namespace Tile
variable {P : Tile}

def useV (P : Tile) (j : ℕ) := !P.D.contains j
def seam (P : Tile) (j : ℕ) : Bool :=
  P.R.isEmpty || (j + P.r < P.s && (P.L.isEmpty || (j ≤ P.a && P.a < j+P.r)))

def mark (l : Blocks) (i : ℕ) := if l.isEmpty then 1 else if live l i then 2 else 0
def hMark (P : Tile) (l b : Blocks) (i j : ℕ) :=
  if j=P.a then mark l i else if j+1=P.s then mark b i else 1

def base (P : Tile) : Form :=
  ⟨P.t,P.s,P.r,P.hMark P.L P.R,
    fun i j => if i+1 < P.t then
      if i=P.I ∧ P.d≠0 then (if P.useV j then 2 else 0) else 1
    else if P.seam j then 1 else 0⟩

def tall (P : Tile) (n : ℕ) (l b : Blocks) : Form :=
  ⟨n,P.s,P.r,P.hMark l b,
    fun i j => if i+1 < n then 1 else if P.seam j then 1 else 0⟩

def band (P : Tile) : Form :=
  ⟨P.d,P.s,0,fun _ j =>
    if j=P.a then (if P.L.isEmpty then 1 else 2)
    else if j+1=P.s then (if P.R.isEmpty then 1 else 2) else 1,
    fun i _ => if i+1 < P.d then 1 else 0⟩

def fitsTile (P : Tile) (l : Blocks) : Bool :=
  l.isEmpty || (size l == P.t && (P.d == 0 || fits l P.I))

structure Sound (P : Tile) : Prop where
  hs : P.a+1 < P.s
  ht : P.I+1 < P.t
  hr : P.r < P.s
  needs : P.R.isEmpty → P.L.isEmpty
  left : P.fitsTile P.L
  right : P.fitsTile P.R
  cycle : ∀ {V : Type} {G : SimpleGraph V} {c}, Realizes G P.base c →
    Circuit G (mass P.t P.s c)
  strips : ∀ {V : Type} {G : SimpleGraph V} {c}, P.d ≠ 0 → Realizes G P.band c →
    Pass G P.s P.useV (fun j => (c 0 j).B) (fun j => (c (P.d-1) j).B) (mass P.d P.s c)

def audit (P : Tile) (es : List Step) (p : ℕ → List Step) : Bool :=
  P.a+1 < P.s && P.I+1 < P.t && P.r < P.s && (!P.R.isEmpty || P.L.isEmpty) &&
    P.fitsTile P.L && P.fitsTile P.R && loopOK P.base es &&
    (P.d == 0 || bandOK P.band P.useV p)

theorem sound_of_audit {es : List Step} {p : ℕ → List Step} (h : audit P es p) :
    Sound P := by
  simp only [audit,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hs,ht⟩,hr⟩,h⟩,hl⟩,hb⟩,he⟩,hp⟩ := h
  refine ⟨hs,ht,hr,fun he => h.resolve_left (by simp [he]),hl,hb,?_,?_⟩
  · intro V G c hc
    exact hc.loop he
  · intro V G c hd hc
    exact hc.band (hp.resolve_left hd)

structure Grows (P : Tile) (l l' : Blocks) (w : ℕ) : Prop where
  empty : l'.isEmpty = l.isEmpty
  dim : l'.isEmpty = false → size l' = P.t+w
  old : ∀ i, live l' (skip P.I w i) = live l i
  mid : ∀ i, P.I < i → i ≤ P.I+w → l'.isEmpty = false → live l' i

theorem grow {l : Blocks} (h : P.fitsTile l) (k : ℕ) :
    ∃ l', Grows P l l' (P.d*k) := by
  simp only [fitsTile,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with h|⟨hs,hd|ha⟩
  · simp only [List.isEmpty_iff] at h
    subst l
    exact ⟨[],rfl,by simp,by simp [live],by simp⟩
  · refine ⟨l,rfl,?_,?_,?_⟩ <;> simp [hs,hd,skip]; omega
  · have he : l.isEmpty = false := by
      cases l <;> simp_all [fits]
    obtain ⟨hs',ho,hm⟩ := stretch_spec (P.d*k) l P.I ha
    refine ⟨stretch (P.d*k) l P.I,?_,by simp [hs',hs],ho,fun i hi hi' _ => hm i hi hi'⟩
    cases l with
    | nil => simp at he
    | cons p l =>
      obtain ⟨k,b⟩ := p
      rw [stretch]
      split <;> rfl

theorem Grows.hOld {l b : Blocks} {w : ℕ} (hl : P.Grows P.L l w)
    (hr : P.Grows P.R b w) (i j : ℕ) :
    P.hMark l b (skip P.I w i) j = P.hMark P.L P.R i j := by
  simp [hMark,mark,hl.empty,hr.empty,hl.old,hr.old]

theorem Grows.hMid {l b : Blocks} {w : ℕ} (hl : P.Grows P.L l w)
    (hr : P.Grows P.R b w) (i j k : ℕ) (hi : P.I < i) (hi' : i ≤ P.I+w) :
    P.hMark l b i j = P.band.h k j := by
  have z (a a' : Blocks) (h : P.Grows a a' w) :
      mark a' i = if a.isEmpty then 1 else 2 := by
    cases he : a'.isEmpty
    · simp [mark,he,← h.empty,h.mid i hi hi' he]
    · simp [mark,he,← h.empty]
  simp [hMark,band,z _ _ hl,z _ _ hr]

variable {l b : Blocks} {w : ℕ}

theorem _root_.Strips.Link.adj (h : Link G x y 0) : G.Adj x y := by
  obtain ⟨p,hp⟩ := h
  apply p.adj_of_length_eq_one
  have := congrArg Multiset.card hp
  simpa [one] using this

theorem vert_zero (h : Realizes G (P.tall w l b) c)
    (i j : ℕ) (hi : i < w) (hj : j < P.s) : (c i j).v = 0 := by
  apply h.vz i hi j hj
  simp only [tall]
  split_ifs <;> decide

theorem vert_adj (h : Realizes G (P.tall w l b) c)
    (i j : ℕ) (hi : i+1 < w) (hj : j < P.s) :
    G.Adj (c i j).B (c (i+1) j).B := by
  have hi' : i < w := by omega
  have a := h.v i hi' j hj (by simp [tall,hi])
  simp only [Form.across,Form.up,tall,hi,if_true,vert_zero h i j hi' hj] at a
  exact a.adj

theorem extract_band (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (a : ℕ) (ha : a+P.d ≤ w) :
    Realizes G P.band (fun i => c (P.I+1+(a+i))) := by
  have ht := S.ht
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    change i < P.d at hi
    exact h.sp _ (show P.I+1+(a+i) < P.t+w by omega) j hj
  · intro i hi j hj hm
    change i < P.d at hi
    apply h.h _ (show P.I+1+(a+i) < P.t+w by omega) j hj
    simp only [tall,hl.hMid hb (P.I+1+(a+i)) j i (by omega) (by omega)]; exact hm
  · intro i hi j hj hm
    simp [band] at hm
    simp only [Form.up,Form.across,band,hm,if_true]
    rw [vert_zero h _ _ (by omega) hj]
    exact Link.edge (vert_adj h (P.I+1+(a+i)) _ (by omega) hj)
  · intro i hi j hj hm
    change i < P.d at hi
    apply h.hz _ (show P.I+1+(a+i) < P.t+w by omega) j hj
    simp only [tall,hl.hMid hb (P.I+1+(a+i)) j i (by omega) (by omega)]; exact hm
  · intro i hi j hj _
    change i < P.d at hi
    exact vert_zero h _ _ (by omega) hj

def useAt (P : Tile) (j : ℕ) := if P.d=0 then true else P.useV j

theorem vertical_bundle (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (k : ℕ) (hw : w = P.d*k) :
    Bundle G P.s P.useAt (fun j => (c P.I j).B) (fun j => (c (P.I+1+w) j).B)
      (mass w P.s (fun i => c (P.I+1+i))) := by
  have ht := S.ht
  by_cases hd : P.d = 0
  · rw [hd,zero_mul] at hw
    subst w
    simp only [mass,total,range_zero,sum_empty,add_zero]
    exact bundleZero _ fun j hj _ => vert_adj h _ _ (by omega) hj
  subst w
  have hu : P.useAt = P.useV := by funext j; simp [useAt,hd]
  rw [hu,show P.I+1+P.d*k = P.I+(P.d*k+1) by omega]
  apply pack P.d k (fun a j => (c (P.I+a) j).B)
    (fun i => total P.s fun j => (c (P.I+1+i) j).mass)
  · exact fun a ha j hj _ => vert_adj h _ _ (by omega) hj
  · intro a ha
    have hp := S.strips hd (extract_band S hl hb h a ha)
    apply hp.congr
    · exact fun _ _ => rfl
    · intro j _
      rw [show P.I+1+(a+0) = P.I+(a+1) by omega]
    · intro j _
      rw [show P.I+1+(a+(P.d-1)) = P.I+(a+P.d) by omega]

def crush (P : Tile) (c : ℕ → ℕ → Cell V) (w : ℕ) (v : ℕ → W V) (i j : ℕ) : Cell V :=
  { c (skip P.I w i) j with v := if i=P.I then v j else 0 }

theorem skip_lt {i : ℕ} (hi : i < P.t) : skip P.I w i < P.t+w := by
  unfold skip; split <;> omega

theorem contractV (S : Sound P) (hl : P.Grows P.L l w) (hb : P.Grows P.R b w)
    (h : Realizes G (P.tall (P.t+w) l b) c) (k : ℕ) (hw : w = P.d*k) :
    Circuit G (mass (P.t+w) P.s c) := by
  have ht := S.ht
  have hI : P.I < P.t := by omega
  obtain ⟨v,hv,hb'⟩ := vertical_bundle S hl hb h k hw
  have v0 (j : ℕ) (hj : j < P.s) (hd : P.d = 0) : v j = 0 := by
    have hw0 : w = 0 := by simp [hw,hd]
    have ht0 : total P.s v = 0 := by rw [hv,hw0]; simp [mass,total]
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Multiset.zero_le _)).mp ht0 j (mem_range.mpr hj)
  have e : mass (P.t+w) P.s c = mass P.t P.s (P.crush c w v) := by
    rw [mass,total_skip _ P.I w hI,show total w (fun i => total P.s fun j =>
      (c (P.I+1+i) j).mass) = total P.s v from hv.symm]
    have hm (i : ℕ) (hi : i < P.t) :
        total P.s (fun j => (P.crush c w v i j).mass) =
        total P.s (fun j => (c (skip P.I w i) j).mass) +
          (if i=P.I then total P.s v else 0) := by
      have hh (j : ℕ) (hj : j < P.s) := vert_zero h _ _ (skip_lt hi) hj
      split
      · next hi' =>
          unfold total
          rw [← sum_add_distrib]
          exact sum_congr rfl fun j hj => by
            simp [Cell.mass,crush,hi',vert_zero h _ _ (skip_lt hI) (mem_range.mp hj)]
      · next hi' =>
          rw [add_zero]
          exact total_eq fun j hj => by simp [Cell.mass,crush,hi',hh j hj]
    rw [mass,total_eq hm]
    simp [total,sum_add_distrib,hI]
  rw [e]
  apply S.cycle
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact h.sp _ (skip_lt (P:=P) hi) j hj
  · intro i hi j hj hm
    apply h.h _ (skip_lt (P:=P) hi) j hj
    simp only [tall,hl.hOld hb]
    exact hm
  · intro i hi j hj hm
    change i < P.t at hi
    change j < P.s at hj
    simp only [base] at hm
    simp only [crush,base,Form.up,Form.across]
    by_cases hu : i+1 < P.t
    · simp only [hu,if_true] at hm ⊢
      by_cases hq : i=P.I
      · subst i
        have hu' : P.useAt j := by
          unfold useAt
          split
          · rfl
          · next hd => simpa [hd] using hm
        specialize hb' j hj
        rw [if_pos hu'] at hb'
        simpa [skip] using hb'
      · rw [if_neg hq]
        have eq : skip P.I w (i+1) = skip P.I w i + 1 := by unfold skip; split_ifs <;> omega
        rw [eq]
        exact Link.edge (vert_adj h _ _ (by unfold skip; split <;> omega) hj)
    · have hh : ¬ skip P.I w i + 1 < P.t+w := by unfold skip; split <;> omega
      have hz := h.v _ (skip_lt hi) _ hj (by simpa [tall,hh,hu] using hm)
      rw [vert_zero h _ _ (skip_lt hi) hj] at hz
      have hi' : i ≠ P.I := by omega
      simpa [Form.up,Form.across,tall,hu,hi',hh,show skip P.I w 0 = 0 by simp [skip]] using hz
  · intro i hi j hj hm
    apply h.hz _ (skip_lt (P:=P) hi) j hj
    simp only [tall,hl.hOld hb]
    exact hm
  · intro i _ j hj hm
    change j < P.s at hj
    simp only [crush]
    split
    · next hi =>
        subst i
        by_cases hd : P.d = 0
        · exact v0 j hj hd
        specialize hb' j hj
        have hu : ¬ P.useV j := by simpa [base,ht,hd] using hm
        simpa [useAt,hd,hu] using hb'
    · rfl

def atom (x : Cell V) := one x.A + one x.B
def basicMass (t s : ℕ) (c : ℕ → ℕ → Cell V) :=
  total t fun i => total s fun j => atom (c i j)

def wrap (s j : ℕ) := if j < s then j else 0

structure Plain (G : SimpleGraph V) (t s r : ℕ) (c : ℕ → ℕ → Cell V) : Prop where
  sp : ∀ i < t, ∀ j < s, G.Adj (c i j).A (c i j).B
  hor : ∀ i < t, ∀ j < s, G.Adj (c i j).A (c i (wrap s (j+1))).A
  ver : ∀ i, i+1 < t → ∀ j < s, G.Adj (c i j).B (c (i+1) j).B
  top : ∀ i, i+1 = t → ∀ j < s, G.Adj (c i j).B (c 0 (shift s r j)).B

def allowed (l : Blocks) (i : ℕ) := l.isEmpty || live l i

variable {s r : ℕ}

theorem across (h : Plain G n s r c) (l : Blocks)
    (a k : ℕ) (ha : a+2*k < s)
    (he : l.isEmpty → k=0) (hs : l.isEmpty = false → size l = n) :
    Bundle G n (allowed l) (fun i => (c i a).A)
      (fun i => (c i (wrap s (a+2*k+1))).A)
      (total (2*k) fun j => total n fun i => atom (c i (a+1+j))) := by
  by_cases h0 : l.isEmpty
  · have hk := he h0
    subst k
    simp only [mul_zero,add_zero,total,range_zero,sum_empty]
    exact bundleZero _ fun i hi _ => h.hor i hi a (by omega)
  have hl : l.isEmpty = false := Bool.eq_false_iff.mpr h0
  have ha' : wrap s a = a := if_pos (by omega)
  rw [show (fun i => (c i a).A) = (fun i => (c i (wrap s a)).A) by simp [ha'],
    show a+2*k+1 = a+(2*k+1) by omega]
  apply pack 2 k (fun j i => (c i (wrap s (a+j))).A)
    (fun j => total n fun i => atom (c i (a+1+j)))
  · intro j hj i hi _
    rw [show wrap s (a+j) = a+j by exact if_pos (by omega)]
    exact h.hor _ hi _ (by omega)
  · intro j hj
    have h1 : a+1+j < s := by omega
    have h2 : a+1+(j+1) < s := by omega
    have hp := pairPass l (fun i => c i (a+1+j)) (fun i => c i (a+1+(j+1)))
      (G:=G) (fun i hi => h.sp i (by rw [← hs hl]; exact hi) _ h1)
      (fun i hi => h.sp i (by rw [← hs hl]; exact hi) _ h2)
      (fun i hi => by
        have hq := h.hor i (by rw [← hs hl]; exact hi) _ h1
        rw [show wrap s (a+1+j+1) = a+1+j+1 from if_pos (by omega)] at hq; exact hq)
      (fun i hi => h.ver i (by rwa [← hs hl]) _ h1)
      (fun i hi => h.ver i (by rwa [← hs hl]) _ h2)
    rw [hs hl] at hp
    have hu : allowed l = live l := by funext i; simp [allowed,hl]
    rw [hu,show wrap s (a+(j+1)) = a+1+j by unfold wrap; split <;> omega,
      show wrap s (a+(j+2)) = a+1+(j+1) by unfold wrap; split <;> omega]
    convert hp using 1
    simp [total,sum_range_succ,atom,sum_add_distrib]; ac_rfl

theorem shifted (S : Sound P) (p q : ℕ) (hl : P.L.isEmpty → p=0)
    (hr : P.R.isEmpty → q=0) (j : ℕ) (_hj : j < P.s) (h : P.seam j) :
    shift (P.s+2*p+2*q) (P.r+2*p) (skip P.a (2*p) j) =
      skip P.a (2*p) (shift P.s P.r j) := by
  by_cases z : P.R.isEmpty
  · simp [hl (S.needs z),hr z,skip]
  simp only [seam,z,Bool.false_or,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with ⟨h,h'|⟨h₁,h₂⟩⟩
  · simp [hl h',shift,skip,h,show j+P.r<P.s+2*q by omega]
  · unfold shift skip
    split_ifs <;> omega

def compress (P : Tile) (c : ℕ → ℕ → Cell V) (p : ℕ) (u v : ℕ → W V)
    (i j : ℕ) : Cell V :=
  { c i (skip P.a (2*p) j) with
    h := (if j=P.a then u i else 0) + (if j+1=P.s then v i else 0)
    v := 0 }

theorem compress_mass (S : Sound P) (p q : ℕ) {u v : ℕ → W V}
    (hu : total n u = total (2*p) fun j => total n fun i => atom (c i (P.a+1+j)))
    (hv : total n v = total (2*q) fun j => total n fun i => atom (c i (P.s-1+2*p+1+j))) :
    basicMass n (P.s+2*p+2*q) c = mass n P.s (P.compress c p u v) := by
  have hs := S.hs
  rw [basicMass,total_flip,mass,total_flip n P.s,total_add,total_skip _ P.a _ (by omega)]
  have hm (j : ℕ) (hj : j < P.s) :
      total n (fun i => (P.compress c p u v i j).mass) =
      total n (fun i => atom (c i (skip P.a (2*p) j))) +
      (if j=P.a then total n u else 0) + (if j=P.s-1 then total n v else 0) := by
    have hq : j+1=P.s ↔ j=P.s-1 := by omega
    simp only [Cell.mass,atom,compress,add_zero,hq]
    split_ifs <;> simp [total,sum_add_distrib,add_assoc]
  rw [total_eq hm]
  have hz : P.s-1+2*p+1 = P.s+2*p := by omega
  have ha : P.a < P.s := by omega
  have hb : P.s-1 < P.s := by omega
  simp only [hz] at hv
  simp only [total,sum_add_distrib,sum_ite_eq',mem_range,if_pos ha,if_pos hb] at hu hv ⊢
  rw [hu,hv]

theorem contractH (S : Sound P) (p q : ℕ)
    (hl : P.L.isEmpty → p=0) (hr : P.R.isEmpty → q=0)
    (h : Plain G n (P.s+2*p+2*q) (P.r+2*p) c)
    (el : l.isEmpty = P.L.isEmpty) (er : b.isEmpty = P.R.isEmpty)
    (dl : l.isEmpty = false → size l = n) (dr : b.isEmpty = false → size b = n) :
    ∃ c', Realizes G (P.tall n l b) c' ∧ mass n P.s c' = basicMass n (P.s+2*p+2*q) c := by
  have hs := S.hs
  obtain ⟨u,hu,hu'⟩ := across h l P.a p (by omega) (by rwa [el]) dl
  obtain ⟨v,hv,hv'⟩ := across h b (P.s-1+2*p) q (by omega) (by rwa [er]) dr
  have hsj (j : ℕ) (hj : j < P.s) : skip P.a (2*p) j < P.s+2*p+2*q := by
    unfold skip; split <;> omega
  have hL (i : ℕ) (_hi : i < n) (hm : mark l i ≠ 0) : allowed l i := by
    simp [allowed,mark] at hm ⊢
    grind
  have hR (i : ℕ) (_hi : i < n) (hm : mark b i ≠ 0) : allowed b i := by
    simp [allowed,mark] at hm ⊢
    grind
  have hz {f : Blocks} {a : W V} {x y : V} {i : ℕ}
      (e : if allowed f i then Link G x y a else a=0)
      (hm : mark f i ≠ 2) (hs : f.isEmpty = false) : a=0 := by
    simp [mark,hs] at hm
    simpa [allowed,hs,hm] using e
  have h0 (u : ℕ → W V) (hu : total n u = 0) (i : ℕ) (hi : i < n) :
      u i = 0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Multiset.zero_le _)).mp hu i (mem_range.mpr hi)
  refine ⟨P.compress c p u v,?_,(compress_mass S p q hu hv).symm⟩
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi j hj
    exact h.sp i hi _ (hsj j hj)
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    simp only [Form.next,tall,compress,hMark] at hm ⊢
    by_cases ha : j=P.a
    · subst j
      have ne : P.a+1 ≠ P.s := by omega
      simp only [if_true,if_neg ne,add_zero,hs] at hm ⊢
      specialize hu' i hi
      rw [if_pos (hL i hi hm)] at hu'
      have e : wrap (P.s+2*p+2*q) (P.a+2*p+1) = P.a+1+2*p := by
        unfold wrap; split <;> omega
      simpa [skip,e] using hu'
    rw [if_neg ha] at hm ⊢
    by_cases hb : j+1=P.s
    ·
      rw [if_pos hb] at hm ⊢
      specialize hv' i hi
      rw [if_pos (hR i hi hm)] at hv'
      have e : wrap (P.s+2*p+2*q) (P.s-1+2*p+2*q+1) = 0 := by
        unfold wrap; split <;> omega
      rw [e] at hv'
      simp only [show ¬ j+1 < P.s by omega,if_false,show skip P.a (2*p) 0 = 0 by simp [skip],
        show skip P.a (2*p) j = P.s-1+2*p by unfold skip; split <;> omega,zero_add]
      exact hv'
    · have e : wrap (P.s+2*p+2*q) (skip P.a (2*p) j+1) = skip P.a (2*p) (j+1) := by
        unfold wrap skip; split_ifs <;> omega
      have hh := h.hor i hi _ (hsj j hj)
      rw [e] at hh
      simp only [hb,if_false,show j+1<P.s by omega,if_true,add_zero]
      exact Link.edge hh
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    by_cases hi' : i+1<n
    · simpa [compress,Form.up,Form.across,tall,hi'] using
        Link.edge (h.ver i hi' _ (hsj j hj))
    · have hz : P.seam j := by simpa [tall,hi'] using hm
      have e := h.top i (by omega) _ (hsj j hj)
      rw [shifted S p q hl hr j hj hz] at e
      simpa [compress,Form.up,Form.across,tall,hi'] using Link.edge e
  · intro i hi j hj hm
    change j < P.s at hj
    change i < n at hi
    simp only [tall,hMark,compress] at hm ⊢
    by_cases ha : j=P.a
    · have ne : j+1≠P.s := by omega
      rw [if_pos ha] at hm ⊢
      rw [if_neg ne, add_zero]
      cases he : l.isEmpty
      · exact hz (hu' i hi) hm he
      · apply h0 u _ i hi
        rw [hu,hl (el ▸ he)]
        simp [total]
    rw [if_neg ha] at hm ⊢
    rw [zero_add]
    split
    · next hq =>
        rw [if_pos hq] at hm
        cases he : b.isEmpty
        · exact hz (hv' i hi) hm he
        · apply h0 v _ i hi
          rw [hv,hr (er ▸ he)]
          simp [total]
    · rfl
  · exact fun _ _ _ _ _ => rfl

theorem solve (S : Sound P) (p q k : ℕ)
    (hl : P.L.isEmpty → p=0) (hr : P.R.isEmpty → q=0)
    (h : Plain G (P.t+P.d*k) (P.s+2*p+2*q) (P.r+2*p) c) :
    Circuit G (basicMass (P.t+P.d*k) (P.s+2*p+2*q) c) := by
  obtain ⟨l,el⟩ := grow S.left k
  obtain ⟨b,eb⟩ := grow S.right k
  obtain ⟨c',hc',he⟩ := contractH S p q hl hr h el.empty eb.empty el.dim eb.dim
  rw [← he]
  exact contractV S el eb hc' k rfl

def Covered (t s r : ℕ) : Prop :=
  ∃ (P : Tile) (p q k : ℕ), Sound P ∧ (P.L.isEmpty → p=0) ∧ (P.R.isEmpty → q=0) ∧
    t=P.t+P.d*k ∧ s=P.s+2*p+2*q ∧ r=P.r+2*p

theorem Covered.realize (h : Covered n s r) (g : Plain G n s r c) :
    Circuit G (basicMass n s c) := by
  obtain ⟨P,p,q,k,h,hl,hb,rfl,rfl,rfl⟩ := h
  exact solve h p q k hl hb g

def c4_3_0 : Tile := ⟨4,3,0,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_3_0_ok : Sound c4_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c4_3_1 : Tile := ⟨4,3,1,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_3_1_ok : Sound c4_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c5_3_0 : Tile := ⟨5,3,0,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_3_0_ok : Sound c5_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,2,0,true⟩,⟨4,1,0,true⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c5_3_1 : Tile := ⟨5,3,1,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_3_1_ok : Sound c5_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c6_3_0 : Tile := ⟨6,3,0,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c6_3_0_ok : Sound c6_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c6_3_1 : Tile := ⟨6,3,1,0,4,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c6_3_1_ok : Sound c6_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩,⟨0,2,0,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c7_3_0 : Tile := ⟨7,3,0,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c7_3_0_ok : Sound c7_3_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,2,0,false⟩,⟨6,0,0,false⟩,⟨6,1,2,false⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c7_3_1 : Tile := ⟨7,3,1,0,4,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c7_3_1_ok : Sound c7_3_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩] else []) (by decide +kernel)

def c4_4_1 : Tile := ⟨4,4,1,0,2,0,[1, 2],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c4_4_1_ok : Sound c4_4_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,2,true⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩] else []) (by decide +kernel)

def c5_4_0 : Tile := ⟨5,4,0,0,2,0,[2, 3],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_0_ok : Sound c5_4_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,0,2,false⟩] else if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else []) (by decide +kernel)

def c5_4_1 : Tile := ⟨5,4,1,0,2,0,[0],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_1_ok : Sound c5_4_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else []) (by decide +kernel)

def c5_4_2 : Tile := ⟨5,4,2,1,2,0,[0, 1],[],[]⟩
set_option maxHeartbeats 2400000 in
theorem c5_4_2_ok : Sound c5_4_2 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩])
    (p := fun j => if j=2 then [⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else []) (by decide +kernel)

def c4_5_0 : Tile := ⟨4,5,0,0,0,0,[],[],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_0_ok : Sound c4_5_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_5_1 : Tile := ⟨4,5,1,0,0,0,[],[],[(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_1_ok : Sound c4_5_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_5_2 : Tile := ⟨4,5,2,0,0,0,[],[],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_5_2_ok : Sound c4_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_6_1 : Tile := ⟨4,6,1,0,0,0,[],[],[(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_6_1_ok : Sound c4_6_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_6_3 : Tile := ⟨4,6,3,0,0,4,[],[(0,true),(0,false)],[(0,false),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_6_3_ok : Sound c4_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_7_3 : Tile := ⟨4,7,3,0,0,5,[],[(0,true),(0,false)],[(2,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_7_3_ok : Sound c4_7_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,6,0,true⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c4_9_4 : Tile := ⟨4,9,4,0,0,4,[],[(0,false),(0,false)],[(0,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c4_9_4_ok : Sound c4_9_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,8,0,true⟩,⟨3,8,2,false⟩,⟨2,8,1,true⟩,⟨2,8,2,true⟩,⟨2,7,0,true⟩,⟨2,6,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨0,8,1,false⟩,⟨1,8,2,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,6,0,false⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨1,7,1,true⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_0 : Tile := ⟨5,5,0,0,0,0,[],[],[(1,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_0_ok : Sound c5_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_1 : Tile := ⟨5,5,1,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_1_ok : Sound c5_5_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_5_2 : Tile := ⟨5,5,2,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_5_2_ok : Sound c5_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_0 : Tile := ⟨5,6,0,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_0_ok : Sound c5_6_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_1 : Tile := ⟨5,6,1,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_1_ok : Sound c5_6_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_2 : Tile := ⟨5,6,2,0,0,0,[],[],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_2_ok : Sound c5_6_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_6_3 : Tile := ⟨5,6,3,0,0,3,[],[(1,true),(0,true)],[(1,true),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_6_3_ok : Sound c5_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨3,5,2,true⟩,⟨3,5,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_7_3 : Tile := ⟨5,7,3,0,0,4,[],[(0,false),(1,true)],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_7_3_ok : Sound c5_7_3 :=
  sound_of_audit (es := [⟨0,6,0,true⟩,⟨0,5,0,true⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨0,6,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,5,0,false⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨2,6,1,true⟩,⟨2,6,2,true⟩,⟨2,6,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_8_4 : Tile := ⟨5,8,4,0,0,2,[],[(3,false)],[(3,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_8_4_ok : Sound c5_8_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨4,1,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,7,0,true⟩,⟨3,7,2,false⟩,⟨3,7,1,false⟩,⟨4,7,2,true⟩,⟨4,6,0,true⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,2,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,7,0,true⟩,⟨2,7,2,false⟩,⟨1,7,1,true⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩])
    (p := fun _ => []) (by decide +kernel)

def c5_9_4 : Tile := ⟨5,9,4,0,0,2,[],[(3,true)],[(0,false),(1,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c5_9_4_ok : Sound c5_9_4 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,2,true⟩,⟨4,5,0,true⟩,⟨4,5,2,false⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,1,0,false⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,6,0,false⟩,⟨3,7,0,false⟩,⟨3,8,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,2,false⟩,⟨0,8,1,false⟩,⟨1,8,1,false⟩,⟨2,8,1,false⟩,⟨3,8,1,false⟩,⟨4,8,2,true⟩,⟨4,7,0,true⟩,⟨4,7,2,false⟩,⟨3,7,1,true⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,7,0,false⟩,⟨2,8,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun _ => []) (by decide +kernel)

def c6_5_0 : Tile := ⟨6,5,0,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_0_ok : Sound c6_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨5,3,1,true⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,2,false⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_5_1 : Tile := ⟨6,5,1,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_1_ok : Sound c6_5_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,0,false⟩,⟨5,3,2,false⟩,⟨5,3,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,2,false⟩,⟨4,4,1,false⟩,⟨5,4,2,true⟩,⟨5,4,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_5_2 : Tile := ⟨6,5,2,0,2,0,[3],[],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_5_2_ok : Sound c6_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨1,3,1,false⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨3,3,1,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c6_6_1 : Tile := ⟨6,6,1,0,2,0,[1, 4],[],[(0,true),(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_6_1_ok : Sound c6_6_1 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,4,2,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,0,2,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,0,0,true⟩,⟨5,5,0,true⟩,⟨5,5,2,false⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c6_6_3 : Tile := ⟨6,6,3,2,2,2,[4, 1],[(2,false),(0,false)],[(0,true),(2,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_6_3_ok : Sound c6_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,2,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c6_7_3 : Tile := ⟨6,7,3,0,2,2,[5],[(2,true),(0,false)],[(0,false),(2,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_7_3_ok : Sound c6_7_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,2,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,1,false⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,0,2,false⟩,⟨5,0,1,false⟩,⟨0,3,1,false⟩,⟨1,3,1,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,0,false⟩,⟨3,6,0,false⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,6,0,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,3,0,true⟩,⟨0,2,0,true⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=6 then [⟨0,6,2,true⟩,⟨0,6,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,2,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩] else []) (by decide +kernel)

def c6_9_4 : Tile := ⟨6,9,4,0,2,4,[6],[(0,false),(2,false)],[(2,true),(0,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c6_9_4_ok : Sound c6_9_4 :=
  sound_of_audit (es := [⟨0,8,0,true⟩,⟨0,7,0,true⟩,⟨0,7,2,false⟩,⟨0,7,1,false⟩,⟨1,7,2,true⟩,⟨1,6,0,true⟩,⟨1,6,2,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,2,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,6,2,false⟩,⟨4,6,1,false⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,7,2,false⟩,⟨4,7,1,true⟩,⟨4,7,2,true⟩,⟨4,7,0,false⟩,⟨4,8,2,false⟩,⟨4,8,1,false⟩,⟨5,8,2,true⟩,⟨5,8,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨0,5,1,true⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨5,2,1,true⟩,⟨4,2,1,true⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨2,0,1,true⟩,⟨2,0,2,true⟩,⟨2,8,0,true⟩,⟨2,8,2,false⟩,⟨2,8,1,false⟩,⟨3,8,2,true⟩,⟨3,7,0,true⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,6,0,true⟩,⟨2,5,0,true⟩,⟨2,5,2,false⟩,⟨2,5,1,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,2,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨5,4,1,false⟩,⟨0,8,1,false⟩,⟨1,8,2,true⟩,⟨1,8,0,false⟩,⟨1,0,2,false⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=7 then [⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩] else if j=8 then [⟨0,8,1,false⟩] else []) (by decide +kernel)

def c7_5_0 : Tile := ⟨7,5,0,0,2,0,[2],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_0_ok : Sound c7_5_0 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,1,false⟩,⟨6,1,2,true⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,2,false⟩,⟨6,3,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨1,2,1,false⟩,⟨2,2,2,true⟩,⟨2,1,0,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,0,false⟩,⟨3,2,2,false⟩,⟨3,2,1,false⟩,⟨4,2,2,true⟩,⟨4,1,0,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨4,3,1,false⟩,⟨5,3,2,true⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,0,0,false⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,4,0,false⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else []) (by decide +kernel)

def c7_5_1 : Tile := ⟨7,5,1,1,2,0,[3],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_1_ok : Sound c7_5_1 :=
  sound_of_audit (es := [⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,3,1,true⟩,⟨6,3,2,true⟩,⟨6,2,0,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,4,0,true⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨6,2,1,true⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨2,0,1,true⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else []) (by decide +kernel)

def c7_5_2 : Tile := ⟨7,5,2,1,2,0,[2],[],[(5,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_5_2_ok : Sound c7_5_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,2,false⟩,⟨6,2,1,false⟩,⟨0,4,1,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,3,0,true⟩,⟨6,3,2,false⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,1,0,true⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,1,false⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨6,1,1,false⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else []) (by decide +kernel)

def c7_6_0 : Tile := ⟨7,6,0,4,2,0,[3, 0],[],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_0_ok : Sound c7_6_0 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨6,0,1,true⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,4,2,false⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨6,3,1,true⟩,⟨5,3,1,true⟩,⟨5,3,2,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨4,1,2,true⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,2,true⟩,⟨6,2,0,false⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨6,4,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,0,false⟩,⟨2,3,0,false⟩,⟨2,4,2,false⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,2,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,5,0,true⟩,⟨4,4,0,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨1,1,1,false⟩,⟨2,1,1,false⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,0,0,false⟩,⟨6,1,2,false⟩,⟨6,1,1,false⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_6_1 : Tile := ⟨7,6,1,0,2,0,[4],[],[(2,true),(1,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_1_ok : Sound c7_6_1 :=
  sound_of_audit (es := [⟨0,5,0,true⟩,⟨0,5,2,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,1,false⟩,⟨3,5,2,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,2,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,1,0,true⟩,⟨5,1,2,false⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨2,2,1,false⟩,⟨3,2,1,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨6,1,1,true⟩,⟨6,1,2,true⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨1,4,1,true⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,3,1,true⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,3,0,false⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=5 then [⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,5,2,false⟩] else []) (by decide +kernel)

def c7_6_2 : Tile := ⟨7,6,2,5,2,0,[0, 3],[],[(1,true),(0,false),(0,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_2_ok : Sound c7_6_2 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,2,true⟩,⟨2,0,0,false⟩,⟨2,1,0,false⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨6,0,1,true⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,0,false⟩,⟨6,3,2,false⟩,⟨6,3,1,false⟩,⟨0,5,1,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,3,2,false⟩,⟨1,3,1,true⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,0,2,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,2,true⟩,⟨5,5,0,true⟩,⟨5,5,2,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,4,0,true⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨3,3,1,true⟩,⟨3,3,2,true⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,5,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,2,false⟩,⟨5,2,1,false⟩,⟨6,2,1,false⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩])
    (p := fun j => if j=1 then [⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩] else if j=2 then [⟨0,2,1,false⟩] else if j=4 then [⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_6_3 : Tile := ⟨7,6,3,2,2,3,[1],[(0,false),(3,false)],[(5,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_6_3_ok : Sound c7_6_3 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,1,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,5,0,true⟩,⟨6,5,2,false⟩,⟨5,5,1,true⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,2,false⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,1,2,false⟩,⟨5,1,1,true⟩,⟨5,1,2,true⟩,⟨5,0,0,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,2,0,true⟩,⟨5,2,2,false⟩,⟨4,2,1,true⟩,⟨4,2,2,true⟩,⟨4,2,0,false⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,0,0,false⟩,⟨4,1,2,false⟩,⟨3,1,1,true⟩,⟨3,1,2,true⟩,⟨3,0,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,2,0,true⟩,⟨3,2,2,false⟩,⟨2,2,1,true⟩,⟨2,2,2,true⟩,⟨2,2,0,false⟩,⟨2,3,2,false⟩,⟨2,3,1,false⟩,⟨3,3,1,false⟩,⟨4,3,1,false⟩,⟨5,3,1,false⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,0,0,false⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else []) (by decide +kernel)

def c7_7_3 : Tile := ⟨7,7,3,5,2,3,[2],[(0,true),(0,false),(1,false)],[(5,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_7_3_ok : Sound c7_7_3 :=
  sound_of_audit (es := [⟨0,6,0,true⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,6,0,false⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,2,false⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,2,false⟩,⟨6,2,1,true⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,0,0,true⟩,⟨6,0,2,false⟩,⟨5,0,1,true⟩,⟨4,0,1,true⟩,⟨3,0,1,true⟩,⟨3,0,2,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,5,2,false⟩,⟨3,5,1,false⟩,⟨4,5,2,true⟩,⟨4,4,0,true⟩,⟨4,4,2,false⟩,⟨4,4,1,false⟩,⟨5,4,1,false⟩,⟨6,4,2,true⟩,⟨6,3,0,true⟩,⟨6,3,2,false⟩,⟨5,3,1,true⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,2,0,true⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,2,true⟩,⟨5,2,0,false⟩,⟨5,3,0,false⟩,⟨5,4,0,false⟩,⟨5,5,2,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,6,2,false⟩,⟨5,6,1,true⟩,⟨5,6,2,true⟩,⟨5,6,0,false⟩,⟨5,0,0,false⟩,⟨5,1,2,false⟩,⟨5,1,1,false⟩,⟨6,1,1,false⟩,⟨0,4,1,false⟩,⟨1,4,2,true⟩,⟨1,4,0,false⟩,⟨1,5,2,false⟩,⟨1,5,1,false⟩,⟨2,5,2,true⟩,⟨2,4,0,true⟩,⟨2,4,2,false⟩,⟨2,4,1,false⟩,⟨3,4,2,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,2,true⟩,⟨4,0,0,true⟩,⟨4,6,0,true⟩,⟨4,6,2,false⟩,⟨3,6,1,true⟩,⟨2,6,1,true⟩,⟨2,6,2,true⟩,⟨2,6,0,false⟩,⟨2,0,2,false⟩,⟨1,0,1,true⟩,⟨0,0,1,true⟩,⟨0,0,2,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=6 then [⟨0,6,1,false⟩] else []) (by decide +kernel)

def c7_8_4 : Tile := ⟨7,8,4,2,2,2,[6, 1],[(0,false),(1,true),(0,true)],[(0,true),(0,true),(1,false)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_8_4_ok : Sound c7_8_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,0,0,false⟩,⟨1,1,0,false⟩,⟨1,2,0,false⟩,⟨1,3,0,false⟩,⟨1,4,2,false⟩,⟨1,4,1,false⟩,⟨2,4,1,false⟩,⟨3,4,1,false⟩,⟨4,4,2,true⟩,⟨4,3,0,true⟩,⟨4,3,2,false⟩,⟨3,3,1,true⟩,⟨2,3,1,true⟩,⟨1,3,1,true⟩,⟨0,3,1,true⟩,⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,2,false⟩,⟨6,0,1,true⟩,⟨6,0,2,true⟩,⟨6,7,0,true⟩,⟨6,7,2,false⟩,⟨5,7,1,true⟩,⟨4,7,1,true⟩,⟨4,7,2,true⟩,⟨4,6,0,true⟩,⟨4,5,0,true⟩,⟨4,5,2,false⟩,⟨4,5,1,false⟩,⟨5,5,1,false⟩,⟨6,5,2,true⟩,⟨6,5,0,false⟩,⟨6,6,2,false⟩,⟨5,6,1,true⟩,⟨4,6,1,true⟩,⟨3,6,1,true⟩,⟨3,6,2,true⟩,⟨3,6,0,false⟩,⟨3,7,2,false⟩,⟨2,7,1,true⟩,⟨2,7,2,true⟩,⟨2,7,0,false⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,2,true⟩,⟨3,0,0,false⟩,⟨3,1,2,false⟩,⟨3,1,1,false⟩,⟨4,1,1,false⟩,⟨5,1,2,true⟩,⟨5,1,0,false⟩,⟨5,2,0,false⟩,⟨5,3,2,false⟩,⟨5,3,1,false⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨5,4,2,true⟩,⟨5,4,0,false⟩,⟨5,5,0,false⟩,⟨5,6,0,false⟩,⟨5,7,0,false⟩,⟨5,0,2,false⟩,⟨4,0,1,true⟩,⟨4,0,2,true⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨4,2,1,false⟩,⟨5,2,1,false⟩,⟨6,2,2,true⟩,⟨6,1,0,true⟩,⟨6,1,2,false⟩,⟨6,1,1,false⟩,⟨0,5,2,true⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,1,false⟩,⟨2,6,2,true⟩,⟨2,5,0,true⟩,⟨2,4,0,true⟩,⟨2,3,0,true⟩,⟨2,2,0,true⟩,⟨2,1,0,true⟩,⟨2,1,2,false⟩,⟨1,1,1,true⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,1,false⟩,⟨2,2,1,false⟩,⟨3,2,2,true⟩,⟨3,2,0,false⟩,⟨3,3,0,false⟩,⟨3,4,0,false⟩,⟨3,5,2,false⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨1,5,2,true⟩,⟨1,5,0,false⟩,⟨1,6,0,false⟩,⟨1,7,2,false⟩,⟨0,7,1,true⟩,⟨0,7,2,true⟩,⟨0,7,0,false⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=2 then [⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,2,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,2,0,true⟩,⟨1,2,2,false⟩] else if j=3 then [⟨0,3,1,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=7 then [⟨0,7,2,true⟩,⟨0,7,0,false⟩,⟨0,0,0,false⟩,⟨0,1,2,false⟩,⟨0,1,1,false⟩,⟨1,1,2,true⟩,⟨1,0,0,true⟩,⟨1,7,0,true⟩,⟨1,7,2,false⟩] else []) (by decide +kernel)

def c7_9_4 : Tile := ⟨7,9,4,2,2,4,[2],[(5,true)],[(0,false),(0,false),(1,true)]⟩
set_option maxHeartbeats 2400000 in
theorem c7_9_4_ok : Sound c7_9_4 :=
  sound_of_audit (es := [⟨0,0,2,false⟩,⟨0,0,1,false⟩,⟨1,0,2,true⟩,⟨1,8,0,true⟩,⟨1,8,2,false⟩,⟨0,8,1,true⟩,⟨0,8,2,true⟩,⟨0,7,0,true⟩,⟨0,7,2,false⟩,⟨6,3,1,true⟩,⟨6,3,2,true⟩,⟨6,3,0,false⟩,⟨6,4,2,false⟩,⟨5,4,1,true⟩,⟨4,4,1,true⟩,⟨3,4,1,true⟩,⟨2,4,1,true⟩,⟨2,4,2,true⟩,⟨2,4,0,false⟩,⟨2,5,0,false⟩,⟨2,6,0,false⟩,⟨2,7,0,false⟩,⟨2,8,2,false⟩,⟨2,8,1,false⟩,⟨3,8,1,false⟩,⟨4,8,1,false⟩,⟨5,8,1,false⟩,⟨6,8,2,true⟩,⟨6,7,0,true⟩,⟨6,7,2,false⟩,⟨5,7,1,true⟩,⟨4,7,1,true⟩,⟨3,7,1,true⟩,⟨2,7,1,true⟩,⟨1,7,1,true⟩,⟨1,7,2,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,4,2,false⟩,⟨0,4,1,true⟩,⟨0,4,2,true⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,2,false⟩,⟨0,6,1,false⟩,⟨1,6,1,false⟩,⟨2,6,1,false⟩,⟨3,6,1,false⟩,⟨4,6,1,false⟩,⟨5,6,1,false⟩,⟨6,6,2,true⟩,⟨6,5,0,true⟩,⟨6,5,2,false⟩,⟨5,5,1,true⟩,⟨4,5,1,true⟩,⟨3,5,1,true⟩,⟨2,5,1,true⟩,⟨1,5,1,true⟩,⟨0,5,1,true⟩,⟨6,1,1,true⟩,⟨5,1,1,true⟩,⟨4,1,1,true⟩,⟨3,1,1,true⟩,⟨2,1,1,true⟩,⟨2,1,2,true⟩,⟨2,0,0,true⟩,⟨2,0,2,false⟩,⟨2,0,1,false⟩,⟨3,0,1,false⟩,⟨4,0,1,false⟩,⟨5,0,1,false⟩,⟨6,0,2,true⟩,⟨6,0,0,false⟩,⟨6,1,0,false⟩,⟨6,2,2,false⟩,⟨5,2,1,true⟩,⟨5,2,2,true⟩,⟨5,1,0,true⟩,⟨5,0,0,true⟩,⟨5,8,0,true⟩,⟨5,7,0,true⟩,⟨5,6,0,true⟩,⟨5,5,0,true⟩,⟨5,4,0,true⟩,⟨5,3,0,true⟩,⟨5,3,2,false⟩,⟨4,3,1,true⟩,⟨4,3,2,true⟩,⟨4,3,0,false⟩,⟨4,4,0,false⟩,⟨4,5,0,false⟩,⟨4,6,0,false⟩,⟨4,7,0,false⟩,⟨4,8,0,false⟩,⟨4,0,0,false⟩,⟨4,1,0,false⟩,⟨4,2,2,false⟩,⟨3,2,1,true⟩,⟨3,2,2,true⟩,⟨3,1,0,true⟩,⟨3,0,0,true⟩,⟨3,8,0,true⟩,⟨3,7,0,true⟩,⟨3,6,0,true⟩,⟨3,5,0,true⟩,⟨3,4,0,true⟩,⟨3,3,0,true⟩,⟨3,3,2,false⟩,⟨2,3,1,true⟩,⟨2,3,2,true⟩,⟨2,2,0,true⟩,⟨2,2,2,false⟩,⟨1,2,1,true⟩,⟨0,2,1,true⟩,⟨0,2,2,true⟩,⟨0,2,0,false⟩,⟨0,3,2,false⟩,⟨0,3,1,false⟩,⟨1,3,2,true⟩,⟨1,2,0,true⟩,⟨1,1,0,true⟩,⟨1,1,2,false⟩,⟨0,1,1,true⟩,⟨0,1,2,true⟩,⟨0,0,0,true⟩])
    (p := fun j => if j=0 then [⟨0,0,1,false⟩] else if j=1 then [⟨0,1,1,false⟩] else if j=3 then [⟨0,3,2,true⟩,⟨0,3,0,false⟩,⟨0,4,0,false⟩,⟨0,5,0,false⟩,⟨0,6,0,false⟩,⟨0,7,0,false⟩,⟨0,8,0,false⟩,⟨0,0,0,false⟩,⟨0,1,0,false⟩,⟨0,2,2,false⟩,⟨0,2,1,false⟩,⟨1,2,2,true⟩,⟨1,1,0,true⟩,⟨1,0,0,true⟩,⟨1,8,0,true⟩,⟨1,7,0,true⟩,⟨1,6,0,true⟩,⟨1,5,0,true⟩,⟨1,4,0,true⟩,⟨1,3,0,true⟩,⟨1,3,2,false⟩] else if j=4 then [⟨0,4,1,false⟩] else if j=5 then [⟨0,5,1,false⟩] else if j=6 then [⟨0,6,1,false⟩] else if j=7 then [⟨0,7,1,false⟩] else if j=8 then [⟨0,8,1,false⟩] else []) (by decide +kernel)

set_option maxHeartbeats 1500000 in
theorem cover4 (n s r : ℕ) (ht : n=4) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c4_5_1,0,(s-r-4)/2,0,c4_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_1] <;> omega
      refine ⟨c4_7_3,(r-3)/2,(s-r-4)/2,0,c4_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c4_5_0,0,(s-r-5)/2,0,c4_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c4_5_2,0,(s-r-3)/2,0,c4_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_5_2] <;> omega
    refine ⟨c4_9_4,(r-4)/2,(s-r-5)/2,0,c4_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_9_4] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c4_6_1,0,(s-r-5)/2,0,c4_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_6_1] <;> omega
  refine ⟨c4_6_3,(r-3)/2,(s-r-3)/2,0,c4_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_6_3] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover5 (n s r : ℕ) (ht : n=5) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (_hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c5_5_1,0,(s-r-4)/2,0,c5_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_1] <;> omega
      refine ⟨c5_7_3,(r-3)/2,(s-r-4)/2,0,c5_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c5_5_0,0,(s-r-5)/2,0,c5_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c5_5_2,0,(s-r-3)/2,0,c5_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_5_2] <;> omega
    refine ⟨c5_9_4,(r-4)/2,(s-r-5)/2,0,c5_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_9_4] <;> omega
  by_cases h3 : r%2=1
  · by_cases h1 : r≤2
    · refine ⟨c5_6_1,0,(s-r-5)/2,0,c5_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_1] <;> omega
    refine ⟨c5_6_3,(r-3)/2,(s-r-3)/2,0,c5_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_3] <;> omega
  by_cases h2 : r=0
  · refine ⟨c5_6_0,0,(s-r-6)/2,0,c5_6_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_0] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c5_6_2,0,(s-r-4)/2,0,c5_6_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_6_2] <;> omega
  refine ⟨c5_8_4,(r-4)/2,(s-r-4)/2,0,c5_8_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_8_4] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover6 (n s r : ℕ) (ht : 6≤n ∧ n%2=0) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c6_5_1,0,(s-r-4)/2,(n-6)/2,c6_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_1] <;> omega
      refine ⟨c6_7_3,(r-3)/2,(s-r-4)/2,(n-6)/2,c6_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c6_5_0,0,(s-r-5)/2,(n-6)/2,c6_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c6_5_2,0,(s-r-3)/2,(n-6)/2,c6_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_5_2] <;> omega
    refine ⟨c6_9_4,(r-4)/2,(s-r-5)/2,(n-6)/2,c6_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_9_4] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c6_6_1,0,(s-r-5)/2,(n-6)/2,c6_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_6_1] <;> omega
  refine ⟨c6_6_3,(r-3)/2,(s-r-3)/2,(n-6)/2,c6_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_6_3] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover7 (n s r : ℕ) (ht : 7≤n ∧ n%2=1) (hs : 5 ≤ s)
    (hr : 2*r ≤ s) (_hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h4 : s%2=1
  · by_cases h3 : r%2=1
    · by_cases h1 : r≤2
      · refine ⟨c7_5_1,0,(s-r-4)/2,(n-7)/2,c7_5_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_1] <;> omega
      refine ⟨c7_7_3,(r-3)/2,(s-r-4)/2,(n-7)/2,c7_7_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_7_3] <;> omega
    by_cases h2 : r=0
    · refine ⟨c7_5_0,0,(s-r-5)/2,(n-7)/2,c7_5_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_0] <;> omega
    by_cases h1 : r≤2
    · refine ⟨c7_5_2,0,(s-r-3)/2,(n-7)/2,c7_5_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_5_2] <;> omega
    refine ⟨c7_9_4,(r-4)/2,(s-r-5)/2,(n-7)/2,c7_9_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_9_4] <;> omega
  by_cases h3 : r%2=1
  · by_cases h1 : r≤2
    · refine ⟨c7_6_1,0,(s-r-5)/2,(n-7)/2,c7_6_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_1] <;> omega
    refine ⟨c7_6_3,(r-3)/2,(s-r-3)/2,(n-7)/2,c7_6_3_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_3] <;> omega
  by_cases h2 : r=0
  · refine ⟨c7_6_0,0,(s-r-6)/2,(n-7)/2,c7_6_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_0] <;> omega
  by_cases h1 : r≤2
  · refine ⟨c7_6_2,0,(s-r-4)/2,(n-7)/2,c7_6_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_6_2] <;> omega
  refine ⟨c7_8_4,(r-4)/2,(s-r-4)/2,(n-7)/2,c7_8_4_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_8_4] <;> omega

set_option maxHeartbeats 1500000 in
theorem cover (n s r : ℕ) (ht : 4 ≤ n) (hs : 3 ≤ s)
    (hr : 2*r ≤ s) (hp : ¬ (n%2=0 ∧ s%2=0 ∧ r%2=0)) : Covered n s r := by
  by_cases h : 5 ≤ s
  · by_cases h4 : n = 4
    · exact cover4 n s r h4 h hr hp
    by_cases h5 : n = 5
    · exact cover5 n s r h5 h hr hp
    by_cases h6 : n%2 = 0
    · exact cover6 n s r (by omega) h hr hp
    exact cover7 n s r (by omega) h hr hp
  by_cases h5 : s=3
  · by_cases h4 : r=0
    · by_cases h2 : n%2=0
      · by_cases h1 : n%4≤1
        · refine ⟨c4_3_0,0,0,(n-4)/4,c4_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_3_0] <;> omega
        refine ⟨c6_3_0,0,0,(n-6)/4,c6_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_3_0] <;> omega
      by_cases h1 : n%4≤1
      · refine ⟨c5_3_0,0,0,(n-5)/4,c5_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_3_0] <;> omega
      refine ⟨c7_3_0,0,0,(n-7)/4,c7_3_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_3_0] <;> omega
    by_cases h2 : n%2=0
    · by_cases h1 : n%4≤1
      · refine ⟨c4_3_1,0,0,(n-4)/4,c4_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_3_1] <;> omega
      refine ⟨c6_3_1,0,0,(n-6)/4,c6_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c6_3_1] <;> omega
    by_cases h1 : n%4≤1
    · refine ⟨c5_3_1,0,0,(n-5)/4,c5_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_3_1] <;> omega
    refine ⟨c7_3_1,0,0,(n-7)/4,c7_3_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c7_3_1] <;> omega
  by_cases h4 : r=0
  · refine ⟨c5_4_0,0,0,(n-5)/2,c5_4_0_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_0] <;> omega
  by_cases h3 : r=1
  · by_cases h2 : n%2=0
    · refine ⟨c4_4_1,0,0,(n-4)/2,c4_4_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c4_4_1] <;> omega
    refine ⟨c5_4_1,0,0,(n-5)/2,c5_4_1_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_1] <;> omega
  refine ⟨c5_4_2,0,0,(n-5)/2,c5_4_2_ok,?_,?_,?_,?_,?_⟩ <;> simp [c5_4_2] <;> omega
end Tile

variable [NeZero m]

def GridCover (t s : ℕ) (a b : ZMod m) :=
  ∀ z : ZMod m, ∃ i < t, ∃ j < s, (i:ZMod m)*a+j*b = z

omit [NeZero m] in
theorem cast_lift {t s : ℕ} (hm : m = t*s) (a b : ℕ) (h : (a:ZMod s) = b) :
    (t:ZMod m)*a = (t:ZMod m)*b := by
  rw [← Nat.cast_mul,← Nat.cast_mul,ZMod.natCast_eq_natCast_iff]
  rw [ZMod.natCast_eq_natCast_iff] at h
  rw [hm]
  exact h.mul_left' t

theorem choose_residue (s a : ℕ) [NeZero s] (h : a.Coprime s) (x : ZMod s) :
    ∃ j < s, (j:ZMod s) * a = x := by
  obtain ⟨u,hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr h
  exact ⟨(x*↑u⁻¹).val,ZMod.val_lt _,by rw [ZMod.natCast_zmod_val,← hu,mul_assoc,Units.inv_mul,mul_one]⟩

theorem grid_cover {t s a b u : ℕ} [NeZero t] [NeZero s]
    (hm : m=t*s) (hb : b=t*u) (hu : u.Coprime s) (ha : a.Coprime t) :
    GridCover t s (a:ZMod m) b := by
  let π := ZMod.castHom (show t ∣ m from ⟨s,hm⟩) (ZMod t)
  intro z
  obtain ⟨i,hi,he⟩ := choose_residue t a ha (π z)
  let y := z - i*(a:ZMod m)
  have ht : t ∣ y.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [← map_natCast π, ZMod.natCast_zmod_val]
    simp [y,he]
  obtain ⟨k,hk⟩ := ht
  obtain ⟨j,hj,hj'⟩ := choose_residue s u hu k
  have e := cast_lift hm (j*u) k (by simpa using hj')
  have hh : (j:ZMod m)*b = y := by
    rw [← ZMod.natCast_zmod_val y,hk,Nat.cast_mul,← e,hb]
    push_cast
    ring
  exact ⟨i,hi,j,hj,by rw [hh]; unfold y; abel⟩

omit [NeZero m] in
theorem GridCover.negB {t s : ℕ} {a b : ZMod m} (h : GridCover t s a b)
    (e : (s:ZMod m)*b=0) : GridCover t s a (-b) := by
  intro z
  obtain ⟨i,hi,j,hj,rfl⟩ := h z
  by_cases hj' : j=0
  · exact ⟨i,hi,j,hj,by simp [hj']⟩
  refine ⟨i,hi,s-j,by omega,?_⟩
  rw [Nat.cast_sub hj.le, mul_neg,sub_mul,e]
  simp

structure Frame (t s r : ℕ) (a b : ZMod m) : Prop where
  dim : m=t*s
  side : 3 ≤ s
  twist : 2*r ≤ s
  parity : ¬ (t%2=0 ∧ s%2=0 ∧ r%2=0)
  lap : (s:ZMod m)*b=0
  seam : (t:ZMod m)*a=(r:ZMod m)*b
  cover : GridCover t s a b

theorem frame {a b t : ℕ} (ha : a.Coprime b) (hp : 0 < b) (hl : 2*b < m)
    (ht : t=b.gcd m) :
    ∃ s r, Frame t s r (a:ZMod m) b ∨ Frame t s r (a:ZMod m) (-(b:ZMod m)) := by
  subst t
  let t := b.gcd m
  let s := m/t
  let u := b/t
  have tp : 0<t := Nat.gcd_pos_of_pos_left _ hp
  have hm : m=t*s := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  have hb : b=t*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hu : u.Coprime s := Nat.coprime_div_gcd_div_gcd tp
  have hat : a.Coprime t := ha.of_dvd_right (Nat.gcd_dvd_left _ _)
  have hs : 3 ≤ s := by
    have ht : t ≤ b := Nat.le_of_dvd hp (Nat.gcd_dvd_left ..)
    by_contra! he
    nlinarith
  let : NeZero t := ⟨tp.ne'⟩
  let : NeZero s := ⟨by omega⟩
  have cv := grid_cover hm hb hu hat
  have lap : (s:ZMod m)*b=0 := by
    rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
    exact ⟨u,by rw [hm,hb]; ring⟩
  obtain ⟨r,hr,he⟩ := choose_residue s u hu a
  have se : (t:ZMod m)*a=(r:ZMod m)*b := by
    rw [← cast_lift hm (r*u) a (by simpa using he),hb]
    push_cast
    ring
  have par : ¬ (t%2=0 ∧ s%2=0 ∧ r%2=0) := by
    rintro ⟨et,es,er⟩
    let π := ZMod.castHom (show 2 ∣ s by omega) (ZMod 2)
    have hr' : (r:ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr (by omega)
    have ha' : 2 ∣ a := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      rw [← map_natCast π, ← he,map_mul,map_natCast,hr',zero_mul]
    have he' := Nat.dvd_gcd ha' (show 2 ∣ t by omega)
    rw [hat.gcd_eq_one] at he'
    omega
  by_cases z : 2*r ≤ s
  · exact ⟨s,r,.inl ⟨hm,hs,z,par,lap,se,cv⟩⟩
  refine ⟨s,s-r,.inr ⟨hm,hs,by omega,by change ¬ (t%2=0 ∧ _); omega,?_,?_,cv.negB lap⟩⟩
  · rwa [mul_neg,neg_eq_zero]
  · change (t:ZMod m)*a = _
    rw [se,Nat.cast_sub hr.le, mul_neg,sub_mul,lap]
    simp

theorem mem_total {v : V} {w : ℕ → W V} {i : ℕ} (hi : i < n) (hv : v ∈ w i) :
    v ∈ total n w := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total, sum_range_succ,Multiset.mem_add]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact .inr hv
    · exact .inl (ih h)

theorem card_total (n : ℕ) (w : ℕ → W V) (k : ℕ) (h : ∀ i < n, (w i).card = k) :
    (total n w).card = n*k := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total,sum_range_succ,Multiset.card_add,h _ (by omega),Nat.succ_mul]
    exact congrArg (·+k) (ih fun i hi => h i (by omega))

variable [DecidableEq V]

def Goal (G : SimpleGraph V) := ∃ v : V, ∃ p : G.Walk v v, p.IsHamiltonianCycle

theorem byCoverage [Fintype V] {v : V} (p : G.Walk v v) (hp : p.length = Fintype.card V)
    (hl : 3 ≤ p.length) (h : ∀ w, w ∈ p.support) : Goal G := by
  classical
  have hn : ¬ p.Nil := fun hnil => by have := Walk.length_eq_zero_iff.mpr hnil; omega
  have he : p.support.tail.toFinset = univ := by
    apply eq_univ_of_forall
    intro w
    apply List.mem_toFinset.mpr
    rcases p.mem_support_iff.mp (h w) with rfl|hw
    · exact Walk.end_mem_tail_support hn
    · exact hw
  have hd : p.support.tail.Nodup := by
    apply List.dedup_eq_self.mp
    apply (List.dedup_sublist _).eq_of_length
    rw [← List.card_toFinset, he, card_univ, List.length_tail, Walk.length_support, hp]
    omega
  refine ⟨v, p, Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
    ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨Walk.IsPath.mk' ?_,hl⟩, hp⟩⟩
  rwa [p.support_tail_of_not_nil hn]

def Together (i j : ZMod m → V) : Prop :=
  ∀ v : V, (∃ z, i z = v) ∨ (∃ z, j z = v)

structure Rims (G : SimpleGraph V) (I J : ZMod m → V) (a b : ZMod m) : Prop where
  left : ∀ z, G.Adj (I z) (I (z+a))
  right : ∀ z, G.Adj (J z) (J (z+b))
  spoke : ∀ z, G.Adj (I z) (J z)
  cover : Together I J

variable {I J : ZMod m → V} {α β : ZMod m}

omit [NeZero m] [DecidableEq V] in
theorem Rims.negB (H : Rims G I J α β) : Rims G I J α (-β) :=
  ⟨H.left,fun z => by simpa using (H.right (z + -β)).symm,H.spoke,H.cover⟩

theorem Circuit.goal [Fintype V] {w : W V} (h : Circuit G w)
    (hcard : w.card = Fintype.card V) (hn : 3 ≤ w.card) (hc : ∀ v : V, v ∈ w) : Goal G := by
  obtain ⟨x,p,hp⟩ := h
  have hl := congrArg Multiset.card hp
  simp only [Multiset.coe_card,Walk.length_support,Multiset.card_add,one,Multiset.card_singleton] at hl
  apply byCoverage p (by omega) (by omega)
  intro v
  change v ∈ (p.support : W V)
  rw [hp]
  exact Multiset.mem_add.mpr (.inl (hc v))

omit [NeZero m] in
theorem Frame.solve [Fintype V] {t s r : ℕ} (f : Frame t s r α β)
    (H : Rims G I J α β) (ht : 4 ≤ t) (hv : Fintype.card V = 2*m) : Goal G := by
  let u (i j : ℕ) := (i:ZMod m)*α+j*β
  let g (i j : ℕ) : Cell V := {A := J (u i j), B := I (u i j)}
  have hh : Tile.Plain G t s r g := by
    refine ⟨fun i _ j _ => (H.spoke (u i j)).symm,?_,?_,?_⟩
    · intro i _ j hj
      have e : u i (Tile.wrap s (j+1)) = u i j + β := by
        unfold Tile.wrap u
        split
        · push_cast; ring
        · have he : j+1=s := by omega
          have hz := f.lap
          rw [← he,Nat.cast_succ] at hz
          push_cast
          linear_combination -hz
      change G.Adj (J _) (J _)
      rw [e]
      exact H.right _
    · intro i _ j _
      have e : u (i+1) j = u i j + α := by unfold u; push_cast; ring
      change G.Adj (I _) (I _)
      rw [e]
      exact H.left _
    · intro i hi j hj
      have e : u 0 (shift s r j) = u i j + α := by
        have he := f.seam
        rw [← hi,Nat.cast_succ] at he
        unfold u shift
        split
        · push_cast
          linear_combination -he
        · rw [Nat.cast_sub (by omega)]
          push_cast
          linear_combination -he - f.lap
      change G.Adj (I _) (I _)
      rw [e]
      exact H.left _
  have h := (Tile.cover t s r ht f.side f.twist f.parity).realize hh
  have hc : (Tile.basicMass t s g).card = t*(s*2) :=
    card_total t _ _ fun i _ => card_total s _ _ fun j _ => by simp [Tile.atom,one]
  have hs := f.side
  apply h.goal
  · rw [hc,hv,f.dim]; ring
  · rw [hc]; nlinarith
  · intro v
    rcases H.cover v with ⟨z,rfl⟩|⟨z,rfl⟩ <;>
      obtain ⟨i,hi,j,hj,he⟩ := f.cover z <;>
      apply mem_total hi <;> apply mem_total hj <;>
      simp [Tile.atom,one,g,u,he]

section Arcs
omit [NeZero m] [DecidableEq V]

theorem Lane.close (h : Lane G x y a) (e : G.Adj y x) : Circuit G a := by
  obtain ⟨b,h,rfl⟩ := h
  simpa using (h.trans (Sweep.link (Link.edge e))).close

/-- Enumerate an orbit beginning just beyond the first deleted edge. -/
def pos (z u : ZMod m) (i : ℕ) := z+(i:ZMod m)*u
def spanW (I : ZMod m → V) (z u : ZMod m) (i j : ℕ) :=
  total (j-i) (fun k => one (I (pos z u (i+k+1))))

theorem combine (I : ZMod m → V) (z u : ZMod m) {i j k : ℕ} (hi : i ≤ j) (hj : j ≤ k) :
    spanW I z u i j + spanW I z u j k = spanW I z u i k := by
  unfold spanW
  rw [show k-i = (j-i)+(k-j) by omega,total_add]
  congr 1
  exact total_eq fun a _ => by rw [show i+(j-i+a)=j+a by omega]

theorem segment (I : ZMod m → V) (z u : ZMod m) (i j : ℕ) {x y : ZMod m}
    (h : ∀ p, G.Adj (I p) (I (p+u))) (hi : i < j)
    (hx : pos z u i + u = x) (hy : pos z u j = y) :
    Lane G (I x) (I y) (spanW I z u i j) := by
  have hl (k : ℕ) : pos z u (k+1) = pos z u k + u := by
    simp [pos,add_mul,add_assoc]
  have e : ∀ k < j-i-1, G.Adj (I (pos z u (i+k+1))) (I (pos z u (i+(k+1)+1))) := by
    intro k _
    rw [show i+(k+1)+1=i+k+1+1 by omega,hl (i+k+1)]
    exact h _
  have hs := Lane.row (j-i-1) (fun k => I (pos z u (i+k+1))) e
  simp only [Nat.add_zero,show i+(j-i-1)+1=j by omega,show j-i-1+1=j-i by omega,
    hl i,hx,hy] at hs
  exact hs

def belt (I : ZMod m → V) (g d : ℕ) (u v : ZMod m) :=
  total g (fun k => spanW I (k*v) u 0 d)

theorem belt_card (I : ZMod m → V) (g d : ℕ) (u v : ZMod m) :
    (belt I g d u v).card = g*d := by
  apply card_total
  intro i _
  unfold spanW
  rw [Nat.sub_zero,card_total _ _ 1 (fun k _ => by simp [one]),mul_one]

theorem belt_mem (I : ZMod m → V) {g d : ℕ} {u v : ZMod m} (h : GridCover g d v u) (z : ZMod m) :
    I z ∈ belt I g d u v := by
  obtain ⟨k,hk,j,hj,e⟩ := h (z-u)
  apply mem_total hk
  unfold spanW
  rw [Nat.sub_zero]
  apply mem_total hj
  have he : pos ((k:ZMod m)*v) u (j+1) = z := by
    unfold pos
    push_cast
    linear_combination e
  simp [one,he]

structure Orbits (m g d t s : ℕ) (u v : ZMod m) : Prop where
  dimL : m=g*d
  dimR : m=t*s
  coverL : GridCover g d v u
  coverR : GridCover t s u v
  lapL : (d:ZMod m)*u = 0
  lapR : (s:ZMod m)*v = 0

def traceMass (I J : ZMod m → V) (g d t s : ℕ) (u v : ZMod m) :=
  belt I g d u v + belt J t s v u

variable {g d t s : ℕ}

end Arcs

omit [NeZero m] in
theorem Orbits.solve [Fintype V] (h : Orbits m g d t s α β)
    (H : Rims G I J α β) (hv : Fintype.card V = 2*m) (hm : 300 < m)
    (p : Circuit G (traceMass I J g d t s α β)) : Goal G := by
  have hw : (traceMass I J g d t s α β).card = 2*m := by
    rw [traceMass,Multiset.card_add,belt_card,belt_card,← h.dimL,← h.dimR,two_mul]
  apply p.goal (hw.trans hv.symm) (by omega)
  intro v
  rw [traceMass,Multiset.mem_add]
  rcases H.cover v with ⟨z,rfl⟩|⟨z,rfl⟩
  · exact .inl (belt_mem I h.coverL _)
  · exact .inr (belt_mem J h.coverR _)

section Cases
omit [NeZero m] [DecidableEq V]
theorem belt_one (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 1 d u v = spanW I 0 u 0 d := by simp [belt,total]
theorem belt_two (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 2 d u v = spanW I 0 u 0 d + spanW I v u 0 d := by
  simp [belt,total,sum_range_succ]
theorem belt_three (I : ZMod m → V) (d : ℕ) (u v : ZMod m) :
    belt I 3 d u v = spanW I 0 u 0 d + spanW I v u 0 d + spanW I (2*v) u 0 d := by
  simp [belt,total,sum_range_succ]

set_option maxHeartbeats 1800000 in
theorem arc0 {b c : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hc : (c:ZMod m)*b = 1)
    (h : m < 2*c ∧ 4 < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  subst b
  push_cast at hc
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 0) (spanW I 0 1 4 m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 2) (spanW J 0 (3:ZMod m) 0 (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a11 : Lane G (J 5) (J 1) (spanW J 0 (3:ZMod m) (2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J 4) (J 0) (spanW J 0 (3:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a02.rev.fuse a11 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a01 (H.spoke _).symm
  have b5 := b4.fuse a12 (H.spoke _)
  have p := b5.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=2*c-(m)) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc1 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*b < 2+m ∧ 2+2*m < 3*c ∧ 4+2*m < 3*c ∧ 4*c < 4+3*m ∧ 0 < b ∧ 2 < b ∧ 2+c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2 ≤ 4*b by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 2*c ≤ 4+2*m by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show c ≤ 4+m by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 2 ≤ 5*b by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I (4*b-(2))) (spanW I 0 1 (3*b) (4*b-(2))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w2]; push_cast; ring
  have a06 : Lane G (I (4*b-(1))) (I (5*b-(2))) (spanW I 0 1 (4*b-(2)) (5*b-(2))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w2]; push_cast; ring
    · simp only [pos,w5]; push_cast; ring
  have a07 : Lane G (I (5*b-(1))) (I 0) (spanW I 0 1 (5*b-(2)) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w5]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J (4*b-(1))) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (4+m-(c))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination -1*hc
  have a13 : Lane G (J (5*b-(1))) (J 2) (spanW J 0 (b:ZMod m) (4+m-(c)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination -1*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J (4*b-(2))) (spanW J 0 (b:ZMod m) (2*c-(m)) (4+2*m-(2*c))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination -2*hc
  have a15 : Lane G (J (5*b-(2))) (J 1) (spanW J 0 (b:ZMod m) (4+2*m-(2*c)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination -2*hc
    · simp only [pos]; linear_combination 1*hc
  have a16 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a17 : Lane G (J (1+3*b)) (J 0) (spanW J 0 (b:ZMod m) (2+c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a15.rev (H.spoke _)
  have b4 := b3.fuse a06.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a16.rev (H.spoke _)
  have b12 := b11.fuse a02 (H.spoke _).symm
  have b13 := b12.fuse a14 (H.spoke _)
  have b14 := b13.fuse a05.rev (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5*b-(2)) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4*b-(2)) (k:=5*b-(2)) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=4*b-(2)) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=4+2*m-(2*c)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=4+2*m-(2*c)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=4+m-(c)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=4+m-(c)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=3*c-(2*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc2 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 4*m < 1+5*c ∧ 2 < b ∧ 1+c < m ∧ 2+3*b < m ∧ 2+c < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 1+4*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 1+5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2+2*c by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 2+3*c by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (4+b)) (spanW I 0 1 (2+b) (4+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (5+b)) (I (2+2*b)) (spanW I 0 1 (4+b) (2+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (3+2*b)) (I (4+2*b)) (spanW I 0 1 (2+2*b) (4+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a06 : Lane G (I (5+2*b)) (I (2+3*b)) (spanW I 0 1 (4+2*b) (2+3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a07 : Lane G (I (3+3*b)) (I 0) (spanW I 0 1 (2+3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (5+b)) (spanW J 0 (b:ZMod m) 0 (1+5*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+2*b)) (J (4+b)) (spanW J 0 (b:ZMod m) (1+5*c-(4*m)) (1+4*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 4*hc
  have a12 : Lane G (J (4+2*b)) (J 3) (spanW J 0 (b:ZMod m) (1+4*c-(3*m)) (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 4*hc
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a13 : Lane G (J (3+b)) (J (3+2*b)) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (2+3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a14 : Lane G (J (3+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+3*c-(2*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J (2+2*b)) (spanW J 0 (b:ZMod m) (2*c-(m)) (2+2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a16 : Lane G (J (2+3*b)) (J 1) (spanW J 0 (b:ZMod m) (2+2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a17 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a16.rev (H.spoke _)
  have b4 := b3.fuse a06.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a03.rev (H.spoke _).symm
  have b7 := b6.fuse a13 (H.spoke _)
  have b8 := b7.fuse a05 (H.spoke _).symm
  have b9 := b8.fuse a12 (H.spoke _)
  have b10 := b9.fuse a01 (H.spoke _).symm
  have b11 := b10.fuse a10 (H.spoke _)
  have b12 := b11.fuse a04 (H.spoke _).symm
  have b13 := b12.fuse a15.rev (H.spoke _)
  have b14 := b13.fuse a02.rev (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=2+3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4+2*b) (k:=2+3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+2*b) (k:=4+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4+b) (k:=2+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=4+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+2*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=2+2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+3*c-(2*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=2+3*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=1+4*c-(3*m)) (k:=3*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=1+5*c-(4*m)) (k:=1+4*c-(3*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc3 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2+m < 3*c ∧ 0 < b ∧ 2 < b ∧ 2 < c ∧ 2*c < m ∧ 3*b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J 1) (spanW J 0 (b:ZMod m) (3*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a14 : Lane G (J (1+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+c) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J 0) (spanW J 0 (b:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a12.rev (H.spoke _)
  have b4 := b3.fuse a03 (H.spoke _).symm
  have b5 := b4.fuse a10.rev (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a11.rev (H.spoke _)
  have b8 := b7.fuse a04.rev (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a02 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=3*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc4 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 0 < b ∧ 2 < b ∧ 0 < c ∧ 2 < c ∧ 3*b < m ∧ 3*c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 1) (spanW J 0 (b:ZMod m) 2 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a13 : Lane G (J (1+3*b)) (J 2) (spanW J 0 (b:ZMod m) (2+c) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J 3) (spanW J 0 (b:ZMod m) (2*c) (3*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; push_cast; linear_combination 3*hc
  have a15 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) (3*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 3*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a14 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a10 (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=3*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc5 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2*m < 3*c ∧ 4*c < 3*m ∧ 5 < b ∧ 5+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 6) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (6*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 2) (spanW J 0 (b:ZMod m) (6*c-(4*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a13 : Lane G (J (2+b)) (J 5) (spanW J 0 (b:ZMod m) (2*c-(m)) (5*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a14 : Lane G (J (5+b)) (J 1) (spanW J 0 (b:ZMod m) (5*c-(3*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a14.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(3*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=5*c-(3*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(4*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=6*c-(4*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc6 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 3*c < 2*m ∧ 3*m < 5*c ∧ 5 < b ∧ 5+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 5) (spanW J 0 (b:ZMod m) 0 (5*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+b)) (J 2) (spanW J 0 (b:ZMod m) (5*c-(3*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a12 : Lane G (J (2+b)) (J 1) (spanW J 0 (b:ZMod m) (2*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 6) (spanW J 0 (b:ZMod m) c (6*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 3) (spanW J 0 (b:ZMod m) (6*c-(3*m)) (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a15 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) (3*c-(m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a01 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a13.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a12 (H.spoke _)
  have b8 := b7.fuse a00 (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(3*m)) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=6*c-(3*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(3*m)) (k:=2*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc8 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 2*m < 3*c ∧ 3*m < 4*c ∧ 5*c < 4*m ∧ 6 < b ∧ 6+b < m ∧ c < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 4*m ≤ 6*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 5*m ≤ 7*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 6) (spanW I 0 1 2 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 7) (I b) (spanW I 0 1 6 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (6+b)) (spanW I 0 1 (2+b) (6+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (7+b)) (I 0) (spanW I 0 1 (6+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 7) (spanW J 0 (b:ZMod m) (3*c-(2*m)) (7*c-(5*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
  have a12 : Lane G (J (7+b)) (J 2) (spanW J 0 (b:ZMod m) (7*c-(5*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a13 : Lane G (J (2+b)) (J 6) (spanW J 0 (b:ZMod m) (2*c-(m)) (6*c-(4*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(4*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 0) (spanW J 0 (b:ZMod m) c m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a14.rev (H.spoke _)
  have b4 := b3.fuse a04.rev (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=6+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=6+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=6) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(4*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=6*c-(4*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=7*c-(5*m)) (k:=2*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(2*m)) (k:=7*c-(5*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc9 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : m < 2*c ∧ 5*c < 3*m ∧ 2*m < 4*c ∧ 5 < b ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 5*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show 3*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 2) (spanW J 0 (b:ZMod m) 0 (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a11 : Lane G (J (2+b)) (J 6) (spanW J 0 (b:ZMod m) (2*c-(m)) (6*c-(3*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(3*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 3) (spanW J 0 (b:ZMod m) c (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a14 : Lane G (J (3+b)) (J 5) (spanW J 0 (b:ZMod m) (3*c-(m)) (5*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a15 : Lane G (J (5+b)) (J 0) (spanW J 0 (b:ZMod m) (5*c-(2*m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a11.rev (H.spoke _)
  have b6 := b5.fuse a03.rev (H.spoke _).symm
  have b7 := b6.fuse a13 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a14.rev (H.spoke _)
  have b10 := b9.fuse a04 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(2*m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=5*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(3*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=6*c-(3*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc10 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 4*c < 2*m ∧ 2*m < 5*c ∧ 5 < b ∧ 2*c < m ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 5) (spanW J 0 (b:ZMod m) 0 (5*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a11 : Lane G (J (5+b)) (J 3) (spanW J 0 (b:ZMod m) (5*c-(2*m)) (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a12 : Lane G (J (3+b)) (J 1) (spanW J 0 (b:ZMod m) (3*c-(m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 6) (spanW J 0 (b:ZMod m) c (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a14 : Lane G (J (6+b)) (J 2) (spanW J 0 (b:ZMod m) (6*c-(2*m)) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a15 : Lane G (J (2+b)) (J 0) (spanW J 0 (b:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a12.rev (H.spoke _)
  have b4 := b3.fuse a04 (H.spoke _).symm
  have b5 := b4.fuse a11 (H.spoke _)
  have b6 := b5.fuse a01 (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a13.rev (H.spoke _)
  have b10 := b9.fuse a03 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=6*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(2*m)) (k:=3*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc12 {b c : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*c < 2*m ∧ 2*m < 6*c ∧ 0 < b ∧ 2*c < m ∧ 6+3 < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  subst b
  push_cast at hc
  have w0 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 7*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 6) (spanW I 0 1 4 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I 7) (I 9) (spanW I 0 1 6 (6+3)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I 10) (I 0) (spanW I 0 1 (6+3) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 6) (spanW J 0 (3:ZMod m) 0 (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a11 : Lane G (J 9) (J 1) (spanW J 0 (3:ZMod m) (6*c-(2*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J 4) (J 7) (spanW J 0 (3:ZMod m) c (7*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
  have a13 : Lane G (J 10) (J 2) (spanW J 0 (3:ZMod m) (7*c-(2*m)) (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 7*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J 5) (J 0) (spanW J 0 (3:ZMod m) (2*c) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a04.rev.fuse a13 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a12.rev (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a14 (H.spoke _)
  have p := b9.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=6+3) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=6+3) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=6) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=2*c) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=7*c-(2*m)) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=c) (k:=7*c-(2*m)) (by omega) (by omega)]
  rw [← combine J 0 (3:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=c) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc13 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 5*c < 2*m ∧ m < 3*c ∧ 5 < b ∧ 0 < c ∧ 5+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show m ≤ 5*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 2*m ≤ 6*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 5) (spanW I 0 1 2 5) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 6) (I b) (spanW I 0 1 5 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (5+b)) (spanW I 0 1 (2+b) (5+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (6+b)) (I 0) (spanW I 0 1 (5+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a11 : Lane G (J (3+b)) (J 6) (spanW J 0 (b:ZMod m) (3*c-(m)) (6*c-(2*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
  have a12 : Lane G (J (6+b)) (J 1) (spanW J 0 (b:ZMod m) (6*c-(2*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 6*hc
    · simp only [pos]; linear_combination 1*hc
  have a13 : Lane G (J (1+b)) (J 2) (spanW J 0 (b:ZMod m) c (2*c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 2*hc
  have a14 : Lane G (J (2+b)) (J 5) (spanW J 0 (b:ZMod m) (2*c) (5*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 2*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
  have a15 : Lane G (J (5+b)) (J 0) (spanW J 0 (b:ZMod m) (5*c-(m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 5*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a05.rev.fuse a12 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a13.rev (H.spoke _)
  have b4 := b3.fuse a03 (H.spoke _).symm
  have b5 := b4.fuse a14 (H.spoke _)
  have b6 := b5.fuse a01.rev (H.spoke _).symm
  have b7 := b6.fuse a10.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04 (H.spoke _).symm
  have b11 := b10.fuse a15 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=5+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=5+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=5) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=5) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=5*c-(m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c) (k:=5*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2*c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=6*c-(2*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=6*c-(2*m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc14 {b c : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 1)
    (h : 6*m < 10*c ∧ 18*c < 11*m ∧ 9*m < 15*c ∧ m < 2*c ∧ 8*c < 5*m ∧ b < 7 ∧ 4*m < 7*c ∧ b < 9 ∧ 0 < b ∧ 2 < b ∧ 18+b < m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show 6*m ≤ 10*c by omega)
  have w1 := Nat.cast_sub (R:=ZMod m) (show 10*m ≤ 18*c by omega)
  have w2 := Nat.cast_sub (R:=ZMod m) (show 11*m ≤ 19*c by omega)
  have w3 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2*c by omega)
  have w4 := Nat.cast_sub (R:=ZMod m) (show m ≤ 3*c by omega)
  have w5 := Nat.cast_sub (R:=ZMod m) (show 5*m ≤ 9*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I 9) (spanW I 0 1 (2+b) 9) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I 10) (I (9+b)) (spanW I 0 1 9 (9+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (10+b)) (I 18) (spanW I 0 1 (9+b) 18) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a06 : Lane G (I 19) (I (18+b)) (spanW I 0 1 18 (18+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a07 : Lane G (I (19+b)) (I 0) (spanW I 0 1 (18+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 10) (spanW J 0 (b:ZMod m) 0 (10*c-(6*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 10*hc
  have a11 : Lane G (J (10+b)) (J 2) (spanW J 0 (b:ZMod m) (10*c-(6*m)) (2*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; linear_combination 10*hc
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
  have a12 : Lane G (J (2+b)) (J 9) (spanW J 0 (b:ZMod m) (2*c-(m)) (9*c-(5*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w3]; push_cast; rw [ZMod.natCast_self]; linear_combination 2*hc
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 9*hc
  have a13 : Lane G (J (9+b)) (J 19) (spanW J 0 (b:ZMod m) (9*c-(5*m)) (19*c-(11*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w5]; push_cast; rw [ZMod.natCast_self]; linear_combination 9*hc
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 19*hc
  have a14 : Lane G (J (19+b)) (J 1) (spanW J 0 (b:ZMod m) (19*c-(11*m)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w2]; push_cast; rw [ZMod.natCast_self]; linear_combination 19*hc
    · simp only [pos]; linear_combination 1*hc
  have a15 : Lane G (J (1+b)) (J 3) (spanW J 0 (b:ZMod m) c (3*c-(m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
  have a16 : Lane G (J (3+b)) (J 18) (spanW J 0 (b:ZMod m) (3*c-(m)) (18*c-(10*m))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w4]; push_cast; rw [ZMod.natCast_self]; linear_combination 3*hc
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 18*hc
  have a17 : Lane G (J (18+b)) (J 0) (spanW J 0 (b:ZMod m) (18*c-(10*m)) m) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w1]; push_cast; rw [ZMod.natCast_self]; linear_combination 18*hc
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have b1 := a07.rev.fuse a14 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a11.rev (H.spoke _)
  have b4 := b3.fuse a05 (H.spoke _).symm
  have b5 := b4.fuse a16.rev (H.spoke _)
  have b6 := b5.fuse a03 (H.spoke _).symm
  have b7 := b6.fuse a12.rev (H.spoke _)
  have b8 := b7.fuse a02.rev (H.spoke _).symm
  have b9 := b8.fuse a15 (H.spoke _)
  have b10 := b9.fuse a01 (H.spoke _).symm
  have b11 := b10.fuse a10 (H.spoke _)
  have b12 := b11.fuse a04 (H.spoke _).symm
  have b13 := b12.fuse a13 (H.spoke _)
  have b14 := b13.fuse a06 (H.spoke _).symm
  have b15 := b14.fuse a17 (H.spoke _)
  have p := b15.close (H.spoke _).symm
  simp only [traceMass,belt_one]
  rw [← combine I 0 1 (i:=0) (j:=18+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=18) (k:=18+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=9+b) (k:=18) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=9) (k:=9+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=9) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=18*c-(10*m)) (k:=m) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=3*c-(m)) (k:=18*c-(10*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=3*c-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=19*c-(11*m)) (k:=c) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=9*c-(5*m)) (k:=19*c-(11*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(m)) (k:=9*c-(5*m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=10*c-(6*m)) (k:=2*c-(m)) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc20 {b s : ℕ} (H : Rims G I J 1 b)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < b ∧ b < m ∧ 0 < s) :
    Circuit G (traceMass I J 1 m 2 s 1 b) := by
  have a00 : Lane G (I 1) (I b) (spanW I 0 1 0 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a01 : Lane G (I (1+b)) (I 0) (spanW I 0 1 b m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 0) (spanW J 0 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 1) (spanW J 1 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a01.rev.fuse a20 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a10 (H.spoke _)
  have p := b3.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_two]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=m) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc21 {b s : ℕ} (H : Rims G I J 1 b) (hb : b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : 4 < m ∧ 0 < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  subst b
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 4) (spanW I 0 1 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 5) (I 0) (spanW I 0 1 4 m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J 3) (J 0) (spanW J 0 (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J 4) (J 1) (spanW J 1 (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J 5) (J 2) (spanW J (2*1) (3:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a02.rev.fuse a30 (H.spoke _)
  have b2 := b1.fuse a00.rev (H.spoke _).symm
  have b3 := b2.fuse a20.rev (H.spoke _)
  have b4 := b3.fuse a01.rev (H.spoke _).symm
  have b5 := b4.fuse a10 (H.spoke _)
  have p := b5.close (H.spoke _).symm
  simp only [traceMass,Nat.cast_ofNat,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=4) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc22 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < b ∧ 2 < b ∧ 2 < c ∧ 3*b < m ∧ 0 < s ∧ 2 < s ∧ c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I b) (spanW I 0 1 2 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a02 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a03 : Lane G (I (3+b)) (I (2*b)) (spanW I 0 1 (2+b) (2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (1+2*b)) (I (3*b)) (spanW I 0 1 (2*b) (3*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (1+3*b)) (I 0) (spanW I 0 1 (3*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J (2*b)) (spanW J 0 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (J (3*b)) (J 3) (spanW J 0 (b:ZMod m) 2 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J (1+2*b)) (spanW J 1 (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a21 : Lane G (J (1+3*b)) (J 1) (spanW J 1 (b:ZMod m) 2 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 2) (spanW J (2*1) (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a21 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a02.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a04 (H.spoke _).symm
  have b7 := b6.fuse a11 (H.spoke _)
  have b8 := b7.fuse a01 (H.spoke _).symm
  have b9 := b8.fuse a10 (H.spoke _)
  have b10 := b9.fuse a03.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=3*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2*b) (k:=3*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=b) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2) (k:=c) (by omega) (by omega)]
  rw [← combine J 1 (b:ZMod m) (i:=0) (j:=2) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc23 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : m < 3*b ∧ 0 < b ∧ 0 < c ∧ 2+2*b < m ∧ 0 < s ∧ 2 < s ∧ 2+c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show m ≤ 2+3*b by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I (2+3*b)) (spanW I 0 1 2 (2+3*b-(m))) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; ring
  have a02 : Lane G (I (3+3*b)) (I b) (spanW I 0 1 (2+3*b-(m)) b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos,w0]; push_cast; rw [ZMod.natCast_self]; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (2+2*b)) (spanW I 0 1 (2+b) (2+2*b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (3+2*b)) (I 0) (spanW I 0 1 (2+2*b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 3) (spanW J 0 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a11 : Lane G (J (3+b)) (J (3+2*b)) (spanW J 0 (b:ZMod m) c (2+c)) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; push_cast; linear_combination 1*hc
  have a12 : Lane G (J (3+3*b)) (J 0) (spanW J 0 (b:ZMod m) (2+c) s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 1) (spanW J 1 (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J (2+2*b)) (spanW J (2*1) (b:ZMod m) 0 2) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a31 : Lane G (J (2+3*b)) (J 2) (spanW J (2*1) (b:ZMod m) 2 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a11.rev (H.spoke _)
  have b2 := b1.fuse a04 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a00 (H.spoke _).symm
  have b7 := b6.fuse a31.rev (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a10.rev (H.spoke _)
  have b10 := b9.fuse a02.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=2+2*b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=2+2*b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+3*b-(m)) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=2+3*b-(m)) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2+c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=2+c) (by omega) (by omega)]
  rw [← combine J (2*1) (b:ZMod m) (i:=0) (j:=2) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc24 {b c s : ℕ} (H : Rims G I J 1 b)
    (hc : (c:ZMod m)*b = 3)
    (hs : (s:ZMod m)*b = 0)
    (h : s < 2*c ∧ 2*c < 2*s ∧ 6 < b ∧ 6+b < m ∧ 0 < s ∧ c < s) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  have w0 := Nat.cast_sub (R:=ZMod m) (show s ≤ 2*c by omega)
  have a00 : Lane G (I 1) (I 2) (spanW I 0 1 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 3) (I 6) (spanW I 0 1 2 6) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 7) (I b) (spanW I 0 1 6 b) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; ring
  have a03 : Lane G (I (1+b)) (I (2+b)) (spanW I 0 1 b (2+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; ring
    · simp only [pos]; push_cast; ring
  have a04 : Lane G (I (3+b)) (I (6+b)) (spanW I 0 1 (2+b) (6+b)) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a05 : Lane G (I (7+b)) (I 0) (spanW I 0 1 (6+b) m) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; rw [ZMod.natCast_self]; ring
  have a10 : Lane G (J b) (J 6) (spanW J 0 (b:ZMod m) 0 (2*c-(s))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
  have a11 : Lane G (J (6+b)) (J 3) (spanW J 0 (b:ZMod m) (2*c-(s)) c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
    · simp only [pos]; linear_combination 1*hc
  have a12 : Lane G (J (3+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a20 : Lane G (J (1+b)) (J 7) (spanW J 1 (b:ZMod m) 0 (2*c-(s))) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
  have a21 : Lane G (J (7+b)) (J 1) (spanW J 1 (b:ZMod m) (2*c-(s)) s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos,w0]; push_cast; linear_combination 2*hc - 1*hs
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 2) (spanW J (2*1) (b:ZMod m) 0 s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hs
  have b1 := a05.rev.fuse a21 (H.spoke _)
  have b2 := b1.fuse a00 (H.spoke _).symm
  have b3 := b2.fuse a30.rev (H.spoke _)
  have b4 := b3.fuse a03.rev (H.spoke _).symm
  have b5 := b4.fuse a20 (H.spoke _)
  have b6 := b5.fuse a02 (H.spoke _).symm
  have b7 := b6.fuse a10 (H.spoke _)
  have b8 := b7.fuse a01.rev (H.spoke _).symm
  have b9 := b8.fuse a11.rev (H.spoke _)
  have b10 := b9.fuse a04.rev (H.spoke _).symm
  have b11 := b10.fuse a12 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_one,belt_three]
  rw [← combine I 0 1 (i:=0) (j:=6+b) (k:=m) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2+b) (k:=6+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=b) (k:=2+b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=6) (k:=b) (by omega) (by omega)]
  rw [← combine I 0 1 (i:=0) (j:=2) (k:=6) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=2*c-(s)) (k:=c) (by omega) (by omega)]
  rw [← combine J 1 (b:ZMod m) (i:=0) (j:=2*c-(s)) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl

set_option maxHeartbeats 1800000 in
theorem arc25 {b c d s : ℕ} (H : Rims G I J 2 b)
    (hc : (c:ZMod m)*b = 6)
    (hd : (d:ZMod m)*2 = 0)
    (hs : (s:ZMod m)*b = 0)
    (h : 0 < c ∧ 4 < d ∧ c < s) :
    Circuit G (traceMass I J 2 d 3 s 2 b) := by
  have a00 : Lane G (I 2) (I 4) (spanW I 0 2 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a01 : Lane G (I 6) (I 8) (spanW I 0 2 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a02 : Lane G (I 10) (I 0) (spanW I 0 2 4 d) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hd
  have a10 : Lane G (I (2+b)) (I (4+b)) (spanW I (b:ZMod m) 2 0 2) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a11 : Lane G (I (6+b)) (I (8+b)) (spanW I (b:ZMod m) 2 2 4) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; push_cast; ring
  have a12 : Lane G (I (10+b)) (I b) (spanW I (b:ZMod m) 2 4 d) := by
    apply segment _ _ _ _ _ H.left (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hd
  have a20 : Lane G (J b) (J 6) (spanW J 0 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a21 : Lane G (J (6+b)) (J 0) (spanW J 0 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a30 : Lane G (J (2+b)) (J 8) (spanW J 2 (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a31 : Lane G (J (8+b)) (J 2) (spanW J 2 (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have a40 : Lane G (J (4+b)) (J 10) (spanW J (2*2) (b:ZMod m) 0 c) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; push_cast; ring
    · simp only [pos]; linear_combination 1*hc
  have a41 : Lane G (J (10+b)) (J 4) (spanW J (2*2) (b:ZMod m) c s) := by
    apply segment _ _ _ _ _ H.right (by omega)
    · simp only [pos]; linear_combination 1*hc
    · simp only [pos]; linear_combination 1*hs
  have b1 := a02.rev.fuse a40.rev (H.spoke _)
  have b2 := b1.fuse a10.rev (H.spoke _).symm
  have b3 := b2.fuse a30 (H.spoke _)
  have b4 := b3.fuse a01.rev (H.spoke _).symm
  have b5 := b4.fuse a20.rev (H.spoke _)
  have b6 := b5.fuse a12.rev (H.spoke _).symm
  have b7 := b6.fuse a41 (H.spoke _)
  have b8 := b7.fuse a00.rev (H.spoke _).symm
  have b9 := b8.fuse a31.rev (H.spoke _)
  have b10 := b9.fuse a11.rev (H.spoke _).symm
  have b11 := b10.fuse a21 (H.spoke _)
  have p := b11.close (H.spoke _).symm
  simp only [traceMass,belt_three,belt_two]
  rw [← combine I 0 2 (i:=0) (j:=4) (k:=d) (by omega) (by omega)]
  rw [← combine I 0 2 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine I (b:ZMod m) 2 (i:=0) (j:=4) (k:=d) (by omega) (by omega)]
  rw [← combine I (b:ZMod m) 2 (i:=0) (j:=2) (k:=4) (by omega) (by omega)]
  rw [← combine J 0 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J 2 (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  rw [← combine J (2*2) (b:ZMod m) (i:=0) (j:=c) (k:=s) (by omega) (by omega)]
  convert p using 1
  ac_rfl


theorem reject {b c : ℕ} (hc : (c:ZMod m)*b = 1)
    (k q : ℕ) (hk : 0 < k) (hk' : k < m) : k*c ≠ q*m := by
  intro e
  have h0 : (k:ZMod m)*c = 0 := by
    rw [← Nat.cast_mul,e,Nat.cast_mul,ZMod.natCast_self,mul_zero]
  have h : (k:ZMod m) = 0 := by
    simpa [mul_assoc,hc] using congrArg (· * (b:ZMod m)) h0
  exact hk'.not_ge (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k m).mp h))

theorem unitArcs {b c : ℕ} (H : Rims G I J 1 b)
    (hm : 300 < m) (hb : 2 < b) (hb' : 2*b < m)
    (hc : (c:ZMod m)*b = 1) (hl : b ≤ c) (hr : c+b ≤ m) :
    Circuit G (traceMass I J 1 m 1 m 1 b) := by
  by_cases h : b ≤ 6
  · have he : c*b % m = 1 := by
      rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod m),ZMod.natCast_eq_natCast_iff'] at hc
      rwa [Nat.mod_eq_of_lt (by omega : 1 < m)] at hc
    obtain ⟨q,hq,hq'⟩ : ∃ q < b, c*b=1+q*m := by
      refine ⟨c*b/m,(Nat.div_lt_iff_lt_mul (by omega)).mpr ?_,?_⟩
      · rw [mul_comm]; exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
      · rw [mul_comm (c*b/m),← he]; exact (Nat.mod_add_div _ _).symm
    have : 1 ≤ q := by
      by_contra! hx
      rw [show q=0 by omega,zero_mul] at hq'
      nlinarith
    interval_cases b
    · interval_cases q
      · exact arc12 H rfl hc (by omega)
      · exact arc0 H rfl hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · omega
      · exact arc1 H hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · exact arc3 H hc (by omega)
      · exact arc14 H hc (by omega)
      · exact arc2 H hc (by omega)
    · interval_cases q
      · exact arc4 H hc (by omega)
      · omega
      · omega
      · omega
      · exact arc2 H hc (by omega)
  have e1 := reject hc 3 1 (by decide) (by omega)
  have e2 := reject hc 5 2 (by decide) (by omega)
  have e3 := reject hc 2 1 (by decide) (by omega)
  have e4 := reject hc 5 3 (by decide) (by omega)
  have e5 := reject hc 3 2 (by decide) (by omega)
  have e6 := reject hc 4 3 (by decide) (by omega)
  by_cases p₁ : 3*c < m
  · exact arc4 H hc (by omega)
  by_cases p₂ : 5*c < 2*m
  · exact arc13 H hc (by omega)
  by_cases p₃ : 2*c < m
  · exact arc10 H hc (by omega)
  by_cases p₄ : 5*c < 3*m
  · exact arc9 H hc (by omega)
  by_cases p₅ : 3*c < 2*m
  · exact arc6 H hc (by omega)
  by_cases p₆ : 4*c < 3*m
  · exact arc5 H hc (by omega)
  by_cases p₇ : 5*c < 4*m
  · exact arc8 H hc (by omega)
  exact arc2 H hc (by omega)

theorem tripleArcs {b c : ℕ} (H : Rims G I J 1 b)
    (hm : 300 < m) (hb : 2 < b) (hb' : 2*b < m) (hd : 3 ∣ b)
    (hm' : m=3*s) (hc : (c:ZMod m)*b = 3) (hcs : c < s) (hs : (s:ZMod m)*b = 0) :
    Circuit G (traceMass I J 1 m 3 s 1 b) := by
  by_cases h : b=3
  · exact arc21 H h hs (by omega)
  have h₂ : 2 < c := by
    by_contra! hl
    have hq : c*b = 3 := by
      have e : (↑(c*b):ZMod m) = (↑(3:ℕ):ZMod m) := by simpa using hc
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (show c*b < m by nlinarith),
        Nat.mod_eq_of_lt (by omega : 3 < m)] at e
      exact e
    interval_cases c <;> omega
  by_cases h₁ : 3*b < m
  · exact arc22 H hc hs (by omega)
  have h₃ : 3*b ≠ m := by
    intro he
    have e : (3:ZMod m)*(c*b) = 0 := by
      rw [show (3:ZMod m)*(c*b) = (c:ZMod m)*((3:ZMod m)*b) by ring]
      have hf : (3:ZMod m)*b = 0 := by
        exact_mod_cast (show ((3*b:ℕ):ZMod m)=0 by rw [he,ZMod.natCast_self])
      rw [hf,mul_zero]
    rw [hc] at e
    have hq : m ∣ 9 := (ZMod.natCast_eq_zero_iff 9 m).mp (by norm_num at e ⊢; exact e)
    exact (by omega : 9 < m).not_ge (Nat.le_of_dvd (by decide) hq)
  by_cases h₄ : 2+c < s
  · exact arc23 H hc hs (by omega)
  exact arc24 H hc hs (by omega)

end Cases


omit [NeZero m] [DecidableEq V] in
theorem lap_eq {t s b u : ℕ} (hm : m=t*s) (hb : b=t*u) : (s:ZMod m)*b = 0 := by
  rw [← Nat.cast_mul,ZMod.natCast_eq_zero_iff]
  exact ⟨u,by rw [hm,hb]; ring⟩

omit [DecidableEq V] in
theorem orbit_data {a b t : ℕ} (hm : 300 < m) (ap : 0 < a) (bp : 0 < b)
    (hd : a ∣ m) (ht : t = b.gcd m) (ht' : t ≤ 3) (ha : a ≤ t)
    (hc : a.Coprime b) :
    ∃ d s c, Orbits m a d t s a b ∧ 0 < c ∧ c < s ∧ (c:ZMod m)*b = t*(a:ZMod m) := by
  have tp : 0 < t := ht.symm ▸ Nat.gcd_pos_of_pos_left _ bp
  let d := m/a
  let s := m/t
  let u := b/t
  have hmd : m=a*d := (Nat.mul_div_cancel' hd).symm
  have hmt : m=t*s := (Nat.mul_div_cancel' (show t ∣ m by rw [ht]; exact Nat.gcd_dvd_right ..)).symm
  have hbu : b=t*u := (Nat.mul_div_cancel' (show t ∣ b by rw [ht]; exact Nat.gcd_dvd_left ..)).symm
  have hu : u.Coprime s := by unfold u s; rw [ht]; exact Nat.coprime_div_gcd_div_gcd (by omega)
  have hat : a.Coprime t := hc.of_dvd_right ⟨u,hbu⟩
  have ds : 3 < d := by by_contra! he; nlinarith
  have ss : 3 < s := by by_contra! he; nlinarith
  let : NeZero a := ⟨ap.ne'⟩
  let : NeZero t := ⟨tp.ne'⟩
  let : NeZero d := ⟨by omega⟩
  let : NeZero s := ⟨by omega⟩
  obtain ⟨c,hc',he⟩ := choose_residue s u hu a
  have cp : 0 < c := by
    by_contra! z
    rw [show c=0 by omega,Nat.cast_zero,zero_mul] at he
    have := (ZMod.natCast_eq_zero_iff a s).mp he.symm
    have := Nat.le_of_dvd ap this
    omega
  have a1 : a=a*1 := by simp
  refine ⟨d,s,c,⟨hmd,hmt,grid_cover hmd a1 (Nat.coprime_one_left _) hc.symm,
    grid_cover hmt hbu hu hat,lap_eq hmd a1,lap_eq hmt hbu⟩,cp,hc',?_⟩
  rw [← cast_lift hmt (c*u) a (by simpa using he),hbu]
  push_cast
  ring

theorem small [Fintype V] {a b t : ℕ}
    (hm : 300 < m) (hv : Fintype.card V = 2*m) (ap : 0 < a) (bp : 0 < b)
    (bl : 2*b < m) (hd : a ∣ m) (ht : t = b.gcd m) (ht' : t ≤ 3)
    (ha : a ≤ t) (hc : a.Coprime b)
    (hb : a=1 → 2 < b)
    (hmin : a=1 → ∀ c : ℕ, c < m → (c:ZMod m)*b = 1 → b ≤ c ∧ c+b ≤ m)
    (H : Rims G I J a b) : Goal G := by
  obtain ⟨d,s,c,orb,cp,cl,he⟩ := orbit_data hm ap bp hd ht ht' ha hc
  have hgd : t ∣ b := by rw [ht]; exact Nat.gcd_dvd_left ..
  have had : a.gcd t = 1 := (hc.of_dvd_right hgd).gcd_eq_one
  have hd' := orb.dimL
  have hs' := orb.dimR
  have hl := orb.lapL
  have hr := orb.lapR
  apply orb.solve H hv hm
  by_cases g : a=1
  · have hb' := hb g
    specialize hmin g
    subst a
    simp only [Nat.cast_one,mul_one,one_mul] at he hd' H ⊢
    subst d
    interval_cases t
    · simp only [one_mul] at hs'
      subst s
      rw [Nat.cast_one] at he
      obtain ⟨h₁,h₂⟩ := hmin c cl he
      exact unitArcs H hm hb' bl he h₁ h₂
    · exact arc20 H hr (by omega)
    · rw [Nat.cast_ofNat] at he
      exact tripleArcs H hm hb' bl hgd hs' he cl hr
  have ht3 : t=3 := by
    by_contra! h
    have : a=t := by omega
    rw [this,Nat.gcd_self] at had
    omega
  have ha2 : a=2 := by
    by_contra! h
    have : a=t := by omega
    rw [this,Nat.gcd_self] at had
    omega
  simp only [ha2,ht3] at H he hl hd' hs' ⊢
  norm_num at H he hl ⊢
  exact arc25 H he hl hr (by omega)


structure Steps (R : Finset (ZMod m)) : Prop where
  card : R.card = 2
  neg : ∀ z, z ∈ R ↔ -z ∈ R
  nz : 0 ∉ R

variable {R T : Finset (ZMod m)}

theorem Steps.nonfixed (s : Steps R) {z : ZMod m} (hz : z ∈ R) : -z ≠ z := by
  obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp s.card
  intro he
  have hf : ∀ w ∈ R, -w = w := by
    intro w hw
    have hn := (s.neg w).mp hw
    rw [h] at hz hw hn
    simp only [mem_insert, mem_singleton] at hz hw hn
    have hzw : -w = z → w = z := by intro h; exact neg_injective (h.trans he.symm)
    grind
  have h₁ : x ∈ R := by simp [h]
  have h₂ : y ∈ R := by simp [h]
  have f : ∀ a ∈ R, 2*a.val = m := fun a ha =>
    ((ZMod.neg_eq_self_iff a).mp (hf a ha)).resolve_left (fun e => s.nz (e ▸ ha))
  exact hxy (ZMod.val_injective _ (by have := f x h₁; have := f y h₂; omega))

theorem Steps.other (s : Steps R) {z w : ZMod m} (hz : z ∈ R) (hw : w ∈ R) :
    w = z ∨ w = -z := by
  have eq : ({z,-z} : Finset (ZMod m)) = R := by
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff, hz, (s.neg z).mp hz]
    · rw [s.card, card_pair (s.nonfixed hz).symm]
  simpa only [← eq, mem_insert, mem_singleton] using hw

def Pair (R T : Finset (ZMod m)) (a b : ℕ) : Prop :=
  ∃ u : ZMod m, IsUnit u ∧ ((u*a ∈ R ∧ u*b ∈ T) ∨ (u*a ∈ T ∧ u*b ∈ R))

omit [NeZero m] in
theorem Pair.swap {a b : ℕ} (h : Pair R T a b) : Pair R T b a := by
  obtain ⟨u,hu,h⟩ := h
  exact ⟨u,hu,h.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩

theorem Pair.change_first {a b d : ℕ} (h : Pair R T a b) {v : ZMod m}
    (hv : IsUnit v) (hd : (a : ZMod m) = v*d) : ∃ c, Pair R T d c := by
  obtain ⟨u,hu,hh⟩ := h
  obtain ⟨w,rfl⟩ := hv
  refine ⟨(↑w⁻¹ * (b:ZMod m) : ZMod m).val,u*w,hu.mul w.isUnit,?_⟩
  rwa [ZMod.natCast_zmod_val, mul_assoc, ← hd, mul_assoc, ← mul_assoc (w : ZMod m), Units.mul_inv,
    one_mul]

theorem Pair.divisor {a b : ℕ} (h : Pair R T a b) :
    ∃ d, d ∣ m ∧ d ∣ a ∧ ∃ c, Pair R T d c := by
  obtain ⟨d,hd,v,hv,he⟩ := ZMod.eq_unit_mul_divisor (a : ZMod m)
  refine ⟨d,hd,?_,h.change_first hv he⟩
  apply (ZMod.natCast_eq_zero_iff a d).mp
  have hh := congrArg (ZMod.castHom hd (ZMod d)) he
  rw [map_natCast, map_mul, map_natCast, ZMod.natCast_self, mul_zero] at hh
  exact hh

theorem Pair.bound {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T z b → a ≤ z) : 0 < a ∧ 2*a < m := by
  obtain ⟨u,hu,hh⟩ := h
  have hz : (a:ZMod m) ≠ 0 := by
    intro e
    simp only [e, mul_zero] at hh
    exact hh.elim (fun h => s.nz h.1) (fun h => t.nz h.1)
  have hn : -(a:ZMod m) ≠ (a:ZMod m) := by
    intro e
    have hn : -(u*a) = u*(a:ZMod m) := by rw [← mul_neg, e]
    exact hh.elim (fun h => s.nonfixed h.1 hn) (fun h => t.nonfixed h.1 hn)
  have hv := hmin (a:ZMod m).val ⟨u,hu,by rw [ZMod.natCast_zmod_val]; exact hh⟩
  have hj := hmin (-(a:ZMod m)).val ⟨u,hu,by
    rw [ZMod.natCast_zmod_val, mul_neg, ← s.neg, ← t.neg]
    exact hh⟩
  have ha : a < m := hv.trans_lt (ZMod.val_lt _)
  have hx := ZMod.val_pos.mpr hz
  have : NeZero (a:ZMod m) := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero, ZMod.val_cast_of_lt ha] at hj
  rw [ZMod.val_cast_of_lt ha] at hx
  rw [Ne, ZMod.neg_eq_self_iff, ZMod.val_cast_of_lt ha] at hn
  omega

theorem choosePair (s : Steps R) (t : Steps T) :
    ∃ a b, Pair R T a b ∧ 0 < a ∧ 2*a < m ∧ 0 < b ∧ 2*b < m ∧
      a ∣ m ∧ a ≤ b.gcd m ∧ (∀ z, Pair R T a z → b ≤ z) := by
  classical
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < R.card by rw [s.card]; decide)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < T.card by rw [t.card]; decide)
  have hh : ∃ a b, Pair R T a b :=
    ⟨x.val,y.val,1,isUnit_one,.inl (by simp [hx,hy])⟩
  let a := Nat.find hh
  have hh' : ∃ b, Pair R T a b := Nat.find_spec hh
  let b := Nat.find hh'
  have h : Pair R T a b := Nat.find_spec hh'
  have minA : ∀ z w, Pair R T z w → a ≤ z := fun _ w e => Nat.find_min' hh ⟨w,e⟩
  have minB : ∀ z, Pair R T a z → b ≤ z := fun _ e => Nat.find_min' hh' e
  obtain ⟨ap,al⟩ := h.bound s t (fun z => minA z b)
  obtain ⟨bp,bl⟩ := h.swap.bound s t (fun z e => minB z e.swap)
  obtain ⟨d,hd,hda,c,hc⟩ := h.divisor
  obtain ⟨e,he,heb,k,hk⟩ := h.swap.divisor
  exact ⟨a,b,h,ap,al,bp,bl,(le_antisymm (minA d c hc) (Nat.le_of_dvd ap hda)).symm ▸ hd,
    (minA e k hk).trans (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ bp) (Nat.dvd_gcd heb he)), minB⟩

theorem Pair.coprime {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (had : a ∣ m)
    {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (hc : H.Connected) : a.gcd b = 1 := by
  let d := a.gcd b
  let π := ZMod.castHom ((Nat.gcd_dvd_left a b).trans had) (ZMod d)
  obtain ⟨u,hu,hh⟩ := h
  have hd (X : Finset (ZMod m)) (sx : Steps X) (z : ℕ) (hz : d ∣ z) (hz' : u*z ∈ X) :
      ∀ w ∈ X, π w = 0 := by
    intro w hw
    have hz0 := (ZMod.natCast_eq_zero_iff _ _).mpr hz
    rcases sx.other hz' hw with rfl|rfl <;> simp only [map_neg,map_mul,map_natCast,hz0,mul_zero,neg_zero]
  have hRT : (∀ w ∈ R, π w = 0) ∧ (∀ w ∈ T, π w = 0) := by
    rcases hh with h|h
    · exact ⟨hd R s a (Nat.gcd_dvd_left ..) h.1,hd T t b (Nat.gcd_dvd_right ..) h.2⟩
    · exact ⟨hd R s b (Nat.gcd_dvd_right ..) h.2,hd T t a (Nat.gcd_dvd_left ..) h.1⟩
  let f (x : ZMod m × Fin 2) := π (x.1 - if x.2 = 0 then 0 else c)
  have he : ∀ x y, H.Adj x y → f x = f y := by
    rintro ⟨x,i⟩ ⟨y,j⟩ h
    fin_cases i <;> fin_cases j <;> simp only [f, Fin.zero_eta, Fin.isValue, Fin.mk_one,
      one_ne_zero, ↓reduceIte, sub_zero]
    · have := hRT.1 _ ((hr x y).mp h)
      rw [map_sub] at this
      exact (sub_eq_zero.mp this).symm
    · have := (hs x y).mp h
      rw [← this, sub_sub_cancel]
    · have := (hs y x).mp h.symm
      rw [← this, sub_sub_cancel]
    · have := hRT.2 _ ((ht x y).mp h)
      rw [map_sub] at this
      rw [map_sub,map_sub,sub_eq_zero.mp this]
  have he' : ∀ {x y}, H.Walk x y → f x = f y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons hf _ ih => exact (he _ _ hf).trans ih
  obtain ⟨p⟩ := hc.preconnected (0,0) (1,0)
  have hz : (1:ZMod d) = 0 := by
    have h := (he' p).symm
    simpa only [f, ↓reduceIte, sub_zero, map_one, map_zero] using h
  exact Nat.dvd_one.mp ((ZMod.natCast_eq_zero_iff 1 d).mp (by simpa using hz))


def Rim (G : SimpleGraph V) (i : ZMod m → V) (a : ℕ) : Prop :=
  ∀ z, G.Adj (i z) (i (z+a))

variable {R T : Finset (ZMod m)}

theorem Pair.inverse_bound {a b : ℕ} (h : Pair R T a b) (s : Steps R) (t : Steps T)
    (hmin : ∀ z, Pair R T a z → b ≤ z) (ha : a=1)
    (c : ℕ) (hc : c < m) (e : (c:ZMod m)*b=1) : b ≤ c ∧ c+b ≤ m := by
  subst a
  obtain ⟨u,hu,hh⟩ := h
  simp only [Nat.cast_one,mul_one] at hh
  have hb : IsUnit (b:ZMod m) := isUnit_of_mul_isUnit_right (show IsUnit ((c:ZMod m)*b) by
    rw [e]; exact isUnit_one)
  rw [mul_comm] at e
  constructor
  · apply hmin c
    refine ⟨u*b,hu.mul hb,?_⟩
    rw [Nat.cast_one,mul_one,mul_assoc,e,mul_one]
    exact hh.elim (fun h => .inr h.symm) (fun h => .inl h.symm)
  · suffices b ≤ m-c by omega
    apply hmin (m-c)
    refine ⟨u*b,hu.mul hb,?_⟩
    rw [Nat.cast_one,mul_one,Nat.cast_sub hc.le,ZMod.natCast_self,zero_sub,mul_assoc,mul_neg,
      e,mul_neg_one,← s.neg,← t.neg]
    exact hh.elim (fun h => .inr h.symm) (fun h => .inl h.symm)

theorem solvePair {H : SimpleGraph (ZMod m × Fin 2)} {c : ZMod m}
    (hr : ∀ x y, H.Adj (x,0) (y,0) ↔ y-x ∈ R)
    (ht : ∀ x y, H.Adj (x,1) (y,1) ↔ y-x ∈ T)
    (hs : ∀ x y, H.Adj (x,0) (y,1) ↔ y-x = c)
    (s : Steps R) (t : Steps T) (hc : H.Connected)
    (h₁ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ u ∈ T))
    (h₂ : ∀ u : ZMod m, IsUnit u → ¬ (u ∈ R ∧ 2*u ∈ T))
    (h₃ : ∀ u : ZMod m, IsUnit u → ¬ (2*u ∈ R ∧ u ∈ T))
    (hm : 300 < m) : Goal H := by
  obtain ⟨a,b,h,ap,al,bp,bl,hd,hg,hmin⟩ := choosePair s t
  have hcop := h.coprime s t hd hr ht hs hc
  have hb : a=1 → 2 < b := by
    intro ha
    subst a
    obtain ⟨u,hu,hu'⟩ := h
    simp only [Nat.cast_one,mul_one] at hu'
    by_contra! hle
    interval_cases b
    · simp only [Nat.cast_one,mul_one] at hu'
      exact h₁ u hu (hu'.elim id And.symm)
    · simp only [Nat.cast_ofNat,mul_comm u] at hu'
      exact hu'.elim (h₂ u hu) (fun e => h₃ u hu e.symm)
  have go (i j : ZMod m → ZMod m × Fin 2) (hi : Rim H i a) (hj : Rim H j b)
      (hsp : ∀ z, H.Adj (i z) (j z)) (hall : Together i j) : Goal H := by
    have rims : Rims H i j a b := ⟨hi,hj,hsp,hall⟩
    have hv : Fintype.card (ZMod m × Fin 2) = 2*m := by simp [ZMod.card,Nat.mul_comm]
    by_cases ht' : 4 ≤ b.gcd m
    · obtain ⟨d,r,hf|hf⟩ := frame hcop bp bl rfl
      · exact hf.solve rims ht' hv
      · exact hf.solve rims.negB ht' hv
    exact small hm hv ap bp bl hd rfl (by omega) hg hcop hb
      (h.inverse_bound s t hmin) rims
  obtain ⟨u,hu,hh⟩ := h
  let i := fun z : ZMod m => (u*z, (0:Fin 2))
  let j := fun z : ZMod m => (u*z+c,(1:Fin 2))
  have hsp : ∀ z, H.Adj (i z) (j z) := by intro z; exact (hs _ _).mpr (by simp)
  have hall : Together i j := by
    rintro ⟨x,d⟩
    obtain ⟨w,hw⟩ := hu
    fin_cases d
    · exact .inl ⟨↑w⁻¹*x, by simp [i, ← hw, ← mul_assoc]⟩
    · exact .inr ⟨↑w⁻¹*(x-c), by simp [j, ← hw, ← mul_assoc]⟩
  have hi (l : ℕ) (hl : u*l ∈ R) : Rim H i l := by
    intro z; exact (hr _ _).mpr (by simpa [mul_add])
  have hj (l : ℕ) (hl : u*l ∈ T) : Rim H j l := by
    intro z; exact (ht _ _).mpr (by simpa [mul_add])
  rcases hh with h|h
  · exact go i j (hi _ h.1) (hj _ h.2) hsp hall
  · exact go j i (hj _ h.1) (hi _ h.2) (fun z => (hsp z).symm) (fun y => (hall y).symm)

end Strips
theorem OMA.solution : OMA.R_arxiv_2504_16205_R1_H1_R1_H1_R1.H2 := by
  intro m hm inst G hinv hreg hc hsp h₁ h₂ h₃
  obtain ⟨c,hc'⟩ := hsp
  obtain ⟨R,S,T,hr,hs,ht,rn,tn,rz,tz,rc,tc⟩ :=
    OMA.R_arxiv_2504_16205_R1.bicirculant_representation G 3 hinv hreg
  have he : S = {c} := by
    ext y
    simpa using ((hs 0 y).symm.trans (hc' y))
  subst S
  rw [Finset.card_singleton] at rc tc
  have hs' : ∀ x y, G.Adj (x,0) (y,1) ↔ y-x = c := by simpa using hs
  apply Strips.solvePair hr ht hs' ⟨by omega,rn,rz⟩ ⟨by omega,tn,tz⟩ hc _ _ _ hm
  · intro u hu; simpa only [hr,ht,sub_zero] using h₁ u hu
  · intro u hu; simpa only [hr,ht,sub_zero] using h₂ u hu
  · intro u hu; simpa only [hr,ht,sub_zero] using h₃ u hu
