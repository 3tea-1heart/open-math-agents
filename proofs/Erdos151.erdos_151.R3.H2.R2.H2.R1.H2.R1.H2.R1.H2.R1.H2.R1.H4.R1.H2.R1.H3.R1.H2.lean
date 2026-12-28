import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
-- Credit: @ThatServerGuy

/-!
Eight-vertex links. Sort the three exterior contact classes of a triangle. The first tests force a book and the other tests bound the contacts of all four marked vertices.
-/

/- A language for the signed eight-vertex extension. -/
namespace SlotProof
abbrev Cl := Nat × Nat
def Good (v : Nat → Prop) (c : Cl) : Prop :=
  (∃ i, c.1.testBit i = true ∧ v i) ∨ (∃ i, c.2.testBit i = true ∧ ¬ v i)

def bit (i : Nat) : Nat := 1 <<< i
def edge (i j : Nat) : Nat := min i j * 8 + max i j
def red (i j : Nat) : Nat := 64 + edge i j
def lost (s : Nat) : Nat := 128 + s
def omitBit (s i : Nat) : Nat := s ^^^ (s &&& bit i)
end SlotProof

/- Adapted from SlotResolve with ten-bit pivots. Resolution with two natural numbers as the bit sets of literals.
A pivot removes only the positive occurrence on the left and the negative
one on the right, so soundness does not require trusting the certificate. -/
namespace PairProof
open SlotProof
def join (a b : Cl) (p : Nat) : Cl :=
  (omitBit a.1 p ||| b.1, a.2 ||| omitBit b.2 p)

private lemma keepLit {z i p : Nat} (yes : z.testBit i = true)
    (ne : i ≠ p) : (omitBit z p).testBit i = true := by
  simp [omitBit,bit,Nat.testBit_xor,Nat.testBit_and,yes,Nat.one_shiftLeft,Ne.symm ne]

lemma join_good {v : Nat → Prop} {a b : Cl} (ha : Good v a) (hb : Good v b) (p : Nat) :
    Good v (join a b p) := by
  by_cases h : v p
  · rcases hb with ⟨i,hi,vi⟩|⟨i,hi,vi⟩
    · exact .inl ⟨i,by simp [join,Nat.testBit_or,hi],vi⟩
    have ne : i ≠ p := fun e => vi (e.symm ▸ h)
    exact .inr ⟨i,by simp [join,Nat.testBit_or,keepLit hi ne],vi⟩
  rcases ha with ⟨i,hi,vi⟩|⟨i,hi,vi⟩
  · have ne : i ≠ p := fun e => h (e ▸ vi)
    exact .inl ⟨i,by simp [join,Nat.testBit_or,keepLit hi ne],vi⟩
  exact .inr ⟨i,by simp [join,Nat.testBit_or,hi],vi⟩

inductive Book
  | empty
  | node (c : Cl) (l r : Book)

namespace Book

def add (t : Book) (i : Nat) (c : Cl) : Book :=
  match t with
  | .empty => .node c .empty .empty
  | .node a l r =>
    if i ≤ 1 then .node c l r
    else if i % 2 = 0 then .node a (add l (i >>> 1) c) r
    else .node a l (add r (i >>> 1) c)

def fetch (t : Book) (i : Nat) : Cl :=
  match t with
  | .empty => (1,1)
  | .node a l r =>
    if i ≤ 1 then a
    else if i % 2 = 0 then fetch l (i >>> 1)
    else fetch r (i >>> 1)

def Valid (v : Nat → Prop) (t : Book) : Prop :=
  match t with
  | .empty => True
  | .node a l r => Good v a ∧ Valid v l ∧ Valid v r

variable {v : Nat → Prop} {t : Book} {c : Cl}
lemma add_ok (ht : Valid v t) (hc : Good v c) (i : Nat) : Valid v (add t i c) := by
  induction t generalizing i with
  | empty => exact ⟨hc,trivial,trivial⟩
  | node a l r il ir =>
    obtain ⟨ha,hl,hr⟩ := ht
    rw [add]
    split
    · exact ⟨hc,hl,hr⟩
    split
    · exact ⟨ha,il hl _,hr⟩
    exact ⟨ha,hl,ir hr _⟩

lemma fetch_ok (ht : Valid v t) (i : Nat) : Good v (fetch t i) := by
  induction t generalizing i with
  | empty =>
    by_cases h : v 0
    · exact .inl ⟨0,by simp [fetch,Nat.testBit_zero],h⟩
    exact .inr ⟨0,by simp [fetch,Nat.testBit_zero],h⟩
  | node a l r il ir =>
    obtain ⟨ha,hl,hr⟩ := ht
    rw [fetch]
    split
    · exact ha
    split
    · exact il hl _
    exact ir hr _

end Book
variable (B : Nat → Cl)

def loadCl (t : Book) (ref : Nat) : Cl :=
  if ref < 1048576 then B ref else t.fetch (ref - 1048576)

def proveLine (t : Book) (code : Nat) : Nat → Cl
  | 0 => loadCl B t (code % 2097152)
  | k+1 =>
    if code < 2097152 then loadCl B t code else
      let a := proveLine t (code >>> 32) k
      let b := loadCl B t (code % 2097152)
      let p := (code >>> 22) % 1024
      if (code >>> 21) % 2 = 0 then join a b p else join b a p

def runProof (t : Book) (i : Nat) : List Nat → Cl
  | [] => t.fetch (i-1)
  | z::zs => runProof (t.add i (proveLine B t z 96)) (i+1) zs

variable {v : Nat → Prop} (base_ok : ∀ code, Good v (B code))
include base_ok
lemma load_ok {t : Book} (ht : Book.Valid v t) (ref : Nat) : Good v (loadCl B t ref) := by
  unfold loadCl
  split
  · exact base_ok _
  exact Book.fetch_ok ht _

lemma line_ok {t : Book} (ht : Book.Valid v t) (code k : Nat) :
    Good v (proveLine B t code k) := by
  induction k generalizing code with
  | zero => exact load_ok B base_ok ht _
  | succ k ih =>
    rw [proveLine]
    split
    · exact load_ok B base_ok ht _
    dsimp only
    split
    · exact join_good (ih _) (load_ok B base_ok ht _) _
    exact join_good (load_ok B base_ok ht _) (ih _) _

lemma run_ok {t : Book} (ht : Book.Valid v t) (i : Nat) (proof : List Nat) :
    Good v (runProof B t i proof) := by
  induction proof generalizing t i with
  | nil => exact Book.fetch_ok ht _
  | cons z zs ih =>
    rw [runProof]
    exact ih (Book.add_ok ht (line_ok B base_ok ht z 96) _) _

theorem refute (proof : List Nat) (cert : runProof B .empty 1 proof = (0,0)) : False := by
  have h := run_ok B base_ok (t := .empty) trivial 1 proof
  rw [cert] at h
  simp [Good] at h

end PairProof

/- The common geometry of a blocked eight- or nine-vertex link. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat}

def Unmet (H R : SimpleGraph (Fin n)) (T : Finset (Fin n)) : Prop :=
  2 ≤ T.card ∧ H.IsClique (T : Set (Fin n)) ∧
  (∀ a : Fin n, ∃ b ∈ T, ¬ H.Adj a b) ∧ ∀ a ∈ T, ∀ b ∈ T, ¬ R.Adj a b

def Missing (H R : SimpleGraph (Fin n)) (s : Nat) : Prop :=
  ∃ T, Unmet H R T ∧ ∀ a ∈ T, s.testBit a.val = true

def Choice (H R : SimpleGraph (Fin n)) (v : Fin n) (Y : Finset (Fin n)) : Prop :=
  ∃ S : Finset (Fin n), v ∉ S ∧ (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) ∧
    (∀ T, Unmet H R T → v ∉ T → (S ∩ T).Nonempty) ∧
    S ∩ univ.filter (H.Adj v) = Y

structure Core (H R : SimpleGraph (Fin n)) : Prop where
  size : n = 8 ∨ n = 9
  sub : R ≤ H
  tf : R.CliqueFree 3
  nf : H.CliqueFree 4
  lower : ∀ v, 2 ≤ (univ.filter (H.Adj v)).card
  upper : ∀ v, (univ.filter (H.Adj v)).card + 3 ≤ n
  sep : ∀ v, ∃ a b, H.Adj v a ∧ H.Adj v b ∧ a ≠ b ∧ ¬ H.Adj a b
  hard : ∀ S : Finset (Fin n), (∀ a ∈ S, ∀ b ∈ S, ¬ R.Adj a b) →
    ∃ T, Unmet H R T ∧ Disjoint S T

def edge (a b : Nat) : Nat := min a b * 9 + max a b
def red (a b : Nat) : Nat := 81 + edge a b
def lost (s : Nat) : Nat := 162 + s
def hi (i : Nat) : Nat := 674 + i

def valAt (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) (i : Nat) : Prop :=
  if i < 81 then ∃ a b : Fin n, edge a b = i ∧ H.Adj a b
  else if i < 162 then ∃ a b : Fin n, red a b = i ∧ R.Adj a b
  else if i < 674 then Missing H R (i-162)
  else ∃ a, high a ∧ hi a.val = i

lemma hasBit (i : Nat) : (bit i).testBit i = true := by
  simp [bit,Nat.one_shiftLeft]

lemma hasL {x i : Nat} (y : Nat) (h : x.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma hasR (x : Nat) {y i : Nat} (h : y.testBit i = true) :
    (x ||| y).testBit i = true := by simp [Nat.testBit_or,h]

lemma trivialCl (v : Nat → Prop) : Good v (1,1) := by
  by_cases h : v 0
  · exact Or.inl ⟨0,by decide,h⟩
  exact Or.inr ⟨0,by decide,h⟩

variable (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

private lemma sameEdge (a b c d : Fin n) (size : n = 8 ∨ n = 9)
    (eq : edge a b = edge c d) : (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold edge at eq
  omega

lemma edgeLit (a b : Fin n) (size : n = 8 ∨ n = 9) :
    valAt H R high (edge a b) ↔ H.Adj a b := by
  have lim : edge a b < 81 := by unfold edge; omega
  rw [valAt,if_pos lim]
  refine ⟨?_,fun e => ⟨a,b,rfl,e⟩⟩
  rintro ⟨c,d,h,e⟩
  rcases sameEdge c d a b size h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma redLit (a b : Fin n) (size : n = 8 ∨ n = 9) :
    valAt H R high (red a b) ↔ R.Adj a b := by
  have lim : edge a b < 81 := by unfold edge; omega
  rw [valAt,if_neg (by unfold red; omega),if_pos (by unfold red; omega)]
  refine ⟨?_,fun e => ⟨a,b,rfl,e⟩⟩
  rintro ⟨c,d,h,e⟩
  rcases sameEdge c d a b size (Nat.add_left_cancel h) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact e
  exact e.symm

lemma lostLit (s : Nat) (hs : s < 512) :
    valAt H R high (lost s) ↔ Missing H R s := by
  unfold valAt lost
  rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left]

lemma highLit (i : Fin n) : valAt H R high (hi i) ↔ high i := by
  unfold valAt hi
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine ⟨?_,fun h => ⟨i,h,rfl⟩⟩
  rintro ⟨j,h,eq⟩
  exact (Fin.ext (Nat.add_left_cancel eq) : j = i) ▸ h

end SlotProof.Geo

/- Local restrictions at an edge with three or four common neighbours. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical

def PairRules {n : Nat} (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) : Prop :=
  ∀ v a b c t : Fin n,
    let B := univ.filter (H.Adj v)
    let pick := Choice H R v
    ((B = {a,b,t} ∧ c = a) ∨ (B = {a,b,c,t} ∧ B.card = 4 ∧ c ≠ a)) →
    H.Adj a b → (c ≠ a → ¬ H.Adj b c) → ¬ H.Adj a t → ¬ H.Adj b t → ¬ H.Adj c t →
    ((H.Adj a c → R.Adj a c) → pick {a} → (c = a → pick {b}) →
      (c ≠ a → pick {b,c}) → (c ≠ a → ¬ H.Adj a c → pick {a,t}) → False) ∧
    (c ≠ a → ¬ high v → H.Adj a c → pick {b} → pick {c} → False) ∧
    (c ≠ a → ¬ high v → ¬ H.Adj a c → ¬ R.Adj a b →
      (∃ L ⊆ ({a,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({b,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({a,b,c} : Finset (Fin n)), pick L ∧ c ∈ L ∧ (a ∈ L ∨ b ∈ L)) → False)

end SlotProof.Geo

/- Numeric masks for the signed link, used by both the star and pair tests. -/
namespace SlotProof.Geo

def comp (n s : Nat) : Nat := (bit n - 1) ^^^ s

def pop (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => pop s i + (if s.testBit i then 1 else 0)

def rowMask (lit : Nat → Nat → Nat) (s a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rowMask lit s a i ||| (if s.testBit i then bit (lit a i) else 0)

def insideMask (lit : Nat → Nat → Nat) (s : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => insideMask lit s i ||| (if s.testBit i then rowMask lit s i i else 0)

def starCase (n s p a b c d : Nat) : Nat → Cl
  | 0 => if a < b ∧ b < n then (bit (edge a b),bit (red a b)) else (1,1)
  | 1 => if a < b ∧ b < s ∧ s < n then
      (0,bit (red a b) ||| bit (red a s) ||| bit (red b s)) else (1,1)
  | 2 => if a < b ∧ b < c ∧ c < d ∧ d < n then
      (0,insideMask edge (bit a ||| bit b ||| bit c ||| bit d) n) else (1,1)
  | 3 => if p < n ∧ pop s n + 2 = n then (0,rowMask edge s p n) else (1,1)
  | 4 => if p < n ∧ pop s n + 2 = n ∧ s.testBit p = false then
      (rowMask edge s p n,0) else (1,1)
  | 5 => if p < n then
      (rowMask edge (comp n (s ||| bit p)) p n,insideMask edge s n) else (1,1)
  | 6 => if s = 0 ∨ s = bit s.log2 then (0,bit (lost s)) else (1,1)
  | 7 => if p < n then (0,bit (lost s) ||| rowMask edge s p n) else (1,1)
  | 8 => if a < b ∧ b < n then
      (bit (edge a b) ||| bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s))
      else (1,1)
  | 9 => if a < b ∧ b < n then
      (bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),bit (lost s) ||| bit (red a b))
      else (1,1)
  | 10 => (bit (lost s) ||| insideMask red (comp n s) n,0)
  | _ => (1,1)

def common (n code : Nat) : Cl :=
  let p := code / 512 % 128
  let s := code % 512
  starCase n s p (p/9) (p%9) (s/9) (s%9) (code/65536)

end SlotProof.Geo

/- Reading the masks on a finite link. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat}

def reveal (n s : Nat) : Finset (Fin n) :=
  univ.filter (fun a => s.testBit a.val = true)

@[simp] lemma revealed (s : Nat) (a : Fin n) :
    a ∈ reveal n s ↔ s.testBit a.val = true := by simp [reveal]

lemma popcount (n s : Nat) : (reveal n s).card = pop s n := by
  have eq : (reveal n s).image Fin.val = (range n).filter (fun i => s.testBit i = true) := by
    ext i
    constructor
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_range.mpr a.isLt,(revealed _ _).mp ha⟩
    intro h
    obtain ⟨lt,inS⟩ := mem_filter.mp h
    exact mem_image.mpr ⟨⟨i,mem_range.mp lt⟩,(revealed _ _).mpr inS,rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective,eq,card_filter]
  clear eq
  induction n with
  | zero => simp [pop]
  | succ n ih => rw [sum_range_succ,ih,pop]

lemma testComp (n s i : Nat) (lt : i < n) :
    (comp n s).testBit i = true ↔ s.testBit i ≠ true := by
  rw [comp,bit,Nat.one_shiftLeft,Nat.testBit_xor,Nat.testBit_two_pow_sub_one]
  simp [lt]

lemma testBitBit (a b : Nat) : (bit a).testBit b = true ↔ a = b := by
  rw [bit,Nat.one_shiftLeft,Nat.testBit_two_pow,decide_eq_true_eq]

lemma rowHit (lit : Nat → Nat → Nat) {s i : Nat} (a : Nat) (hi : s.testBit i = true)
    (n : Nat) (lt : i < n) : (rowMask lit s a n).testBit (lit a i) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [rowMask]
    by_cases h : i = n
    · subst n
      rw [if_pos hi]
      exact hasR _ (hasBit _)
    exact hasL _ (ih (by omega))

lemma insideHit (lit : Nat → Nat → Nat) {s a b : Nat}
    (ha : s.testBit a = true) (hb : s.testBit b = true) (ba : b < a)
    (n : Nat) (lt : a < n) : (insideMask lit s n).testBit (lit a b) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [insideMask]
    by_cases e : a = n
    · subst n
      rw [if_pos ha]
      exact hasR _ (rowHit lit _ hb _ ba)
    exact hasL _ (ih (by omega))

lemma insideEdge {s : Nat} {a b : Fin n} (ha : s.testBit a.val = true)
    (hb : s.testBit b.val = true) (ne : a ≠ b) :
    (insideMask edge s n).testBit (edge a b) = true := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [show edge a b = edge b a by simp [edge,min_comm,max_comm]]
    exact insideHit edge hb ha h n b.isLt
  exact insideHit edge ha hb h n a.isLt

lemma insideRed {s : Nat} {a b : Fin n} (ha : s.testBit a.val = true)
    (hb : s.testBit b.val = true) (ne : a ≠ b) :
    (insideMask red s n).testBit (red a b) = true := by
  rcases lt_or_gt_of_ne ne with h|h
  · rw [show red a b = red b a by simp [red,edge,min_comm,max_comm]]
    exact insideHit red hb ha h n b.isLt
  exact insideHit red ha hb h n a.isLt

lemma offBit {s i j : Nat} (inS : s.testBit j = true) (ne : i ≠ j) :
    (omitBit s i).testBit j = true := by
  simp [omitBit,Nat.testBit_xor,Nat.testBit_and,bit,Nat.one_shiftLeft,ne,inS]

lemma omitSmall {s : Nat} (hs : s < 512) (a : Nat) : omitBit s a < 512 := by
  apply lt_of_le_of_lt _ hs
  apply Nat.le_of_testBit
  intro i hi
  by_contra h
  simp [omitBit,Nat.testBit_xor,Nat.testBit_and,Bool.eq_false_iff.mpr h] at hi

lemma offComp {s : Nat} (a : Fin n) (v : Fin n) (h : s.testBit a.val ≠ true) (ne : a ≠ v) :
    (comp n (s ||| bit v)).testBit a.val = true := by
  apply (testComp _ _ _ a.isLt).mpr
  rw [Nat.testBit_or]
  intro t
  have eq := (testBitBit _ _).mp ((Bool.or_eq_true _ _).mp t |>.resolve_left h)
  exact ne (Fin.ext eq.symm)

lemma failPos {v : Nat → Prop} {x y : Nat} (h : ¬ Good v (x,y)) {i : Nat}
    (hi : x.testBit i = true) : ¬ v i := fun e => h (.inl ⟨i,hi,e⟩)

lemma failNeg {v : Nat → Prop} {x y : Nat} (h : ¬ Good v (x,y)) {i : Nat}
    (hi : y.testBit i = true) : v i := by_contra fun e => h (.inr ⟨i,hi,e⟩)

end SlotProof.Geo

/- Upper and lower link degrees, common-neighbour separation and clique exclusions. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) (core : Core H R)

include core

lemma forcedClique {x s : Nat} (bad : ¬ Good (valAt H R high) (x,insideMask edge s n))
    (a b : Fin n) (ha : s.testBit a.val = true) (hb : s.testBit b.val = true) (ne : a ≠ b) :
    H.Adj a b :=
  (edgeLit H R high a b core.size).mp (failNeg bad (insideEdge ha hb ne))

lemma forcedFree {x s : Nat} (bad : ¬ Good (valAt H R high) (insideMask red s n,x))
    (a b : Fin n) (ha : s.testBit a.val = true) (hb : s.testBit b.val = true) :
    ¬ R.Adj a b := fun e =>
  failPos bad (insideRed ha hb e.ne) ((redLit H R high a b core.size).mpr e)

private lemma excludeFour (a b c d : Fin n)
    (ab : a.val < b.val) (bc : b.val < c.val) (cd : c.val < d.val) :
    Good (valAt H R high) (0,insideMask edge (bit a ||| bit b ||| bit c ||| bit d) n) := by
  by_contra bad
  let T : Finset (Fin n) := {a,b,c,d}
  have mark (i : Fin n) (m : i ∈ T) :
      (bit a.val ||| bit b.val ||| bit c.val ||| bit d.val).testBit i.val = true := by
    simp only [T,mem_insert,mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact hasL _ (hasL _ (hasL _ (hasBit _)))
    · exact hasL _ (hasL _ (hasR _ (hasBit _)))
    · exact hasL _ (hasR _ (hasBit _))
    exact hasR _ (hasBit _)
  apply core.nf T
  refine ⟨fun i hi j hj ne => forcedClique H R high core bad i j (mark i hi) (mark j hj) ne,?_⟩
  exact card_eq_four.mpr ⟨a,b,c,d,by omega,by omega,by omega,by omega,by omega,by omega,rfl⟩

private lemma upperClause {s : Nat} (a : Fin n) (count : pop s n + 2 = n) :
    Good (valAt H R high) (0,rowMask edge s a n) := by
  by_contra bad
  have sub : reveal n s ⊆ univ.filter (H.Adj a) := by
    intro i hi
    have lit := rowHit edge a ((revealed s i).mp hi) n i.isLt
    exact mem_filter.mpr ⟨mem_univ _,(edgeLit H R high a i core.size).mp (failNeg bad lit)⟩
  have h := card_le_card sub
  rw [popcount] at h
  have := core.upper a
  omega

private lemma lowerClause {s : Nat} (a : Fin n) (count : pop s n + 2 = n)
    (off : s.testBit a.val = false) :
    Good (valAt H R high) (rowMask edge s a n,0) := by
  by_contra bad
  have sub : insert a (univ.filter (H.Adj a)) ⊆ (reveal n s)ᶜ := by
    intro i hi
    apply mem_compl.mpr
    intro inside
    have bitOn := (revealed s i).mp inside
    rcases mem_insert.mp hi with rfl|adj
    · exact Bool.false_ne_true (off.symm.trans bitOn)
    exact failPos bad (rowHit edge a bitOn n i.isLt)
      ((edgeLit H R high a i core.size).mpr (mem_filter.mp adj).2)
  have h := card_le_card sub
  rw [card_insert_of_notMem (by simp),card_compl,Fintype.card_fin,popcount] at h
  have := core.lower a
  omega

private lemma separatedClause (s : Nat) (a : Fin n) :
    Good (valAt H R high) (rowMask edge (comp n (s ||| bit a)) a n,insideMask edge s n) := by
  by_contra bad
  have on (i) (e : H.Adj a i) : s.testBit i.val = true := by
    by_contra off
    have yes := offComp i a off e.ne.symm
    exact failPos bad (rowHit edge a yes n i.isLt) ((edgeLit H R high a i core.size).mpr e)
  obtain ⟨i,j,ai,aj,ne,no⟩ := core.sep a
  exact no (forcedClique H R high core bad i j (on i ai) (on j aj) ne)

lemma ordinaryStar (s p a b c d t : Nat) (ht : t ≤ 5) :
    Good (valAt H R high) (starCase n s p a b c d t) := by
  interval_cases t <;> rw [starCase] <;> split
  · rename_i guard
    let i : Fin n := ⟨a,by omega⟩
    let j : Fin n := ⟨b,by omega⟩
    by_cases h : R.Adj i j
    · exact .inl ⟨edge a b,hasBit _,(edgeLit H R high i j core.size).mpr (core.sub h)⟩
    exact .inr ⟨red a b,hasBit _,mt (redLit H R high i j core.size).mp h⟩
  · exact trivialCl _
  · rename_i guard
    let i : Fin n := ⟨a,by omega⟩
    let j : Fin n := ⟨b,by omega⟩
    let l : Fin n := ⟨s,by omega⟩
    by_cases ij : R.Adj i j
    · by_cases il : R.Adj i l
      · have no : ¬ R.Adj j l := fun e => core.tf _ (is3Clique_triple_iff.mpr ⟨ij,il,e⟩)
        exact .inr ⟨red b s,hasR _ (hasBit _),mt (redLit H R high j l core.size).mp no⟩
      exact .inr ⟨red a s,hasL _ (hasR _ (hasBit _)),mt (redLit H R high i l core.size).mp il⟩
    exact .inr ⟨red a b,hasL _ (hasL _ (hasBit _)),mt (redLit H R high i j core.size).mp ij⟩
  · exact trivialCl _
  · rename_i h
    exact excludeFour H R high core ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩
      h.1 h.2.1 h.2.2.1
  · exact trivialCl _
  · rename_i h
    exact upperClause H R high core ⟨p,h.1⟩ h.2
  · exact trivialCl _
  · rename_i h
    exact lowerClause H R high core ⟨p,h.1⟩ h.2.1 h.2.2
  · exact trivialCl _
  · rename_i h
    exact separatedClause H R high core s ⟨p,h⟩
  exact trivialCl _

end SlotProof.Geo

/- The remaining ordinary clauses track masks containing a missed link constraint. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

private lemma tooSmall {s : Nat} (h : s = 0 ∨ s = bit s.log2) : ¬ Missing H R s := by
  rintro ⟨T,unmet,inc⟩
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < T.card from lt_of_lt_of_le (by decide) unmet.1)
  obtain ⟨b,hb,ne⟩ := exists_mem_ne unmet.1 a
  have one := inc a ha
  have two := inc b hb
  rcases h with empty|single
  · simp [empty] at one
  have unique (i : Nat) (hi : s.testBit i = true) : s.log2 = i := by
    rw [single] at hi
    exact (testBitBit _ _).mp hi
  exact ne (Fin.ext ((unique _ two).symm.trans (unique _ one)))

private lemma shrink {s : Nat} (a b : Fin n) (ne : a ≠ b) (m : Missing H R s) :
    Missing H R (omitBit s a) ∨ Missing H R (omitBit s b) ∨ H.Adj a b ∧ ¬ R.Adj a b := by
  obtain ⟨T,unmet,inc⟩ := m
  have remove (d : Fin n) (hd : d ∉ T) : Missing H R (omitBit s d) := by
    refine ⟨T,unmet,fun u hu => offBit (inc u hu) ?_⟩
    intro e
    exact hd ((Fin.ext e).symm ▸ hu)
  by_cases ha : a ∈ T
  · by_cases hb : b ∈ T
    · exact .inr (.inr ⟨unmet.2.1 ha hb ne,unmet.2.2.2 a ha b hb⟩)
    exact .inr (.inl (remove b hb))
  exact .inl (remove a ha)

variable (core : Core H R)
include core

private lemma clauseMax {s : Nat} (hs : s < 512) (a : Fin n) :
    Good (valAt H R high) (0,bit (lost s) ||| rowMask edge s a n) := by
  by_cases m : Missing H R s
  · obtain ⟨T,unmet,inc⟩ := m
    obtain ⟨b,hb,no⟩ := unmet.2.2.1 a
    exact Or.inr ⟨edge a b,hasR _ (rowHit edge a (inc b hb) n b.isLt),
      fun h => no ((edgeLit H R high a b core.size).mp h)⟩
  exact Or.inr ⟨lost s,hasL _ (hasBit _),fun h => m ((lostLit H R high s hs).mp h)⟩

private lemma clausePair {s : Nat} (hs : s < 512) (a b : Fin n) (ne : a ≠ b) :
    Good (valAt H R high) (bit (edge a b) ||| bit (lost (omitBit s a)) |||
      bit (lost (omitBit s b)),bit (lost s)) ∧
    Good (valAt H R high) (bit (lost (omitBit s a)) ||| bit (lost (omitBit s b)),
      bit (lost s) ||| bit (red a b)) := by
  by_cases m : Missing H R s
  · rcases shrink H R a b ne m with sa|sb|⟨ab,no⟩
    · have val := (lostLit H R high _ (omitSmall hs a)).mpr sa
      exact ⟨.inl ⟨_,hasL _ (hasR _ (hasBit _)),val⟩,.inl ⟨_,hasL _ (hasBit _),val⟩⟩
    · have val := (lostLit H R high _ (omitSmall hs b)).mpr sb
      exact ⟨.inl ⟨_,hasR _ (hasBit _),val⟩,.inl ⟨_,hasR _ (hasBit _),val⟩⟩
    exact ⟨.inl ⟨edge a b,hasL _ (hasL _ (hasBit _)),(edgeLit H R high a b core.size).mpr ab⟩,
      .inr ⟨red a b,hasR _ (hasBit _),fun h => no ((redLit H R high a b core.size).mp h)⟩⟩
  have no := mt (lostLit H R high s hs).mp m
  exact ⟨.inr ⟨_,hasBit _,no⟩,.inr ⟨_,hasL _ (hasBit _),no⟩⟩

private lemma clauseHard {s : Nat} (hs : s < 512) :
    Good (valAt H R high) (bit (lost s) ||| insideMask red (comp n s) n,0) := by
  by_contra bad
  let S := reveal n (comp n s)
  have safe (i) (hi : i ∈ S) (j) (hj : j ∈ S) : ¬ R.Adj i j := by
    intro e
    have lit := insideRed ((revealed _ i).mp hi) ((revealed _ j).mp hj) e.ne
    exact failPos bad (hasR _ lit) ((redLit H R high i j core.size).mpr e)
  obtain ⟨T,unmet,dis⟩ := core.hard S safe
  apply failPos bad (hasL _ (hasBit _))
  apply (lostLit H R high s hs).mpr
  refine ⟨T,unmet,?_⟩
  intro i hi
  by_contra h
  have inside : i ∈ S := (revealed _ _).mpr ((testComp n s _ i.isLt).mpr h)
  exact Finset.disjoint_left.mp dis inside hi

private lemma allStar {s : Nat} (hs : s < 512) (p a b c d t : Nat) :
    Good (valAt H R high) (starCase n s p a b c d t) := by
  by_cases low : t ≤ 5
  · exact ordinaryStar H R high core s p a b c d t low
  by_cases highTag : 11 ≤ t
  · obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le highTag
    rw [Nat.add_comm]
    exact trivialCl _
  interval_cases t <;> rw [starCase]
  · split
    · rename_i h
      exact .inr ⟨lost s,hasBit _,mt (lostLit H R high s hs).mp (tooSmall H R h)⟩
    exact trivialCl _
  · split
    · rename_i h
      exact clauseMax H R high core hs ⟨p,h⟩
    exact trivialCl _
  · split
    · rename_i h
      exact (clausePair H R high core hs ⟨a,by omega⟩ ⟨b,h.2⟩ (fun e => h.1.ne (congrArg Fin.val e))).1
    exact trivialCl _
  · split
    · rename_i h
      exact (clausePair H R high core hs ⟨a,by omega⟩ ⟨b,h.2⟩ (fun e => h.1.ne (congrArg Fin.val e))).2
    exact trivialCl _
  exact clauseHard H R high core hs

theorem commonGood (code : Nat) : Good (valAt H R high) (common n code) := by
  unfold common
  exact allStar H R high core (Nat.mod_lt _ (by decide)) _ _ _ _ _ _

end SlotProof.Geo

/- Encoding of the five finite rooted exclusions. -/
namespace SlotProof.Geo

def joinMask (x y : Cl) : Cl := (x.1 ||| y.1,x.2 ||| y.2)

def fourBits (a b c t : Nat) : Nat := bit a ||| bit b ||| bit c ||| bit t

def prescribed (n v a b c t : Nat) : Cl :=
  let B := fourBits a b c t
  let incident := (rowMask edge (comp n (B ||| bit v)) v n,rowMask edge B v n)
  let avoid := bit (edge a t) ||| bit (edge b t) ||| bit (edge c t) |||
    (if c = a then 0 else bit (edge b c))
  joinMask incident (avoid,bit (edge a b))

def useMask (n v s : Nat) : Cl :=
  (insideMask red s n ||| bit (lost (comp n (s ||| bit v))),0)

def fits (n v s : Nat) : Prop :=
  s.testBit v = false ∧ comp n (s ||| bit v) < 512

instance decFits (n v s : Nat) : Decidable (fits n v s) := by unfold fits; infer_instance

def rootCases (n v a b c t B x y z : Nat) : Nat → Cl
  | 0 => if c = a ∧ (x &&& B) = bit a ∧ (y &&& B) = bit b then
      (bit (red a b),0) else (1,1)
  | 1 => if c ≠ a ∧ (x &&& B) = bit a ∧ (y &&& B) = (bit b ||| bit c) ∧
        fits n v z ∧ (z &&& B) = (bit a ||| bit t) then
      joinMask (bit (red a b) ||| bit (edge a c),0) (useMask n v z) else (1,1)
  | 2 => if c ≠ a ∧ (x &&& B) = bit a ∧ (y &&& B) = (bit b ||| bit c) then
      (bit (red a b),bit (edge a c) ||| bit (red a c)) else (1,1)
  | 3 => if c ≠ a ∧ (x &&& B) = bit b ∧ (y &&& B) = bit c then
      (bit (hi v),bit (edge a c)) else (1,1)
  | 4 => if c ≠ a ∧ x.testBit b = false ∧ x.testBit t = false ∧
        y.testBit a = false ∧ y.testBit t = false ∧ fits n v z ∧ z.testBit t = false ∧
        z.testBit c = true ∧ (z.testBit a = true ∨ z.testBit b = true) then
      joinMask (bit (red a b) ||| bit (edge a c) ||| bit (hi v),0) (useMask n v z)
      else (1,1)
  | _ => (1,1)

def pairTest (n v a b c t x y z kind : Nat) : Cl :=
  if v < n ∧ a < n ∧ b < n ∧ c < n ∧ t < n ∧
    a ≠ v ∧ b ≠ v ∧ c ≠ v ∧ t ≠ v ∧
    a ≠ b ∧ b ≠ c ∧ a ≠ t ∧ b ≠ t ∧ c ≠ t ∧ fits n v x ∧ fits n v y then
    joinMask (prescribed n v a b c t)
      (joinMask (useMask n v x) (joinMask (useMask n v y)
        (rootCases n v a b c t (fourBits a b c t) x y z kind)))
  else (1,1)

def pairClause (n key : Nat) : Cl :=
  pairTest n (key%16) (key/16%16) (key/256%16) (key/4096%16) (key/65536%16)
    (key/1048576%512) (key/536870912%512) (key/274877906944%512) (key/140737488355328)

end SlotProof.Geo

/- Recover projections and their common-neighbour graph from a failed clause. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat}

lemma splitBad {v : Nat → Prop} {x y : Cl} (h : ¬ Good v (joinMask x y)) :
    ¬ Good v x ∧ ¬ Good v y := by
  constructor
  · rintro (⟨i,hb,yes⟩|⟨i,hb,no⟩)
    · exact h (.inl ⟨i,hasL _ hb,yes⟩)
    exact h (.inr ⟨i,hasL _ hb,no⟩)
  rintro (⟨i,hb,yes⟩|⟨i,hb,no⟩)
  · exact h (.inl ⟨i,hasR _ hb,yes⟩)
  exact h (.inr ⟨i,hasR _ hb,no⟩)

lemma revealBit (a : Fin n) : reveal n (bit a) = {a} := by
  ext j
  rw [revealed,testBitBit,mem_singleton]
  exact ⟨fun h => Fin.ext h.symm,fun h => congrArg Fin.val h.symm⟩

lemma revealOr (n x y : Nat) :
    reveal n (x ||| y) = reveal n x ∪ reveal n y := by
  ext i
  simp [Nat.testBit_or]

lemma revealAnd (n x y : Nat) :
    reveal n (x &&& y) = reveal n x ∩ reveal n y := by
  ext i
  simp [Nat.testBit_and]

lemma revealPair (a b : Fin n) : reveal n (bit a ||| bit b) = {a,b} := by
  rw [revealOr,revealBit,revealBit]
  simp

lemma revealFour (a b c t : Fin n) :
    reveal n (fourBits a b c t) = {a,b,c,t} := by
  simp only [fourBits,revealOr,revealBit]
  ext i
  simp

variable (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) (core : Core H R)
include core

lemma maskChoice (v : Fin n) (s : Nat) (ok : fits n v s)
    (bad : ¬ Good (valAt H R high) (useMask n v s)) :
    Choice H R v (reveal n s ∩ univ.filter (H.Adj v)) := by
  refine ⟨reveal n s,by simp [ok.1],?_,?_,rfl⟩
  · intro a ha b hb e
    have lit := insideRed ((revealed _ a).mp ha) ((revealed _ b).mp hb) e.ne
    exact failPos bad (hasL _ lit) ((redLit H R high a b core.size).mpr e)
  intro T unmet out
  by_contra miss
  apply failPos bad (hasR _ (hasBit _))
  apply (lostLit H R high _ ok.2).mpr
  refine ⟨T,unmet,?_⟩
  intro a ha
  apply offComp a v _ (fun e => out (e ▸ ha))
  exact fun yes => miss ⟨a,mem_inter.mpr ⟨(revealed s a).mpr yes,ha⟩⟩

lemma maskExact (v : Fin n) (B s target : Nat)
    (nei : univ.filter (H.Adj v) = reveal n B) (ok : fits n v s)
    (bad : ¬ Good (valAt H R high) (useMask n v s)) (proj : (s &&& B) = target) :
    Choice H R v (reveal n target) := by
  rw [← proj,revealAnd,← nei]
  exact maskChoice H R high core v s ok bad

lemma knowNeighbours (v : Fin n) (B : Nat)
    (bad : ¬ Good (valAt H R high)
      (rowMask edge (comp n (B ||| bit v)) v n,rowMask edge B v n)) :
    univ.filter (H.Adj v) = reveal n B := by
  ext i
  rw [mem_filter,and_iff_right (mem_univ _),revealed]
  constructor
  · intro e
    by_contra miss
    have hit := rowHit edge v (offComp i v miss e.ne.symm) n i.isLt
    exact failPos bad hit ((edgeLit H R high v i core.size).mpr e)
  intro yes
  exact (edgeLit H R high v i core.size).mp (failNeg bad (rowHit edge v yes n i.isLt))

def Consequences (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)
    (v a b c t : Fin n) : Prop :=
    let pick := Choice H R v
    ((H.Adj a c → R.Adj a c) → pick {a} → (c = a → pick {b}) →
      (c ≠ a → pick {b,c}) → (c ≠ a → ¬ H.Adj a c → pick {a,t}) → False) ∧
    (c ≠ a → ¬ high v → H.Adj a c → pick {b} → pick {c} → False) ∧
    (c ≠ a → ¬ high v → ¬ H.Adj a c → ¬ R.Adj a b →
      (∃ L ⊆ ({a,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({b,c} : Finset (Fin n)), pick L) →
      (∃ L ⊆ ({a,b,c} : Finset (Fin n)), pick L ∧ c ∈ L ∧ (a ∈ L ∨ b ∈ L)) → False)

lemma force (rules : PairRules H R high) (v a b c t : Fin n)
    (ab : a ≠ b) (bc : b ≠ c) (at' : a ≠ t) (bt : b ≠ t) (ct : c ≠ t)
    (bad : ¬ Good (valAt H R high) (prescribed n v a b c t)) :
    univ.filter (H.Adj v) = reveal n (fourBits a b c t) ∧ Consequences H R high v a b c t := by
  unfold prescribed at bad
  obtain ⟨incident,edges⟩ := splitBad bad
  have eq := knowNeighbours H R high core v (fourBits a b c t) incident
  refine ⟨eq,?_⟩
  apply rules v a b c t
  · rw [eq,revealFour]
    by_cases ca : c = a
    · left
      subst c
      exact ⟨by ext i; simp; tauto,rfl⟩
    right
    exact ⟨rfl,card_eq_four.mpr ⟨a,b,c,t,ab,Ne.symm ca,at',bc,bt,ct,rfl⟩,ca⟩
  · exact (edgeLit H R high a b core.size).mp (failNeg edges (hasBit _))
  · intro ne e
    have ne' : c.val ≠ a.val := fun h => ne (Fin.ext h)
    apply failPos edges _ ((edgeLit H R high b c core.size).mpr e)
    apply hasR
    rw [if_neg ne']
    exact hasBit _
  · exact fun e => failPos edges (hasL _ (hasL _ (hasL _ (hasBit _))))
      ((edgeLit H R high a t core.size).mpr e)
  · exact fun e => failPos edges (hasL _ (hasL _ (hasR _ (hasBit _))))
      ((edgeLit H R high b t core.size).mpr e)
  exact fun e => failPos edges (hasL _ (hasR _ (hasBit _))) ((edgeLit H R high c t core.size).mpr e)

end SlotProof.Geo

/- Entailment of the five rooted pair clauses from the graph rules. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} (H R : SimpleGraph (Fin n)) (high : Fin n → Prop) (core : Core H R)
include core

private lemma sideSets (v a b c t : Fin n) (x y z : Nat)
    (eq : univ.filter (H.Adj v) = {a,b,c,t})
    (fx : fits n v x) (fy : fits n v y) (fz : fits n v z)
    (hx : ¬ Good (valAt H R high) (useMask n v x))
    (hy : ¬ Good (valAt H R high) (useMask n v y))
    (hz : ¬ Good (valAt H R high) (useMask n v z))
    (xb : x.testBit b.val = false) (xt : x.testBit t.val = false)
    (ya : y.testBit a.val = false) (yt : y.testBit t.val = false)
    (zt : z.testBit t.val = false) (zc : z.testBit c.val = true)
    (zor : z.testBit a.val = true ∨ z.testBit b.val = true) :
    (∃ L ⊆ ({a,c} : Finset (Fin n)), Choice H R v L) ∧
    (∃ L ⊆ ({b,c} : Finset (Fin n)), Choice H R v L) ∧
    (∃ L ⊆ ({a,b,c} : Finset (Fin n)), Choice H R v L ∧ c ∈ L ∧ (a ∈ L ∨ b ∈ L)) := by
  have X := maskChoice H R high core v x fx hx
  have Y := maskChoice H R high core v y fy hy
  have Z := maskChoice H R high core v z fz hz
  rw [eq] at X Y Z
  refine ⟨⟨_,?_,X⟩,⟨_,?_,Y⟩,⟨_,?_,Z,?_,?_⟩⟩
  · intro i hi
    obtain ⟨m,h⟩ := mem_inter.mp hi
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · simp [xb] at m
    · exact .inr rfl
    simp [xt] at m
  · intro i hi
    obtain ⟨m,h⟩ := mem_inter.mp hi
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases h with rfl|rfl|rfl|rfl
    · simp [ya] at m
    · exact .inl rfl
    · exact .inr rfl
    simp [yt] at m
  · intro i hi
    obtain ⟨m,h⟩ := mem_inter.mp hi
    simp only [mem_insert,mem_singleton] at h ⊢
    rcases h with rfl|rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    simp [zt] at m
  · simp [zc]
  simpa using zor

private lemma roots (v a b c t : Fin n) (x y z kind : Nat)
    (eq : univ.filter (H.Adj v) = reveal n (fourBits a b c t))
    (fx : fits n v x) (fy : fits n v y)
    (hx : ¬ Good (valAt H R high) (useMask n v x))
    (hy : ¬ Good (valAt H R high) (useMask n v y))
    (facts : Consequences H R high v a b c t) :
    Good (valAt H R high) (rootCases n v a b c t (fourBits a b c t) x y z kind) := by
  have one (s : Nat) (i : Fin n) (fs : fits n v s)
      (hs : ¬ Good (valAt H R high) (useMask n v s))
      (proj : (s &&& fourBits a b c t) = bit i) : Choice H R v {i} := by
    rw [← revealBit i]
    exact maskExact H R high core v _ _ _ eq fs hs proj
  have two (s : Nat) (i j : Fin n) (fs : fits n v s)
      (hs : ¬ Good (valAt H R high) (useMask n v s))
      (proj : (s &&& fourBits a b c t) = (bit i ||| bit j)) : Choice H R v {i,j} := by
    rw [← revealPair i j]
    exact maskExact H R high core v _ _ _ eq fs hs proj
  match kind with
  | 0 =>
    rw [rootCases]
    split
    · rename_i h
      obtain ⟨ca,px,py⟩ := h
      have e : c = a := Fin.ext ca
      apply False.elim
      exact facts.1 (fun ac => (ac.ne e.symm).elim) (one x a fx hx px)
        (fun _ => one y b fy hy py) (fun ne => (ne e).elim) (fun ne => (ne e).elim)
    exact trivialCl _
  | 1 =>
    rw [rootCases]
    split
    · rename_i h
      obtain ⟨ca,px,py,fz,pz⟩ := h
      have ne : c ≠ a := fun e => ca (congrArg Fin.val e)
      by_contra bad
      obtain ⟨fix,hz⟩ := splitBad bad
      have no : ¬ H.Adj a c := fun e =>
        failPos fix (hasR _ (hasBit _)) ((edgeLit H R high a c core.size).mpr e)
      exact facts.1 (fun e => (no e).elim) (one x a fx hx px) (fun e => (ne e).elim)
        (fun _ => two y b c fy hy py) (fun _ _ => two z a t fz hz pz)
    exact trivialCl _
  | 2 =>
    rw [rootCases]
    split
    · rename_i h
      obtain ⟨ca,px,py⟩ := h
      have ne : c ≠ a := fun e => ca (congrArg Fin.val e)
      by_contra bad
      have ac := (edgeLit H R high a c core.size).mp (failNeg bad (hasL _ (hasBit _)))
      have r := (redLit H R high a c core.size).mp (failNeg bad (hasR _ (hasBit _)))
      exact facts.1 (fun _ => r) (one x a fx hx px) (fun e => (ne e).elim)
        (fun _ => two y b c fy hy py) (fun _ miss => (miss ac).elim)
    exact trivialCl _
  | 3 =>
    rw [rootCases]
    split
    · rename_i h
      obtain ⟨ca,px,py⟩ := h
      by_contra bad
      have ne : c ≠ a := fun e => ca (congrArg Fin.val e)
      have ac := (edgeLit H R high a c core.size).mp (failNeg bad (hasBit _))
      have low := mt (highLit H R high v).mpr (failPos bad (hasBit _))
      exact facts.2.1 ne low ac (one x b fx hx px) (one y c fy hy py)
    exact trivialCl _
  | 4 =>
    rw [rootCases]
    split
    · rename_i h
      obtain ⟨ca,xb,xt,ya,yt,fz,zt,zc,zor⟩ := h
      have ne : c ≠ a := fun e => ca (congrArg Fin.val e)
      by_contra bad
      obtain ⟨fix,hz⟩ := splitBad bad
      have low := mt (highLit H R high v).mpr (failPos fix (hasR _ (hasBit _)))
      have ac := mt (edgeLit H R high a c core.size).mpr (failPos fix (hasL _ (hasR _ (hasBit _))))
      have ab := mt (redLit H R high a b core.size).mpr (failPos fix (hasL _ (hasL _ (hasBit _))))
      rw [revealFour] at eq
      obtain ⟨p,q,r⟩ := sideSets H R high core v a b c t x y z eq fx fy fz hx hy hz xb xt ya yt zt zc zor
      exact facts.2.2 ne low ac ab p q r
    exact trivialCl _
  | _ + 5 => exact trivialCl _

lemma pairTestGood (rules : PairRules H R high) (v a b c t x y z kind : Nat) :
    Good (valAt H R high) (pairTest n v a b c t x y z kind) := by
  rw [pairTest]
  split
  · rename_i h
    obtain ⟨vn,an,bn,cn,tn,_,_,_,_,ab,bc,at',bt,ct,fx,fy⟩ := h
    by_contra bad
    obtain ⟨fixed,others⟩ := splitBad bad
    obtain ⟨hx,others⟩ := splitBad others
    obtain ⟨hy,hz⟩ := splitBad others
    obtain ⟨eq,facts⟩ := force H R high core rules ⟨v,vn⟩ ⟨a,an⟩ ⟨b,bn⟩ ⟨c,cn⟩ ⟨t,tn⟩
      (fun e => ab (congrArg Fin.val e)) (fun e => bc (congrArg Fin.val e))
      (fun e => at' (congrArg Fin.val e)) (fun e => bt (congrArg Fin.val e))
      (fun e => ct (congrArg Fin.val e)) fixed
    exact hz (roots H R high core _ _ _ _ _ x y z kind eq fx fy hx hy facts)
  exact trivialCl _

theorem pairGood (rules : PairRules H R high) (key : Nat) :
    Good (valAt H R high) (pairClause n key) := by
  rw [pairClause]
  exact pairTestGood H R high core rules _ _ _ _ _ _ _ _ _

end SlotProof.Geo

/- Normalized hypotheses for the local link checks. -/

namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} [NeZero n]

def hit (H : SimpleGraph (Fin n)) (a b : Nat) : Prop :=
  H.Adj (Fin.ofNat n a) (Fin.ofNat n b)

noncomputable def ext (H : SimpleGraph (Fin n)) (k a : Nat) : Nat :=
  (univ.filter fun i : Fin n => k ≤ i.val ∧ H.Adj (Fin.ofNat n a) i).card
noncomputable def outer (H : SimpleGraph (Fin n)) (k : Nat) : Nat :=
  (univ.filter fun e : Fin n × Fin n =>
    k ≤ e.1.val ∧ e.1.val < e.2.val ∧ H.Adj e.1 e.2).card

noncomputable def score (H : SimpleGraph (Fin n)) (r i : Nat) : Nat :=
  let z := fun a => if hit H a i then 1 else 0
  if r = 1 then 4*z 2 + 2*z 3 + z 1
  else if r = 2 then 2*z 2 + z 3
  else if r = 3 then z 2
  else 4*z 1 + 2*z 2 + z 3

def ordered (H : SimpleGraph (Fin n)) (r start finish : Nat) : Prop :=
  ∀ i : Nat, start ≤ i → i+1 < finish → score H r i ≤ score H r (i+1)

def book (H : SimpleGraph (Fin n)) : Prop :=
  hit H 0 1 ∧ hit H 0 2 ∧ hit H 0 3 ∧ hit H 1 2 ∧ hit H 1 3 ∧ ¬ hit H 2 3

def LabelA (H : SimpleGraph (Fin n)) (a b c : Nat) : Prop :=
  hit H 0 1 ∧ hit H 0 2 ∧ hit H 1 2 ∧
  (∀ i : Nat, 3 ≤ i → i < 8 →
    (hit H 0 i ↔ i < 3+a) ∧ (hit H 1 i ↔ 3+a ≤ i ∧ i < 3+a+b) ∧
    (hit H 2 i ↔ 3+a+b ≤ i ∧ i < 3+a+b+c)) ∧
  (∀ x y z w : Fin n, z ≠ w → H.Adj x y → H.Adj x z → H.Adj y z →
    H.Adj x w → H.Adj y w → False) ∧
  10 ≤ outer H 3 + a + b + c

def LabelB (H : SimpleGraph (Fin n)) (i : Nat) : Prop :=
  book H ∧
  (∀ j : Nat, 4 ≤ j → j < 8 → (hit H 0 j ↔
    (i = 2 ∧ j < 6) ∨ (3 ≤ i ∧ j = 4))) ∧
  (3 ≤ i → (∀ j : Nat, 4 ≤ j → j < 8 →
    (hit H 1 j ↔ j = i+1)) ∧ 2 ≤ ext H 4 2) ∧
  (i = 1 → ordered H 1 4 8) ∧
  (i = 2 → ordered H 2 4 6 ∧ ordered H 2 6 8) ∧
  (3 ≤ i → ordered H 3 (i+2) 8)

def LabelC (H : SimpleGraph (Fin n)) (high : Fin n → Prop) (y c d f : Nat) : Prop :=
  book H ∧ (∀ j : Nat, 4 ≤ j → j < 9 → (hit H 0 j ↔ j = 8)) ∧
  ext H 4 1 = y ∧ ext H 4 2 = c ∧ ext H 4 3 = d ∧ outer H 4 = f ∧
  ordered H 4 4 8 ∧ ¬ high 0 ∧
  (6+y+c+d+f = 13 → ∀ i j, high i → high j → i = j) ∧
  (y ≤ 1 → c ≤ 1 → d ≤ 1 → ¬ ∃ l : Fin n → Prop,
    ∀ i j : Fin n, 4 ≤ i.val → 4 ≤ j.val → H.Adj i j → (l i ↔ ¬l j))
end SlotProof.Geo

/- Numeric clauses justified by the labelled link assumptions. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical

/-- Family 0 fixes a triangle with no book. Family 1 fixes an eight-slot
book. Family 2 fixes a nine-slot book and the exterior contact counts. -/
structure Frame where
  family : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Frame.size (f : Frame) : Nat := if f.family = 2 then 9 else 8

variable {n : Nat} [NeZero n] (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

def Recorded (f : Frame) : Prop :=
  if f.family = 0 then LabelA H f.a f.b f.c
  else if f.family = 1 then LabelB H f.a
  else LabelC H high f.a f.b f.c f.d

def pin (f : Frame) (a b : Nat) : Option Bool :=
  if f.family = 0 then
    if b < 3 then some true
    else if a = 0 then some (decide (b < 3+f.a))
    else if a = 1 then some (decide (3+f.a ≤ b ∧ b < 3+f.a+f.b))
    else if a = 2 then some (decide (3+f.a+f.b ≤ b ∧ b < 3+f.a+f.b+f.c))
    else none
  else if b < 4 then some (decide (a ≠ 2))
  else if f.family = 1 then
    if a = 0 then some (decide ((f.a = 2 ∧ b < 6) ∨ (3 ≤ f.a ∧ b = 4)))
    else if a = 1 ∧ 3 ≤ f.a then some (decide (b = f.a+1)) else none
  else if a = 0 then some (decide (b = 8)) else none

lemma pin_ok (f : Frame) (sz : n = f.size) (rec : Recorded H high f)
    (a b : Nat) (ab : a < b) (bn : b < n) (t : Bool) (h : pin f a b = some t) :
    hit H a b ↔ t = true := by
  by_cases fa : f.family = 0
  · have nn : n = 8 := by simp [sz,Frame.size,fa]
    simp only [Recorded,fa,if_true] at rec
    obtain ⟨u,v,w,hi,_⟩ := rec
    simp only [pin,fa,if_true] at h
    by_cases small : b < 3
    · simp only [if_pos small,Option.some.injEq] at h
      subst t
      have eq : (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 1 ∧ b = 2) := by omega
      rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [u,v,w]
    have out := hi b (by omega) (by omega)
    rw [if_neg small] at h
    split at h
    · obtain rfl := ‹a = 0›
      simpa [← Option.some.inj h] using out.1
    split at h
    · obtain rfl := ‹a = 1›
      simpa [← Option.some.inj h] using out.2.1
    split at h
    · obtain rfl := ‹a = 2›
      simpa [← Option.some.inj h] using out.2.2
    contradiction
  simp only [Recorded,if_neg fa] at rec
  simp only [pin,if_neg fa] at h
  by_cases small : b < 4
  · have bk : book H := by split at rec <;> exact rec.1
    simp only [if_pos small,Option.some.injEq] at h
    subst t
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := bk
    have lim : a < 4 := by omega
    interval_cases a <;> interval_cases b <;> first | omega | simp [h1,h2,h3,h4,h5,h6]
  rw [if_neg small] at h
  by_cases fb : f.family = 1
  · have nn : n = 8 := by simp [sz,Frame.size,fb]
    rw [if_pos fb] at rec h
    split at h
    · obtain rfl := ‹a = 0›
      simpa [← Option.some.inj h] using rec.2.1 b (by omega) (by omega)
    split at h
    · obtain ⟨rfl,le⟩ := ‹a = 1 ∧ 3 ≤ f.a›
      simpa [← Option.some.inj h] using (rec.2.2.1 le).1 b (by omega) (by omega)
    contradiction
  rw [if_neg fb] at rec h
  have nn : n ≤ 9 := by unfold Frame.size at sz; split at sz <;> omega
  split at h
  · obtain rfl := ‹a = 0›
    simpa [← Option.some.inj h] using rec.2.1 b (by omega) (by omega)
  contradiction

def budgetClause {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (lit : α → Nat) (low up M : Nat) : Cl :=
  if (univ.filter fun i => p i ∧ (M.testBit (lit i)) = false).card < low then (M,0)
  else if up < (univ.filter fun i => p i ∧ M.testBit (lit i) = true).card then (0,M)
  else (1,1)

lemma budget_ok {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p]
    (lit : α → Nat) (low up M : Nat) (v : Nat → Prop)
    (r : α → Prop) [DecidablePred r] (link : ∀ i, v (lit i) ↔ r i)
    (lo : low ≤ (univ.filter fun i => p i ∧ r i).card)
    (hi : (univ.filter fun i => p i ∧ r i).card ≤ up) :
    Good v (budgetClause p lit low up M) := by
  unfold budgetClause
  split
  · rename_i test
    left
    by_contra! no
    apply test.not_ge
    refine lo.trans (card_le_card ?_)
    intro i h
    obtain ⟨mem,p0,r0⟩ := mem_filter.mp h
    refine mem_filter.mpr ⟨mem,p0,?_⟩
    cases b : M.testBit (lit i)
    · rfl
    exact (no _ b ((link i).mpr r0)).elim
  split
  · rename_i test
    right
    by_contra! no
    apply test.not_ge
    refine le_trans (card_le_card ?_) hi
    intro i h
    obtain ⟨mem,p0,m⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem,p0,(link i).mp (no _ m)⟩
  exact trivialCl _

def outsideClause (n k low up M : Nat) : Cl :=
  budgetClause (fun e : Fin n × Fin n => k ≤ e.1.val ∧ e.1.val < e.2.val)
    (fun e => edge e.1 e.2) low up M

def spokeClause (n : Nat) [NeZero n] (a low up M : Nat) : Cl :=
  budgetClause (fun i : Fin n => 4 ≤ i.val)
    (fun i => edge (Fin.ofNat n a).val i.val) low up M

omit [NeZero n] in
lemma outside_ok (size : n = 8 ∨ n = 9) (k low up M : Nat)
    (lo : low ≤ outer H k) (hu : outer H k ≤ up) :
    Good (valAt H R high) (outsideClause n k low up M) := by
  have desc : outer H k =
      (univ.filter fun e : Fin n × Fin n =>
       (k ≤ e.1.val ∧ e.1.val < e.2.val) ∧ H.Adj e.1 e.2).card := by
    simp only [outer,and_assoc]
  rw [desc] at lo hu
  exact budget_ok (fun e : Fin n × Fin n => k ≤ e.1.val ∧ e.1.val < e.2.val)
    (fun e => edge e.1 e.2) low up M _ (fun e => H.Adj e.1 e.2)
    (fun e => edgeLit H R high e.1 e.2 size) lo hu

lemma spoke_ok (size : n = 8 ∨ n = 9) (a low up M : Nat)
    (lo : low ≤ ext H 4 a) (hu : ext H 4 a ≤ up) :
    Good (valAt H R high) (spokeClause n a low up M) :=
  budget_ok (fun i : Fin n => 4 ≤ i.val)
    (fun i => edge (Fin.ofNat n a).val i.val) low up M _ (fun i => H.Adj (Fin.ofNat n a) i)
    (fun i => edgeLit H R high (Fin.ofNat n a) i size) lo hu

end SlotProof.Geo

/- Encoding of the additional clauses for the labelled link proofs. -/
namespace SlotProof.Geo

def weightOf (r x y z : Nat) : Nat :=
  if r = 1 then 4*y + 2*z + x
  else if r = 2 then 2*y + z
  else if r = 3 then y
  else 4*x + 2*y + z

def rank (r i M : Nat) : Nat :=
  weightOf r (if M.testBit (edge 1 i) then 1 else 0)
    (if M.testBit (edge 2 i) then 1 else 0)
    (if M.testBit (edge 3 i) then 1 else 0)

def sortedAt (f : Frame) (r i : Nat) : Bool :=
  if f.family = 1 then
    if f.a = 1 then decide (r = 1 ∧ 4 ≤ i ∧ i+1 < 8)
    else if f.a = 2 then decide (r = 2 ∧ (i = 4 ∨ i = 6))
    else decide (3 ≤ f.a ∧ r = 3 ∧ f.a+2 ≤ i ∧ i+1 < 8)
  else decide (f.family = 2 ∧ r = 4 ∧ 4 ≤ i ∧ i+1 < 8)

def fact (n : Nat) [NeZero n] (f : Frame) (a b c d M N : Nat) : Nat → Cl
  | 0 => if a < b ∧ b < n then
      match pin f a b with
      | some true => (bit (edge a b),0)
      | some false => (0,bit (edge a b))
      | none => (1,1)
    else (1,1)
  | 1 => if f.family = 0 ∧ a < n ∧ b < n ∧ c < n ∧ d < n ∧ c ≠ d then
      (0,bit (edge a b) ||| bit (edge a c) ||| bit (edge a d) |||
        bit (edge b c) ||| bit (edge b d)) else (1,1)
  | 2 => if f.family = 0 then outsideClause n 3 (10 - (f.a+f.b+f.c)) (n*n) M
    else if f.family = 2 then outsideClause n 4 (if b = 0 then f.d else 0) f.d M else (1,1)
  | 3 => if f.family = 1 ∧ 3 ≤ f.a ∧ a = 2 then spokeClause n a 2 n M
    else if f.family = 2 ∧ 1 ≤ a ∧ a ≤ 3 then
      let k := if a = 1 then f.a else if a = 2 then f.b else f.c
      spokeClause n a (if b = 0 then k else 0) k M
    else (1,1)
  | 4 => if f.family = 2 then (0,bit (hi 0)) else (1,1)
  | 5 => if f.family = 2 ∧ 6+f.a+f.b+f.c+f.d = 13 ∧ a < b ∧ b < n then
      (0,bit (hi a) ||| bit (hi b)) else (1,1)
  | 6 => if f.family = 2 ∧ f.a ≤ 1 ∧ f.b ≤ 1 ∧ f.c ≤ 1 ∧
      ∀ i j : Fin n, 4 ≤ i.val → 4 ≤ j.val → i ≠ j →
        N.testBit i.val = N.testBit j.val → M.testBit (edge i.val j.val) = true
      then (M,0) else (1,1)
  | 7 => if sortedAt f a b ∧ b+1 < n ∧
      weightOf a 1 1 1 < rank a b N + rank a (b+1) M then (M,N) else (1,1)
  | _ => (1,1)

def unpack (n : Nat) [NeZero n] (f : Frame) (key : Nat) : Cl :=
  fact n f ((key >>> 4) % 16) ((key >>> 8) % 16) ((key >>> 12) % 16) ((key >>> 16) % 16)
    ((key >>> 20) % (2^81)) (key >>> 101) (key % 16)

def geometry (n : Nat) [NeZero n] (f : Frame) (labels pairs : List Nat) (code : Nat) : Cl :=
  if code < 720896 then common n code
  else if code < 786432 then unpack n f (labels[code - 720896]?.getD 0)
  else pairClause n (pairs[code - 786432]?.getD 0)

end SlotProof.Geo

/- Soundness of the optional symmetry-breaking clauses. -/
namespace SlotProof.Geo
open SimpleGraph
open scoped Classical
variable {n : Nat} [NeZero n] (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

lemma hitLit (size : n = 8 ∨ n = 9) (a b : Nat) (ha : a < n) (hb : b < n) :
    valAt H R high (edge a b) ↔ hit H a b := by
  have h := edgeLit H R high (Fin.ofNat n a) (Fin.ofNat n b) size
  have aa : (Fin.ofNat n a).val = a := Nat.mod_eq_of_lt ha
  have bb : (Fin.ofNat n b).val = b := Nat.mod_eq_of_lt hb
  rw [aa,bb] at h
  exact h

lemma sorted_ok (f : Frame) (rec : Recorded H high f) (r i : Nat)
    (s : sortedAt f r i) : score H r i ≤ score H r (i+1) := by
  by_cases eq : f.family = 1
  · simp only [sortedAt, eq, if_true] at s
    simp only [Recorded, eq, Nat.one_ne_zero,if_false,if_true] at rec
    obtain ⟨_,_,_,f1,f2,f3⟩ := rec
    split at s
    · simp only [decide_eq_true_eq] at s
      obtain ⟨rfl,lb,ub⟩ := s
      exact f1 ‹f.a = 1› i lb ub
    split at s
    · simp only [decide_eq_true_eq] at s
      rcases s with ⟨rfl,rfl|rfl⟩
      · exact (f2 ‹f.a = 2›).1 4 (by decide) (by decide)
      · exact (f2 ‹f.a = 2›).2 6 (by decide) (by decide)
    simp only [decide_eq_true_eq] at s
    obtain ⟨h3,rfl,lb,ub⟩ := s
    exact f3 h3 i lb ub
  simp only [sortedAt, if_neg eq,decide_eq_true_eq] at s
  obtain ⟨hh,rfl,lb,ub⟩ := s
  simp only [Recorded,hh,show (2:Nat) ≠ 0 by decide, show (2:Nat) ≠ 1 by decide,if_false] at rec
  exact rec.2.2.2.2.2.2.1 i lb ub

private lemma mono_weight (r x y z a b c : Nat) (h : x ≤ a) (k : y ≤ b) (l : z ≤ c) :
    weightOf r x y z ≤ weightOf r a b c := by
  unfold weightOf
  split_ifs <;> omega

private lemma joint_weight (r x y z a b c : Nat)
    (h : x+a ≤ 1) (k : y+b ≤ 1) (l : z+c ≤ 1) :
    weightOf r x y z + weightOf r a b c ≤ weightOf r 1 1 1 := by
  unfold weightOf
  split_ifs <;> omega

private lemma score_def (r i : Nat) :
    score H r i = weightOf r (if hit H 1 i then 1 else 0)
      (if hit H 2 i then 1 else 0) (if hit H 3 i then 1 else 0) := rfl

lemma symm_ok (size : n = 8 ∨ n = 9) (f : Frame) (rec : Recorded H high f)
    (r i M N : Nat) (s : sortedAt f r i) (hb : i+1 < n)
    (large : weightOf r 1 1 1 < rank r i N + rank r (i+1) M) :
    Good (valAt H R high) (M,N) := by
  unfold Good
  by_contra! no
  obtain ⟨neg,pos⟩ := no
  have gets (z : Nat) (hz : z < n) :
      (if N.testBit (edge z i) then 1 else 0 : Nat) ≤ (if hit H z i then 1 else 0) := by
    by_cases h : N.testBit (edge z i) = true
    · have h' := (hitLit H R high size z i hz (by omega)).mp (pos _ h)
      simp [h,h']
    simp [h]
  have avoids (z : Nat) (hz : z < n) :
      (if hit H z (i+1) then 1 else 0 : Nat) +
      (if M.testBit (edge z (i+1)) then 1 else 0) ≤ 1 := by
    by_cases h : M.testBit (edge z (i+1)) = true
    · have h' := mt (hitLit H R high size z (i+1) hz hb).mpr (neg _ h)
      simp [h,h']
    simp [h]
    split <;> decide
  have h1 : rank r i N ≤ score H r i := by
    rw [score_def]
    exact mono_weight r _ _ _ _ _ _ (gets 1 (by omega)) (gets 2 (by omega)) (gets 3 (by omega))
  have h2 : score H r (i+1) + rank r (i+1) M ≤ weightOf r 1 1 1 := by
    rw [score_def]
    exact joint_weight r _ _ _ _ _ _ (avoids 1 (by omega)) (avoids 2 (by omega)) (avoids 3 (by omega))
  have := sorted_ok H high f rec r i s
  omega

end SlotProof.Geo

/- Verification of all additional clauses supplied to the resolution checker. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} [NeZero n] (H R : SimpleGraph (Fin n)) (high : Fin n → Prop)

private lemma getC (f : Frame) (rec : Recorded H high f) (h : f.family = 2) :
    LabelC H high f.a f.b f.c f.d := by
  simpa [Recorded,h] using rec

private lemma val_ofNat (a : Nat) (ha : a < n) : (Fin.ofNat n a).val = a :=
  Nat.mod_eq_of_lt ha

set_option maxHeartbeats 1200000 in
lemma fact_ok (size : n = 8 ∨ n = 9) (f : Frame) (sz : n = f.size)
    (rec : Recorded H high f) (a b c d M N k : Nat) :
    Good (valAt H R high) (fact n f a b c d M N k) := by
  unfold fact
  split
  · split
    · obtain ⟨ab,bn⟩ := ‹a < b ∧ b < n›
      have rel := hitLit H R high size a b (by omega) bn
      cases h : pin f a b with
      | none => exact trivialCl _
      | some t =>
        have he := rel.trans (pin_ok H high f sz rec a b ab bn t h)
        cases t
        · exact Or.inr ⟨edge a b,hasBit _,fun z => Bool.false_ne_true (he.mp z)⟩
        · exact Or.inl ⟨edge a b,hasBit _,he.mpr rfl⟩
    exact trivialCl _
  · split
    · rename_i h
      obtain ⟨ff,an,bn,cn,dn,cd⟩ := h
      simp only [Recorded,ff,if_true] at rec
      right
      by_contra! no
      apply rec.2.2.2.2.1 (Fin.ofNat n a) (Fin.ofNat n b) (Fin.ofNat n c) (Fin.ofNat n d)
      · intro eq
        apply cd
        simpa only [val_ofNat c cn,val_ofNat d dn] using congrArg Fin.val eq
      · exact (hitLit H R high size a b an bn).mp (no _ (by simp [Nat.testBit_or,hasBit]))
      · exact (hitLit H R high size a c an cn).mp (no _ (by simp [Nat.testBit_or,hasBit]))
      · exact (hitLit H R high size b c bn cn).mp (no _ (by simp [Nat.testBit_or,hasBit]))
      · exact (hitLit H R high size a d an dn).mp (no _ (by simp [Nat.testBit_or,hasBit]))
      · exact (hitLit H R high size b d bn dn).mp (no _ (by simp [Nat.testBit_or,hasBit]))
    exact trivialCl _
  · split
    · rename_i ff
      simp only [Recorded,ff,if_true] at rec
      apply outside_ok H R high size
      · have lower := rec.2.2.2.2.2
        omega
      · unfold outer
        exact (card_filter_le _ _).trans (by simp)
    split
    · have e := (getC H high f rec ‹f.family = 2›).2.2.2.2.2.1
      apply outside_ok H R high size
      · split <;> omega
      exact e.le
    exact trivialCl _
  · split
    · rename_i h
      obtain ⟨ff,h3,rfl⟩ := h
      simp only [Recorded,ff,Nat.one_ne_zero,if_false,if_true] at rec
      apply spoke_ok H R high size
      · exact (rec.2.2.1 h3).2
      · unfold ext
        exact (card_filter_le _ _).trans (by simp)
    split
    · rename_i h
      obtain ⟨ff,l,u⟩ := h
      obtain ⟨_,_,e1,e2,e3,_⟩ := getC H high f rec ff
      have eq : ext H 4 a = (if a = 1 then f.a else if a = 2 then f.b else f.c) := by
        interval_cases a <;> simp [e1,e2,e3]
      apply spoke_ok H R high size
      · split <;> omega
      exact eq.le
    exact trivialCl _
  · split
    · have z := (getC H high f rec ‹f.family = 2›).2.2.2.2.2.2.2.1
      right
      have rel := highLit H R high 0
      simp only [Fin.val_zero] at rel
      exact ⟨hi 0,hasBit _,mt rel.mp z⟩
    exact trivialCl _
  · split
    · rename_i h
      obtain ⟨ff,eq,ab,bn⟩ := h
      have one := (getC H high f rec ff).2.2.2.2.2.2.2.2.1 eq
      right
      by_contra! no
      have an : a < n := by omega
      have h1 := highLit H R high (Fin.ofNat n a)
      have h2 := highLit H R high (Fin.ofNat n b)
      rw [val_ofNat a an] at h1
      rw [val_ofNat b bn] at h2
      have eq' := congrArg Fin.val (one _ _
        (h1.mp (no _ (hasL _ (hasBit _)))) (h2.mp (no _ (hasR _ (hasBit _)))))
      rw [val_ofNat a an,val_ofNat b bn] at eq'
      omega
    exact trivialCl _
  · split
    · rename_i h
      obtain ⟨ff,fa,fb,fc,test⟩ := h
      have imp := (getC H high f rec ff).2.2.2.2.2.2.2.2.2 fa fb fc
      left
      by_contra! no
      apply imp
      refine ⟨fun i => N.testBit i.val = true, ?_⟩
      intro i j hi hj ij
      have diff : N.testBit i.val ≠ N.testBit j.val := fun same =>
        no _ (test i j hi hj ij.ne same) ((edgeLit H R high i j size).mpr ij)
      cases h : N.testBit i.val <;> cases h' : N.testBit j.val <;> simp [h,h'] at diff ⊢
    exact trivialCl _
  · split
    · rename_i cond
      exact symm_ok H R high size f rec a b M N cond.1 cond.2.1 cond.2.2
    exact trivialCl _
  exact trivialCl _

lemma geometry_ok (core : Core H R) (rules : PairRules H R high)
    (f : Frame) (sz : n = f.size) (rec : Recorded H high f) (labels pairs : List Nat)
    (code : Nat) : Good (valAt H R high) (geometry n f labels pairs code) := by
  unfold geometry
  split
  · exact commonGood H R high core _
  split
  · exact fact_ok H R high core.size f sz rec _ _ _ _ _ _ _
  exact pairGood H R high core rules _

end SlotProof.Geo

/- Resolution certificates for the normalized link cases. -/
namespace SlotProof.Geo
open PairProof

set_option maxRecDepth 50000 in
def dataA111 : List Nat := [0x300,
0x400,
0x500,
0x600,
0x700,
0x310,
0x410,
0x510,
0x610,
0x710,
0x320,
0x420,
0x520,
0x620,
0x720,
0x100,
0x200,
0x210,
0x65431,
0x75431,
0x64531,
0x74531,
0x54631,
0x74631,
0x64731,
0x63541,
0x73541,
0x73641,
0x75641,
0x63741,
0x65741,
0x73651,
0x74651,
0x64751,
0x43761,
0x53761,
0x54761,
0x2058000000000002,
0x4058000000000002,
0xa018000000000002,
0x1002018000000000002,
0x200002018000000000002,
0x804018000000000002,
0x1004018000000000002,
0x200004018000000000002,
0x808018000000000002,
0xa028000000000002,
0x802028000000000002,
0x1002028000000000002,
0x200002028000000000002,
0x1004028000000000002,
0x808028000000000002,
0x1008028000000000002,
0x1800028000000000002,
0x201000028000000000002,
0x802048000000000002,
0x200002048000000000002,
0x804048000000000002,
0x1004048000000000002,
0x2070000000000002,
0x800070000000000002,
0x200000070000000000002,
0xa030000000000002,
0x200002030000000000002,
0x1004030000000000002,
0x1008030000000000002,
0x6050000000000002,
0xa050000000000002,
0x200002050000000000002,
0xc050000000000002,
0x804050000000000002,
0x200004050000000000002,
0x808050000000000002,
0x1004060000000000002,
0x808060000000000002,
0x1006020000000000002,
0x80a020000000000002,
0x100a020000000000002,
0x100c020000000000002,
0x1808020000000000002,
0x806040000000000002,
0x1006040000000000002,
0x80a040000000000002,
0x80c040000000000002,
0x1804040000000000002,
0x100e000000000000002]

set_option maxRecDepth 50000 in
def witsA111 : List Nat := []

set_option maxRecDepth 50000 in
def trackA111 : List Nat := [0x82a0c298600042a860008,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x830442986000438860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x832842986000448860080,
0x800010b0001,
0xa00014b0002,
0x100002018b0003,
0x10000501cb0004,
0x1800030b0005,
0x1c00038b0007,
0x1e0003cb0008,
0x10000303cb0008,
0x2000040b0009,
0x100006040b0009,
0x2a00054b000a,
0x100001054b000a,
0x2c00058b000b,
0x100004060b000d,
0x3200064b000e,
0x100007064b000e,
0x70006006b000f00ab0010,
0x7000e00eb0000006b000f00ab0010,
0x83046060b000d3910000f2a100018,
0x83286064b000e491000112a100018,
0x70205006b000f02eb0011,
0x7040300ab001002eb0011,
0x7042305eb000c00ab001002eb0011,
0x83045060b000d38d0000a29d0001c,
0x83285064b000e48d0000b29d0001c,
0x81e4303cb000838d0000a2950001d,
0x82083040b000948d0000b2950001d,
0x50c880ccb00140a8b0012018b000303cb0008060b000d,
0xb00180aeb00550d050ca80f650c280a500023018b000303cb0008060b000d,
0x50e280f4b00170ac708c80ab000245aa82acc5ba818ce5c2a00ce1e813e051c2a00e31c6a00d55a0830c6614820e35dc832d5598830c459081ec260c706e15cc706d1588706c03dc82c553cc7065141481c6340c7066101cb0004040b0009064b000e054b000a030b000515500008159000091990001219d000141750000c17d0000d060b000d4a10001b4990001703cb00084910001100eb000039500021038b000739d0001f058b000b,
0xb001f0d2b00510ceb00500f650c28060b000d03cb0008018b0003,
0xb001a0aeb00530d2b00540ccb00140a70002608900025,
0xb001b0aeb00520f650c180a4b00120ccb00160ab0002708900025060b000d03cb0008018b0003,
0xb00130a6b004b0aeb004e0d050ca808500028018b000303cb0008060b000d,
0x70ac80d2b004d0ceb004c0ac708ca5aa832cc5b2832ce5ba820ce5c2a00ce1e8052003b88424c3c08424e08500028036b0006064b000e040b000915500008159000092c1000193a10001a2b90001339900015,
0xb004f0ccb00190d0b00150acb00130a70002a0ab0002908500028,
0xb00490d050ca0018b000303cb0008060b000d,
0xb004a0cc50e700acb001a0a70002a0d250e500ab0002c0890002b08500028064b000e040b000901cb0004,
0xb00210a6b00420f6b00470ceb00460aeb0045,
0xb001b0f6b00440aeb00430ab0002e0d206800216a00551cc04400088706d15ce832d53dc82c553cc706515dea00d51c4040000810002d00eb000017d0000d1750000c064b000e39d0001f058b000b18500010,
0xb00480acb001e0cc50e700f650e300a70002f0ab0002e0d206800216a00551cc04400088706d15ce832d53dc82c553cc706515dea00d51c4040000810002d01cb0004040b0009064b000e1750000c17d0000d1850001000eb0000058b000b39d0001f,
0xb00400d050ca00810002d08500030018b000303cb0008060b000d,
0xb001d0f6b003f0aeb003e0810002d085000300ab00031,
0xb00410d070ad40acb001c0f650c300a7000320ce066005da80cd5212a00954dc82c954cc706915dea00d51c4040000810002d1c804200085000300ab0003105eb000c018b000303cb0008060b000d1750000c17d0000d1810000e058b000b49d0002000eb0000,
0xb00200f6b003d0ceb003c0a6b003b0d250e50089000330ab00031085000300810002d01cb0004040b0009064b000e,
0x3e0007d00034,
0xa00e319d00014199000121c100035,
0xb001f0d2b003a0ceb00390f650c28088706e160e820e341481c6340c7066107d00034018b000303cb0008060b000d00eb000061700036040b000939500021038b0007,
0xb001f0f6b00380ceb00370a4708e00d250e500ab000370ae056001f2a00631cc04400088706e160a820e260e820e361280ee341481c6341081c6240c70661408706603910000f39500021038b00076170003600eb00001c1000351a90001619d0001419900012064b000e040b000901cb000407d00034,
0xb00320d050ca0060b000d03cb0008018b000307d00034,
0xb001c0ceb00350aeb00340a6b00300f6b00360ab0003907d00034,
0xb00240f6b00310ceb002f0aeb002e0ab000390d30003a07d00034,
0xb001e0aeb00330ccb00200f650c300a70003b0d30003a0ab0003907d00034018b000303cb0008060b000d,
0x1000380870003c,
0x40000810003d,
0xa00d517d0000d1750000c1c50003e,
0xb002308ab00260f6b002c0d2b002b0ceb002a0870003c07d000340810003d,
0x708e261280ce30a6b00280ae50e48514868a3036b00060ab00040018b00036170003607d000340810003d01cb0004040b0009064b000e0870003c495000223150001e,
0xb002208ab00250f6b00290aeb00270870003c0ab0004007d000340810003d,
0x708620ab00040036b00060a700042,
0x70a940d30004105eb000c0a700042,
0x80a6339500021014b000241100043,
0x8089549d00020010b00014d900044,
0x80ee36170003601cb000441500045,
0x80cd55df0003f018b00034dd00046,
0x708e20ab000400a700042036b000661300047,
0x70ad40d3000410a70004205eb000c5db00048,
0xb002d0810003d07d000340cd0004a0ad00049]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedA111 : runProof (geometry 8 ⟨0,1,1,1,0⟩ dataA111 witsA111)
    .empty 1 trackA111 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataA211 : List Nat := [0x300,
0x400,
0x500,
0x600,
0x700,
0x310,
0x410,
0x510,
0x610,
0x710,
0x320,
0x420,
0x520,
0x620,
0x720,
0x100,
0x200,
0x210,
0x50431,
0x60431,
0x70431,
0x76531,
0x75631,
0x65731,
0x76541,
0x75641,
0x65741,
0x43651,
0x73651,
0x74651,
0x43751,
0x63751,
0x64751,
0x53761,
0x54761,
0xa038000000000002,
0x802038000000000002,
0x200002038000000000002,
0x804038000000000002,
0x200004038000000000002,
0x808038000000000002,
0x1008038000000000002,
0x200008038000000000002,
0x1800038000000000002,
0x200800038000000000002,
0xc058000000000002,
0x1004058000000000002,
0x806018000000000002,
0x20000c018000000000002,
0x200804018000000000002,
0x201004018000000000002,
0x200808018000000000002,
0x200002068000000000002,
0x804068000000000002,
0x200004068000000000002,
0x806028000000000002,
0x100a028000000000002,
0x200802028000000000002,
0x80c028000000000002,
0x1804028000000000002,
0x806048000000000002,
0x200006048000000000002,
0x1804048000000000002,
0x200806008000000000002]

set_option maxRecDepth 50000 in
def witsA211 : List Nat := [0x34a160102,
0xad094a443120,
0xb2868c234210,
0x384150201,
0x38c150201,
0xb4858c243210,
0xab0a4a434120]

set_option maxRecDepth 50000 in
def trackA211 : List Nat := [0x8180a290600022a860008,
0x82a0c298600042a860008,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x82e242986000430860020,
0x840282a86000830860020,
0x852302c86001030860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x842482a86000838860040,
0x854502c86001038860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x832842986000448860080,
0x844882a86000848860080,
0x868a03086002048860080,
0x87ac03886004048860080,
0x97ac03886004048860080,
0x7001800eb0000012b0001,
0xa00014b0002,
0x100004014b0002,
0xc00018b0003,
0x100008018b0003,
0xe0001cb0004,
0x10000d01cb0004,
0x1800030b0005,
0x100001030b0005,
0x1a00034b0006,
0x100003034b0006,
0x81a1a2b10001c2e900014034b0006,
0x1e0003cb0008,
0x10000903cb0008,
0x2000040b0009,
0x10000e040b0009,
0x2a00054b000a,
0x100002054b000a,
0x2c00058b000b,
0x82c1c2b9000252e900014058b000b,
0x2e0005cb000c,
0x10000505cb000c,
0x3200064b000e,
0x10000f064b000e,
0x70006006b000f00ab0010,
0x7001e012b000100eb0000006b000f00ab0010,
0x83286064b000e491000232a10002c,
0x70205006b000f02eb0011,
0x7022503ab0007006b000f02eb0011,
0x7040300ab001002eb0011,
0x70443062b000d00ab001002eb0011,
0x83285064b000e48d0001a29d0002f,
0x82083040b000948d0001a29500031,
0xb0012012b000100eb0000,
0xb0013012b000100eb0000,
0xb0014012b000100eb0000,
0xc00001790001d1750001b1610001915900015064b000e05cb000c058b000b054b000a03cb0008018b0003006b000f00ab001002eb0011062b000d,
0xc00011a90002a1a10002819d00026181000201750001b058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc00021a10002819d0002618500022181000201750001b058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc000319d000261990002415d0001705cb000c040b000903cb0008034b0006030b0005014b0002006b000f00ab001002eb001103ab0007,
0xc000419d00026199000241610001915d0001705cb000c040b000903cb0008034b0006030b0005014b0002006b000f00ab001002eb001103ab0007,
0xc00051a1000281990002418500022181000201790001d058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc00061a90002a1a10002819900024181000201790001d058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0x87ac80f470ca83a870a480ce06600212a008b1a49307552a82eac5aa81eca45ea007553a80aad5b280ccb1cc044004bc82a8d4b48188b4b882a8c4b08188a089000374ac708894a87088853ea00ad0ae508091ec0540044c706710a90003635c852352dc82c152cc706115b6a00cb1e8052000a50003519d000261a10002805cb000c03cb00081750001b18500022014b0002018b0003054b000a49d00033030b0005495000344990002b49100023012b00011790001d18100020034b0006058b000b00eb000029d0002f31d00030,
0xa0035239000131cc0440058a844c8088706b15aa820ca54e832b55b280ecb55ea00b53b48424b3b08424a3a90000a1c8042000850003f5b6a00cb35c852351e8052000a5000352dc82c152cc706112b48180b2ac708091750001b181000201850002200eb0000040b0009064b000e01cb000439500032391000212b10001c19d000261a10002831d0003029500031030b0005012b000129d0002f058b000b,
0xa0053214968a84a9000101cc0440052a832ac088706d153a80ead5ce820d353ea00ad3d4854531ec054000a9000362d481a132cc70611329000063388402c33c8402d2bc82a0d2ac708095d6a00d31c40400008100040199000241a1000281a90002a064b000e00eb000001cb0004040b00091790001d181000203950003229d0002f054b000a012b000131d000302b9000253190002929500031034b0006,
0x97ad023aa002d3c90000b1ec0540033c8402d2bc82a0d2ac708094c8706901f0056005ca81ed25d280cd34d4856932d481a132cc706115d6a00d31c4040004d0856920ad0003708a5061108500041081000401790001d18100020185000222d10001e49100023012b0001054b000a030b000503cb00081a10002819900024018b000329500031034b000600eb00004950003429d0002f31d00030,
0x930641a6a00934090000c210066001c4040001c8042004d4856932d481a132cc7061141a80c6541e8426d43ea006d1f0056000ad0003708a506110850004133c8402d081000402bc82a0d2ac7080931900029199000241a10002831d00030018b000329d0002f054b000a012b0001185000221790001d030b000529500031034b000600eb000049500034,
0x954d01eea002d5890001223807a000f470cb40cf000430ab000425ca81ed255a80ab55d280cd34dc856954d4856934d0856921f0056004c8706900ad0003755ea00b508a506111c804200085000415d6a00d333c8402d1c404000081000402bc82a0d2dc82c152d481a132ac708092cc706111790001d1810002018500022062b000d03cb0008014b0002018b000349d0003349500034491000232d10001e1750001b030b0005054b000a012b0001199000241a10002831d0003029d0002f058b000b034b00062950003100eb0000,
0x3e0007d00044,
0x708a10aeb00280a6b0024080706a008a8449e502a009e210066000cc70ca450a82ea450e82ea551a80aa551ea00a51c804200012b000107d000443010002d1590001515d00017062b000d05cb000c4990002b49d00033014b00021750001b1790001d181000201c100045,
0x1020214f0003b172a00e160c97ae114aa00bc50c80aa157870cbc50870ca040c966610ce06600212a009e5008189e4f870c9c4e081a964d870c940f607a001c1000451750001b1790001d1990002419d0002615d0001718100020014b000248d0001a062b000d38d0001830d0001615900015030b00054a10002e034b0006,
0xb001a0d2b002b0aeb00280a6b00240f607a000850004707d00044,
0x1020214ea005a14b000382140680060c97ae10d070a8850c706a1083000484aa83e98172a00614ea8329c1cc9449e08a8449e4fa8209e502a009e40c86661210066004c870c901f0154073f09545a1ef000464e081a964d870c940f607a003b08424a0850004715900015161000191a1000281a90002a1c10004500eb000007d000441750001b1790001d185000221990002419d00026064b000e2f9000273010002d040b000915d0001738d0001830d000162f10001f2b10001c391000214a10002e034b0006062b000d,
0xb00290acb00190d0b001d0a6052001eaa00c31c4040000f607a0059497ac3085000470cf0004907d000441990002419d000261a1000281c1000453950003249500034,
0x1020214b00038172a006160c97ae114ea005a1c1000451750001b1790001d185000221990002419d000261a90002a1a1000281610001915900015,
0xa00b4148102021509064b173000393b6a004b1e8052000a47086140f0004b14ea005a214068000d070a884aa83e984ea8329c1cc9449e4fa8209e4c870c901c8042001f0154073f09545a1ef000464e081a964d870c943b08424a0850004755870cb450c80aa150870ca00cf000490f607a000830004a15d000171750001b181000203950003207d0004419d000261a1000281a90002a012b00011590001516100019064b000e2f9000273010002d040b000948d0001a014b0002062b000d2f10001f2b10001c391000214a10002e034b0006,
0x1020214b000381730003914ea005a60c966e11e81520621416607212a009e5010004c50c80aa150870ca055870cb40cf000493f09545a1f0154071ef000463b08424a1c804200085000474e081a964d870c9458c97ac10f607a001c10004507d0004415900015161000191a1000281a90002a15d00017014b000248d0001a062b000d2f10001f391000212b10001c034b00064a10002e38d00018,
0x70a88082b00234aa83e980acb00220a4b001d4c870c900d206800216a001e2390004d4ea8329c4fa8209e502a009e07d000442f900027064b000e3010002d040b000915d000171590001516100019,
0xa00ca1549083514c1020235ea00351730003a14aa003c1cc1400737882a3c1c6a00c336870e3808ab00341e8052000ae50e280a470a9a5b070aca1c80420059480cc359070ac20d2068001590001519d000261a10002831d000301750001b181000201850002207d0004415d0001716100019054b000a199000241c10004501cb0004040b0009064b000e03ab000749500034018b0003,
0xb00180aeb002a0a6b00250810004f0f50004e0d2068004f28329e216a001e502a009e2390004d35870c3407d00044064b000e3010002d1590001515d0001716100019062b000d,
0xa00b4148102021509064b173000393b6a004b14ea005a1f005600214068000acb00190d0b001d1c80420055870cb43f09545a3b08424a1e8152061ef000464e081a964d870c942130005015d000171750001b181000203950003207d0004419d000261a1000281a90002a15900015161000194a10002e034b0006062b000d2f10001f2b10001c39100021,
0x1020214b00038172a00e160c966e158c708c114ea005a0aeb0038214068001c1000451750001b1790001d1990002419d00026012b000115900015161000191a1000281a90002a07d00044,
0xb001f082b002308a50e600acb00220d3000520a5000513f09545a1ef0004650c80aa14e081a9650870ca04d870c943b08424a2130005007d0004401cb0004040b0009064b000e2f10001f014b000248d0001a034b00064a10002e062b000d2b10001c39100021,
0x1020214b00038172a00e114ea005a60c868e1214068001c1000451750001b1790001d1990002419d0002615900015161000191a1000281a90002a,
0xb002a08050e2807d0004401cb0004040b0009064b000e,
0x1000543f083e5a0d0b00183d070a523b08424a40c966612130005058c87ac10af000550f50005307d0004403ab000738d0001848d0001a30d000162b10001c39100021,
0x1020214f0003c172a00e114aa003c60c87ae13789403c50c706a11c6a00c308ab0034082b00251e8052000a50005659487ac30f50005340c96661213000502390004d35870c341c1000451750001b1790001d1990002419d0002615d000171610001918100020185000222f90002700eb00001a10002807d00044495000343950003238d0001830d00016062b000d,
0x1020214f0003c172a00e114aa003c1c1000451750001b1790001d1990002419d0002618500022181000201610001915d00017,
0xa00d214c102021509062d1730003d33ea002d1ec152061f005600212a001e5d070ad20ac708e1214968e10d2868e11eaa00c359481ec31c40400058c706c1080b001b08a50e7040c7086133870c2c14aa003c60f0005837870c3c087000572390004d15900015199000241a10002831d0003007d000441790001d181000201850002215d00017161000193010002d03ab0007012b000119d000261c10004503cb00084950003400eb000001cb0004040b0009064b000e062b000d,
0x966e0588708c060a80ce1212a001e0ae50e4850c868a1509000112140680060f0005837870c3c087000572390004d018b00031590001515d00017161000193010002d01cb0004040b0009064b000e48d0001a30d00016062b000d,
0xa00ca14c10202154908351730003a35ea00351c814006212a001e1cc04400214968e05b070aca088b001540870660082040001c6a00c360a80ae159480cc358c80cc159070ac258870ac00d30005a1e8052000a50005960f0005814aa003c37870c3c0870005735870c342390004d1590001519d000261a10002831d0003007d000441750001b181000201850002215d00017161000193010002d03ab0007199000241c100045014b0002018b00034950003448d0001a062b000d,
0xb001a0f6b002c0aeb002808070a9a4f28329e502a009e0d206800216a001e210066000cd0005b2390004d07d0004403ab00073010002d1610001915d0001715900015064b000e,
0x83e984c870c904a870a880f6b0039082b00240a50005c0d206800216a001e2390004d4ea8329c4fa8209e502a009e210066000cd0005b07d000442f900027064b000e3010002d040b000915d000171590001516100019,
0x70e380aeb003308a50e3008070a9a4f28329e0d20680036a82e3c37b0005860c87ae10f470c9c0870005d4fa8209e502a009e50c968a1216a001e2100660040c866610cd0005b2390004d07d0004401cb0004040b0009064b000e03ab00072f90002705cb000c30d0001638d0001848d0001a3010002d1610001915d0001715900015062b000d,
0x940381c6a00c3349000071e8052000a50005e36a82e3c37b0005860c87ae159487ac30f470c9c0870005d50c968a14fa8209e216a001e502a009e40c86661210066000cd0005b2390004d2e9000141990002419d000261a1000281c10004505cb000c2f9000274950003439500032062b000d48d0001a30d00016040b00093010002d1590001515d000171610001938d00018,
0x54000a90005f,
0x854522d10001e391000210a90005f,
0x706a108ab0036082b00270f470ca450e82ea551a80aa551ea00a51c80420000eb000007d000440a90005f062b000d05cb000c49d00033014b00021750001b1790001d181000201c1000451ed00060,
0xa00ac15490853148102023d6a00531730003e1c414006212a001e23897ac11cc0440058f00054088b001640c7066114ea005a3f09425a1caa00a551c868a52140680053870cac0870006215d000171790001d181000201ed000603d10006139500032199000241a1000281a90002a07d0004415900015161000193010002d48d0001a38d0001800eb0000062b000d2f10001f1c1000451750001b31d0003049d00033,
0xa00ac15490853148102023d6a00531730003e1cc1420723aa001e2109666140f0005458c706c108ab002e1c4040000810006353870cac0870006214ea005a3f09425a1caa00a551c868a52140680015d000171790001d181000201ed000603d10006139500032199000241a1000281a90002a07d0004415900015161000193010002d38d0001830d0001600eb00000a90005f062b000d2f10001f1c1000451750001b31d0003049d00033,
0x7066140f00054082b003258c87ac10f5000643f09425a1caa00a551c868a50870006200eb000007d000440a90005f48d0001a38d000183d1000612f10001f1750001b1790001d181000201c1000451ed0006049d0003331d00030,
0xb002d0acb0020080b001c088b0021087000620d30006507d000440a90005f,
0xa00d214c102021509062d1730003d33ea002d1f015207216a001e210966e160f0005814aa003c3789523c50c708a11eaa00c30aeb00301c404000080b001508a50e3023807a000f5000665d070ad233870c2c0870006258c80cc158870ac059480cc359070ac20d30006515900015199000241a10002831d0003007d000441ed000601790001d181000201850002215d00017161000193010002d2f900027012b000119d000261c1000450a90005f01cb0004040b0009064b000e03ab000749500034018b000348d0001a062b000d,
0xb003d088b00150f4b001c082040001c6a00c31e8052000a50006759480cc359070ac20d3000650870006207d000440a90005f1990002419d000261a1000281c100045018b00034950003403ab0007,
0x66000cd00068,
0x8666130d0001638d000180cd00068,
0xa009e15d000171590001521100069,
0x8209e3010002d040b00095030006b,
0x8329e3010002d064b000e5030006b,
0x8329c2f900027064b000e4fb0006c,
0xb001e0aeb003a0a6b0037082b00260d2b003b08ab003507d000440cd000680a90005f,
0x1000543f09425a58c706c11caa00a508ab003e51c868a540d0006a3d1000612f10001f00eb00000870006f1750001b1790001d181000201c1000451ed0006007d000440a90005f0cd0006849d0003331d00030,
0xb0017082b002f08ab003c0a470a904ca83e984a870c880870006f0d30007007d000440cd000680a90005f4eb0006e,
0xb00310cd000680a90005f07d000440f500071,
0xb003f0cd000680a90005f07d000440f500071,
0x70a9a4f30006d0d30007003ab00070a70007308300072]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedA211 : runProof (geometry 8 ⟨0,2,1,1,0⟩ dataA211 witsA211)
    .empty 1 trackA211 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataA311 : List Nat := [0x300,
0x400,
0x500,
0x600,
0x700,
0x310,
0x410,
0x510,
0x610,
0x710,
0x320,
0x420,
0x520,
0x620,
0x720,
0x100,
0x200,
0x210,
0x54301,
0x53401,
0x43501,
0x60431,
0x70431,
0x60531,
0x70531,
0x60541,
0x70541,
0x43761,
0x53761,
0x1006038000000000002,
0x1006058000000000002]

set_option maxRecDepth 50000 in
def witsA311 : List Nat := [0x744170102,
0x788160201]

set_option maxRecDepth 50000 in
def trackA311 : List Nat := [0x8180a290600022a860008,
0x82a0c298600042a860008,
0x82c14298600042c860010,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x830442986000438860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x7001800eb0000012b0001,
0x7002800eb0000016b0002,
0x70030012b0001016b0002,
0x70038012b000100eb0000016b0002,
0xc00018b0003,
0x100005018b0003,
0xe0001cb0004,
0x10000801cb0004,
0x1800030b0005,
0x100001030b0005,
0x1a00034b0006,
0x81a1a2b1000122e900009034b0006,
0x1c00038b0007,
0x81c3a2f1000143690000c038b0007,
0x2000040b0009,
0x2a00054b000a,
0x100002054b000a,
0x2c00058b000b,
0x100003058b000b,
0x82c1c2b9000192e900009058b000b,
0x2e0005cb000c,
0x10000405cb000c,
0x82e2c2b9000193290000a05cb000c,
0x82e342d90001b3490000b05cb000c,
0x82e3c2f90001c3690000c05cb000c,
0x3000060b000d,
0x100006060b000d,
0x7003e016b0002012b000100eb0000006b000f00ab0010,
0xa003e1610000f15d0000d38100024,
0x7a0023b00025,
0x97ac138d0000e48d0001023b00025,
0x70205006b000f02eb0011,
0x7024503eb0008006b000f02eb0011,
0x7040300ab001002eb0011,
0x70483066b000e00ab001002eb0011,
0xb0012016b0002012b000100eb0000,
0xb0013016b000200eb0000012b0001,
0xb0014012b000100eb0000016b0002,
0xb0015012b000100eb0000,
0xb0016012b000100eb0000,
0xb0017016b000200eb0000,
0xb0018016b000200eb0000,
0xb0019016b0002012b0001,
0xb001a016b0002012b0001,
0xb001b0f700026,
0xb001c0f700026,
0xc000058d0002717d00015179000131750001115d0000d060b000d05cb000c058b000b054b000a040b000901cb0004006b000f00ab001002eb0011066b000e,
0xc000158d000271a10001d19d0001a199000181610000f060b000d040b0009038b0007034b0006030b0005018b0003006b000f00ab001002eb001103eb0008,
0xa00551cc044002141660708900030212a008b3dc854550ae508091ec054004b480e8b0a90002f4b070c8a2dc82c152cc706112b48180b2ac708091c4040000810002c1e8052000a50002d1750001117d000151850001723b0002519d0001a1a10001d1a50002239d00029034b0006058b000b00eb000001cb000403eb00080f7000262950002a030b0005012b000129d00028,
0x16607212a0093216a004d4d4856931f0056000ad000303bc8424d08a506111c804200085000391e8052001c4040002bc82a0d2d481a130a50002d0810002c2ac708092cc7061123b00025199000181a10001d1a5000221790001317d00015185000174950002b39d00029030b0005054b000a012b000129d00028034b00062950002a00eb0000,
0x3e0007d0003a,
0x1020214b0003714ea00aa570956ba154908551f2a00453dea005553070caa214166070ce066001ec054003d885454172a00c11c10003b15d0000d19d0001a1a5000223710001639d00029175000111790001317d000151850001703eb00080f70002623b0002558d000271a10001d199000182d90001b39900023,
0x1020214f0003814aa00744789427c45870e740d2b001e08070a092ae80e891509068b4ae8188b1caa00834b6a008b2110003c172a00c14a870c884b070c8a1cc044001e8052001ec054000ae508091c10003b1610000f175000111850001737900021066b000e0f70002607d0003a016b000201cb00044950002b030b00051990001819d0001a1a10001d1a5000221790001317d0001558d0002700eb0000058b000b034b000603eb0008,
0xa008b4b480e8b210066002b48180b0cd000312ac70a09082040001c70003d1ec054004b070c8a1e80520019d0001a1a10001d1a50002201cb0004030b00052950002a016b00020f70002603eb0008,
0x1020214b0003714ea00ba172a00c11c10003b15d0000d1a50002258d000271a10001d19d0001a1990001817d000151790001317500011,
0x1020214f0003814aa00744788527c3f883e5c4389426c3b89424c1509068b1caa00834b6a008b172a00c11e8052001c10003b1610000f175000111850001707d0003a3390001f399000232b9000194950002b1990001819d0001a1a10001d1a50002258d0002717d0001517900013,
0x154071ef0004045870e743d870e540ae056001f2a00454188666421006600214968ba0d2868ba0cc70cba5730003f4b070c8a1e8052004f070c9a23b00025066b000e0f700026175000111790001317d00015185000171c10003b39d00029399000233190001e3710001603eb0008,
0xa008b1ec154074b480e8b1f2a0065210066002b48180b41c82e650cd000312ac70a0940c70661082040001c7000410ab0003e1e8052004b070c8a1cc0440019d0001a1a10001d1a50002223b0002501cb00041750001117900013185000171c10003b030b00052950002a05cb000c39d00029016b000200eb00000f70002603eb0008,
0x6800216a00550d1000343dc854550ae508212dc82c152cc70a111c4040000810002e1750001117d000151850001739d00029034b0006058b000b07d0003a016b000229d00028,
0x56001f2a00650ad0003441c866650d250a110cd000330ab0004331c82e250810002e30c708210a7000421cc044001750001117900013185000171c10003b39d00029038b000705cb000c012b000129d00028,
0xa00451f0956b82140680052870ca80d10003608b0004456a820ba5730003f175000111790001317d00015185000171c10003b39d000293690000c0f70002637100016040b0009,
0x10004045886674418866640cd000452110003c4b070c8a1e8052001ec054003d88545435900020399000233190001e2d90001b0f70002603eb0008,
0x1020214f0003814aa007c4789667c212a00831c8142071cf00046172a00c11e8052001ec054003f88545c3b870e4c08b000441c10003b1610000f18500017379000211990001819d0001a1a10001d1a5000224950002b23b00025175000111790001317d0001558d000272f90001c0f700026066b000e,
0x50a090d1000320cd0003108b00044038b000705cb000c00eb0000,
0x1020214f0003814aa007c4789547c1eea00831c8142074388666c210066001cf000410cc70cba0ab000475730003f172a00c11c404000081000481e8052003b870e4c08b000441c10003b1610000f18500017379000211990001819d0001a1a10001d1a5000224950002b23b000253390001f03eb00080f700026175000111790001317d0001558d00027066b000e,
0xa00a3514868a31c8142070d1000341cf000430ae508211ec0540031481c2330c708211990001819d0001a1a5000221c10003b4950002b23b00025034b0006058b000b07d0003a016b00022950002a038b0007012b0001,
0x142071cea00651caa00931f00560041c86665210066004d480e930ad000350cd000334d070c920ab0004a1c4040002d481a1331c82e250810002e2cc70a1130c708210a70004908b0004423b000251750001117900013185000171c10003b199000181a10001d1a50002239d0002901cb000403eb00080f700026034b00062950002a05cb000c29d00028016b0002012b0001,
0x42000850004b,
0x8424c2b900019399000230850004b,
0x50621016b000207d0003a054b000a030b00050850004b,
0x1020214f0003814aa007c47870e7c172a00c10d2b001d1c404000080706a150e81ca3516a00a30ae508091ec054001e8052001c10003b1610000f18500017066b000e08b0004e0f700026175000111790001317d000151990001819d0001a1a10001d58d0002707d0003a0850004b00eb0000038b00074950002b1a5000221c90004c034b0006058b000b,
0x1020214f0003814aa005c4789667c3f870e5c0ae0560015890aa11f2a004550870ca0214166070ce0660050e81ca3212a0083516a00a3172a00c11c10003b1610000f17d000151850001737900021066b000e08b0004e0f70002648d00010175000111790001339d0002923b00025038b00074950002b1990001819d0001a1a10001d1a5000221c90004c58d00027,
0x1020214f0003814aa007c172a00c11c10003b1610000f1850001758d000271a10001d19d0001a1990001817d000151790001317500011,
0x68000d070e6c216a004543a9547c1f0154071ef0005047b00051066b000e08b0004e0f700026175000111790001317d00015185000171c10003b39d000293790002123b00025,
0x954701eea008340900007210066000cc70cb2552944ba1cf0005244a8427846a8307c47b000515730003f1e8052000ab0004f3490000b1990001819d0001a1a10001d1a5000221c10003b1c90004c4950002b03eb00080f700026371000160850004b3690000c060b000d37900021,
0xa004d1f0154073bc80c4d1eea00a3214068002bc82a0d51481ca30d1000322ac70a0950c706a1082040001c7000531e8052001790001317d000151850001723b00025018b00033b90004d1990001819d0001a1a5000221c10003b1c90004c054b000a29d00028038b00074950002b08b0004e016b000200eb0000,
0x70a11016b00020a700054,
0x10002e0a700054,
0x10004a0a700054,
0x81a132950002a034b00062cd00055,
0x400008100056,
0x70c920f70002603eb00080ab00057,
0x1000330a7000540ab00057,
0x80e934d10005a01cb00042d500058,
0x66000cd0005b,
0xa00931c90004c1c5000591a5000221a10001d199000182110005d4d50005c]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedA311 : runProof (geometry 8 ⟨0,3,1,1,0⟩ dataA311 witsA311)
    .empty 1 trackA311 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataA221 : List Nat := [0x300,
0x400,
0x500,
0x600,
0x700,
0x310,
0x410,
0x510,
0x610,
0x710,
0x320,
0x420,
0x520,
0x620,
0x720,
0x100,
0x200,
0x210,
0x50431,
0x60431,
0x70431,
0x65731,
0x31651,
0x41651,
0x71651,
0x43751,
0x43761,
0x200802038000000000002,
0x200806018000000000002,
0x1802068000000000002,
0x200802068000000000002,
0x1806028000000000002,
0x200806028000000000002,
0x201802028000000000002,
0x201806008000000000002]

set_option maxRecDepth 50000 in
def witsA221 : List Nat := [0xa28e88234210,
0x346170102,
0xa84b88156201,
0x8f1821c56021,
0x9d1146443120,
0x971421c65021,
0xa48d88243210,
0x9b1246434120]

set_option maxRecDepth 50000 in
def trackA221 : List Nat := [0x8180a290600022a860008,
0x82a0c298600042a860008,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x830442986000438860040,
0x854502c86001038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x844882a86000848860080,
0x7001800eb0000012b0001,
0xa00014b0002,
0x100005014b0002,
0xc00018b0003,
0x100007018b0003,
0xe0001cb0004,
0x10000a01cb0004,
0x1800030b0005,
0x100001030b0005,
0x1a00034b0006,
0x100003034b0006,
0x81a1a2b1000152e90000d034b0006,
0x7026003ab000703eb0008,
0x80a6138d00011014b000240900019,
0x2000040b0009,
0x10000b040b0009,
0x2a00054b000a,
0x100002054b000a,
0x2c00058b000b,
0x100004058b000b,
0x82c1c2b90001e2e90000d058b000b,
0x2e0005cb000c,
0x10000605cb000c,
0x3000060b000d,
0x100008060b000d,
0x830643190002340900019060b000d,
0x70006006b000f00ab0010,
0x7000e00eb0000006b000f00ab0010,
0x7001e012b000100eb0000006b000f00ab0010,
0x70205006b000f02eb0011,
0x7022503ab0007006b000f02eb0011,
0x7024503eb0008006b000f02eb0011,
0x7026503eb000803ab0007006b000f02eb0011,
0x7040300ab001002eb0011,
0x70483066b000e00ab001002eb0011,
0xb0012012b000100eb0000,
0xb0013012b000100eb0000,
0xb0014012b000100eb0000,
0xb001603eb000803ab0007,
0xb001703eb000803ab0007,
0xb001803eb000803ab0007,
0xc00001a5000241a10002219d0001f1850001b17500014058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc0001179000161750001415d000101590000e060b000d05cb000c058b000b054b000a040b000901cb0004006b000f00ab001002eb0011066b000e,
0xc00021a50002419d0001f1990001d161000121590000e060b000d05cb000c040b0009034b0006030b0005018b0003014b0002006b000f00ab001002eb001103ab000703eb0008,
0xc00031a10002219d0001f1990001d1610001215d00010060b000d05cb000c040b0009034b0006030b0005018b0003014b0002006b000f00ab001002eb001103ab000703eb0008,
0xc00041a5000241a10002219d0001f1850001b17500014058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc00051a50002419d0001f1990001d161000121590000e060b000d05cb000c040b0009034b0006030b0005018b0003014b0002006b000f00ab001002eb001103ab000703eb0008,
0xc00061a5000241a1000221990001d1850001b17900016058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0xc00071a5000241a1000221990001d1850001b17900016058b000b054b000a034b0006030b000501cb0004018b0003014b0002006b000f00ab001000eb0000012b000102eb0011,
0x8188b4ac708894b6a008b210066000ae508091ec054000cd000330a9000311e8052000a500030030b00054950002f012b000119d0001f1a1000221a500024034b0006058b000b00eb0000,
0x44001cea00750890003245c854750ae5080935c852352dc82c152cc70611175000141850001b41d0002d034b0006058b000b00eb000029d0002a31d0002b,
0xa008b210066001ec954750cc70a4a45ea00753b280c4b1cc044004b48188b3b6820cb089000324ac708895ac708c92b48180b2ac7080935c852352dc82c152cc706115b6a00cb1e8052000ab0003f0a50003019d0001f1a1000221a50002441d0002d03ab0007175000141850001b018b0003030b00054950002f040b0009012b000129d0002a058b000b00eb000031d0002b2950002e,
0x80ecb5b070aca3b480c4b0d2868a23b070a4a31070c220ce06600212a0093512852b21c49406d55280ab343ea006d4d4856934d0856921f0056000ad00040556a00b33bc8424d1c8042000850003e5b6a00cb1e8052000a5000302d481a132cc706112b48180b2bc82a0d2ac7080901cb000403ab0007018b00034910001c03eb00081990001d1a1000221a50002441d0002d014b0002179000161850001b4950002f2d10001739d0002c19d0001f29d0002a054b000a012b00012950002e030b0005034b000600eb0000,
0x70c22312820a2512818aa0ce0660053280aab508708a0528708a8212a008b536a00ab1e8952710a70003f1ec0540044e82c753cc706510a90003145ea0075086506111cc044004b48188b089000324ac708890810004103eb0008040b0009030b0005014b000219d0001f1a1000221a50002440d0001a058b000b41d0002d00eb0000175000141850001b054b000a012b00014950002f,
0x80eab53070caa33480a2b0f687ac233070c2a39070a42536a00ab0ce06600592854d21ec05400212a00930a9000311c89426d0868426d5d280cd343ea006d4d4856934d0856921f0056000ad000425d6a00d333c8402d1c404000081000412bc82a0d2b48180b2d481a132ac708092cc7061101cb000403eb0008014b00024910001c03ab000719d0001f1a5000241990001d1a10002241d0002d018b0003179000161850001b4950002f2d10001731d0002b054b000a29d0002a030b00052950002e034b0006012b000100eb0000,
0x3e0007d00043,
0xa00e319d0001f1990001d1c100044,
0xa007c4789407c148102021c6a00831730003a14ea009a4f09569a1f2a0065161000121850001b1990001d19d0001f1a1000221a5000241c1000444950002f07d0004315d000101590000e2f10001841d0002d1790001617500014,
0x1020214b00037172a00e160c968e1216a001e238154071ef0004614ea009a3f88425c4f09569a45870e743d870e541f2a00650f6b001e0d2b001d4b08448a1cc04400210066001c8042001c10004417500014179000161990001d19d0001f40d0001a1590000e15d0001016100012301000291a1000221a5000242f9000212f100018066b000e1850001b41d0002d07d000434910001c2b100015,
0x1020214b0003714ea009a172a00e11c1000441590000e15d000101a1000221a50002419d0001f1990001d1790001617500014,
0xa007c148102024789407c1c6a008314f0003b458852741ec154073f870e5c3d870e5423aa001e0f6b0021214068000d070a8a4b29569a1c80420050c706a1172a00e14f30004821006600161000121850001b1990001d19d0001f1a1000221a5000241c1000444950002f41900026066b000e1590000e15d000103010002907d0004303ab00072f100018179000161750001400eb0000,
0xa007c148102024789547c1eea008314f000394388426c1c41400737870e3c33870e2c216a001e0d2b002123807a000f470c904ca944981cea00651f1000494ea8209a4f300048172a00e160c866e150c706a108b000471c8042002100660058c708c1161000121850001b1990001d19d0001f1a1000221a5000241c1000444950002f41900026066b000e1590000e15d000103010002907d000432e90000d175000141790001641d0002d040b00092f10001800eb0000012b0001,
0xa003c1481020218091ec314f00039596a00c31c4140071cea00651f09569837870e3c4a870a880d206800216a001e4ea8209a23807a004f300048172a00e10f4b001a60c706e12100660058c708c115d00010161000121850001b4950002f1c1000441990001d19d0001f1a100022175000141790001641d0002d2e90000d066b000e1590000e30100029040b00092f10001800eb0000012b0001,
0xa00741509068b148102024b6a008b1730003a45870e741ec154070f607a0023aa001e214968e10d2868e160f0004814ea009a4f09569a1f2a00654b08448a1cc044000890004b0870004a58c708c12100660016100012175000141850001b4950002f19d0001f1a1000221a50002407d00043066b000e1590000e15d000103010002940d0001a2f100018179000161c10004441d0002d4910001c2b100015012b0001,
0x1000464b070a8a3f88425c0d2b001f1c804200210066001ec054003d885454458854743588523403ab00072f90002107d000432d900020319000234190002639900025,
0xb00220f470c8a0d070a8a4b29569a4f30004860c706e10870004d1f2a00652100660007d0004303eb000803ab00072f10001800eb000017500014179000161850001b1c10004441d0002d,
0xa00e160c97ae11701020223aa001e14f0003814aa007c2141400747870e7c1c6a00833f88425c0d2b001f0f6b00201c804200210066001ec054003d88545417500014179000161990001d19d0001f1c10004440d0001a1590000e15d0001016100012301000291850001b066b000e1a1000221a5000244950002f2f90002107d000432d90002039900025,
0xa003c1481020218091ec314f00039596a00c31c414007216a001e23807a0037870e3c0f4b00152100660058c706c1172a00e160c706e115d00010161000121850001b4950002f1c1000441990001d19d0001f1a1000221590000e30100029066b000e179000161750001400eb0000,
0xa007c4789407c148102021c6a008314f0003b1c8142073f870e5c23aa001e0f6b0022214068000d100050172a00e160c706e10870004f1cf0004e50c706a1210066001ec05400458854740a90004c35885234161000121850001b1990001d19d0001f1a1000221a5000241c1000444950002f066b000e1590000e15d000103010002907d00043175000141790001600eb00002d9000203190002341900026,
0x102021730003a14ea008a14aa00744f09569a15490875150906891f2a006545ea00754b08448a4a90000c1cc04400089000514ae8188b4b6a008b458854741ec054000a90004c358852342100660007d000431590000e15d0001019d0001f1a1000221a50002416100012175000141850001b2f10001841d0002d48d00013179000161c1000444910001c2b100015030b00054950002f41900026319000232d900020,
0xa005c1481020217c91ca314f0003b516a00a33f870e5c1ec154070f607a0023aa001e1c804200214068000850004b0d070a9a08a8449a4f300048172a00e160c708e12100660050c708a10a7000524d0956921590000e161000121850001b4950002f1c1000441990001d19d0001f1a500024066b000e15d000103010002903ab00072f1000181750001417900016012b00012d1000174910001c,
0xa005c1481020217c91ca314f0003b516a00a31c80420008470c8a4b29569a4f300048172a00e13f870e5c60c97ae10f607a0023aa001e214068000d0b00192100660050c708a11590000e161000121850001b4950002f1c1000441990001d19d0001f1a50002403eb00082f1000181750001417900016066b000e40d0001a15d0001030100029012b0001,
0x1020214aa00741730003a45870e740d206800216a001e0f687ae123897ae160f0004814ea009a150906894f08449a4b08448a4a90000c089000544ae8188b4b6a008b1ec054000a9000534d0956921f2a00652100660050c708a10a70005216100012175000141850001b07d00043066b000e1590000e15d000103010002940d0001a1a1000221a50002448d000132f1000184910001c2b100015030b00054950002f19d0001f2d100017179000161c10004441d0002d012b0001,
0xa005c1481020217c91ca314f0003b516a00a31ec054000a870c924d283e9a4f300048172a00e13f870e5c1c81420760c97ae10f607a0023aa001e214068000d0b00194b09448a08a044001cf0005550c708a10a700052210066001590000e161000121850001b4950002f1c1000441990001d19d0001f1a50002403eb000807d000431750001417900016066b000e40d0001a15d00010301000294910001c2b100015012b0001,
0x8449a089000544f3000481ec1540760c97ae123aa001e214152074d0956922100660050c708a10a6052001eb000562f10001840d0001a1590000e15d0001016100012301000294910001c2d100017012b0001,
0xa005c1481020217c91ca314f0003b516a00a31ec054000a870c924d283e9a4f300048172a00e13f870e5c1c81420760c97ae10f607a0023aa001e214068000d0b00194b09448a08a044001cea00651f10005750c708a10a6052001eb00056210066001590000e161000121850001b4950002f1c1000441990001d19d0001f1a50002403eb000807d000431750001417900016066b000e40d0001a15d00010301000294910001c2b10001541d0002d012b0001,
0xa00c31c49403e594820c3382a003e58c708c1238154070aa054001990001d19d0001f1a1000221c10004430100029040b000915d0001016100012012b0001,
0xa005e4008545e214068000a870c320d070e3435282c3635a81a3632082e2631070c221590000e161000123010002903eb0008066b000e058b000b034b00062a10002705cb000c,
0xa00c31c414007594820c31e805200216a005e58c708c10a5000344009545e0aa054001eea00a3514820a350c706a108a0440039480c4331480a2331070c221c804200085000333c082a4e3b070a4a3a08304639070a420cf000581990001d19d0001f1a1000221c100044040b00091590000e16100012012b0001301000291a50002400eb00002a100027060b000d03ab0007054b000a2950002e014b000203eb0008018b0003,
0xa0036150906cb59487ac323807a005b070aca0f470ca20d2868a351280aa3516a00a31ed000595b6a00cb39480c4331480a2331070c221c804200085000333610005a3c082a4e3b070a4a3a08304639070a420cf000581f2a00651cd0005b15d00010161000124950002f03ab000703eb0008014b00021990001d19d0001f1a5000241c1000441a10002241d0002d1850001b17900016175000142a100027060b000d054b000a2950002e018b0003,
0x82c5e402a005e3f070a5a214152070a6052001eb0005c1f2a00651cd0005b3c082a4e3a0830463b070a4a39070a420cf000582a100027060b000d054b000a41d0002d1c1000441850001b179000161750001403ab0007161000121590000e058b000b,
0xa006c14810202154908931730003d4d6a009343870e6c1c4140070d206800216a001e1c8042000f687ae123897ae1084706e160f0004814ea009a4f09449a4d08569250c706a108a044001cea00651f0056000ad0005d16100012179000161850001b4950002f07d000431990001d1a1000221a500024066b000e1590000e15d000103010002940d0001a00eb000041d0002d1c100044175000142f1000182d1000174910001c,
0x6800216a005e0d1000354009545e0f687ae31eea00a3514820a3414966633c082a4e1c80420031480a233a08304639480c433b070a4a0850003331070c2239070a420ce066002130005e50c706a100eb000003eb000803ab0007018b00032a100027060b000d2950002e014b0002054b000a040b00091c1000441a50002419d0001f1990001d6170004530100029161000121590000e,
0x10005f08a044001cea00651f0056000ad0005d17500014179000161850001b1c10004441d0002d,
0x400008100060,
0x8402c2b90001e3190002308100060,
0x1020214f00039172a00e114aa003c60c866e118091ec258c708c1588708c0238154070aa054000ae0560059280cc3596a00c31c1000441c50006117500014179000161990001d19d0001f15d00010161000121850001b4910001c012b00014950002f018b00031a100022,
0x1020214f0003914aa003c23807a000f470c9a4f300048172a00e160c866e118091ec258c708c1588708c02100660059280cc3596a00c31c1000441c50006115d00010161000121850001b03eb000817500014179000161990001d19d0001f4910001c012b00014950002f018b00031a100022,
0x1020214ea008a1730003614aa007c4b070c8a154908514788547c0f6b001c458854743c9000090a9000644389426c086042001caa00831ed00063210066000ae056001f2a0065358852343ce8527144e82c7545ea00753788523c1590000e15d0001019d0001f1a1000221a50002407d00043161000121850001b03eb000838d000110810006041900026339000621990001d1c5000611c1000444950002f2f90002141d0002d058b000b1750001440d0001a2d9000203190002317900016,
0x102021730003614ea008a4b070c8a14aa007c086042004789427c154908511caa008345870e743c870e501ec154070f607a0023aa001e214968a150f000653788523c3ce852710d250a422100660044e82c7545ea00750ae056001f2a006507d000431590000e15d0001019d0001f1a1000221a50002403eb0008161000121850001b38d000111990001d1c5000611c1000444950002f066b000e3010002948d0001330d0000f339000622f90002140d0001a014b000205cb000c0810006041d0002d1790001617500014058b000b,
0x102021730003614ea008a14aa007c07d000431590000e15d0001019d0001f1a1000221a5000241850001b16100012,
0x10202172a00e114f0003960c87ae158c87ac123807a000f470c8a4b30006714aa007c154908714788547c45885474448854700a9000644389426c086042001caa00831ed000633788403c35870e3434870e302100660044e82c7545ea007550c708a10a7000660ae056001f2a006517500014179000161990001d19d0001f1c1000441c50006140d0001a48d0001338d0001103eb0008161000121850001b4190002640900019339000621a1000221a5000244950002f081000602f900021066b000e41d0002d012b0001058b000b,
0x70c8a086042004b29569a1caa00834f3000481ec1540760c97ae10f607a0023aa001e214068000d10006850c708a10a700066210066000ae056001f2a006503eb00082f1000181990001d19d0001f1a1000221a5000241c5000611c1000444950002f40d0001a1590000e15d000101610001230100029012b000141d0002d1850001b1790001617500014,
0x1020214f0003814aa007c1c8042004788667c08470c8a3f870e5c4b29569a08a8449a4f300048172a00e11ec1540760c97ae10f607a0023aa001e50c708a13789523c214152070a6052001eb000694d0956920ae056001f2a0065210066001c100044161000121850001b03eb0008066b000e2f10001817500014179000161990001d19d0001f40d0001a1590000e15d0001030100029012b0001339000622f9000214910001c2d10001741d0002d,
0x968e0216a001e588706c023814207086042002100660008a044001cf0006a409000191590000e15d000101610001230100029,
0x968e0216a001e588708c0238154070aa054001eea00831c90006b60a80ee160f000484f09569a210066004b09448a1cf0006a409000191590000e15d0001016100012301000291990001d19d0001f1a1000221a5000241c5000611c1000444950002f01cb000440d0001a2f1000182b1000154910001c,
0x1020214aa003c14f0003937870e3c172a00e10d20680018091ec260c80ae1216a001e58c706c1588706c06090006b23814207086042002100660008a044001cf0006a59280cc3596a00c315d00010161000121850001b1c1000441c500061066b000e17500014179000161990001d19d0001f4910001c014b00021590000e3010002900eb00004950002f018b00031a100022,
0xb001b0f470c920a470a924d283e9a4f3000480850006437870e3c60c968e150c968a10d20680008a044004b09448a1cf0006a58c708c10aa054001eea00831c90006d2100660007d000430810006003eb000803ab0007066b000e40d0001a48d0001330d0000f012b00014950002f1c1000441c5000611a5000241a10002219d0001f1990001d2b1000154910001c,
0x102021730003d14ea009a14aa006c4388406c4f09449a154908913b870e4c4d070c924c870c900f607a0023aa001e2150006e0aa054004ce81a931eea00834d6a00931c90006d1f10006c2100660008a044001cf0006a07d000431c5000611590000e15d000101a1000221a50002416100012179000161850001b41900026081000602f10001848d00013066b000e03eb000830100029034b00064950002f1990001d19d0001f1c100044,
0x102021730003c14aa007c43870e6c47870e7c1c90006b0f687ae160a80ee160f0004814ea009a4f09449a4d070a921f0152070d2068002100660008a044001cf0006a50c708a10a6052001eb0006f07d000431c500061161000121850001b066b000e40d0001a01cb00041590000e15d000101a1000221a5000242f10001803ab0007012b0001,
0x1000381ec0540014c102020a870c9214aa007c4d283e9a4788667c4f300048172a00e13f870e5c60c97ae11c8142070f607a0023aa001e2150007050c708a13789523c0a6052001eb0006f2100660008a044004b09448a1cf0006a1c10004403eb0008161000121850001b07d0004317500014179000161990001d19d0001f066b000e40d0001a1590000e15d0001030100029012b0001339000622f9000212b1000154910001c,
0x1020214aa006c1730003d1f00560014ea009a154908934d6a00931c90006b60a80ee160f000484f08569a4b09448a1cf0006a210066004d0856920ad0007116100012179000161850001b07d000431c5000614950002f2d1000174910001c1a5000241a1000221990001d40d0001a01cb00042f1000182b10001515d000101590000e,
0xa001e214968e023807a00588706c00f470e4c0868426c3ba8406c43b0007260a80ee160f000484f08569a0ad000714b09448a08a044001cf0006a210066001590000e15d00010161000123010002940900019066b000e41900026339000620810006001cb000440d0001a2f1000184910001c2b100015,
0x70a4203ab00070cf00073,
0x70c2203eb00080cf00073,
0x830462a100027060b000d39100074,
0x80a232950002e014b000231100075,
0x82e262a10002705cb000c31100075,
0x8402e2c1000280810006032100078,
0x9424e1caa00a33c28545e514820a3402a005e50c708a1214152070ae056001ec054000a9000340a6052003a1000762c1000281990001d19d0001f1a5000241c10004430100029040b0009315000771590000e16100012012b00010cf00073,
0xa00a31c81420751480aa31cea006551070ca21f10007a0f607a001ec0540023aa003e0a9000343809523e0a6052001990001d19d0001f1a5000241c100044014b00024950002f17500014179000161850001b41d0002d03eb00080cf0007315d00010161000123410007930100029,
0xa00c31c5000611c1000441a10002219d0001f1990001d1e90007b,
0x80cc34950002f018b00035970007c,
0x70ac20cf0007303ab00075930007d,
0x68000d10007e,
0x50a4203eb00080810006005cb000c014b00020d10007e,
0x868a3315000774950002f0d10007e,
0xa005e161000121590000e2150007f,
0x1000340cf000730a700080,
0x70a520cf0007303ab00070a700080,
0x8305e30100029060b000d40300082,
0x54000a900083,
0x9425a2f1000183d1000843f300085,
0xa00a3515000811c1000441a50002419d0001f1990001d1ed000861c900087]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedA221 : runProof (geometry 8 ⟨0,2,2,1,0⟩ dataA221 witsA221)
    .empty 1 trackA221 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataB1 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x8000000000000000000080000000417,
0x1000000000000000000010080000000417,
0x40000000000000010080400000417,
0x1000040000000000000000080400000417,
0x10000000000000000000100000000517,
0x2000000000000000000020100000000517,
0x2010000000000000000020000000000517,
0x80000000000000020100800000517,
0x10080000000000000020000800000517,
0x2000080000000000000000100800000517,
0x2010080000000000000000000800000517,
0x20000000000000000000200000000617,
0x4020000000000000000040000000000617,
0x20100000000000000040001000000617,
0x4020100000000000000000001000000617]

set_option maxRecDepth 50000 in
def witsB1 : List Nat := []

set_option maxRecDepth 50000 in
def trackB1 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x82e242986000430860020,
0x840282a86000830860020,
0x852302c86001030860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x830442986000438860040,
0x930442986000438860040,
0x842482a86000838860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x868a03086002048860080,
0x87ac03886004048860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0xa00f31990001a,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100004014b0007,
0xa00de1590001e,
0xc00018b0008,
0x100009018b0008,
0xe0001cb0009,
0x10000e01cb0009,
0xa007e16100023,
0x304f3066b0015062b000e05eb000a00ab000102eb0003,
0x2c0005900026,
0xa00ce1e8952f25c097ace5d0706d23c081e4e07e03e003b870e4c1c2a00e3652808f34c08208e08ab0016614704e3610704e2066b00154b870c8c086b0012062b000e0f607a001550001c1590001e032b00042c1000151990001a19d000276570001b010b000600ab000102eb0003,
0x306f308ab001600eb0002032b0004,
0xa004e214068001f0056000d070a8a0ac7088a4b2842ca3c08424e085000295b282ace5c2a00ce1e8052000a421829082b000b59097ac24910000f3910000a05d000285a097ac63a081e4639870e44066b00154a08208649870c840f607a0023aa003d37c7023d18001e0003c3027d18402000040302bd1550001c1590001e161000232c100015054b0005032b00042a10001202eb0003006b0000,
0xa005e40081e5e214068003f870e5c0d070e7c1590001e16100023,
0x9666e212a009e442a006e5008569e1f0056000ad0002b30083e1e3408402e2e082c1632082e262d070a12310708220a6052001eaa00c33c081e4e4c08208e1c4040003b870e4c4b870c8c080706e308ab00160f607a0059497ac34948208339481e4347a80c7d47ea007d1a002e0005d0002823aa003d37c7023d18001e0018402000040302bd03c3027d066b0015616a00e31c003e0007d0002a1590001e15d000211550001c161000232c100015059000262a1000121990001a19d0002700eb0002032b000402eb0003006b0000018b00082950001738d0002248d00024,
0xa00b555c956b5174118051f2a004e1c6a00c31e8052000a470a122d283e1a17ea005d2f282c1e3fc8085d51c868a5214068003030002b3f870e5c0d070e7c31c7022518001e001c003e001550001c1590001e161000231990001a19d000272b100013059000262c100015010b000602eb0003006b0000,
0x706a351697ae30828406a41480a6300eb0002032b0004014b0007,
0x70a8a4b297aca0d206800082040005b282ace216a004e1c6a00c35c2a00ce1e8052000a4708624130002e43282e6e442a006e0aa508221f0056000ad0002d35c7023559497ac34948208339481e4347a80c7d47ea007d1a002e0005d0002849c80e855a097ac64a08208649870c84616a00e31c003e0007d0002a1c8042003b08424a3910000a3bc8424d39c80c453c08424e0850002c3a081e4639870e44066b00150f607a0023aa003d37c7023d18001e0018402000040302bd03c3027d054b00051550001c1590001e161000231990001a19d00027010b0006059000262c1000152a100012032b000402eb0003006b00002bd0001929d00016018b00082b10001301cb00092950001738d0002248d00024,
0xa005e4008545e214068000a8708e20d070e741590001e16100023,
0x6600212a009e0cc70ad25008569e0d250e440ad0003030082a1e2e082c162f070a1a2d070a125d283eda0a6052005f282cde1eaa00ce082506075c0844ce5b0844ca4c08448e0890002f45a8427c3c08424e3b08424a0850002c61280ae3616a00e31c003e0007d0002a5a097ac63a081e4639870e444a082086066b001549870c843787023c0f607a0059097ac24910000f3910000a59497ac323aa003d18001e004948208339481e4303c3027d47a80c7d47ea007d18402000040302bd37c7023d1590001e15d0002101cb0009054b0005059000262a100012603000201550001c006b000000ab000102eb00032c1000152b100013014b00071990001a19d00027032b0004018b00082950001738d0002248d00024,
0xa005e4009425e214068001caa00a30d070ad21ec054000ce866e251480aa33e081e560a8708e2510708a23d870e540f607a0059097ac24910000f3910000a1a403000066504035d2808d35d6a00d361280ae3616a00e330083e1e2e082c162d070a120a6052001eaa00c31c003e001a002e001c40400059497ac34948208339481e4307cb000b080b00130610003105d0002823aa003d37c7023d18001e0018402000040302bd03c3027d1590001e161000231990001a19d00027014b00072c100015032b000402eb0003006b00002a100012059000262950001738d0002248d00024010b0006054b0005,
0xa00931c89426a210066004328306e0cc70a5241070862442a006e4d4856933d2856d20aa508221f0056000ad000323408402e2d4808133308402a32082e262d070a12310708220a6052001eaa00c35d2808d31c003e005d6a00d307cb000b1c404000080b00131a403000061000311a002e0005d0002859497ac359097ac223aa003d494820834910000f1840200039481e433910000a18001e0037c7023d040302bd03c3027d032b000402eb0003006b000038d0002248d0002419d000272a1000122b100013295000172c10001505900026010b0006161000231550001c1990001a,
0xa005d3fc8425d214068003dc8085539c80c450d070e60084706603d870e5439870e4440a97ae00f607a002fc7021d17c01c0003900033010b0006018b000829d00016032b000402eb0003006b0000,
0xa00c31e8152071c4940381f2a002734870e3036a82e3c32491627172a00d91c8042005ec808d95ac844c91cc04400084706625e870ad808870e3c412968e20d20680037a80a3d216a001d37ea003d23900034184020000407029d3ac80c494fea009d3a870a481ec05400210966e00ce866e00a8708e2508708a02e8702182f87021c2fc7021d17c01c0031481c2358c704c1588704c060a81ce261280ae3594704c3590704c21a002e0031c82e25082b000c05c704e3616a00e3066b0015039000331990001a19d00027010b0006032b0004014b0007006b000002eb0003018b00082ad0001800ab000129d0001630d0001f29500017,
0x50ac808ab0016014b0007,
0x70ca00ce8667d50b0003447ea007d184020000407029d4fe97add3fc8425d085000363dc8085539c80c453d870e5439870e440f607a002fc7021d5fea00dd17c01c00066b0015082b000c03900033006b000002eb0003032b0004010b0006018b000829d00016,
0x70e162e283e1e0420200030281c3e186a003d382a003e2390003737c9403d3789403c1c6a00c33588523435c852351e8052000a50003531c82e25319000061a002e0060a81ce205c704e361280ae3616a00e31c003e002d8702142dc702152f87021c2fc7021d03900033594704c3590704c2066b00152c10001515d00021161000231990001a19d0002730d0001f29d0001600ab000102eb0003014b0007032b0004006b0000,
0x81e5e40281c7e3f870e5c4790002b48300025,
0x70a904ca93e980d2068004ea97ad8216a005e5ea82cdc5fa80edd4008425e5b8842cc3fc8425d3e884258084b0016089000393e081e563dc8085539c80c454b882a8c59897ac43d870e5439870e4449870c843c870e500f607a002e8702182fc7021d5fea00dd17c01c004a87088830093e1e1c2a00e3614704e305eb000d03900033066b00152e082c162d07061207f0003818001e001590001e161000230590002601cb0009010b0006018b000829d00016054b00052c1000152a100012032b000419d000271990001a02eb000300ab0001006b0000,
0xa00573e4904571cc13e0714ea00aa1f2a002e3e0854561ec054003a081e460a870c3039870a441a412e060ce06600212a001d34a92e3434092e2e214068001a2a00d31840200035a8403c1c4040000d070e3c5d4706d30402182b3d470653080706f208ab00162d8702142f87021c2fc7021d17c01c00652808f33307082a530708aa37a81c3e382a003e2390003a30093e1e1c2a00e3614704e305eb000d03900033066b00152e082c162d07061207f0003818001e001550001c15d0002119d00027161000232a1000122c1000151990001a00eb0002032b00040590002602eb000300ab0001010b00066570001b006b0000,
0x70a543da8425c0ce066003fa81e5e212a001e402a005e214068000d070e3435a8403c080b00100850003b37a81c3e382a003e2390003a2f87021c30093e1e1c2a00e3614704e305eb000d03900033066b00152e082c162d07061207f0003818001e001590001e15d00021161000232c1000152a10001205900026032b000419d000271990001a02eb000300ab0001,
0xb0010084b001608250ac408900039066b0015014b0007,
0x706d208ab0016032b0004,
0x70c340ce50a8435a8403c0aa50c24080b00100850003e37a81c3e382a003e23807a000f50003d5d2852f20a50003c30093e1e1c2a00e3652808f3614704e3610704e22e082c1605eb000d2d07061207f00038066b00152f87021c0390003318001e00014b0007018b000815d00021161000232c1000151990001a19d000276570001b010b000600ab000102eb0003059000262a100012032b0004,
0xa008b4b49188b1e815207176a00751f2a0063184020001a89329d0407029d4fea009d4ec80899210066004e870a980cc70ac058a968e00d206800216a005e45c808754008545e459000302fc7021d17c01c000390003349480e83490708821ec054000a8708e261280ee3616a00e319d000271990001a006b000002eb0003032b0004010b00061590001e1610002301cb000929500017,
0x152071eaa008b1f2a00634b49188b1a89329d176a00754fea009d45c808754ec808992100660045870e744e870a980cc70ac058a968e00d206800216a005d1840200004070e162e283e1e303000403fc9425d3c09424e1caa00a33dc854551ec054000f687ae260a81ee251480aa30a8708e2510708a22dc702152fc7021d17c01c0018001e0049480e83490708821a4030003a0830463910000a066504031a002e00408706604107066261280ee34147066341c82e6540c7066139c830451cc044004ac84489088706e3616a00e31c003e0007cb000d086b000f082b000c05cb000e039000330610003f19d000271990001a010b00062c100015014b00072ad0001848d00024032b000400eb000229d0001638d0002201cb0009006b000005900026054b00052a1000122950001702eb0003,
0x932941aaa00634c870c901f0154070aa054001eea008b4b49188b176a00754da8449c184020004fa80e9d0407029d4fea009d210066000cc70ca045c8087550a81ca245870e7451297ae20f607a002d8702142f87021c2fc7021d17c01c000390003349480e834907088261280ee3616a00e31cc044004ac844891990001a19d0002701cb0009006b000002eb0003032b0004010b00062ad0001848d0002429500017,
0xa00751749188b184020004b6a008b040508861ec054000a8708c22100660059280ec30cc70c28596a00c332a852381c49403c36a82e3c2e8702182f87021c49480e83490708821a002e001cc044004ac84489088706e3616a00e31c003e0007cb000d082b000c039000331e80520035885234319000062d87021419d00027010b000602eb000301cb00091990001a2ad0001848d00024032b000400eb000229500017,
0x70e16042020002e283e1e186a003d30281c3e37c80a3d2fc7021d03900033382a003e2c100015014b00071610002315d00021032b000402eb0003006b0000,
0x70e740f687ac345a80875596a00c345f000431c49403c37b00044239000420d250a48358852341e8052000a500041088706e341c82e65616a00e34107066240c70661414706631c003e00086b000f07cb000d082b000c319000061a002e000665040305cb000e39c830451a4030000610003f49480e83490708822d8702142f87021c0390003318001e0039481e43010b00061990001a19d00027014b000700eb0002032b0004054b000505900026006b000038d0002229d0001601cb00092950001702eb0003,
0xb000c080706e305c704e30390003308ab001600eb0002032b000400ab000102eb0003,
0x8406c41892e643b870e4c39870e44,
0x820864a29048714ea006a49870a844a682c971a812e070d2068000407029d4e6a0097216a001e4fea009d210066004307086a0cc70c3836a81c3a1c813e060aa0540037292e3e1eea002e382a003e23807a000f50004743a81e6e34092e2e30093e1e1a2a00d3408704602f093e1a2e082c161c4040005d4706d34d4706933307082a05eb000d2d0706120807067307e03e00456856f31c2a00e36150004608ab001617c01c000390003318001e00442a006e1f0056000ad00045494704832a1000121550001c1610002319d0002705900026006b000002eb0003032b00041590001e15d000212c1000151990001a2b10001300eb00026570001b00ab0001,
0x20000407029d186a005d4fea009d3fc8545d21406800210966620a8708620d070e6c4130002e2fc7021d17c01c003110000518001e003910000a39481e4343a81c6e3c082a4e3a081e4639870e440f607a0003900033442a006e1f0056000ad00045006b000002eb0003032b0004161000231550001c054b00052a1000122950001738d00022,
0x70ca050a966e00ce06600212a009d4fc8449d0890004943282e6e3c082a4e3bc82a4d4dc856953a081e4639c80c4549c80e8539870e4449870c840f607a002dc702152fc7021d17c01c0018001e00442a006e1f0056000ad00045588704c03ac842493b08424a085000483910000a60a81ce261280ae3616a00e31c003e0007cb000d594704c303900033590704c2054b00052a100012018b000829d0001601cb000902eb000300ab0001014b000719d000271990001a2b1000132ad0001838d00022161000231550001c032b0004006b0000,
0xa002e1ec0540034081c2e0a87086233870e2c412968e20d206800216a001d184020000407029d4fea009d210966e3514706a32fc7021d17c01c0018001e001f0056000ad00045590704c2082b000c61280ae3616a00e31c003e0007cb000d03900033594704c32390004a1550001c15d00021161000232c100015006b000002eb0003032b000400eb000200ab0001014b000719d000271990001a,
0x70ca050a966e00ce06600212a009d4fc82a9d4dc8569549c80e8549870c842dc7021517c01c000390003318001e000ad00045054b000501cb000929d0001602eb0003006b0000,
0x91627172a00d9326a00275ec854d91ec0540017c01c0031481c232950001730d0001f,
0xa00271ec15206324916271eaa00c3172a00d91c49403c5ec80cd935870c345e870ad80ce06600212a001d37a80a3d37ea003d2f87021c2fc7021d17c01c0031481c230390003318001e001f0056000ad000451990001a19d00027018b0008014b00072950001730d0001f032b000402eb0003006b0000,
0x70ad85ea808d90ce066005eea00d9212a009d170116071870004e4fc9329d1aaa0063214968e241480a63410708620ab0004d0d250e070f50004c5ac844c94ec844991cc044000890004b2390004a60a81ce261280ae3616a00e31c003e0007cb000d082b000c31c82e251a002e002ec702192fc7021d17c01c000390003318001e0039481e431f0056004cc856910ad00045594704c358c704c1588704c0590704c21c8042003ac8424908500048010b00061990001a19d00027014b0007006b000000ab000102eb000330d0001f29d000162ad0001838d000222cd0001d48d0002429500017032b0004,
0x9186b436a006b176a00951a813007210066001a6a00b30cc70a50554952b33ca81e521eaa004e3d2856d2214068005d2808d30d070e645d6a00d341a81c663c082a4e1a092e664dc856953a081e4649c80e8539870e4449870c840f607a002dc7021517c01c000390003318001e00594704c3590704c21c80420041470463514704a31c40400042c8406940c704613ac8424942282a6e4308406a080b00103b08424a085000483910000a41070462442a006e1f0056002d0706124d4856932d47061307e03e001c2a00e3614704e305f0004f494704830ad0004519d000271990001a1550001c1590001e16100023010b0006054b00052a10001201cb000929d0001602eb000300ab0001032b000400eb00022b1000132ad0001838d00022006b0000,
0x6600212a001e0cc70c34214068000aa854d30d070e645d6a00d341a81c661a092e663a081e4639870e44594704c31590001e15d00021161000231990001a2a10001202eb000300ab0001,
0x12e071a2a00931aaa006a1a49306614c9048732081c264a08208631870e2449870a844a682c970d2068000407029d4e6a0097216a001e4fea009d210066000cc70c340aa50c240f50005135a81c363628403e382a003e2390005030093e1e4d4856932e082c162d4706132d07061242282a6e07e03e004308406a1c4040001c2a00e3080b0010614704e34107046205f0004f3b08424a1c8042000850004817c01c000390003318001e003910000a442a006e1f0056000ad00045494704831990001a1550001c1610002319d000272a10001205900026006b000002eb0003032b00041590001e15d00021018b00082c10001500eb0002054b000500ab00012b100013,
0x81c6a428966683b081e4a32870c283a870a480ce06600212a009917091667426a00674ec844991cc04400088706e343282a6e616a00e34208306641c830651c003e004107066240c7066141470663086b000f32082e2607cb000d082b000c31c82e251a002e0005cb000e1a4030002ec7021917c01c00311000050390003318001e004cc85691442a006e1f0056000ad000452b10001300eb0002032b0004054b00051990001a19d000272a10001230d0001f29d00016161000231550001c2cd0001d48d00024006b0000,
0xa004e3c08424e214068003a081e460d070e6439870e441550001c1590001e161000232c1000152a100012,
0x44001cea0063088706a01a8116074149666350a82ea4172a00d9212a009d51a940ac5ec842d94fc7029d4ec702994b87028c498702845cc954d1042020001eea002e186a003d23807a000f50005441a8426c53a856bc43a81e6e57a80ebd3409402e37c9403d3789403c3389402c085000461c6a00c3616a00e31c003e0035c82e3535882e3432082e2607cb000d082b000c319000061a002e002d8702142dc702152f87021c2fc7021d17c01c003110000531481c230390003339481e4357ea00bd18001e004cc85691442a006e1f0056000ad00045594704c358c704c11e8052003490000834c852310a500052063000531990001a19d00027006b000002eb0003032b00041550001c15d000211610002301cb00092c1000152b9000142a1000122cd0001d30d0001f00ab000148d000242950001738d00022,
0x81c66418930643a09304642282a6e31870e241a6a00b34308406a0d250a44554856b3080b00101c804200354852333b07084a0850003e2d47061307e03e005d2852f21c2a00e3652808f3514704a3614704e3610704e2410704624087046005f000550aa5080b0a50005231481c23039000333910000a442a006e1f0056000ad00045063000532a100012054b00051990001a014b000700eb0002032b000419d000276570001b010b000600ab000102eb000305900026006b0000161000231550001c2950001730d0001f,
0xb00150650005606300053,
0xa00a31a4116061ec05400172a00d90a870c365ec80cd94ec808994ac80e8936283e3e1c003e005e870ad84e870a984a870a8807cb000d082b000c1a002e000d206800514968a3216a005d1840200017c01c003fc7025d4948208331481c23039000331c804200084b0018040302dd03f000571990001a19d00027018b0008010b000601cb00092ad00018032b000402eb0003006b00002950001730d0001f48d00024,
0x706122d293e1a07e03e001c2a00e3614704e305f000582f282c1e30281c3e182a003d382a003e0ce8667c37c80a3d23807a0037870e3c0f470e7c2fc7021d3f87025c47a80a7d47ea007d34081c2e33870e2c08ab00170d206800216a005d18402000040302dd17c01c003fc7025d03f0005703900033032b00042b1000131990001a19d0002700ab000102eb0003059000262c10001515d0002116100023014b0007006b0000,
0xa002e23807a001ec054000f470e600a87086240a968e0412968e260a81ce20d206800216a005d18402000040302dd17c01c00039000333fc7025d03f000571550001c15d0002116100023032b000402eb0003006b0000,
0xa00691a812e0717811804170916661a2a0093176a00d541870e64210166075dc97ad50f607a003dc702551a49306632081c2631870e240d206800216a005d18402000040302dd17c01c003fc7025d03f000570390003319d000271990001a2a100012032b000402eb0003006b0000,
0x9066b436a006b152a00961a812e07210066001a2a00d30cc70c325d4954d30aa054001eea002e2390005b352856b2552808b3556a00b34dc808951c40400049c80e851a4930664308426a42c842694e0820964d870a94080b001049870a84414704634107046240c704612e082c164d47069305eb000d2d07061207e03e001c2a00e361480ae36110005a4228426e442a006e1f0056000ad00059510968a24910000f31100005514968a34948208331481c2332081c2631870e24594704c3588704c0590704c21c804200084b001834081c2e33870e2c32c80a2933081c2a32870e2808ab00170d206800216a005d18402000040302dd17c01c003fc7025d03f000570390003319d000271590001e15d000211990001a1550001c16100023010b000601cb000929d0001600ab000102eb0003059000262a10001200eb0002032b0004014b00072b100013006b00002ad000182c1000152950001730d0001f48d00024,
0x954f3614704e355481cb34d47069305eb000d1eea002e54c856b107e508461f00560050c968a134081c2e33870e2c34c8523123807a000f470e6c43a8527c0a50005c3f87025c47a80a7d47ea007d0d206800216a005d1840200017c01c00039000333fc7025d08ab0017040302dd03f000576570001b00ab000102eb000300eb0002032b00041550001c15d0002116100023010b0006006b0000014b00072cd0001d30d0001f2c10001548d00024,
0x7088807e03e004aa82a8c1c2a00e349870a84614704e3054b00051990001a19d0002700ab000102eb0003,
0xa00a31a4116061ec05400172a00c90a870c365ac80cc94ac80e8936283e3e1c003e005a870ac84a870a8807cb000d082b000c1a002e0005d0005e0af0005d4ba8208e4c287ace3c091e4e17891a3e182a003d382a003e23807a000f470e6c0ce8666d5c2a00ce37c8523d3788523c43a8527c43e8527d1e8052000a50005c34081c2e33c80a2d1c80420033870e2c084b001808ab00172f87021c2fc7021d3b87024c3bc7024d3f87025c47a80a7d47ea007d0d206800514968a3216a005d1840200017c01c003fc7025d49482083040302dd03f0005731481c23039000331990001a19d00027018b000801cb00092ad000182c10001515d00021161000231550001c1590001e014b00072bd000192950001730d0001f48d00024032b000402eb0003006b0000,
0xa00a31ec054001c8118060a870c9a176a0065182a009d4f282c9e17891a1b2b49060b4fc9329d4c09328e2f68209b152a00661aaa00634ec856991f0056002ec702192fc7021d4ac80e894b08208a4a870a8841c8306540c7066131c80a254208306632081c2631870e240f687ae3514968a34948208331481c231cc04400088706e3502a009e4f6a009b210066000cc70ac058a968e060a820e261280ee341470663616a00e31c003e0007cb000d4107066240870660086b000f082b000c0d206800216a005d18402000040302dd17c01c00039000333fc7025d03f000571a4030001a002e0005cb000e0610005f1990001a19d00027059000262b100013295000172c1000151550001c16100023032b000402eb0003006b000001cb000900eb000215d000211590001e30d0001f48d000242a10001229d00016014b00072ad00018,
0xa00631a89329d1f0152074fea009d1eaa008b4ec80899180118064b49188b4e870a981caa00a3176a00750a7000431ec0540045c808750a8708c245870e740af0006037a8667c210066000cc70ac058a968e01cc04400592968e260a820e2088706e30f687ae341c8306561280ee3616a00e34ac80e89410706624087066040c7066141470663394706431c003e004a870a88086b000f07cb000d082b000c1a002e0005cb000e1a4030000610005f31c80a2531870e242fc7021d3f87025c47a80a7d47ea007d0d206800514968a3216a005d1840200017c01c003fc7025d49482083040302dd03f0005731481c23039000331990001a19d00027010b000600eb0002032b000401cb00092ad00018014b000729d000162950001730d0001f48d0002402eb0003006b0000,
0x5040305cb000e060b0015054b000505900026006b0000,
0x10000305900026,
0x82c1529d000162cd0001d05900026,
0x7048202eb000306700062,
0x7048302eb000300ab000106700062,
0x10006106700062,
0x81a162a100012035000672d900063,
0x1a0003500067,
0x10000203500067,
0x81a13295000172cd0001d03500067,
0xa00ed17900069,
0xa006b4349066b1a813007152a009623aa001e210066001a6a00b30cc70a50554952b33ca952701eaa004d214068000d070e6c1c40400043a80a6d4308426a080b00101c80420043ea006d084b001808ab0017184020004e0856960402163d4a070c861f0056004d4856933bc7024d4087046041470463514704a344a81a72452856f2652808f3614704e3610704e24107046219d000271590001e15d00021161000231990001a1790006906700062014b00072e10006802eb000303500067010b00066570001b00ab0001032b0004006b00002d50006b49500066,
0xa006d1840200043c8666d040702cd0cc70c360aa054005bea00cd36293e3e1eea002e1e89523c34081c2e33c80a2d3bc7024d2f893e1c17c01c0037a81c3e382a003e30093e1e17900069006b000002eb0003032b00041550001c15d00021161000232c100015014b00072bd000192e1000682b9000142d900063,
0x68000d070e24216a001e210066000cc70c2431a82a2c33b0006e23807a000f50006d33081c2a17c01c001f00560030093e1e3287082807e03e00067000621590001e15d0002116100023054b00052b1000132c1000152e100068,
0x2000186a006d040702ed43c7026d17900069006b000002eb0003032b000463f0006c,
0xa006d1840200043c82e6d0402163d42c80a690f607a004287086823b0006e0aa5082833882e2c082b000b05d0006f328708283ac702493bc7024d039000701f00560007e03e001790006902eb000306700062014b0007010b000603500067059000262b900014032b0004006b0000,
0x7a0023b0006e0f470e6c33870e2c0d20680043a80a6d216a004d43ea006d08ab001718402000040702cd5bea00cd1e8052000a5000713bc7024d17c01c00039000701f00560006700062014b000717900069006b000002eb0003032b0004,
0xb000b0805082807e508600a8708600ce866e040a868e050900010010b00060350006705900026,
0x80a6d43870e6c43ea006d08ab0017184020000402163d3bc7024d014b0007067000621790006902eb0003032b0004006b0000,
0x706a00820400050a87ae01c6a00d3408708605d4954d30aa054001eea002e34081c2e33870e2c1f0056004d48569323807a001990001a1550001c15d00021161000232c100015067000622d50006b49500066,
0x81a3a3689523833081c2a2e870a1832870828082b000b035000672b100013,
0xa001e214968e021006600408708600cc5086030083e1e0aa508a007d0007637282a3e360952361eaa00cd5bc702cd042b001708900075382a003e23807a000f5000740d300073588704c017c01c001a002e0032082e2605c704e33110000560a81ce261280ae3616a00e31c100072594704c3039000701f005600590704c21590001e15d0002116100023010b000603500067059000262e1000682c100015054b000517900069006b000002eb0003032b00040670006200ab0001014b000719d000271990001a2a100012,
0xa0036150906cb23807a005b0820ca0f470e6c5a870ac81cc140070d20680043a80a6d0ce50a88216a004d43ea006d08ab001718402000040702cd082b000b3b08424a1c8042005b6a00cb5bea00cd1c6a00c33608523607e508440845084a1e8052000a50007732082e261a002e0005c704e3616a00e31c1000723110000517c01c00039000703bc7024d39070442594704c31f00560015d000211610002306700062014b000717900069006b000002eb0003032b00042b10001319d000271990001a2e100068010b000603500067059000262a10001200ab0001,
0x70e6c08a8449d43a81e6e4fea009d34082a2e2100660032081c260cc22e3d31870e24442a006e1f00560018001e0003d0007817c01c002fc93e1d1c2a00e3614704e34dc8569549c80e8549870c8406700062054b00052a1000122dd0006429d0001601cb00092bd0001919d000271990001a02eb000300ab0001161000231550001c,
0xa0069184020001a813007170916970407028d1a6a00934e6a00974be8569d1c8042004fea009d1a092e6c08470650210066001c413e0542c86669428708683ca82c540cc70a5443a81c6e1eaa004e3ac80c490aa8545c3da93e5c3c081e4e3a870e483b870e4c4d485693442a006e1f00560018001e0017c01c002f893e1c2fc93e1d32c80a293287082807e03e0039870e443fa81e5e402a005e30093e1e1790006919d00027006b000002eb0003032b00041990001a059000261550001c1590001e16100023018b00082ad000182c100015067000622e100068014b00072bd000192dd000642b9000142d9000632d50006b49500066,
0x66000cc70a54212a009d3da8425c4fc8449d084b00162f893e1c2fc93e1d1c2a00e3614704e32bd000192dd0006419d000271990001a0670006202eb000300ab00012b9000142d900063,
0x66000cc70a54212a001e3da93e5c2390007a3b870e4c08b0007b3fa81e5e402a005e214068000d1000794dc8569549c80e8549870c8418001e0003d0007817c01c0030093e1e33081c2a3287082807e03e001c2a00e3614704e31590001e15d0002116100023067000622dd0006401cb000929d000162b10001319d000271990001a02eb000300ab00012c1000152e100068,
0xa006b4349186b1a812e07216a001e176a00951a2a00d342c80c69210066001c404000428708680cc70c30080706305d4954d31c813e060aa0540034a82c341eea002e35a93e3c34082a2e4dc8089549c80e8533882a2c32081c264d870a9449870a8431870e2417c01c0032c80a2933081c2a3287082807e03e0037a81c3e382a003e30093e1e19d000271590001e15d00021161000231990001a018b0008059000261550001c054b0005010b000601cb000929d000162a100012067000622c1000152e1000682b1000132ad00018014b0007,
0xa002e1ec0540034082a2e0a870c3032081c2634a9667031870c243c870a500ce06600212a001e214068000d10007d23807a000f50007c33081c2a3287082844a81a7230093e1e07e03e00452856f21c2a00e3652808f3614704e341470463610704e241070462594704c31f0056004d48569318001e0003d000781550001c15d0002116100023054b00052a1000121590001e2b100013035000672e1000682c1000151990001a19d000276570001b010b000600ab000102eb0003067000622d50006b49500066,
0x8426a33081c2a0850002932870828082b000b2b100013,
0x8424a3b30002e08470c9c08a8449d4fa80e9d23aa001e4fea009d214968e321006600616a00e30cc5086030083e1e0aa508a02fc83e1d1c003e0007d0007f41481e6343282a6e41081e6240c80a6142081e6640870e6041870e643907044239470443594704c3442a006e1f00560018001e0003d0007817c01c0031481c2332082e2605d0007e311000054dc8569549c80e8549870c842b10001301cb00091590001e15d00021161000231990001a19d00027010b000603500067059000262e1000682c1000152dd000642bd00019054b0005014b000738d000220670006229d000162a1000122950001730d0001f1550001c02eb000300ab0001,
0x82c543da8425c3c870a50085000293fa81e5e0ce50a18082b000b2f893e1c30093e1e07e03e001c2a00e361481ee360c80ae1402a005e60900073514868a3214068000d10008039870e4458c704c1588704c003d0007831481c2305d0007e05900026014b00072d9000632b9000142e1000682c1000151990001a19d000271590001e1610002349500066067000622950001730d0001f00ab0001,
0x93e3a33081c2a3507063237282e3e32870828082b000b30093e1e07e03e002b100013032b00042e1000682c100015,
0x9523e1eaa00c930081a1e34082e2e1709163735c82e352f882a1c33081c2a3547063334c706312e870a1832870828082b000b17c01c001a002e0019d0002717900069035000672c1000152dd00064054b00052d9000632b10001300eb0002032b0004,
0xa001e214968e021006600408708600cc5086030083e1e0aa508a007d00083366a00371c8042005ac842c9084b00164ac844891cc044000890007558c704c1588704c01a002e0060a81ce261280ae3616a00e31c100082382a003e23807a000f50008105d0007e594704c3590704c21590001e15d0002116100023010b000603500067059000262e1000682c10001548d000242ad000180670006202eb000300ab0001014b000719d000271990001a,
0x1000730d10008460a81ce261280ae3616a00e31c100082382a003e23807a000f50008105d0007e594704c3588704c0590704c2014b00071990001a19d0002715d00021161000230670006202eb000300ab0001,
0x9048714ea006a4a070a864a682c971a812e070d2068004e6a0097216a001e2100660043081e6a0cc70c3c428708681c813e060aa0540037a81a3e1eea002e382a003e23807a000f50004743a81e6e34092e2e1a2a00d35d4706d330093e1e07e03e0008ab00161c2a00e33308402a1c404000086b0012614704e340870460080b0014310704224d485693442a006e1f00560003d0007803b00085495000661550001c1610002319d00027059000261590001e15d0002103500067067000622c1000151990001a00eb0002032b00042e1000682b10001300ab000102eb00032d50006b,
0x702ad0420200053e97aed186a006d006b000002eb0003032b000463f0006c17900069,
0xb001608870e6c0868426d43a80c6d41c80a6541870e6439c80c4539870e4406700062018b000829d00016014b0007,
0xa00d31c49402a5d4954d33328426a084b00161eea00ad43282a6e41070e6208870e6e53c702ad42070e6631070e2204202000186a006d43d00088594704c34d485693442a006e1f00560018001e0003d0007833c7022d03b000851a002e0005d000861990001a2b10001317900069054b000506700062006b000002eb0003032b0004161000231550001c2d50006b4950006600ab0001,
0x82e6c428708683b88424c0aa5082a08500029082b000b03b0008505d000862b900014010b000605900026032b0004,
0x8449d08870e4c4fea009d17c91ce33ba8666c21006600616a00e30cc508602fc83e1d1c003e0007d0008a594704c318001e0003d000783387022c03b0008539870e444dc8569549c80e8549870c8460c80ae1609000730d10008905d00086588704c058c704c1067000621990001a19d00027010b000603500067059000262dd000642bd0001900ab0001014b000729d0001601cb0009032b000402eb0003,
0x706223129402a082040001c6a00d35d4954d31eea00ad53c702ad0420200033282e2e186a006d34281e6e43c80c6d442a006e18001e0033c7022d1a002e00032b00042b1000131990001a17900069006b000002eb00032c100015018b0008161000231550001c,
0x70ad20ce066005d2808d3212a00935d6a00d30d2868b31c49403e556a00b330082a1e1c80420036082e361a50000c2f070a1a08500029354706333507063239b0008a082b000b1a002e00382a003e23807a000f50008b43b0008c05d0008603b0008503d000784d4856931f005600594704c3010b00061990001a054b00052e10006800eb0002032b00041610002315d000210670006202eb000300ab00012d50006b49500066,
0x954d31eea002d5d6a00d3184020001c40400004070e2208070623312968a2316968a30d206800512866e2216a001e516866e361280ae321006600616a00e30cc5086030083e1e1c003e0007d0008d23807a000f50008b43b0008c1a002e0005d0008633c7022d03b00085594704c3590704c21f0056004d48569318001e0003d00078179000691990001a00eb0002032b000449100065495000661590001e15d0002116100023014b000719d00027010b000603500067059000262e1000682c100015006b000002eb00032d50006b0670006200ab0001,
0x9180b2b68448b08870e68176a00b54b6842cb0d20680042a81c6a55c968b55b6a00cb216a004e43282a6e35c82e351a002e003c08424e4dc8089542081c6605cb00103a081e4649c80e854d870c944190005408250ac439870e4449870c84594704c3442a006e1f00560018001e0003d000781e80520034c852310aa5080b1c8042003b08424a084508480a50008e390704422ad00018295000174950006619d000271550001c1590001e16100023054b00052dd000642c100015010b00062a10001201cb000929d0001606700062014b00072b10001302eb00030590002603500067032b000400eb0002006b00002cd0001d30d0001f00ab0001,
0x82a3c37a81c3e35870c3436893e3830093e1e0ce50a84329000071c2a00e3080b0010614704e334900008084508480aa5080b0a50008e382a003e23807a000f50008f054b00052e1000682c100015014b0007067000621990001a19d0002700ab000102eb00031610002315d00021032b000400eb0002006b00000590002603500067010b0006,
0x14007216a004e1c6a00c33c09304e1c093e3e1a6a00b334081c2e554706b333870e2c08a044001cea003736491637172a00c95ac87ac94ac80e894a870a8817c01c00382a003e23807a001550001c1590001e161000231990001a19d000272c10001500eb0002032b0004067000621790006901cb00092ad0001815d00021,
0x9304e1a6a00b33c2a004e554868b3214068000d10009136082e36082b000b35c82e351a002e0005d000900f50008f35481c3335081c32594704c31f0056004d4856931e8052003490000834c8523107e508441c8042003ac842493b08424a084508480a50008e390704422c1000151990001a1550001c1590001e161000232e1000682dd000642d50006b2d10006a2b10001302eb00030590002603500067010b00062ad0001838d000222cd0001d30d0001f495000660670006200ab0001,
0xa00c31c4140071c093e3d216a004e37ea003d3c09304e184020001a6a00b304021834554706b308a044001cea00361509068b4b070a8a33c7022d1990001a19d000271550001c1590001e161000232c100015032b000400eb000215d000214950006602eb0003006b0000,
0x9304e1a6a00b33c2a004e554868b3214068000d10009323807a0036082e360f5000544b6842cb354706333507063241a8426c5b6a00cb082b000b43b0008c1a002e0035c8523505cb00123387022c31c7022503b000923b08424a1c8042000845084807e508441e8052000a50008e18001e0003d000784d4856931f00560039070442594704c32c1000151990001a1550001c1590001e161000232e1000680670006200eb0002032b000419d000272dd0006402eb0003006b00002b100013010b00060350006705900026495000662d50006b00ab0001,
0x1e00182a009d03d000744fc93e9d1f0956f0210066004dc8089544870e700cc22e3d4d870a94608704e064a81af2652808f3610704e24bc82a8d49c80e8549870c844ac80e894a87088807e03e001c2a00e3614704e30af00094010b0006067000622ad0001801cb000919d000271990001a02eb000300ab0001054b000529d00016035000676570001b,
0xa005d184020003fc93e5d0402163d3bc7024d3dc808553d870e540af0009439c80c4539870e4402eb000306700062006b0000032b000429d00016018b0008010b0006,
0x8425e084b00163e081e560890003903d00096402a005e214068000d1000953d870e540af0009417c01c0030093e1e1c2a00e3614704e32e100068067000621590001e161000232c10001519d000271990001a02eb000300ab0001,
0x82a3c36893e3835870e3434870e30054b000506700062,
0x702c9042b001803e01e005ae966e9086842e9182a00a962ea00e91a412e06170916571a2a00d33e6a00575d4956d31cc13e071f2a002e1c4040001ec05400080706300a870c3434a82c3435a93e3c34082a2e3d481a533dc8085533882a2c32081c263cc8085139c80c453d870a5431870c243c870a5039870a440ce06600212a001e214068000d10009837a81c3e382a003e23807a000f50009733081c2a52c80aa94ac80e8932870828528708a84a87088830093e1e07e03e001c2a00e3614704e360c704e139470443594704c30af00094006b0000032b000419d00027179000691990001a1550001c15d000211610002305900026054b000503500067010b00062a10001238d00022018b000829d000161590001e2b100013014b000701cb00092ad000182e1000682c10001500ab000102eb000306700062,
0x82aed62c842e961c97ae560c97ae10850002952c80aa94ac80e8923aa003e082b000b528708a84a8708883810008207e03e0050c80aa1508708a00af0009405d00099054b000563f0006c014b000701cb00092ad0001815d000211610002348d00024,
0x81a1a2e870a182f282c1e082b000b302a001e07e508e023897ae3214968e3210966e30ce866e3616a00e31c10009a41481c6340c80a6141c80a6540870e6041870e6439470443594704c351481ca339c80c4539870e4451c82ea549c80e8549870c8405d0009950c80aa1508708a00af00094035000672b100013059000262c1000151590001e15d0002116100023010b00061990001a19d00027014b000738d000220670006248d0002429d0001601cb0009018b00084950006602eb000300ab0001,
0x8425e085000293e081e56082b000b03d0009630093e1e07e03e003d870e540af00094402a005e2e1000682c100015161000231590001e06700062,
0x91e5e30081a1e182a00ad3f88425c2f882a1c53c82aad085000292e870a1852c80aa94ac80e89082b000b528708a84a8708880af00094035000672c10001517900069054b00052d900063014b000701cb00092ad00018,
0x9304e1a6a00a33b08424a1c8042002c1000151990001a19d000272b100013,
0x70cae03f0003908ab00160870009e3c28545e30083e1e07d0009d542a00ae1ec054000a8708e060a81ce20ce866e361280ae3616a00e31c10009c402a005e214068000d10009b51c82ea549c80e853d870e5449870c8439070442594704c3590704c217c01c0051481ca350c80aa1508708a00af0009405d00099067000622e1000682c1000151550001c15d00021014b00071990001a19d000271590001e1610002301cb000929d000164950006648d0002402eb000300ab0001,
0x940381c6a00d336a81a3a2e870a1833081c2a5d481ad337282a3e082b000b328708285cc808d136081c3607e508a05c870ad035870e3434870e3058c704c11a002e000ce866e351481ca350c80aa1508708a00a8708e060a81ce261280ae3616a00e31c100082382a003e23807a000f50009f05d00099594704c3590704c20af000941990001a035000672b100013054b0005010b00062e100068059000260670006202eb000300ab0001014b000719d000271610002315d000214950006648d00024,
0x70a18082b000b2ea81a1a07e83e1e2f282c1e302a001e214068000d1000a0210966e3616a00e31c100082382a003e23807a000f50009f05d0009951481ca350c80aa1508708a0594704c30af00094035000672b1000132e1000682c100015059000261590001e15d00021161000231990001a19d0002749500066014b000748d000240670006202eb000300ab0001,
0xa003e38081c3e23807a00379000980d250a440f450ac432900007080b00100850003e30093e1e07e03e005d2852f21c2a00e3652808f3614704e3610704e20af000940a5000a115d0002116100023014b0007067000622e1000682c1000151990001a19d000276570001b010b000600ab000102eb0003,
0x706b308a04400556a00b31cea003323897acc1a4930cc1a8932cc5ba80ecd5a8842c84b882a8c3bc8424d4a8708881c8042003b88424c39c80c4507e508c408250ac40850003639870e4449870c84588704c00af000943548523331481c235bea00cd1e8052000a5000a117c01c0005d000a200eb0002032b00041990001a01cb0009054b00052bd000192b900014018b000829d00016010b00060350006706700062014b0007179000692d50006b2950001730d0001f,
0x81c3a2f081a1a36870e382e870e18035000672b100013,
0xa00361509064b3b08424a1c8042003b6844cb084b00161cc044003907044239470443594704c336082e3635085232311000055b6a00cb1a002e0005d000a21e8052000a5000a123807a000f5000a315d00021161000232b10001319d000272e1000682d10006a0670006202eb000300ab0001,
0x13e071cea00371f2a004e364916373c09304e172a00c91a6a00b35ac80ec9554706b35a8708c807e03e001c2a00c33b08424a1c8042003ac80c491c49403a08450a48214068003a870a4808250a502f081a1a0d1000a40ce50a880aa508882e870e1808b000a537282a3e382a003e23807a000f5000a336082e3635c82e351a002e0005d000a2354852333508523234c852311e8052000a5000a131481c233110000517c01c0039070442594704c30af000941550001c1590001e161000232c10001519d00027179000691990001a01cb000900eb0002032b00042b100013018b00082ad00018014b000703500067010b000605900026054b000515d000212e1000682dd000642d50006b2d10006a30d0001f2cd0001d295000170670006202eb000300ab0001,
0xa003d18001e0023807a0003c216330f422e3d0ce06600212a009e5008209e37c80a3d184020004f893e9c379000984b90005e040216344d870a940af000943287022803b000a630093e1e2fc93e1d1c2a00e3614704e302eb0003067000621590001e15d00021014b00072bd000192dd0006419d000271990001a00ab00012c1000152e100068032b0004,
0xb001608870e5c086b00123fa81e5e0af0009403b000a630093e1e1c2a00e3614704e3067000622c1000152e10006819d000271990001a02eb000300ab0001,
0x91656172a00e93e28425e62c842e9084b00180402163d03f000a83d081a523d870e543c870e503907044260c704e130093e1e52c80aa9528708a84ac80e894a87088807e03e001c2a00e3614704e30af00094402a005e214068000d1000a71790006919d0002702eb00030670006203500067161000231590001e2ad0001801cb00091990001a00ab0001014b00072c1000152e100068,
0xa00571cc13e073e4916571f2a002e172a00a91ec054000a8708481a412e0634092e2e3aa81e4a1a2a00d35d4706d308ab00163b293e5a3308402a1c40400018001e000868425e3f282a5e3dc808553d48085339c80c4508070a5e03c216333e070a563d870a543d070a5239870a440ce06600212a001e23807a000f5000a9402a005e214068000d1000a752c80aa9528708a83947044303b000a63107042230093e1e4ac80e894a87088807e03e001c2a00e3614704e30af000941550001c15d000211610002319d00027179000692c1000152b1000131990001a00eb0002032b0004054b0005010b0006018b000829d0001602eb00031590001e014b00072ad0001801cb00090670006200ab00012e100068,
0x930ce1a6a00b34c08208e5b0820ca554956b34b90005e040702ed1f3000700d250a465a8842c803eb0012080b00103b08424a1c8042000850003e5c2a00ce5d2852f2354852331e8052000a5000aa4a87088807e03e001c2a00e3652808f3514704a3614704e3610704e23147042339070442588704c00af0009403b000a61990001a2c10001506700062006b000002eb0003032b000463f0006c014b00072b1000131550001c1590001e2d50006b19d000276570001b010b000600ab0001,
0x10008c03d00074594704c303b000a605d000ab0670006202eb000300ab0001,
0x97afc23aa003e4789407c67aa00fc578940bc38082e3e3f88425c1489029b4f882a9c4ec80e993709403a30082a1e35081a322ec808192f882a1c4f070a9a4e870a982f070a1a310706222e870a18082040004f6842db1c6a00d3558956b45d4956d31f3000ac4388426c594704c33387022c5f6a00db1a002e0034870e3035870e344d4808934d070a9203b000a63d870e5441870e6445870e7451882ea405d000ab508708a04d882c9449870c844c870a903d481a533cc808513c870e500af000943947044315d0002116100023054b000501cb00092e10006803500067010b00062ad000182d900063032b00041990001a02eb000300ab000138d00022059000260670006249500066,
0xa007d47c8087d1840200047870e7c04070e7e08ab0016087000ad43d000880af0009433c7022d03b000a6010b00060670006248300025032b000402eb0003006b0000,
0x708e862aa00e80aa854d314c9043714890237170916375d6a00d3366a00371c49403e1cc0440030082a1e36082e3608823e342f070a1a3547063335070632082b000b594704c31a002e0005d000ab4d4808934d070a9235c8083535870e340af0009431c7022503b000a6382a003e23807a000f5000ae1550001c1790006919d000271990001a054b00052e10006800eb0002032b00041610002315d0002102eb0003006b0000010b0006067000624950006600ab0001,
0x152071f300070216a001e03e01e0021006600182a003d0cc70ad2184020005d2808d304070e221eaa00c35d6a00d33128402a1c404000594704c31a002e001c003e0037c83e3d33c7022d35c8083535870e3431c7022533281a3a36883e3834870e300af000943287022803b000a637282e3e30083e1e05d000ab382a003e23807a000f5000ae1590001e15d0002116100023010b00061990001a19d000272b1000132c1000152e10006803500067032b000402eb0003006b00000670006200ab0001,
0x706a3516866e308a044000cc70ad21cea00375d2808d3364916375d6a00d3172a00e135481a331c49402a1749182a3147062331070622083000b060c80ae133281a3a608708e037282e3e616a00e336883e380aa508a030083e1e1c003e0007d000af594704c358c704c1328702281a002e0005d000ab34c8083134870e3035c8083535870e340af0009431c7022503b000a6382a003e23807a000f5000ae00eb0002032b0004010b00061990001a1790006919d00027035000672b100013014b0007059000262e1000682c1000151610002315d0002102eb0003006b00000670006230d0001f00ab0001,
0x1e00182a003d03cb00181840200037c80a3d2fc8081d04070e3e37870e3c2f870e1c08ab0016086042001cb000b1382a003e23807a000f5000ae0af00094014b0007010b00062bd000190670006215d0002116100023,
0xa005d1840200017c91c6340c7026104070e56416868e303e81e5e3e28425e616a00e33fc83e5d3f883e5c30083e1e1c003e0039470443594704c303b000a6402a005e214068003b88424c3dc808553d870e540af000943bc8424d39c80c4539870e44006b0000067000621990001a19d000272e1000682c1000152bd0001929d00016018b0008010b00062b900014161000231590001e02eb000300ab0001,
0xa00e962c80ce91709165e3f882a5c628708e83f09545a3e8954580aa0540052c80aa92f070a1a2e870a184ac80e891ef0009d528708a8082b000b4a87088807f000b351c82ea549c80e853d870e5449870c8403b000a605d000ab50c80aa1508708a00af00094402a005e214068000d1000b23a90000d3b08424a390704421790006919d00027018b0008054b0005014b000701cb00092ad0001829d00016067000622b10001302eb0003161000231590001e48d00024,
0x44001cea003708870692364916374d287ad2172a00e93d070a525d2808d362c966e90ce066005d6a00d3212a001e1c49403e30082a1e35c82c355ac842c936082e3652c80aa92f070a1a34c706314ac80e893547063335070632528708a8082b000b4a870888594704c358c704c10af0009431c7022503b000a61a002e0005d000ab214068000d1000b21c804200382a003e23807a000f5000b4032b00041790006919d00027010b00061990001a1590001e15d0002116100023054b00052e10006805900026014b000700eb000201cb00092ad0001802eb0003006b00000670006200ab0001,
0x702ad0420200053ea00ad186a002d1ec152061f0956d31eaa00c35d6a00d318001e001c40400003c70c223d48085308070623312966623d070a5231696663412868e20ce06600416868e361280ae3212a001e616a00e330083e1e1c003e0007d000b523807a000f5000b43907044239470443594704c3590704c233c7022d03b000a61a002e0005d000ab214068000d1000b2006b000002eb0003032b0004179000691990001a19d00027010b000600eb0002014b00071590001e15d00021161000232e1000682c1000150670006200ab0001,
0x81e5e03cb00183f870e5c04070e5e402a005e214068000d1000b230081a1e2f870e1c08ab0016087000b60af00094067000622c10001503500067161000231590001e,
0x100029082b000b05d000ab,
0x702ad0420200053ea00ad186a002d18001e001ec152061f0956d303c70c221eaa00c35d6a00d3312966621c404000412868e2080706e361280ae3616a00e31c003e0007d000b83d4808533d070a520ce06600212a001e23807a000f5000b730081a1e2f870e1c08ab0016087000b6214068000d1000b23907044239470443594704c3590704c20af0009433c7022d03b000a61a002e0005d000ab006b000002eb0003032b0004179000691990001a19d0002700eb0002014b0007010b00061590001e15d0002116100023035000672c1000150670006200ab0001,
0x6600212a008e0cc70ca44c08208e51a956b41ec15407040702ad55a97af41f30008753e97aed1e805200358852343187022403b000a64b882a8c4a87088807e508c40a5000b90af0009449870c841550001c1590001e15d000212c100015006b000002eb0003032b000463f0006c054b00050670006203500067010b00062d900063,
0x82cb551c82ea555e820b754c706b150c706a104070e3e08a044001cea0036382a003e239000ba3649043714ea00ca65a80ef51509068b5b0842ca45c8087541c80a654b070a8a43d0008845870e7441870e64590704c233c7022d03b000a6566a00b71c80420049c80e8549870c8439c80c4539870e443547063336082e3635070632082b000b65ea00f51749188b4ac80e894a87088807e508c40af000944b6842cb594704c35b6a00cb1e8052000a5000b91a002e0005d000ab0590002600eb00020670006215d00021161000231550001c1590001e19d0002701cb000949500066010b0006014b000702eb000300ab00012ad00018035000672e100068032b000429d00016018b0008006b0000,
0x154071eea00ad1f30005418001e0003c7026d41a97ae443e97aed1e805200518868a43187022461a842ec63a80ced53c868ad4bc82a8d4ac80e8949c80e8533c7022d538868ac0d1000bb3387022c03b000a64b882a8c4a87088807e508c40a5000b90af0009449870c841790006906700062006b000002eb0003032b000463f0006c054b000503500067010b0006018b000829d0001601cb00092ad00018,
0x1000961c2a00c317c91c2e03e81e561c49403e3428523e3e28425e594704c33387022c03b000a61a002e001e8052003d870e540af0009436082e3635070632082b000b07e508c40a5000b905d000ab402a005e214068000d1000bb382a003e239000bc1990001a19d000272c1000152e1000681610002315d000211590001e0670006203500067010b0006032b000402eb000300ab0001,
0x9068b152a00364b08448a1cc0440008870e1c2fa81a1e303000bd239000bc36082e3635070632082b000b07e508c40af000941c8042004b6842cb594704c35b6a00cb1e8052000a5000b91a002e0005d000ab4950006615d0002116100023491000652b10001306700062035000672c1000152e100068032b0004010b000619d0002702eb000300ab0001,
0x11606182a003d172a00c91a6a00b31840200037c80a3d17c91c3a2fc8081d2f081a1a554706b304070e3e37870e3c36870e382f870e1c2e870e1808a044001cea003637282a3e1509068b5ac842c936082e364b070a8a4ac80e8935070632082b000b4a87088858c704c10af0009403b000a61c8042004b6842cb594704c35b6a00cb1e8052000a5000b91a002e0005d000ab382a003e23807a000f5000be19d00027179000691990001a014b0007010b00062bd00019035000672b10001300eb0002032b00040670006215d0002116100023054b0005495000662e10006801cb00092ad0001802eb000300ab0001,
0x706223129402a082040003328523a37282e3e1c6a00c32f083e1a30083e1e1c003e00594704c31a002e0005d000ab1e8052000a5000b9032b00042b1000131990001a19d000272d10006a2e1000682c1000150670006202eb000300ab0001,
0x9304e1a6a00b33c2a004e554706b31f013e0708a044001cea003736491637172a00c91c2a00c317c91c2e1c49403e3428523e594704c33387022c1a002e001e80520035c852350a5000b931c7022503b000a61c8042003b08424a390704423547063336082e3635070632082b000b05d000ab214068000d1000bf5ac842c94ac80e894a87088807f000c0382a003e23807a000f5000be0af0009458c704c12c1000151990001a1550001c1590001e1610002300eb0002032b000419d00027179000690670006200ab00012ad0001801cb000915d000212e1000682b10001302eb00032dd00064006b0000,
0x9068b152a00364b08448a1cc0440008870e1c2fa81a1e303000c136082e3635070632082b000b07f000c0382a003e23807a000f5000be4b6842cb1c804200594704c30af000945b6a00cb1e8052000a5000b91a002e0005d000ab4950006615d0002116100023491000652b10001306700062035000672c1000152e100068032b000419d0002702eb000300ab0001,
0xa003e23807a00381000c00f4508c807d000b808ab0016087000c20a5000b915d0002116100023010b00060350006705900026,
0x3000061000c3,
0x10000b061000c3,
0x8304529d0001638d00022061000c3,
0xb000e061000c3,
0x2e0005d000c7,
0x10000605d000c7,
0x82e2529d0001630d0001f05d000c7,
0x6600212a00930cc508604d4856931c8042001c40400007cb000b080b000f1990001a1a5000c41a1000c8010b00060350006705900026495000662d50006b05d000c7061000c3,
0xa00a31ec0540051481ca30a850ad01c8042001c003e0007cb000b080b000f0af000cb1990001a19d000271a5000c449500066014b000705d000c7061000c3,
0xa00a351480aa31ec0540051070ca20a870cb20ce0660055280ab3212a00934d4956931f30007003eb001103b000cc556a00b31c8042001c4040001c003e0007cb000b080b000f1990001a19d000271a5000c4014b0007495000661a1000c82d50006b061000c305d000c7,
0x54001eea00a30a870c3251481ca30ce50a901c8042001c003e0003e50c3035282e363628403e382a003e23807a000f5000cd50c80aa1508708a00af000cb30083e1e07cb000b080b000f1990001a19d000271a5000c449500066014b000705d000c72e1000682c100015061000c31610002315d0002148d00024018b0008,
0xa0093210066004d4956930cc70c321f3000700aa50c2203b000ce35282e363628403e382a003e03e50c3023807a000f5000cd50c80aa1508708a01c8042001c40400030083e1e07cb000b080b000f0af000cb1990001a1a5000c41a1000c8495000662d50006b018b0008061000c305d000c72e10006815d0002116100023014b000748d000242c100015,
0x200004070e3e186a003d0d250a42382a003e18091ec303e81ec358c87ac123807a00596a00c337c8523d0f4508c01e8052000a5000cf0af000cb2fc83e1d1c003e0008a5060733c8402d07cb000b1c404000080b000f06700062014b000705d000c715d00021161000234950006648d0002438d000221990001a19d000271a1000c8010b000603500067059000262dd000642bd00019006b000000ab000102eb000331d000ca061000c3,
0x70642032b0004087000d0,
0x70643032b000400eb0002087000d0,
0x830462a100012061000c3391000d1,
0xa00931c89424e210066003c28666e0cc508603408402e07cb000b1c4040004d485693442a006e1f0056001990001a1a5000c41a1000c83a1000d32c100015010b0006035000670590002605d000c7161000231550001c2d50006b49500066,
0x9328e1aaa00734b08448a1cc0440045470673088306f32c1000151990001a491000652b10001300eb0002032b0004087000d0,
0x9068b152a00664b08448a1cc04400088706e3616a00e31c003e0007d000d54b681a9b4c28569e4f6a009b502a009e4ec8569930081a1e42086666210066002ec808192f882a1c0cc508682e870a18083000d41f005600495000661550001c16100023491000652b10001300eb0002032b0004087000d01990001a19d00027035000671a5000c41a1000c81590001e15d000212c1000153a1000d3010b00062ad00018054b00052d90006305900026,
0x2000186a006d0407028d43c9426d4be8569d1caa00934fea009d41c86665210066000cc508602fc83e1d07cb000b1c40400018001e000807062203d0007033c7022d31282e2617c91c2603a81c261f0056004d48569317900069006b000002eb0003032b00041990001a1a5000c41a1000c839d000c631d000ca010b000603500067059000262dd000642bd0001905d000c72a100012319000c92d50006b49500066,
0xa00e31c003e00614706e307c306f3087000d0032b000400eb000219d000271990001a,
0x1000d808a844894af000d6083000d4321000d748d000242ad00018,
0x9425e402a005e1caa00a3214068001ec054000d0508e00a850ad01c003e0030083e1e07cb000b0ce50a901590001e161000231990001a19d000271a5000c4010b00060350006705900026014b000705d000c72c1000152e100068,
0x9523e1eaa00c3382a003e59487ac323807a000f5000da3e081a563d8830543c870a5034081c2e0ce50a9051481ca350c80aa1508708a00af000d91c4040003388402c1c003e0030083e1e07cb000b1990001a19d000271a1000c815d000211610002349500066395000d2035000673a1000d3061000c32d9000632c100015014b000705d000c72e1000682b900014319000c948d00024,
0xa00573e4916571cc04400172a00a91ec0540008850c8818001e000a870c902140680003d000704ca81a920d070a921f0956934d2808934d6a0093210066001c40400003b000db3dc808553d870e5452c840a94ac80e894a870c8850c80aa1508708a03d481a533cc808513c870e500af000d919d00027179000691a5000c4018b0008061000c30350006749100065495000662d50006b010b00061990001a1a1000c8395000d238d0002248d00024014b00072ad0001801cb0009087000d039d000c606700062,
0x10007003e81e4e1f0956d33b870e4c594706c32c1000150670006200eb0002032b0004087000d0,
0x54001eea00ad0a870c9018001e004ca81a9203c7026d4d297ad243e97aed179000690350006749100065006b000002eb0003032b000463f0006c,
0xa00aa1ec0540053070caa0a870c3a1550001c15d0002119d000271a5000c4087000d0,
0x70cb80aa0540056aa00b81eea00ad18001e0003d000df37282e3e382a003e239000de53c932ad1489025714c90457170916571aaa00533e6a00571cc04400089000dd3c283e5e402a005e214068000d0508e030083e1e5d280ed35d6a00d3087000d015d000211a5000c41790006905d000c7161000231990001a1a1000c81590001e010b0006035000670590002601cb00092c1000152e100068,
0x956d01f2a006d588708c05ca820d2184020000aa508a004070e760d2068004628407e216a005e4009425e43c9426d1cb000dc41c866650cd000e05d280ed33d481a5352c840a93e081a563dc808553d081a523cc808514ac80e893d870e543c870e504a870c8850c80aa1508708a00af000d933c8402d5d6a00d31c40400030083e1e07cb000b03b000db17900069010b0006035000670590002606700062483000251590001e1610002339d000c631d000ca01cb0009395000d23a1000d3391000d138d000222ad00018087000d02c1000152e10006805d000c71a1000c81990001a2bd0001948d00024014b0007,
0x70a920d2068004d280893216a001e4d6a00931c40400030083e1e07cb000b03b000db23807a000f5000e1010b0006495000661590001e15d00021161000231990001a1a5000c41a1000c82c1000152e10006805d000c7,
0x2000040702ad186a002d53ea00ad18001e001f0956d003c70c2a3c870a501ec152060ce0660033c8402d03b000db589000115ca81ad25d2808d35d6a00d359087ac23329523a1eaa00c359487ac31c4040001c003e002f083e1a37282e3e382a003e23807a000f5000e130083e1e07cb000b006b000002eb0003032b000417900069087000d02c1000152e10006805d000c71610002315d000212b1000132d10006a1a1000c819d000271990001a395000d249500066391000d14910006503500067010b00062bd0001931d000ca,
0x10008c4d4808934388666c03d000700cc70ad24d070a923b89424c1f0152070d2068001cb000e2216a001e211000e31eaa00c35d2808d359487ac323807a000f5000e103b000db30083e1e1c003e005d6a00d33388402c07cb000b1c40400005d000c7010b000649500066399000c52b9000141590001e15d00021161000231990001a19d000271a1000c8395000d22e1000682c100015319000c9,
0x708e80aa0540062a830ec63a80ced1eea00ae538932ac53c932ad54082eae33c82e2d1aaa007353081caa52c80aa933882e2c32c80a294c1000d545470673528708a8328708280af000d91cc044004ac844894b08448a089000d8083000e4061000c3018b000863f0006c1550001c15d0002105d000c72bd000191990001a014b00072b9000142ad0001800eb0002032b0004087000d02b1000134910006548d00024,
0x702cd5bea00cd042820e203e81ee21e8952b0608708e04c870c9054a81ab20aa05400552808b31eea00a3556a00b34107066217c01c0051081ca251481ca350c80aa1508708a00af000d961280ee3616a00e31c003e0007d000e541470663083000e4006b000002eb0003032b00041790006903500067010b00061990001a19d000271a5000c4087000d000eb000201cb00094950006648d00024014b000749100065,
0xa009a14c9047745481c73210066004f081a9a46081c7644c80a710cc508e04e870a9845870e7444870e700d206800216a005e4009425e1cb000e63d481a533e081a563cc808513d870e543c870e500af000d94b08448a30081a1e2f882a1c2e870a18466a00771cc04400089000d8083000e407d000e51590001e15d000211a1000c81a5000c403500067014b0007010b0006059000260670006216100023395000d23a1000d338d000222c1000152d900063054b00052b10001349100065,
0x87ae30f5000e7616a00e31c003e0007d000e551481ca350c80aa1508708a00af000d941470663083000e41990001a19d0002749500066087000d0032b000400eb000248d00024014b0007,
0x68000d070e74216a001e0f687ae323897ae3616a00e31c003e0045aa007407d000d51749189b1509069b4c282c9e1489029b4f6a009b502a009e514820a3184020004f09569a4ec956994d49569321006600040702ed1f3000700cc2183303eb001303b000e830081a1e4b08448a4ac844891cc044002f081a1a2ec808192f882a1c089000d841470663314706232e870a18083000e450c80aa1508708a0014b000700eb00022d900063054b0005010b00062ad0001848d000242b100013491000652c10001503500067061000c3087000d063f0006c032b000402eb0003006b00002d50006b495000661a1000c81a5000c40590002619d000271990001a1610002315d000211590001e06700062,
0x1000e90af000d9,
0x52000a5000ea,
0x50848087000d00590002603500067010b00060a5000ea,
0x852342d900063319000c90a5000ea,
0xa00c359487ac31c003e000f450ac007cb000b1c4040001990001a19d000271a1000c81e9000eb49500066395000d2014b000705d000c70a5000ea,
0xa008a210066001ec054000cc70ac80a8708c85aaa00c814c90477148902771709167746081c7645c808753e081a564547067345870e743d870e5407e508c017c01c000d250a4841c8306540c706614b08448a466a00771cc04400089000d8083000ee1550001c1590001e15d0002119d000271a1000c81a5000c41e9000eb0af000ec17900069010b0006035000673a1000d300eb0002032b0004087000d006700062059000260a5000ea2b1000134910006531d000ca061000c305d000c7014b0007,
0x50c090cc70ac80a8708c803c7024d5aa82acc5ba80ccd3be87acd598932c44bc9328d1aaa0073454706730d250a485bea00cd17c01c001cc044004ac84489089000d8083000ee589000110f5000ef061000c300eb00020af000ec006b000002eb0003032b0004054b0005018b0008399000c52bd000191990001a087000d02ad0001848d000241e9000eb179000690a5000ea05d000c7014b0007,
0x9403e1c6a00c330083e1e1c003e0007d000f0382a003e59487ac323807a000f5000ef36081c361990001a19d000271a1000c81e9000eb2e1000682c10001515d000211610002349500066395000d2359000ed,
0x87ac3596a00c30f4508c01c003e0007cb000b1c40400049500066395000d21990001a19d000271a1000c81e9000eb010b000603500067059000260a5000ea05d000c7,
0x70622032b0004083000f2,
0xb001303b000f1061000c3083000f2,
0x82e262a10001205d000c7311000f3,
0x852322d10006a0a5000ea311000f3,
0x70248032b000403f000f4,
0x7024c032b000402eb000303f000f4,
0x7024d032b000402eb0003006b000003f000f4,
0x21833087000d003b000f1083000f2032b000403f000f4,
0x7026d03b000f1032b000402eb0003006b000003f000f4,
0x702ed03b000f163f0006c032b000402eb0003006b000003f000f4,
0x852362e1000680a5000ea321000f5,
0x66000cd000fa,
0x2000041000fc,
0xa009e15d000211590001e211000fe,
0xa007d185000ff,
0x8527d0a5000ea43d000fb47f00101,
0x8085d3bd000f9010b00063ff00102,
0x82c5c3b9000f8059000263fb00103,
0x70c9a0aa054004f282c9e1eea008e4c1000d507e508c003f000f4087000d005900026503001001550001c1590001e15d00021211000fe1e9000eb083000f2010b0006035000670a5000ea,
0x7a000f500105,
0x87ac3395000d2495000660f500105,
0x50c2a083000f203b000f1032b0004061000c3018b00080f500105,
0xa003e1610002315d0002123900106,
0x70c18087000d00ab00108,
0x70c1a087000d003f000f40ab00108,
0x82a3e361000fd054b000538300109,
0x954583eb001043a9000f72e90010a,
0x9403a3730010c351000f62f10010b,
0xa008e1e9000eb211000fe15d000211590001e1550001c1ed0010d,
0xa00c31e9000eb1a1000c85950010719d000271990001a1c50010e,
0x1000d5083000f24c30010f,
0x3e0007d001111c300110]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedB1 : runProof (geometry 8 ⟨1,1,0,0,0⟩ dataB1 witsB1)
    .empty 1 trackB1 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataB2 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x8000000000000000000080000000427,
0x1000000000000000000010080000000427,
0x1008000000000000000010000000000427,
0x20000000000000000000200000000627,
0x4000000000000000000040200000000627,
0x4020000000000000000040000000000627]

set_option maxRecDepth 50000 in
def witsB2 : List Nat := [0x1000588162301,
0x1000588163201,
0x1000788162301,
0x1000788163201]

set_option maxRecDepth 50000 in
def trackB2 : List Nat := [0x80c4128c6000138860040,
0x81e422906000238860040,
0x830442986000438860040,
0x854502c86001038860040,
0x954502c86001038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x832842986000448860080,
0x956902c86001048860080,
0x968a03086002048860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0xa00f319900013,
0x70012006b0000012b0006,
0x7001400ab0001012b0006,
0x7001600ab0001006b0000012b0006,
0x7001800eb0002012b0006,
0x7001a00eb0002006b0000012b0006,
0x7001c00eb000200ab0001012b0006,
0x7001e00eb000200ab0001006b0000012b0006,
0x70022006b0000016b0007,
0x7002400ab0001016b0007,
0x7002600ab0001006b0000016b0007,
0x7002800eb0002016b0007,
0x7002a00eb0002006b0000016b0007,
0x7002c00eb000200ab0001016b0007,
0x7002e00eb000200ab0001006b0000016b0007,
0x70032012b0006006b0000016b0007,
0x70034012b000600ab0001016b0007,
0x70036012b000600ab0001006b0000016b0007,
0x70038012b000600eb0002016b0007,
0x7003a012b000600eb0002006b0000016b0007,
0x7003c012b000600eb000200ab0001016b0007,
0x7003e012b000600eb000200ab0001006b0000016b0007,
0xc00018b0008,
0x100001018b0008,
0xe0001cb0009,
0x10000601cb0009,
0xa00be15d0002a,
0xa007e1610002c,
0xa003e3810002915d0002a1610002c,
0x7a0023b00030,
0x97ac138d0002b48d0002d23b00030,
0xc0000199000131610002c054b0005018b0008006b000000ab000100eb000202eb0003032b0004,
0xc0001199000131610002c054b0005018b0008006b000000ab000100eb000202eb0003032b0004,
0xc000258d00032199000131610002c054b0005018b0008006b000000ab000100eb000202eb0003032b0004,
0xc000358d00032199000131610002c054b0005018b0008006b000000ab000100eb000202eb0003032b0004,
0xa00c3594820c31e8052001c40400039481e431a002e000a42022908020220040302bd03c3027d05c2021719c02c00058202161c003e0007c2021f1990001358d0003238d0002b29500010006b0000012b0006016b000700eb0002032b000402eb000300ab0001,
0xa009d210066004fc8569d0cc70cbc0ac708e32fc7021d616a00e31c003e0007c2021f19c02c000582021617c01c00039000374bc80e8d4b870c8c0f700031012b00062bd0001201cb000902eb000300ab0001006b000019900013032b000400eb0002,
0x6800216a005d0d070a913fc8545d4ce854d10a9000385ce83ed95ee82cdd5bc97acd5ac97ac93bc80c4d3ac80c494bc80e8d3b870e4c3a870e484ac80e894b870c8c08ab000f4a870c880582021607c2021f2fc7021d5fea00dd17c01c00039000371840200057a820be066b000d016b000758d0003223b00030018b00082bd000122ad0001101cb00090f700031381000295830002e032b000402eb0003006b0000012b000600eb000200ab0001,
0xa00631a8130071cc9449d1a6a00934fea009d210066004d491a930cc70ca017aa006d50a97ae043c8406d60a80ee141c82e654dc856951f0056004cc80e914147086340c70861408708600ac708e34c870c902cc702112dc702152fc7021d616a00e31c003e0007c2021f19c02c000582021617c01c00039000371a002e001c4040001990001323b000300f70003101cb0009012b000602eb000300ab0001006b0000032b000400eb0002,
0x6800216a005d0d070e6c3fc8545d43a8547c0a90003a08a506133bc8424d1c8042000850003939c80c4539870e4449c80e85066b000d49870c842fc7021d17c01c0018001e0047a81e7e184020004948208360e81ce3616a00e3039000370a6052001eaa00c31c4040001c003e0007c2021f19c02c0005820216594820c339481e431a002e000f70003137900028054b0005006b0000012b00062bd00012018b000829d0000f01cb00092950001038d0002b58d0003202eb000300ab0001032b000400eb00021990001348d0002d381000294830002f,
0xa006e1549089344081e6e4d6a009343870e6c1c81420708a044001cea00631a89329d4fea009d210066000cc70ca050a97ae00d2868e160a80ee14ec856991f0056004d0820924147086340c70861408708600ac708e34c870c902ec702192fc7021d17c01c0018001e004948208360e81ce3616a00e3039000370a6052001eaa00c31c003e0007c2021f19c02c0005820216594820c339481e431610002c34100022199000130f70003123b0003058d0003201cb00092d100015012b00062950001038d0002b02eb000300ab0001006b0000032b000400eb000248d0002d,
0x68000d070e60216a005d40a942683fc9425d2fc7021d17c01c00039000370f7000313290001f032b000402eb0003006b0000,
0x9329d4fea009d1aaa006341486663210066001cc044000cc70ca008870e6c4ec856991f00560050a80ea10d2868a30ac708a350e820a3516a00a31c90003d42a854783dc8545543a8547c1ec054000a90003c2dc702152ec702192fc7021d17c01c000390003718001e0047a81e7e184020004948208330c70821314708230a6052001eaa00c31c003e0007c2021f19c02c0005820216594820c339481e43199000130f70003101cb0009012b000636900026379000282950001038d0002b58d0003202eb000300ab0001006b0000032b000400eb000248d0002d381000294830002f,
0xa00631a8932851f00560049f0003a414708630ac708e3616a00e31c003e0007c2021f19c02c00058202161990001348d0002d29d0000f012b000602eb000300ab0001006b0000032b000400eb0002,
0x868a3516a00a30d050ca01ec054000a90003f3bc8424d1c80420008470c881cc944894aa80e894af0003e46a8307c0665041339c830451a4030000610003b314708230a6052001eaa00c31c40400018001e0047a81e7e184020004948208360e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c0005820216039000371a002e0019900013018b00082bd000120f70003148d0002d2ad0001101cb000937900028054b0005006b0000012b000638d0002b29d0000f02eb000300ab0001032b000400eb00022950001058d00032381000294830002f,
0xa009d210066004fc82a9d0cc70ca04ec70a9950a97ae00d2868e160a80ee140c7086140870860054b00050f700031016b000723b0003058d0003201cb0009012b0006,
0x706e308ab000f00eb0002032b0004,
0x6600212a009d0cc70ca44fc8569d51a940ac4bc82a8d4b882a8c53a856bc4ac70a894a870a880ac70e742fc7021d17c01c0003900037066b000d49c80e8549870c840f700031054b000537900028016b000729d0000f01cb0009032b000402eb0003006b0000,
0xa004b1a8130071f0056001a6a00a30ac70e5c3b49184b1ec9545d3fa80c5d176a00b508a844bc3fea005d55c868b5558868b4514868a3214068000d1000431c6a00c335c852351e8052000a5000414dc80e954d870c942dc702152fc7021d17c01c0018001e00184020004948208357a820be60e81ce3594820c339481e43039000371a002e003147062331c82e2530c706211c8042003ac842493bc8424d39c80c4539870e44066b000d45a8427c0850004208300040616a00e31c003e0007c2021f19c02c000582021647a81e7e23b00030199000130f700031018b0008379000283590002401cb0009381000294830002f012b000602eb000300ab0001006b0000032b000400eb00022bd0001229d0000f2ad0001138d0002b2950001058d000325830002e48d0002d,
0x68000d070e64216a005d41a854743fc8545d0a90004445a8427c3bc8424d0850004239c80c4539870e44066b000d2fc7021d616a00e31c003e0007c2021f19c02c000582021617c01c000390003747a81e7e18402000083000400f70003135900024379000282bd00012018b000829d0000f381000294830002f012b000602eb000300ab0001006b000019900013032b000400eb0002,
0x44001cea0063088706a11a89329550e97ae11f0056004df000414147086340c708610ac708e32dc70215616a00e31c003e0007c2021f19c02c000582021617c01c00039000374cc80e914c870c902cc702111990001300eb000223b00030012b0006006b000001cb00090f70003102eb000300ab0001032b0004,
0xa00761509068b46081e764b6a008b45870e741ec154070ae056001f2a00631a89329d4fea009d210066001cc044000cc70ca0088706a150a97ae050e97ae160a80ee141481e634ec83e994b08208a40c80c614ac70a894a870a8840870e602fc7021d17c01c00494820831a002e0030c70621314706231a40300006650413061000454cc80e914c870c902cc702111e8052000a5000460830004060e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c00058202160390003718001e001610002c361000250f70003123b000301990001300eb000201cb00092b10000c018b0008016b0007012b000602eb000300ab0001006b0000032b00042950001038d0002b58d00032054b000548d0002d,
0xa00a31ec954591c8042003ee8305d3ac70a49084706613fea005d0ce50a0b40e868e1514868a3214068000d1000470a5000462ec702192fc7021d17c01c0018001e00184020004948208360e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c00058202160390003731470623083000401a4030000610004519900013016b000700eb0002006b0000032b000458d00032012b000602eb000300ab00012950001038d0002b48d0002d,
0xa00631a8932941f0056004c870a900ac708a30a6052001eaa008b4da8449c4b49068b4fa80e9d152a00764fea009d4608667621006600414706630cc70ca04b08448a1cc0440008650ca050a80ea1088706a30d2868a350e820a3516a00a31c90003d42a854783e0854563dc854551ec054000a90004846a8307c3a08304639c830451a403000061000453147062330c70621083000401a002e002dc702152fc7021d19c02c00058202161c003e0007c2021f17c01c000390003718001e003910000247a81e7e184020004910000749482083199000132d900016012b00062f90001a01cb00091610002c3610002500eb0002032b00040f7000312b10000c018b0008369000262e100017379000282a10000b38d0002b29d0000f2950001048d0002d381000294830002f006b000002eb000300ab0001,
0x9449d4fea009d1cea0063210066001a8032000cc70ca0064704a14dc70a9550a97ae050e97ae10d2868e160a80ee11f0056004147086340c70861408708600ac708e32fc7021d616a00e31c003e0007c2021f19c02c000582021617c01c0003900037199000130f70003100ab0001016b000723b0003058d0003201cb0009012b000602eb0003006b0000032b000400eb0002,
0x56001f2a00630ac70e781cc9449d08a8449d4fea009d46a8307c21006600060b000d1a8032000cc70ca0064704a150a97ae050e97ae160a80ee141481e634dc82c9540c80c6149c70a8540870e602fc7021d17c01c0018001e0047a81e7e60e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c00058202160390003730c704213147042305f00049199000130f7000313790002800ab000123b0003001cb0009018b0008016b000702eb0003012b0006006b0000032b000400eb00022950001038d0002b58d00032381000294830002f,
0x954581eea00a33a870e481c81420708a0440019c02c00058202161c003e0007c2021f2e900018199000130f70003123b00030012b0006032b000400eb0002006b000002eb000300ab0001,
0xa00a31ec954581c8042003a870e4808470cb808a844ba56aa00b8572a00ba1709164714c904471489024719c02c00058202161c003e0007c2021f18001e0039481e43199000132e9000180f7000313710002715d0002a2950001038d0002b012b0006032b000400eb0002006b000002eb000300ab0001,
0x942581caa00a33c870e501ec154070ae056001f2a00473a50004d1cd0004c3ea8305c3a0830461a4030003fa80c5d39c70a45060704613fea005d0ce50a0740e868e1550868b2514868a3214068000d10004b1e8052000a50004a4d0820924cc80e914c870c902cc702112fc7021d17c01c0018001e0039100002184020004948208360e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c0005820216039000373147042305f000491c4040002e900018199000130f70003123b000302f90001a2a10000b018b0008016b000700ab0001006b000002eb000358d00032351000232d10001501cb0009012b0006032b000400eb00022950001038d0002b48d0002d,
0xa00a31c89424d1a40300039c70a453be8545d060704610ce866e13fea005d40e868e1514868a350c868a1214068002fc7021d19c02c00058202161c003e0007c2021f17c01c000390003730c70421314704231ec05400199000132bd00012016b000700ab000158d0003248d0002d02eb0003012b0006032b000400eb0002006b0000,
0x44001cea006308850c88060b000d1a8032000cc70ca0064704a150a97ae050e97ae160a80ee141481e631f09569140c80c614cf0004b40870e600d30004f2cc70211184020004948208360e81ce3594820c339481e43616a00e31c003e0007c2021f19c02c00058202160390003730c704213147042305f0004919900013018b00080f70003100ab000123b0003001cb000948d0002d02eb0003012b0006006b0000032b000400eb00022950001038d0002b58d00032,
0xa00a31ec954583ea8305c1c8042001a4030003a870a483fa80c5d08470661060704610ce866e13fea005d40e868e1514868a350c868a1214068000d10004b4cc80e910830004e4c870c900ab000503147042330c7042105f0004960e81ce3594820c349482083184020002cc702112fc7021d616a00e31c003e0007c2021f19c02c000582021617c01c000390003739481e43199000132e9000182f90001a018b000800eb000200ab000158d0003248d0002d01cb00090f70003102eb00032950001038d0002b012b0006006b0000032b0004,
0xa00631f0056001cc044001a8032000ac7088308870683064704a349681ca351697ae34149666350c80ea13147042330c70421616a00e31c003e0007c2021f19c02c000582021639481e4350870ca00ce06600212a009d4fc7029d0430005117c01c000390003718001e0019900013012b000600eb0002032b000400ab000102eb000323b0003001cb00090f700031006b00002950001038d0002b,
0x5040b060b000d006b000000eb0002032b0004,
0x52000a4708231eaa00c31c4040000807062331680ea3516966e359497ac351081ca24947048349070482067000531a002e0005d0005250870ca00ce06600212a009d4fc7029d0430005139481e4318001e00616a00e31c003e0007c2021f19c02c000582021617c01c0003900037012b00061990001300eb0002032b000401cb000923b0003000ab000102eb00030f700031006b000038d0002b29500010,
0xa00a31ec054001c8042000a870843084706431a40300039681c630607046341697ae351480ea340c80c613147042330c70421616a00e31c003e0007c2021f19c02c0005820216510968a249070c8240870e600d206800216a005d3fc7025d17c01c000390003718402000040302dd03f0005419900013012b000600eb0002032b000400ab000102eb000323b0003001cb0009018b00080f700031006b00003110001c,
0xa00c31c4040001e805200080706230a47086331680c63416968e3594820c341081c623947084339070842616a00e31c003e0007c2021f19c02c000582021640870e600d206800216a005d3fc7025d17c01c000390003718402000040302dd03f000541a002e0005d000551990001300eb0002032b0004012b0006018b000858d000320f70003102eb0003006b000000ab0001,
0x706c20860420059281ce208a844ab1caa00a361280ce33348402b51480ea3616a00e31c003e0007c2021f510968a249070c8260897ae05090000a2b49020b14aa007c4788407c4588547441882e6405d0005540870e600d206800216a005d3fc7025d17c01c0003900037398702443f87025c18402000040302dd03f00054536a00ab19c02c00058202161ec054000a900056032b000419900013018b000801cb0009012b000602eb000300ab0001006b00002ad000112b10000c1610002c359000240f70003123b000303110001c00eb0002,
0x7064308604200396820c31caa0083596a00c31e8052000a4708233170005719c02c00058202161c003e0007c2021f49480e8349070c8221016607216a005d3fc7025d17c01c000390003718402000040302dd03f000541a002e0005d000551ec054000a9000561c40400000eb0002032b000458d0003219900013012b000623b0003002eb0003006b00002950001001cb00090f70003100ab0001,
0x52000a5000391eaa00c30868424a594704c3390704423b29304e062030001a70005818091e6e3c281c6e4388406c1c40400019c02c001c003e0007c2021f3b87024c1a002e00067000530582021641882e6405d0005540870e600d206800216a005d3fc7025d17c01c000390003718402000040302dd3987024403f000544428547e0a900056199000132b10000c00ab000102eb00032c10000e34100022381000294830002f0f700031032b0004006b0000012b000600eb0002,
0xa00a31a4030001c804200060704c30847066359681ce341697ae360c80ee151480ea340c80c613147062330c70621083000591ec054000a9000560670005305d0005560897ae040870e60510968a25090000a0d206800216a005d184020003fc7025d040302dd49070c8203f0005417c01c0003900037616a00e31c003e0019c02c0007c2021f058202161990001300ab000102eb000300eb0002032b000423b0003001cb0009018b00080f7000313110001c006b0000012b0006,
0x1a000350005a,
0xa00ed1790005b,
0x70ca20ce0660051280ea3212a0083516a00a31c80420008470643396820c3596a00c3494820830f70003101cb00091990001300eb0002032b000458d000322950001048d0002d,
0xa005d2140680017c01c000d070e740387026d45a80c7543e8547d45e9427d3fc8545d37c82c3d1caa00a32fc83e1d36c9523935c9523533c8402d514820a32ec83e192dc82c1532c8402931c82e2550c708a12cc70a1130c708210a6052001eb0005d1c40400047ea007d184020001a002e00067000533bc7024d1ec054000ae50821058b000a07cb000b0f700031006b000002eb0003032b0004018b0008199000132bd000122ad0001129d0000f012b0006016b00070350005a,
0x10003314ea00b21a4030001c8042000350005a15d0002a19900013,
0xa00c1170102021741020314f000341530005f08470643396820c3596a00c314aa007c1840200017c01c00199000131790005b58d000320350005a1610002c032b000400eb0002,
0x10003514ea00b21a4030001c80420008470643396820c3596a00c30350005a15d0002a19900013032b000400eb000258d00032,
0xa00c1170102021741020314f0003615300061550956b21f2a004d17c01c0014aa007c51070ca203870a424789667c214166070ce06600212a00831c80420039280c4308470643396820c3596a00c318402000494820831a4030003bc7024d1ec054003f88545c3b87024c199000131790005b58d000320350005a351000231610002c0f7000313790002823b00030018b00082950001000eb0002032b00042f90001a02eb0003006b000048d0002d,
0x9527c47aa007c4387026c1489022303a81c2330c708210a6052001eb000623170005e3f88545c1c404000184020001a002e001a4030003b87024c1610002c02eb0003032b00043110001c29500010012b00062f90001a,
0xa00c1170102021741020314f000361530006114aa005c4789667c3f870e5c0ae056001f2a004d55070cb2214166070ce0660015890a23212a00833170005d184020004948208306700053058b000a1a4030003bc7024d1c80420008470643396820c3596a00c31a002e0017c01c00199000131790005b58d000320350005a1610002c379000280f70003123b000303110001c29500010032b000400eb000202eb0003006b000048d0002d,
0xa00c1170102021741020314f000361530006114aa007c4789547c43870e6c550968b20d206800216a004d1f0154071ef0006417c01c001840200006700053058b000a3bc7024d4d070c9208470643396820c3596a00c31a002e00199000131790005b58d000320350005a1610002c379000280f7000313510002323b00030032b000400eb000202eb0003006b0000,
0xa00831ec15407210066001f2a006d0cc70a4343c7026d03b0006508a506031c80420008470643396820c3596a00c31c40400018402000494820831a002e0007cb000b1a4030000ab000631990001323b000301790005b016b0007006b000002eb0003032b0004054b000500eb000258d000322950001048d0002d,
0x80c553d870e543de83e5d0ae056003fe9527d1f2a006d43c8406d41c82e652dc82c1540c708612cc70a110a6052001eb000660ab000633bc7024d47ea007d1840200007cb000b39c80c4539870e4406700053058b000a018b00080f7000311790005b29d0000f012b0006016b0007006b000002eb0003032b0004,
0xa00531a89328c1cc044004a870c8808870e5c0868425e3faa005c402a005e17c91ca3148902a315890aa318402000494820831a002e0006700053058b000a199000132b90000d0f7000313010001b1610002c2950001048d0002d,
0x932ac1aaa005352870ca81cc14207086042000ce866e31caa00a3515000684ba868ac21406800510820a253a80ead0d070a91508708a050c708a153ea00ad4ce854d13e0854563d4854530ae508211ec05400616a00e3058b000a5ce81ad35d6a00d32d481a132cc70a110a6052001eaa00c31a002e0033900021199000130f70003123b000303110001c01cb0009016b0007012b00061790005b58d000322e1000170350005a29500010,
0xa006d43c9426d1f0056001caa00930ac70e50210066003ca80c510cc70a513ce97ad14d480e9341c82e654cc80e914d08209240c708614c870c900ab0006933c8402d2d481a1331c82e252cc70a1130c708210a6052005ce81ad31eaa00c33a081e4659481ec339481e4318001e0003d000671a403000184020004948208307cb000b5d6a00d31a002e001c40400039c80c4539870e4406700053058b000a1790005b199000130f700031018b0008016b000723b0003001cb00092d100015012b00062bd000120350005a2950001029d0000f2a10000b58d0003238d0002b48d0002d,
0xa005d17c01c003fc8545d0387026c3bc7024d02eb0003032b0004006b0000,
0xa00531a8130071cc944ad1a70006953ea00ad3a081e4618001e0003d0006b2140680051c82ea50d070a9150c708a14ce854d143a8547c3d4854530ae508211ec0540039870e44067000535ce81ad35d6a00d32d481a1347a80c7d37c9523d2fc83e1d2dc82c152cc70a110a6052001eaa00c31a002e00058b000a47ea007d184020001990001323b000301790005b2a10000b016b0007012b000658d00032379000280350005a018b00082bd0001229d0000f295000100f700031,
0x70e4c08ab000f3ba8406c0868426d43a80c6d43ea006d1f0056000ac70e503ca80c513ce97ad141c82e6541882e644cc80e9140c70861408708604c870c900ab0006c33c8402d31c82e252cc70a1130c708210a6052005ce81ad31eaa00c349c80e85594704c33947044349870c840630006a39c80c4539870e445d6a00d307cb000b06700053058b000a1a002e001c404000184020000f700031018b00081790005b23b0003001cb0009012b00062bd0001229d0000f016b00070350005a1990001300ab000102eb0003,
0x9028714aa007c4a6a00874788667c210066000cc70ca24a08328649c8328551280ea3064704a3516a00a3314704231610002c379000280f7000312a10000b48d0002d29d0000f01cb000900ab000102eb000319900013,
0xa00ba570956ba14c104051f2a004d15aa005621406800150906ab3e085456514704a30d070e6053070caa3a0830460668328c40a81c620ce86662390706424a870c884129426a1cc14207086042001cb0006e4ba80e8d4be97acd3f88545c1a3000623bc7024d3b87024c18402000491000074328306e4428547e536a00ab1a4030001ec054005bea00cd17c01c000382021715d0002a371000271790005b1610002c2e10001700ab000102eb00030f7000312a10000b2b90000d3110001c032b00043310002023b0003001cb00092bd000122f90001a006b0000016b000734100022381000294830002f,
0xb000e08870e6808650ca00d2868a3064704a33147042342a81e6a4328306e4428547e0f700031018b000800ab000102eb00033310002034100022381000294830002f,
0xa00aa14c104051549085d15aa005e3fea005d21406800530820aa0d070e6052870ca840a942684009425e3f89425c3bc9424d086042000ce866e31caa00a3515000701a2a00c342a81e6a3e081e5659481ec303d0006f616a00e3184020004948208317c01c00038202171ec054001a40300039c830453d8830543c9000044328306e4428547e15d0002a1610002c331000200f7000313290001f3010001b2f90001a2bd00012199000132e10001758d0003234100022381000294830002f2d90001629d0000f38d0002b016b000702eb000300ab0001006b00002950001048d0002d,
0xa00934d485693210066000ac708a10cc70ca250e820a351280ea3516a00a3494820832d481a132cc70a1119900013012b00060f70003101cb0009295000100350005a016b000748d0002d,
0xa00551749182b2140680033680eab0d070e6053070caa40a81c620ce86662390706424129426a1cc142070860420017c01c0001cb00090f7000313110001c032b00043310002023b00030,
0xa006d1f00560043c8666d0ac708a10cc70ca233c92e2d50e820a351280ea31a300072516a00a31c9000733bc7024d18402000536a00ab1790005b012b00060f7000312bd0001201cb000919900013006b000002eb0003032b0004,
0xa0055174918ab2140680052c80ea90d070e6052870ca840a942681cc14207086042000ce866e31caa00a35150007042a81e6a59481ec303d000743dc854552dc70a150a6052001eb00071536a00ab4328306e39c830451a403000616a00e318402000494820833147042317c01c00038202171ec054004428547e01cb00090f7000313290001f23b00030199000133310002058d00032016b00073410002238d0002b29d0000f381000294830002f02eb000300ab0001006b00002950001048d0002d,
0x704e3066b000d00ab000102eb0003,
0x70e580ae0560008a8448c1f2a004d499000083ea8305c214968a3064704a33fb0006e516a00a3314704231a40300006100076616a00e34ba80e8d4be97acd3bc7024d5bea00cd17c01c00038202170f7000312b90000d1790005b2f90001a00ab000102eb0003199000132bd0001201cb0009016b0007006b000023b00030032b0004,
0xa00543d870e54158104050ae0560014ea00ba1f2a004d1749188b1509068b1489028b570868ba214068004b6840ab0d070a84514704a349a82a8c0668328c4ac80e894b070c8a4f070c9a4a870c881cc14207086042001cb000771a30005d536a00ab184020004910000749482083314704231a4030000ab0007506100076616a00e332c8402930c704211c4040004ba80e8d4be97acd3bc7024d5bea00cd17c01c000382021705f0006d1610002c0f70003115d0002a1790005b3710002700ab000102eb0003054b00052b90000d01cb00092ad0001123b000302bd00012016b0007006b0000032b0004199000132950001048d0002d,
0x100061151000364788407c08470c881a092e6514c90465458852744aa82a8c40c80c614188306449870a8440870e60550968b20d20680041e8406d216a004d43ea006d3f89545c3d8954541f0154071ef000784ba80e8d4be97acd3bc7024d3b87024c184020003990000339c830454d0820924c870c900ab0007506100076616a00e332c8402930c704211c4040005bea00cd1e80520017c01c000382021705f0006d0350005a0f700031054b0005018b00083190001d351000231790005b2f90001a2d90001623b0003001cb00092bd00012006b000002eb0003032b0004016b000700ab00012d1000152ad000111990001329d0000f38d0002b,
0x56000ac70e581f2a006308a8448d1cc9448d4bea008d414866633ea86678210066000cc70ca050a820a249c832851a80320051280ea3064704a33147042317c01c00038202170f700031199000132bd000121790005b369000263110001c48d0002d29d0000f01cb000900ab000102eb0003016b0007006b0000,
0x70e543daa00540ae05600158104051f2a004d14ea00ba1509068b1489028b1749188b21406800066832bc570820ba4b08208a4ac80e890d070e6056870cb84a870c8840a80c613bc9424d1cc142070860420040e81e634b6840ab0ce866e31caa00a341697ae35150007a536a00ab1840200057a820be3147042317c01c00038202171a40300039c830450ab0007532c8402930c7042118001e0039481e4346a81e7a4728307e0610007605f0006d616a00e31a2a00c359481ec303d00079494820831c4040001e8052000f7000311610002c1790005b15d0002a37900028371000272b10000c01cb00092ad00011018b00082bd0001223b00030199000132950001048d0002d58d00032381000294830002f38d0002b00ab000129d0000f016b000702eb0003006b00005830002e,
0x68000d070e60216a004d40a842683bc8424d0f7000311790005b3290001f2bd00012,
0x70cb856aa00b80ce866e31709164714c9044714890247514704a33a6a0047066b000e1cc0440008870e483aa82a4c3ba80c4d3bea004d17c01c00038202171a4030003990000339c83045061000760f70003115d0002a00ab000102eb0003054b0005018b00082bd000121790005b29d0000f38d0002b016b0007006b0000,
0x80c6140870e6040e968e10d2068002170007d0870007c42a954781f0154071ef0007b60e81ce346a81e7a3a081e4659481ec339481e4318001e0003d000791e805200184020004948208317c01c00038202173990000339c830454728307e0ab0007506100076616a00e332c8402930c7042105f0006d1c404000018b00080f70003158d000323690002623b00030371000272a10000b38d0002b295000102ad0001100ab000119900013381000294830002f29d0000f016b000702eb0003006b000048d0002d,
0x100060550968b21a092e6d216a004d43ea006d5cc954d14789547c1f0154071ef000781840200017c01c00038202174d0820924cc80e912cc70a114c870c903bc7024d42c840693ac7024940c708614388406c3b87024c41883064408708600a70007e0ab0007532c8402930c704211c4040000610007605f0006d616a00e3351000231790005b58d000323790002823b000303190001d199000132ad0001100ab0001032b000402eb0003012b0006006b00000f70003101cb0009016b00072d100015,
0x56001f2a006d0ac708a143c92e6d50e820a31a300072516a00a3184020003bc7024d1790005b012b000619900013032b000402eb0003006b0000,
0xa00631a8032001f005600064704a30ac70e700d2868e351697ae344a81a7241481c63594820c341081c6239470643390706424529427a1cc1420708604200038202174728307e06100076616a00e31990001300ab000102eb00030f70003123b000300350005a58d0003200eb0002032b000437100027381000294830002f016b0007006b0000,
0x92e6d43ea006d1a2a00931f015407210152061ef000801eb0007f42c840693bc7024d3ac7024918402000314704231a4030004d480e932d481a132cc70a114d0820924c870c901c90008140c70861408708600a70007e0ab0007506100076616a00e332c8402930c704211c40400005f0006d1790005b1990001323b00030006b000002eb0003032b00042ad0001100ab0001012b00062d1000150f70003101cb0009295000100350005a016b0007,
0x80c493ae9184b3a870e48176a009508a044003b68406b210066001cea0063436a006b0cc70ca01a80320050a80ea11f0056004dc70a95064704a350e97ae10ac708e10d2868e351697ae360e81ce341481e6359481ec339481e4318001e0003d000821c90008140c70861408708600a70007e0ab000750610007617c01c0032c84029038202173147042330c7042105f0006d49482083616a00e31c404000018b00082ad000110f7000311990001301cb0009016b000700ab000102eb000323b00030012b000658d0003238d0002b29500010006b000048d0002d,
0x11e07182a00ad186a005d53c868ad214068000d070a914ce854d13fc8545d23b000301790005b016b000758d00032,
0xa009d18011e0721006600186a006d0cc70ad143c8406d4fc8569d1f0056000d2868e141c82e650ac708e140c708612fc83e1d07cb000b2dc82c15058b000a2cc70a1123b000301790005b016b000758d00032012b00062bd0001229d0000f,
0x1000841ec054000a9000855ce81ad32fc83e1d2dc82c155d6a00d333c82e2d07cb000b058b000a1a002e001c4040002cc70a1132c8402930c708210350005a2bd0001229d0000f199000132ad00011012b0006016b0007,
0xb000e08650c8208870e6a0cc70ca20d2868a351280ea3064704a349480e8349070c8231481c2330c708210a6052001eaa00cd5bc702cd17c01c00038302ed4328547a4728307e018b00080f70003101cb000900ab000102eb000337100027381000294830002f29500010032b0004006b0000012b00061790005b,
0x90aad15aa005653ea00ad538868ac214068001509060b18011e070d070e622b69208b187000731cc1420741280c634b6840ab1caa00a341697ae3515000874328547a3e0854563dc854551c4040004ac702894b87028c32c8402931481c2330c708212dc70a154728307e3a083046536a00ab1a4030000610007605f0008660e81ce30a6052001eaa00cd5bc702cd59497ac349480e8349070c8239480c4339070e4217c01c00038302ed3bc7024d39c702454bc7028d04300083616a00e31610002c1790005b339000212b10000c2950001023b000300f700031018b000819900013371000272e100017032b000402eb0003006b000001cb00092a10000b381000294830002f016b0007012b00062ad00011,
0xa006d18411e0743c92e6d182a00951a2a00931749186b1c81420721006600436a006b1cea00630cc70ca01a80320050a80ea1064704a14dc856951f00560050e97ae142c8406941481c634d480e930ac708e140c708614d070c921c40400049c702853ac7024930c708212d481a132cc70a112dc70a151a4030000610007605f0008660e81ce30a6052001eaa00cd5bc702cd59497ac349480e8349070c8239480c4339070e4217c01c00038302ed3bc7024d39c702454bc7028d04300083616a00e31790005b23b00030199000130f70003101cb000900ab0001012b0006032b000402eb0003006b000029500010018b0008016b00070350005a,
0x1000881ec054000a900089,
0xa009d4fc8569d210066000ac708a10cc70ad117c01c0050e840a90d2868ad038702ad52e82ead4ac702894bc7028d5ce81ad359497ac3494704830670005339480c4339070e425d6a00d31a002e001c40400033c82e2d32c8402930c708212fc83e1d2dc82c152cc70a11058b000a07cb000b012b0006016b0007006b000002eb0003032b00042bd0001229d0000f2ad00011199000130350005a29500010018b00080f70003123b0003000ab0001,
0x80ed15c897ad04c870c903cc954513c9000050aa054001eea00ad53d0008b2cc70a110a6052005ce81ad31eaa00c359497ac3494704835d6a00d306700053058b000a1a002e001c40400039480c4339070e420430008318001e0003d0008a01cb000923b000300f70003138d0002b1790005b016b00070350005a1990001300ab000102eb000329500010018b0008,
0xb000e08870e48064704a33aa82a4c516a00a33ba80c4d1c8942cd086842cd3be97acd4bc7028d1a4030003990000359c830c50610007605f0008c616a00e349c70285043000830f70003100ab000102eb0003054b000519900013018b00082bd0001223b00030006b000058d00032032b0004,
0x68000d050ca0216a0053084b000e1cc04400088706831a80320049700070064704a3018b00081990001300eb0002032b000400ab000102eb0003,
0x918ab176a005552c868a9214068000d070e621cc1420741280c631caa00a341697ae31c4040004ac70289043000833147042332c8402930c7042117c01c0003820217536a00ab1a4030000610007605f0008c616a00e30f70003123b00030018b000819900013016b000702eb000300ab0001006b00002ad00011032b0004,
0x50ca00d2868a5084b000e31c92e25088706831a30008e49700070064704a330c70421018b000829d0000f00eb0002032b000400ab000102eb0003,
0x90aad15aa0056538868ac214068001509068b0d070e624b09208a494920831cc1420741280c631870008f4b6840ab1caa00a341697ae3515000903e0854563dc854553d4854531c40400049c702854a8702884b87028c39480c433147042339c830453a08304639070e42536a00ab1a40300006100076616a00e351e840ad53ea00ad18001e0003d0008a4bc7028d043000832dc70a152d481a132cc70a110a6052001eaa00cd5bd0008d17c01c000382021705f0008c1610002c339000210f7000312b10000c48d0002d2950001023b00030018b0008199000132e1000170350005a016b000702eb000300ab0001006b00001790005b032b00042a10000b29d0000f38d0002b,
0x66000cc70ad1212a00935ce81ad34d481a9359497ac35d6a00d3016b0007199000130350005a23b00030,
0x56000ac50cb01f2a0063084b000e1cc0440008870683497000921c40400003d0008a1a403000061000764cc80e914c870c902cc70a111a803200064704a351697ae341481c6340c708610ab000910a6052001eaa00cd5bd0008d17c01c000382021739480c4339070e4204300083616a00e305f0008c018b00081990001300eb0002032b000402eb000300ab000123b00030295000100f700031016b0007006b00001790005b012b000601cb0009,
0x70e520ae056003d28425a1f2a00633f2a005a084b000e1cc0440014c904ad15890aad08870683538868ac52c868a9496868a3214068004ac702894b87028c4bc7028d3147042332c8402930c7042153ea00ad18001e0003d0008a1a803200064704a351697ae341481c6340c708610ab000910a6052001eaa00cd5bd0008d17c01c000382021739480c4339070e4204300083616a00e305f0008c0f7000312f100019199000131610002c00eb0002032b00043390002102eb000300ab000123b0003029500010018b0008016b0007006b00001790005b012b00062ad00011,
0x56000ac70e721f2a00634529427a1cc142071cb000930d3000944728307e061000761a803200064704a351697ae341481c6340c708610ab000910a6052001eaa00cd5bd0008d17c01c000382021739480c4339070e4204300083616a00e305f0008c0f700031199000133710002723b0003002eb000300ab000129500010018b0008016b0007006b00001790005b012b0006381000294830002f,
0x9180b2b680c4b176a00951c8142073b070e4a3b68406b08a0440021006600436a006b1cea00630cc70ca01f00560050a80ea10ac708e150e92ea560e92ee51a3000951a803200064704a351697ae34dc82c9541481c634cc80e9140c708614c870c900ab00091058204292cc70a110a60520061e840ed1eaa00cd5bd0008d51e840ad53ea00ad1c4040004bc7028d39480c4339070e4218001e0003d0008a30c7042117c01c000382021759c830c50610007605f0008c616a00e349c70285043000832ad0001129500010018b000823b000300f7000311990001301cb0009012b000600ab000102eb0003016b000763f0005c1790005b006b000058d00032032b0004,
0x10007d21406800184920960d070e624e292eb641280c631a2a00c34d882c94550852b241697ae359497ac34d081a92058704b3510704a2514704a34947048349070482066b000e562844be08870e483aa82a4c556a00b33ba80c4d1c8942cd086842cd3be97acd5bea00cd1e8052001c404000498702844bc7028d39480c4318001e0003d0008a3147042317c01c00038202171a403000399000033a08304639070e4259c830c50610007605f0008c616a00e349c70285043000831f0154074c870c900aa054001ef000962e1000170f700031018b00081990001323b000300350005a00ab000102eb00035830002e38100029054b00052bd000121790005b006b000058d000322a10000b016b000729500010032b0004,
0x704a3066b000e51697ae308870e4841481c63086842683aa8406840c70861408708600a70009742a954780aa054001ef0009646a8307c061000760382021705f0008c47a81e7e03d0008a39480c4339070e4204300083616a00e300ab000102eb000323b000300f7000313290001f012b00063690002637900028006b0000016b00074830002f38100029018b00082950001019900013,
0x100062060704c303e81ec3596a00c3494820831a002e0006700053058b000a00ab000102eb000358d00032199000132950001048d0002d,
0x81c6240870e60390704420d20680006203000216a005d1a6a00a33fc8425d1c80420041280c630847066341697ae33dc80c55514820a32fc82a1d2dc82c1550c708a12ec70a192cc70a110a6052001eb000993d8854540ae50829616a00e33147062317c01c0003820220083000981840200039870e4406700053058b000a0f70003102eb000319900013018b000800eb0002032b000423b00030054b000529d0000f012b0006016b00072d9000160350005a006b0000,
0x30001a70005d060704c303e81ec3596a00c33147062308300098494820831a002e0006700053058b000a00ab000102eb000358d00032199000132950001048d0002d032b000400eb0002,
0x9189b176a00654f6a009b1f005600210066000ac70e500cc70a504ec844993ca81a52088706e3390706421cc14207086042001cb00072616a00e331470623184020002ec70a19083000983d280c533d697ad35d6a00d32d481a132cc70a111790005b0f7000310350005a00eb0002032b000423b0003029500010016b0007018b000819900013,
0x44001cea0063088706a31f00560051697ae30ac70e5041481c633ca81a5239470443390704421a81300706203000616a00e303820220083000981990001300eb0002032b000423b000300f7000310350005a00ab000102eb0003016b0007006b0000,
0xa00631cc142071a8932951f0056001cb000924df000410ac70e500d2868e360e81ce341481e633ca81e5259481ec339481e4318001e0003d0009c1a50009d3d280c533d697ad34d480e9341c82e654cc80e912dc82c152d481a1340c708612cc70a110a6052001eb0009b4d0820924c870c900ab0009a5d6a00d3616a00e33147062317c01c000382022008300098494820831a002e0039c80c4539870e4406700053058b000a1990001323b000300f7000312d10001558d0003238d0002b29500010018b000801cb000929d0000f0350005a012b0006016b000748d0002d032b000400eb0002006b0000,
0x9028b14aa007c4b6a008b4788667c210066000cc70ca24b08448a4ac8448951280ea3088706a33147062318402000491000071610002c379000280f7000312b10000c48d0002d2ad0001101cb000900eb0002032b0004,
0x4200084706631caa00a341697ae35150009f616a00e30830009800eb0002032b00041990001323b00030,
0xa00b615010605560956b615aa005e1f30007c4008425e520868a62140680042a81c6a3e082c560d070a883b08424a1c8042003a0930463d0854524aa82a8c4a070c86085000423907044249870c844329306e062030001a7000a04ba80e8d4be97acd3f88545c3bc7024d3b87024c616a00e3184020001a002e0039c80c4539870e4406700053058b000a1c70009e5bea00cd17c01c0003820220083000984428547e15d0002a361000251610002c3010001b3210001e2b10000c2a10000b2d100015054b00050f70003102eb00033410002201cb00092bd0001223b000302f90001a006b0000032b0004381000294830002f016b000700eb00021790005b29d0000f018b000819900013,
0x9068b4b6a008b152a00762100660046081e760cc70ca045870e7450a820a24b08448a1cc044000d2868a351280ea3088706a33147062349100007494820831a002e0006700053058b000a1610002c361000250f7000313110001c2b10000c01cb000900eb0002032b00042950001048d0002d,
0x4200084706631caa00a341697ae3515000a2616a00e30ae50829058b000a0830009803d000a100eb0002032b00041990001323b00030016b00070350005a,
0x10605152a00b615aa005e560820b621406800558956b40d070e7451870ca41f30007c4008425e45a8427c0ce50c841c8042000850004242a9306c062030001a7000a33e081e5643a81e6e47a81e7e03d000a13d8854540ae508294428547e616a00e317c01c0003820220083000981840200039c80c4539870e4406700053058b000a1c70009e15d0002a1610002c36100025359000240f7000313010001b37900028018b0008339000212e100017341000224830002f381000292d9000160350005a00eb0002016b000729d0000f032b0004006b000019900013,
0xa00741509068b1489028b1749188b45870e744b6a008b0ae05600210066001f2a004d0cc70ca24b08448a4ac844891cc04400214968a30d2868a351280ea3088706a33147062317c01c00038202201840200049100007494820831a002e0006700053058b000a3bc7024d1610002c0f7000311790005b2b10000c48d0002d2ad0001101cb000900eb0002032b000402eb0003006b000029500010016b0007,
0x4200084706631caa00a341697ae3515000a5616a00e30830009800eb0002032b00041990001323b00030,
0xa005c3f870e5c158106050ae05600152a00b61f2a004d148902a7560868b62140680051c82ea552082ea6526a00a70d070a8850c706a1510706a21c8042004aa82a8c08a8448c49c80e854e070c964a070c860850004249870c84062030001a7000a64ba80e8d4be97acd3bc7024d616a00e31840200006700053058b000a1c70009e5bea00cd17c01c0003820220083000980ab000a41610002c0f70003115d0002a1790005b3610002500eb0002032b0004054b00052b90000d01cb000929d0000f2bd0001223b00030006b000002eb0003016b000719900013,
0xa008b4b49188b21006600176a006541c80c650cc70ca01f00560041870e6450a820a24ac844891cc044000ad000a20d2868a351280ea3088706a33147062318402000494820831a002e0006700053058b000a31c82e2530c706210830009803d000a71790005b018b00080f7000313110001c48d0002d2ad0001101cb000900eb0002032b000429d0000f29500010,
0x4200084706631caa00a341697ae3515000a8616a00e30830009800eb0002032b00041990001323b00030,
0xa005c3f870e5c158106050ae05600152a00b61f2a004d14890287560868b6214068004a682ea70d070a89514706a34ae82a8d08a844cd4be97acd526a00a759c97ac54e0820963bc8424d1c8042004a08208649c80e854d870c940850004249870c84062030001a7000a90ab000a45bea00cd616a00e317c01c0003820220083000981840200039c80c4539870e4406700053058b000a1c70009e1610002c0f70003115d0002a1790005b36100025016b000700eb0002032b0004054b000523b000302e1000172bd000122a10000b01cb000929d0000f018b0008006b000019900013,
0x9189b4f6a009b176a00652100660041c80c654d4856931f0056000cc70ca04ec70a9941870e640ac708a150a820a21cc044000d2868a350e820a351280ea3088706a33147062318402000494820832d481a132cc70a111790005b018b00080f700031016b0007012b00063110001c01cb000900eb0002032b0004295000100350005a48d0002d,
0x4200084706631caa00a341697ae3515000ab616a00e31a002e0006700053058b000a31c82e2530c70621083000980a6052001eb000aa00eb0002032b00041990001323b0003029d0000f,
0x10009d3d28667240c8666130c706214528427a085000420620300008300098616a00e34729307e3510002338d0002b37100027381000294830002f1990001300eb0002,
0x6800216a005d0d070e603fc82c5d40a952703ec70a593c870a500cf000ad44a842783bc8424d0850004246a9307c062030001a7000ac47a80c7d37c9523d2fc82c1d2ec70a190a6052001eb000aa33c9402d1c70009e39c80c4539870e4431c82e2506700053058b000a616a00e330c7062117c01c00038202200830009847ea007d184020000f700031016b0007369000262bd0001237900028018b000829d0000f032b000400eb0002006b000019900013,
0x842cd4bc8448d084b000e59c832c549c83285088706a3064704a32bd0001258d0003248d0002d29d0000f00eb0002032b000400ab000102eb0003,
0x4200084706631caa00a341697ae3616a00e30830009800eb0002032b00041990001323b00030,
0xa006341491e631f005600182a009d0ac708a14fc70a9d210066000a60520040c80c610cc70ca01eaa00cd40870e6050a820a21cc044001a8032005bd000af0d2868a350e820a351280ea3088706a3064704a3517000b039c830451a4030000610007605f000ae616a00e330c706213147062317c01c0003820220083000984948208319900013012b0006016b0007018b00080f7000311790005b3110001c01cb000900eb0002032b000400ab000102eb000338d0002b29d0000f2950001048d0002d006b0000,
0x1060515aa009a152a00761c6a00c314c9044746081e763a081e4659481ec339481e43210066003a681c6703c7024d41c80c65458954740cc70ca0426a00673bea004d41870e6450a820a24f08449a1cc04400214968a30d2868a351280ea3088706a33147062317c01c000382022018402000494820831f0154074d0820924c870c900aa054001ef000b11a002e0031c82e2530c706210830009839870e4406700053058b000a15d0002a1610002c19900013361000252a10000b58d0003238d0002b29500010006b000002eb0003032b0004018b0008359000240f7000311790005b3110001c2f10001901cb000900eb000229d0000f2d10001523b0003048d0002d016b0007,
0x10006103e81e6a4328306e03820220083000984429547e1ef000b13310002034100022381000294830002f016b0007032b000400eb0002006b0000,
0x70c84063000b3150906291c49402949a82a8c4a870a884789547c32e80c694ba80e8d550968b20d20680043882e6c42e82e6d4be97acd216a004d4290007c3bc8424d3b88424c0847066341697ae3515000b25bea00cd616a00e330c7062117c01c00038202200830009843ea006d1f015407184020004d0820924c870c900aa054001ef000b11a002e0039c80c4539870e4406700053058b000a0f7000313290001f2ad00011054b000537900028018b000801cb00092bd000123510002323b000301790005b2b90000d00eb0002032b000429d0000f2d100015016b0007006b000019900013,
0xa00b31c804200554952b3084706634d480e9341697ae32d481a13515000ab2cc70a110a6052001eb000b4616a00e34d0820924c870c900aa054001ef000b11a002e0006700053058b000a31c82e2530c70621083000981990001300eb0002032b000401cb000923b000300350005a29500010016b000729d0000f2d1000150f700031,
0x52000a4708601eb0007c40a81c6242a81c6a4128426a3b08424a08500042390704424329306e062030001a7000b539c80c4539870e4406700053058b000a616a00e317c01c000382022008300098184020000aa054001f0154074429547e1ef000b1331000202b10000c02eb000334100022018b000829d0000f0f700031381000294830002f23b00030016b0007032b000400eb0002006b000019900013,
0x70a8d0d2068004be97acd216a004d3bc8424d0847066341697ae3515000af5bea00cd17c01c000382022039c8304506100076016b000723b000301790005b2bd0001200eb0002032b000429d0000f38d0002b006b0000,
0x954dd5bd000af4fc70a9d516952b30d2868b3556a00b34d480e93354952331c9000812d481a1340c70861408708602cc70a110a6052001eb000b739c830451a4030000610007605f000b64d0820924c870c901f0154070aa054001ef000b118402000616a00e3314706235fea00dd17c01c000382022008300098016b00071990001301cb00090350005a29500010012b000638d0002b29d0000f2d1000150f70003123b00030032b000400eb0002006b0000,
0xa009a1581060514c904674f081a9a152a0076426a00674e870c98460954761f0154070aa054001eea008d210066001a403000420830664b08448a1cc044000cc70a49061000424147066341070662088706e33ae82a4d18001e00086842cd3be97acd03c702cd1c6a00c35bea00cd616a00e317c01c0003820220083000984bc7028d1a002e004907048259497ac34947048339480c4339070e4259c97ac539c80c4539870e4406700053058b000a49c70285043000b815d0002a0350005a1610002c0f7000313610002523b000301790005b3210001e2b10000c016b000700eb0002032b0004054b0005006b000002eb00031990001329d0000f018b00082950001000ab0001,
0xa00651749189b18411e074f6a009b18300041210066000aa508211f0056004dc82c954d481a9341c80c650cc70ca00ac708a14ec70a994cc70a9141870e6450a81ca21cc0440050e81ca30d2868a351280ea3088706a3517000b03147062317c01c0049c702851a002e0031c82e2530c706214907048260e81ce359497ac34947048306700053058b000a39480c4339070e42043000b8616a00e30382022007c206290a6052001eb000b9083000981790005b23b000300350005a016b0007018b00080f700031012b000601cb000900eb0002032b0004006b0000199000132950001002eb000300ab000129d0000f,
0xa005b214068003f49185b0d070ad9176a00a55ee82cdd3d481a5351c80ea518001e005bc842cd1c8042003ec70a593cc70a5151870ca403c2163d085000420cf000ad1a813007062030001a7000ba616a00e35fea00dd17c01c00038202204bc7028d39480c4339070e421a002e0031c82e2530c706210830009859c97ac539c80c4539870e4406700053058b000a49c70285043000b80a6052001eb000b9016b00071790005b0350005a01cb00090f70003102eb000323b00030006b000029d0000f018b000800eb000229500010032b000419900013,
0x702cd03e01e005be954dd183000414fc8569d4dc856950ac708e10aa054001ef000bb2fc82c1d2dc82c152ec70a192cc70a110a6052001eb000b960e81ce359497ac34947048306700053058b000a616a00e35fea00dd17c01c00038202200830009849c702854bc7028d39480c4339070e42043000b8006b000002eb0003032b0004012b00062bd0001229d0000f016b000723b0003000ab000129500010018b00080f70003100eb000219900013,
0x7066341697ae3086842cd515000af39c830450610007600eb0002032b000423b0003029d0000f38d0002b,
0x80cd15c897ad03c870e504cc956914c9000090ae05600018b000823b000300f70003148d0002d,
0xa005d184920a2214068003fc70a5d50870ca00d070e620ce8666341280c63416a00631cc044001a80320051280ea3088706a3064704a33147062339480c4339070e421f1000be5ce82cd55de83edd07c206295fea00dd058204292cc70a110a6052001eaa00cd5bd000bd59c830c50610007649c7028505f000bc4bc7028d043000b8616a00e317c01c0003820220083000983110001c016b00070f700031018b00081990001301cb000900eb0002032b000400ab000102eb0003006b00001790005b58d00032012b000629500010,
0x708610aa0540040e81c631ef000b041697ae3515000bf0a6052001eaa00cd5bd000bd59c830c51a4030000610007605f000bc39480c434bc7028d49c7028539070e42043000b817c01c000382022008300098616a00e319900013016b000700eb00020f700031032b000402eb0003006b000029500010018b000858d000321790005b23b00030012b0006,
0x82a4d3ac708493bea004d0aa508091f005600214968a30ad000a203d000a5494704833147062339c80c4539870e4406700053058b000a17c01c00038202201e8052000a420629082b000b07e03e001c3000c018402000054b0005012b00061790005b0350005a00eb0002016b0007032b0004006b000029d0000f018b00080f70003102eb000300ab0001,
0x9028b14aa007c4b6a008b4788547c0a870c902101660743882e6c4ca820924b08448a4ac70889216a004d4290007c4d280e93088706b30ae856b31f0956b34d6852b3556a00b33bc8424d3b88424c1c8042002d4706131a002e00490704823547063339c80c4539870e4406700053058b000a17c01c00038202201e8052000a420629082b000b07e03e001c3000c018402000515000c11610002c379000280f70003123b000302d1000152b10000c012b00061790005b01cb000900eb0002032b0004199000132bd000122b90000d016b0007006b000029d0000f018b000802eb0003,
0xa00761509062b46083076336844ab1cc0440045070672088306f3087000c2515000c1536a00ab1a40300031470623082b000b07e03e001c3000c01610002c3310002036100025032b000400eb0002,
0xb000f088306f300eb0002032b0004,
0xa004d1f005600214068000ac708890d070a894ae842c93bc8424d085000c45ae82acd59c97ac549c80e8549870c8439c80c4539870e4406700053058b000a5bea00cd1e8052000a42062917c01c0003820220082b000b1790005b012b0006016b000758d000322bd00012054b000523b0003001cb000929d0000f0f700031032b000400eb0002006b0000018b0008,
0xa004d214968b255280eb33bc82a4d4d082092556a00b33ac708494c870c901c813e061f0154070aa054001ef000c31a403000061000c5184020003547063339c80c4539870e4406700053058b000a17c01c00038202201e8052000a420629082b000b07e03e001c3000c01790005b3510002301cb0009054b00052d10001519900013012b00060f70003123b00030016b000700eb0002032b0004006b000029d0000f018b0008,
0xa008d1ec05400210066000a8708490cc70a493ae82a4d18001e003be97acd03c702cd4bc7028d043000c65bea00cd1e80520017c01c0039c80c450a4206290382022039870e44082b000b06700053058b000a07e03e001c3000c01790005b012b0006016b0007054b000523b00030006b000002eb0003032b0004018b000829d0000f00eb00020f700031,
0xb000e0868425808870e583c870e502e9000180f700031,
0x82a4d3ac708493bea004d0aa508091f0056000ad000c83ea8305c3fa80c5d3fea005d214968a3064704a33147042317c01c000382021705f000c718402000494820832fc82c1d2ec93e192cc7061107e03e001c3000c039c830451e805200054b0005012b00061790005b0350005a00eb00022f90001a018b000800ab000102eb000329d0000f38d0002b2bd000122ad000112950001048d0002d016b0007006b0000,
0x70e740d20680045aa0074216a0055066832cd1509068b1489028b3dc80c555ac942c93bc9424d1749188b4b08208a3d882c541caa00b34ac708894a8708883c870e501cc13e07554956b30ae0560017c01c000382021705f000c718402000494820831c4040002dc82c15058b000c2cc7061107e03e001c3000c01a4030003990000339c830450f7000311610002c018b000858d000322bd000122b10000c19900013012b000629d0000f38d0002b00eb00022950001048d0002d016b000702eb000300ab0001006b0000,
0x70a8449a82a8c4a8708880d2068004ba80e8d0ae856b3216a004d4be97acd556a00b33bc8424d1c80420007e03e001c3000c01a40300039c830455bea00cd17c01c000382021705f000c7054b000501cb00092bd000121790005b23b0003019900013016b000702eb000300ab0001006b000029d0000f38d0002b,
0x70e583ea8305c08a044003fa80c5d1cea00553fea005d0f7000312f90001a018b0008,
0xa0074458830741cc0440044870e7008870e780d206800217000cc46a8307c47aa007c1610002c359000240f70003137900028,
0xa004d214068003bc82a4d0d070a843ac7084949a856940aa508090ad000cd4da80e954de97ad55dea00d51509068b1489028b1749188b3dc830554b08208a4ac80e893cc706514a870c88087000cb1f1000ca4b6840ab515000c95bea00cd354852331e8052002d4706133147042317c01c000382021705f000c718402000494820831c4040002dc82c152fc82c1d058b000c2ec93e192cc7061107e03e001c3000c039c830451790005b054b0005012b00062d9000160350005a00eb000201cb000923b000302b10000c2ad000110f70003129d0000f38d0002b2bd000122950001048d0002d016b000702eb000300ab0001006b0000032b0004,
0x708490ab000703ae82a4d03c7024d07e03e001c3000c005f000c739c83045012b0006054b0005006b000002eb0003032b000429d0000f38d0002b,
0x4200084706511caa00933ce82c551a092e653de93e5d41e8406d3bd000cf43ea006d2100660040c80c614d4856931f0056000cc70ca03fea005d40870e600ac708a150a820a2214968a30d2868a350e820a351280ea32d47061330c704213147042317c01c000382021705f000c718402000494820831c404000058b000c07e03e001c3000c01a40300039c8304500eb0002199000131790005b018b00080f700031012b00063110001c01cb000929d0000f38d0002b2950001048d0002d016b000702eb000300ab0001006b0000032b0004,
0x1000cd1509068b1489028b3dc80c551749188b4b08208a3d882c544ac708894a8708883c870e5017c01c000382021705f000c718402000494820831c4040002dc82c152fc82c1d058b000c2ec93e192cc7061107e03e001c3000c039900003018b00082b10000c012b00060f7000312bd000122ad0001100eb000229d0000f2950001048d0002d016b000702eb000300ab0001006b0000,
0xa00551749188b1cc044003dc830554ac80e8908870e483cc706514a870c883aa82a4c0868424d3ba80c4d3bea004d17c01c000382021705f000c718402000494820831c4040002dc82c15058b000c2cc7061107e03e001c3000c03990000339c830451f0056000ad000d101cb00092ad000110f70003100eb0002054b00052bd00012018b00081790005b29d0000f38d0002b2950001048d0002d016b000702eb000300ab0001006b0000,
0x92e6d1a2a009342c842693bc8424d1c80420008470c884aa82a8c40c80c6149870a8440870e604ba968ac210166070d2068001c40400032c8402930c70421199000132bd000120f700031054b0005018b00083390002123b000302ad0001100ab0001,
0x706503ca94258086042001caa00b33ea8305c554952b33fa80c5d1eb000d23fea005d215000d343ea006d53a856bc4d4856931f0056000ad000d14b6840ab515000d00a7000ce536a00ab39c830451a4030002d47061317c01c000382021705f000c7184020004948208357a820be2fc82c1d058b000c2ec93e192cc7061107e03e001c3000c02e900018199000132f90001a018b00081790005b3790002838d0002b29d0000f2bd000122ad0001100eb0002381000295830002e2950001048d0002d016b000702eb000300ab0001006b0000032b0004,
0xb000f08870e4c0868424d3ba80c4d39c80c4539870e44066b000d0f7000312bd00012018b000829d0000f,
0x10604156a006e152a00964409306e1a6a009315890a6d4e082c964308426a1c80420043870e6c4d4706934d070692084706d31a092e65210166070d20680008a844cd41e8406d216a004d43ea006d1f1000be5bea00cd5ce852f15d6852f31e8052002cc7061117c01c000382021705f000c71c404000058b000c07e03e001c3000c064e81af339c80c4539870e441610002c15d0002a3410002219900013331000200f70003100eb0002032b000423b000301790005b6570001429d0000f018b00080350005a016b000702eb000300ab0001006b0000,
0x92eac1a2a00d34b882a8c5d481ad3528708a84a87088853a956bc5cd000be0ae056002cc7061119900013054b00050350005a3790002800eb0002,
0x10604156a006e152a00964409306e1a6a009315890a6d4e082c964308426a1c80420043870e6c4d4706934d070692084706d3210166070d20680008a844cd216a004d5bea00cd17c01c000382021705f000c7058b000c07e03e001c3000c043ea006d5d6a00d31c4040001610002c15d0002a3410002219900013331000200f70003100eb0002032b000423b000301790005b016b000702eb000300ab0001006b0000,
0xa00931c8042004d485693084706510ac70e54210066003ce82c553da80c550cc70a552d47061305f000c71c4040002dc82c15058b000c2cc7061107e03e001c3000c039c80c4539870e441990001300eb00020f700031018b0008016b000729d0000f032b0004,
0x1000d353a93ebc4d482093558952b44d870a944cc70a91518968a40d206800216a005d3fc93e5d3dd000d92d47061317c01c0003820217494820831eb000d81a092e6541e8406d43ea006d1f1000d70a7000d660c704e16150007640c70461594704c31c40400057a820be07e03e001c3000c03bd000d559c97ac539c80c4539870e4449c80e854a08208649870c844107046205f000c7066b000d18402000016b00073190001d02eb00032a10000b0f70003129d0000f01cb000923b00030018b0008381000295830002e00ab00011790005b2950001048d0002d006b0000032b000400eb0002,
0x11606182a00951c804200172a00694dc80e951749184b084706512100660042c708694d870c943ac708493ce930550cc70a550aa8545d3de93e5d17c01c00038202171c4040002dc82c152fc82c1d058b000c2ec93e192cc7061107e03e001c3000c0394704433bd000d53b68406b436a006b1a8130074147046305f000c71790005b01cb000900eb0002012b00060f700031016b000702eb000300ab000123b000302bd000122ad0001129d0000f006b0000,
0x9064b152a00963b08424a1c804200084706514e0820963ce97ad14d870a944cc70a91210166070d206800216a005d3fd000db3b68406b15890a65436a006b418930641a8130071a7000da5ce81ad35d6a00d31a092e6541e8406d43ea006d1f1000d70a7000d63bd000d559c97ac539c80c4560c704e139870e444a08208649c80e85594704c361500076414704634107046240c7046140870460066b000d394704433907044249870c8407e03e001c3000c017c01c000382021705f000c71840200057a820be1c40400015d0002a2b10000c00eb00022e10001723b00030016b00073190001d0350005a199000131790005b018b000829d0000f00ab00010f7000312a10000b01cb000902eb0003381000295830002e006b0000,
0x968b455a93ebc4d870a940a685231539000d30d20680034e968b1216a005d54e81cb33fc9545d4d480e933bc82a4d4cc80e914d082092556a00b343ea006d3ac708494c870c901c813e061f0154070aa054001ef000d439c830451a403000061000dc2fc82c1d058b000c2d4706132ec93e192cc7061107e03e001c3000c030c7042117c01c000382021705f000c71840200057a820be3590002401cb0009054b00052d100015199000131790005b012b00060f70003123b0003038d0002b29d0000f2bd00012381000295830002e016b000702eb000300ab0001006b00002ad0001100eb0002032b0004,
0x4200084706731caa00b345697af300eb0002032b0004199000136570001423b00030,
0xa00aa154106041ec05400530844aa152a00760a870c90510704a214c90477460830764ca82092066b000e4547067345070672466a00774d280e93087000cb1cc044004d6852b31f0956b3088706b3557000de515000af39c830451a4030002d47061318402000354706335bea00cd1e8052000a420629083000dd07e03e001c3000c017c01c000382021705f000c715d0002a331000201610002c0f70003102eb0003361000252d10001500eb0002032b000401cb000938d0002b29d0000f016b000700ab0001006b00001790005b012b0006,
0x6800216a004d0d070a8d1f1000be4be97acd5ce81ad35d6852f33bd000d5594704c361500076066b000d063000df5bea00cd1e8052000a420629083000dd184020002cc7061107e03e001c3000c017c01c000382021705f000c71790005b016b000723b000300350005a6570001400ab000102eb000300eb0002012b0006006b0000,
0xa00551749188b214166074b6840ab514704a349470483212a008d536a00ab066b000e1cc044001ec0540008870e483dc82c550a8708493aa82a4c3cc706513ae82a4d3ba80c4d18001e00086842cd3be97acd03c702cd5bea00cd17c01c000382021705f000c74ac702894bc7028d1a4030003990000339c8304559c830c549c70285043000e01c404000058b000c07e03e001c3000c023b0003000ab000102eb00031790005b0f700031012b0006054b000500eb0002018b00082bd00012006b0000032b000458d0003229d0000f38d0002b016b0007,
0x1000c8064704a33ea97ad851681ab3556a00b35ea82adc54c952b11c8942dd5fa80cdd5d8830d45dc82cd55c897ad050c708a13c870e504fc9569d4e8956984d8956945cd000be4cc956914c9000090ae056005fea00dd17c01c000382021705f000c7498702844a8702884bc7028d1a40300059c830c549c70285043000e02fc82c1d2ec93e192cc7061107e03e001c3000c00a60520000ab000102eb000323b000300350005a19900013054b0005018b0008012b00060f7000312e9000182d90001648d0002d2bd000122ad0001100eb0002006b000058d00032032b0004016b0007,
0x70c9203e01e004d280e93182a009d4d6a00934fc8569d1c8042000ac70e50084706513ca82c54210066001a092e6540c708613ce82c553da80c550cc70a5541e8406d0aa8545d3de93e5d2d47061317c01c000382021705f000c74bc7028d043000e01a4030003990000339c830451c4040002dc82c152fc82c1d2ec93e192cc706110a60520043ea006d1f1000e21eb000e1058b000c07e03e001c3000c00f70003101cb00091990001300eb0002012b0006018b0008016b00071790005b2bd000122ad0001129d0000f38d0002b032b000402eb0003006b000000ab0001,
0x844ab5150009051e840ad53ea00ad536a00ab05f000c749c702854bc7028d043000e01a4030001c40400018001e001790005b032b000402eb0003006b0000,
0x54001ef000e4,
0x1000e53349182b176a00551cc044003dc82c5508870e480a8708493d4706533cc706513aa82a4c3ae82a4d0868424d3ba80c4d03c7024d3bf000e33fea005d3147042317c01c00038202173990000339c830451c404000058b000c07e03e001c3000c032c8402930c7042105f000c70f700031012b000600eb0002032b0004054b00052bd00012018b0008006b000002eb00032ad0001100ab000129d0000f38d0002b016b0007,
0x7024d03e01e003bf000e3182a009d3fe97add4fc93e9d4dc70a95210166070d206800217000e60a6052001eb000e11c3000c05fea00dd17c01c000382021705f000c74bc7028d043000e0006b000002eb0003032b000423b00030016b000700ab0001,
0xa0076460966761509062b212a008d337000e51cc044001ec0540008870e483e0830560a8708493aa82a4c3d4706533d0706523ae82a4d3ba80c4d086842cd3be97acd03c702cd5bea00cd07e03e001c3000c03147042317c01c000382021705f000c74bc7028d3990000339c8304559c830c549c70285043000e018011e07187000e71610002c36100025331000201790005b0f7000312e100017012b0006054b000500eb0002032b0004018b00082bd0001223b00030006b000002eb000358d0003229d0000f38d0002b016b000700ab0001,
0xa005e15890a2d4008545e33f0008417c01c000382021705f000c74bc7028d043000e01610002c339000212bd000123010001b032b000402eb0003006b0000016b000700ab0001,
0x93e9d4fea009d4dc82c95210066004cc80e910cc70cb04c870c902cc7061107e03e001c3000c017c01c000382021705f000c749c702854bc7028d043000e001cb00090f700031032b000402eb0003006b0000016b000700ab000100eb0002,
0x1000e91ec054000a9000ea54a920b255280eb3556a00b33c08424e1c8042001a4030003a08304639070e422fc82c1d2ec93e192cc7061118011e07187000e70a605200354952331eb000e8314704232d4706135ce82cd55de93edd5bc97acd4bc7028d5fea00dd17c01c000382021705f000c7058b000c07e03e001c3000c059c830c549c70285043000e03510002301cb0009199000132c10000e02eb0003006b000058d00032016b000700ab0001032b000423b0003000eb00022bd000122ad000112a10000b0f700031,
0xa00a91ec05400170916570a870c903e6a00574ca80e9152c708a91cc044004ce97ad10ae856d13dc82c55088706d13d4706533cc70651087000eb2cc706111a40300039c830451c40400018011e07187000e70a6052001eb000e85ce82cd55de93edd5bc97acd4bc7028d5fea00dd17c01c000382021705f000c7058b000c07e03e001c3000c059c830c549c70285043000e01790005b0f70003101cb0009012b000623b0003058d0003200eb0002032b000402eb0003006b0000016b000700ab000129d0000f38d0002b,
0x952b455a93ebc4d870a94518968a4538968ac0d2068001c3000c005f000c7498702844b87028c043000e00a6052003190001d33900021032b000402eb0003,
0x916573e6a0057172a00a91cc0440052c708a91ec054003dc82c5508870e480ae856b3556a00b30a8708493d4706533cc706513aa82a4c515000cf1c89424d3ae82a4d0868424d3ba80c4d3bf000ec215000ed354952330a6052001eb000e857a920be4949208318011e07187000e7058b000c1c4040002d47061307e03e001c3000c03147042305f000c71a4030003990000339c830451790005b012b00060f7000311990001300eb0002032b0004054b00052bd00012018b00085830002e3810002948d0002d2950001023b0003029d0000f38d0002b02eb000300ab0001,
0x54001eea008d0a8708492100660018001e003ae82a4d0cc70a4d03c702cd3be844cd5bea00cd088706b31e805200557000de0a420629083000ee59c830c539c830451a40300007e03e001c3000c017c01c000382021705f000c749c702854bc7028d043000e01790005b012b0006054b0005016b0007006b000002eb0003032b000400eb000258d0003238d0002b29d0000f00ab0001,
0x1000d93de93e5d1a5000db494704831f1000be5ce952f164e81af3615000762cc706111a092ee561e840ed080206290a6052001eaa00cd17c01c000382021707e03e001c3000c05bc97acd3bd000d54bc7028d60c704e105f000c759c97ac539c80c4539870e44066b000d063000ef49c70285043000e002eb0003006b000023b0003029d0000f018b00080f70003100ab0001032b000463f0005c016b0007012b000600eb00021790005b0350005a65700014,
0x70a950d2068004de93e9d216a005d4fe97add3fd000f01c3000c05fea00dd0a6052001eaa00cd5bc97acd3bd000d5063000ef4bc7028d043000e017c01c000382021705f000c7016b000723b0003002eb000300ab0001006b00001790005b032b0004,
0x8424e3c3000e9084b000f1ec05400088706910a870c944ce82c954da80e9549c702853a070e462dc82c152fc82c1d058304f32ec93e192cc7061107e03e001c3000c00a6052005ce952f164e81af36150007660c704e1066b000d215000ed57a920be187000f11eaa00cd5bc97acd3bd000d5063000ef4bc7028d043000e017c01c000382021705f000c72c10000e00eb00020f70003101cb0009016b000702eb000300ab0001006b00001790005b032b000423b00030381000295830002e0350005a657000142bd000122ad0001129d0000f,
0x66000cc70a55212a009d3de97ad54fc93e9d4dd000f20a6052005de93edd1eaa00cd5bc97acd18001e003bd000d503c2163d066b000d063000ef4bc7028d043000e05fea00dd17c01c000382021705f000c71c3000c0016b000723b000301790005b02eb00030f700031006b0000032b000400ab0001,
0x2c0019f000f3,
0x7041100ab000105b000f4,
0xb000a05b000f4,
0x2042905f000f6016b0007012b000600ab000105b000f4,
0x7043305f000f602eb000300ab000105b000f4,
0x7042302eb000300ab000105f000f6,
0x20217016b000702eb000300ab0001006b000005f000f6,
0x52000a5000f7,
0x1c00039000fa,
0xa00cd17d000fc1790005b1e9000fb,
0x80c513c870e503ce92c550ae056003de83e5d1f2a004d3fea005d184020000407028d4be97acd018b00082cd000f50f70003119f000f31e9000fb17d000fc1790005b032b000402eb0003006b00005bf000fd23b00030,
0xa00874a4902871ec0540014aa007c0a870c9047892c7c4ca852b046870e7854a820b20ae856b355280eb3556a00b34388426c1c80420008470c8808a8448c4aa82a8c4a0820864188306449c70a8549870a8440870e60514968a35090000a210166070d206800217000fe49482083184020004ba80e8d0407028d4be97acd1a40300039c830451c4040001c003e0007cb000c1e9000fb1610002c0f70003119f000f30a5000f735100023355000f801cb000919900013339000212b90000d054b00052a10000b3190001d016b000705f000f6315000f923b0003048d0002d295000102bd00012006b000002eb0003032b00045bf000fd05b000f429d0000f38d0002b,
0xb000e064704b308870e48556a00b33aa82a4c1c89424d0868424d3ba80c4d1a4030003990000339c8304500ab000102eb000305b000f405f000f60f70003119900013054b00052bd00012018b000829d0000f38d0002b,
0x7088d0ae0560007f000fe1f2a004d21406800184020000d070a8d0407028d083000ff4be97acd3bd0010039c83045012b000605b000f41e9000fb17d000fc1790005b016b000705f000f6006b000002eb0003032b000423b000305bf000fd38d0002b29d0000f,
0xb000d06300101,
0x304f305b000f405f000f602eb000300ab00010670010206300101]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedB2 : runProof (geometry 8 ⟨1,2,0,0,0⟩ dataB2 witsB2)
    .empty 1 trackB2 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataB3 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x410,
0x500,
0x510,
0x600,
0x610,
0x700,
0x710,
0x1c0000000023,
0x2c0000000023,
0x10000000000000000000100000000537,
0x20000000000000000000200000000637]

set_option maxRecDepth 50000 in
def witsB3 : List Nat := []

set_option maxRecDepth 50000 in
def trackB3 : List Nat := [0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x70006006b000000ab0001,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x70012006b0000012b0006,
0x7001400ab0001012b0006,
0x7001800eb0002012b0006,
0x7001a00eb0002006b0000012b0006,
0x7001c00eb000200ab0001012b0006,
0x7001e00eb000200ab0001006b0000012b0006,
0x70211006b0000036b0007,
0x7021502eb0003006b0000036b0007,
0x20216012b000602eb000300ab0001006b0000036b0007,
0x70219032b0004006b0000036b0007,
0x2021f012b0006032b000400eb0002006b0000036b0007,
0x7021d032b000402eb0003006b0000036b0007,
0x2c0005900015,
0x3e0007d00017,
0xa00e319d000191990000c1c10001a,
0xa00014b0008,
0x100001014b0008,
0x1c00038b0009,
0x100002038b0009,
0x81c232950000930d0001d038b0009,
0xa00dd17d0001e,
0xc00018b000a,
0x100003018b000a,
0x1e0003cb000b,
0x81e432950000938d0002303cb000b,
0xa00bd18100024,
0xe0001cb000c,
0x10000501cb000c,
0x2000040b000d,
0x820832950000948d00028040b000d,
0xb000e05900015,
0xb000f05900015,
0xb0011064704e36170001b02eb000300ab0001,
0x10002d062b0010,
0x2e0005d0002e,
0x82e2529d0000830d0001d05d0002e,
0x82e262a1000063110001f05d0002e,
0x10002b05d0002e,
0x10002c05d0002e,
0xa00db1a10002f,
0x704c00630003206700033,
0x704c10630003200ab000106700033,
0x704c20630003202eb000306700033,
0x704c30630003202eb000300ab000106700033,
0x80ae3014b00086170001b59500038,
0x81ce259100037038b000961300039,
0xa003e38081c3e23807a0037870c3c0f470cbc0630003230100012038b00091610002715d00022,
0x10003b0ce0660057a80abd212a009d4fc9329d1aaa00631f0056000ac708e3014b000857f0002617d0001e181000242fd000181990000c1c10001a19d00019012b0006036b00076170001b,
0x140061caa00271c6a00c31f0056001e89523e0ac708a0212a001e382a003e50a87ae023807a00324916270f470e44172a00d934081c2e39a82a4c5ec80cd933870c2c3a870a485e870ad8408706601ec054003ba8545c0a90003c4ec80e994e870a980d2868e31cc04400088706e33fa81e5e402a005e214968e3414706631c10001a1990000c19d000191a10002f59500038301000121590001c15d000221610002760b0003a31d00030315000200670003317d0001e038b00092c100007054b0005018b000a063000322f90001103cb000b6170001b032b000400eb00022ed0001601cb000c,
0xa00631f0056001a89329e0ac708a0502a009e50a866e0210066000cd0003d4f08209a4e870a981cc04400088706e30d2868e3414706631990000c1c10001a19d00019301000121590001c15d000225890003560b0003a040b000d2f100010595000386170001b032b000400eb0002,
0x9188b4b6a008b176a00751a41300745c854751ec054001aaa00630a870c9c1f09569e4fa8209e502a009e2100660041c80a654c08208e39c80c450cc70ca041870e644b870c8c39870e4450a97ae00f607a0023aa003d37c9403d1c6a00c335c852351e8052000a50003e0d2868e34ac844891cc044004087066041470663088706e3032b000400eb00022ad0000a48d000286170001b2dd0001431d00030595000382fd000181810002460b0003a0670003329d00008018b000a2c100007014b000815d000221590001c040b000d30100012063000321c10001a1990000c185000291a10002f19d000194950002a,
0x152061eaa00c3212a001e1c494038214968e034870c30408708600aa0540036a82e3c1eea002737aa003c23807a000f470e6441a81e6642280c67426a00671990000c1c10001a19d000191a10002f595000381590001c15d0002216100027301000122e90000f5890003560b0003a05d0002e2f90001118100024185000290670003303cb000b32100031018b000a,
0x918cb176a00355b6a00cb23807a001e8152070f470c84216a005c49a930c43f89305c1a6a00a31ec0540035c80a35514708a30a8708e035870e340ae056001f30004059500038181000241850002919d000191a10002f063000321590001c17d0001e16100027589000352f9000111990000c1c10001a014b00082dd00014012b0006036b000760b0003a06700033,
0xa00c31c4140071e89523e216a001e382a003e23807a000f470c8449a82a8c4ba82c9c4faa009c210966e334081c2e514706a333870e2c08a044001cf0004159a904c53249162759e82cd5148902db14ea00da172a00d95de82add5f081eda5ec80cd95cc80cd14cc80e914f08209a4ec80e995ac80cc94ac80e895e870ad85c870ad04c870a904e870a985a870ac84a870a881c8042000850003f3e870a581990000c1c10001a19d000191a10002f59500038301000121590001c15d000221610002706300032054b00050590001517d0001e181000246170001b038b00092c10000700eb0002032b00040670003358d0003631d00030315000205f7000345ff0002103cb000b018b000a01cb000c2cd00013040b000d2f1000102ed000162ad0000a,
0xa00a31ec054001a49305e0a870860402a005e40a868e0514868a3214068000d1000423f081e5a3e870a581c8042000850003f1990000c1c10001a19d00019301000121590001c161000275890003560b0003a4950002a3150002003cb000b2f100010,
0x9184b3b6a004b176a00b51f00560055c80ab54dc80e951a8130070ac70e5455870cb44d870c941a6a00a33da8425c0aa8545e1ec9545e3fa81e5e402a005e214068000d070e6051481ca33c08424e40a97ae050c80aa13a081e4650870ca039870e440f607a0023aa003d37c9403d1c6a00c335c852351e8052000a5000431c8042003ac842490850003f3950002519d000191a10002f18100024014b000801cb000c2dd0001406700033063000321990000c1c10001a2f9000113010001203cb000b1590001c16100027038b00094950002a2c10000760b0003a48d000282a100006185000292fd000185950003831d000302ad0000a38d00023,
0x70c940f607a004da8449c23aa001e4fa8209e088706a0214968e0502a009e0aa50c8450a866e040900004210066000cd000440850003f063000322f9000111590001c15d000221610002730100012040b000d5890003560b0003a018b000a03cb000b06700033,
0x400008100045,
0x8402d2bd0000b31d0003008100045,
0xa00c3595000381a10002f19d000191c10001a1990000c1c500046,
0x52001eb00048,
0x9523d2fd0001833d000471eb00048,
0xa003d185000291810002437d0004a,
0x7a0023b0004b,
0x70c84063000320f70004c,
0x70e44067000330f70004c,
0x80c4529d00008018b000a3990004e,
0x81e462a10000603cb000b3990004e,
0x91a533d6a005317aa00ad1cc044001a81300753c80aad4bc80e8d08870e4c1a6a00a353870cac4b870c8c3ba8545c1c89425e0868425e3fa81e5e402a005e214068001ec054000d070e600a87086051481ca33e082c5640a97ae050c80aa13d081e523cc80c5150870ca03c870a50395000251990000c1a10002f1c5000461810002423b0004b014b000801cb000c2bd0000b067000330f70004c1c10001a19d00019063000322f9000113010001203cb000b1590001c161000270a700049038b00094950002a059000153a10005060b0003a48d000282d10000d018b000a2cd00013,
0x66000cd00051,
0x8666331500020395000250cd00051,
0x50a900810004505d0002e038b0009014b00080cd00051,
0x8666531d0003039d0004f0cd00051,
0xa009e15d000221590001c21100052,
0x56000ad00054,
0x856912cd0001348d000280ad00054,
0x856942d90000e4990004d0ad00054,
0x8209e30100012040b000d50300056,
0x83e9c4fb0005a07d000174d900059,
0x9449c2f9000114fb0005a4d900059,
0x70c8c0f70004c063000324bb0005b,
0xa00631f1000574150005319d000191c10001a1990000c1cd0005c,
0x42000850005d,
0x8426d33d0004741d000550850005d,
0x1300723b0004b1ab0005e,
0xa006d1f1000571850002943d00060,
0xa0093211000521c90005f1c5000461a10002f1990000c1a500061,
0x91a934950002a4cd000584d70006317b00062]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedB3 : runProof (geometry 8 ⟨1,3,0,0,0⟩ dataB3 witsB3)
    .empty 1 trackB3 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def dataB4 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x410,
0x500,
0x510,
0x600,
0x610,
0x700,
0x710,
0x1c0000000023,
0x340000000023,
0x380000000023,
0x20000000000000000000200000000637]

set_option maxRecDepth 50000 in
def witsB4 : List Nat := [0x100058c243210,
0x100058c242310]

set_option maxRecDepth 50000 in
def trackB4 : List Nat := [0x80a2128c6000130860020,
0x852302c86001030860020,
0x952302c86001030860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x854502c86001038860040,
0x954502c86001038860040,
0x866603086002038860040,
0x966603086002038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x968a03086002048860080,
0x87ac03886004048860080,
0x97ac03886004048860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0xa00f319900017,
0x70012006b0000012b0006,
0x7001400ab0001012b0006,
0x7001600ab0001006b0000012b0006,
0x7001800eb0002012b0006,
0x7001a00eb0002006b0000012b0006,
0x7001c00eb000200ab0001012b0006,
0x7001e00eb000200ab0001006b0000012b0006,
0x1a00034b0007,
0xa00ed17900020,
0xa00014b0008,
0x100001014b0008,
0xa00de15900022,
0x7022402eb000303ab0009,
0x7022502eb0003006b000003ab0009,
0x70228032b000403ab0009,
0x70229032b0004006b000003ab0009,
0x7022c032b000402eb000303ab0009,
0x7022d032b000402eb0003006b000003ab0009,
0xc00018b000a,
0x100004018b000a,
0x1e0003cb000b,
0x10000503cb000b,
0x81e432950001438d0002c03cb000b,
0xa00bd1810002d,
0xe0001cb000c,
0x10000a01cb000c,
0xa007e16100031,
0x2000040b000d,
0x10000b040b000d,
0x820832950001448d00032040b000d,
0xa007d18500034,
0xc000019900017185000341810002d054b0005034b000701cb000c018b000a014b0008006b000000ab000100eb0002012b000602eb0003032b0004,
0xc000119900017185000341810002d054b0005034b000701cb000c018b000a014b0008006b000000ab000100eb0002012b000602eb0003032b0004,
0x304f3066b001100ab000102eb0003,
0x56000ac708c01f2a006d58a954d00aa0540043c8306d1eea00ad42c942695ca968f053c844ad40c7066144870670088706f2216a005e4009425e3e0830563d07065208604200179000201850003433d0002a1810002d32d0002800eb0002032b000416100031159000223010001f2e10001b,
0x9666d212a009e43ea006d5008569e1f00560033d0002a1590002215d0002b17900020185000343010001f,
0xa00c75a481ec71e80520059c708c50a4708e10af0003c4a4904871c013e0660e954f10aa0540014ea00ba1eea00ad570844ba53c844ad4c08448e03cb000b012b00064950003615d0002b179000201810002d33d0002a2c100012,
0x82a8c4ba8569c4a870c880ac70e7c0f607a0047a81e7e23aa003e4fa8209e38092e3e502a009e1a2a00d3210966f05d4706d35c8706d008b0003d3708403a1c4040000810003b51c968a549c80e854a070a8649870a840d206800216a005e4009425e3e0830563d070652350704324c870490548704b054c704b164e81ef364a81ef265280cf3550704b2086042003bc9424d1caa00b3554704b31a40300039c830450610003a054b00052f90001e03cb000b4830003315d0002b16100031040b000d3010001f159000221990001700eb0002032b00042f10001d31d0002601cb000c29d0001303ab00092e10001b2bd0001638d0002c02eb000300ab0001018b000a65700018,
0x70a560a6052003e29425e1eaa0047402a005e1c40400021406800080706630d070a86416830670ce8666d4a282a8e426a006743ea006d4c30003c1f005600086042003bc9424d39c8304503ab00093010001f159000221610003100eb0002032b000433d0002a054b000517900020185000342bd0001629d0001338d0002c,
0x97ac723aa003e5a6a00c73808403e1c40400015d0002b161000313010001f,
0x80ec75a6a00c75a070ac61c4140060ce06600212a009e5009569e1f2a006541c8306540c70661083000401e805200360916360a422c3435870e343507043208604200174918ab52c844a950c704a153683ebb576a00bb514704a34a49168749c708854c08448e4a082086498708840af0003f3a49164739c8304532491627172a00b956c844b954c704b136c83e3934c70431314704234b08448a1cc044001c003e0007d0003e1caa00b3554704b31a4030000610003a01cb000c03ab00091590002215d0002b3010001f179000201850003431d0002600eb00022c1000122a10000f040b000d1990001702eb000300ab00012b100010491000351810002d32d000283950002f29d0001338d0002c49500036012b0006,
0x9545e1eea00ad402a005e53c868ad214068000d1000414bc8448d49c708850af0003f3a49164732491627172a00b956c844b94b08448a1cc044003147042339c8304554c704b13c09424e1caa00b3554704b31a4030003a0830460610003a1c003e0036c83e3907d0003e34c704313010001f179000201810002d159000221610003133d0002a2bd00016012b00063950002f31d00026491000352b10001032d0002800ab00012c1000122a10000f3910002e1990001702eb000329d0001338d0002c,
0xa00d35d4954d31a092e3e1eea002d382a003e199000173010001f179000201810002d1850003433d0002a15d0002b16100031,
0x10003f324916273a490447172a00b914ea00ba56c83eb9570856ba52c80ea9530868aa4b08208a52870ca80d070e6c4a870c881cc142070f607a0023b000433708403a3308402a1c4040000807066140e942690ce8666d42e8306d43a80c6d43ea006d1f00560031070422314704231a4030003a0830463bc9424d39c830451c003e00594706c30860420031d000263950002f1810002d15d0002b01cb000c32d00028040b000d2b1000102f10001d00eb000233d0002a018b000a1790002018500034032b00042bd0001629d0001338d0002c2a10000f3910002e02eb000300ab0001,
0x7a000f470e7c23aa003c47aa007c37870e3c15d0002b1810002d1610003118500034,
0x70a8e4c280e8f082040004c6942cf1c6a00c75a4902c72c49020f14b000455c6a00cf1e8052000a422c341c003e0059c830c549c7088558c706c15a0830c64a082086498708840af0004407d0003e54c704b14d47049335070432590706c208b00042086042001caa00b3554704b31a4030000610003a03ab000901cb000c2c1000122bd000161990001702eb000300ab0001032b00042a10000f040b000d00eb0002012b0006,
0xa00e3614966e319c92c3d212a001e37ea003d23807a000f470e5c3fa81e5e402a005e214068000d1000460af00044594706c308b0004236c83e391c003e0007d0003e086042001caa00b3554704b354c704b1514704a34d47049334c70431350704321a4030000610003a1990001733d0002a1590002215d0002b161000313010001f1810002d1850003403cb000b00eb0002032b000432d0002800ab000102eb0003,
0xa009e210066005008449e0cc50e604e0856964a0832861590002215d0002b3010001f01cb000c040b000d2e10001b2a10000f49100035,
0x1000433708403a1c40400008050e2a59487ac323807a001f0056002f10001d01cb000c032b000403ab0009495000363950002f,
0x42001caa00b308450e48554868b30d070e680f70004908b0004842a8306c43a80c6d43ea006d4d4856931f0056001a4030001990001701cb000c040b000d33900029018b000a33d0002a179000201850003449500036,
0x91c3e17ea00cd3788523c1e8052005bc942cd1caa0033382a003e0a450e3459c87ac523807a00354704331a40300039c830450610003a1a8032001cc044004bc8448d49c83285065000473010001f17900020339000292f90001e1990001715d0002b1610003101cb000c040b000d2bd0001629d0001348d0003238d0002c02eb000300ab0001,
0xa00ad1ec0540053c868ad0a850e500d070e700f70004b44a81e7245280c73456a00734bc8448d1cc044001a80320049c832850af0004a065000470610003a35470433350704322d470413179000201810002d33d0002a01cb000c040b000d03cb000b018b000a199000172bd0001602eb000300ab000129d0001348d00032,
0x968f3216a005e5d4956d31f2a006d45481e7340082a5e3e0830563d480c5343c8306d44c80a713f081a5a3cc80c513d081a5242c80a6944870e703e870e583c870e5042870e682cc704110af0004a065000470610003a35470433350704322d4704133ac942493b09424a594706c30860420008b0004c657000181590002216100031179000201850003403cb000b054b00052e10001b018b000a33d0002a014b0008034b00073910002e032b000400eb00022b1000102ad0001538d0002c02eb000300ab0001,
0x952351eaa00c735e83e3d1c003e0007c706d35a4904c72dc904155d6a00d314ea003a1a092e3e594706c3382a003e37ea003d31d0002633d0002a00eb0002032b00042d90001a1990001715d0002b161000313010001f185000341810002d,
0xa00e561c830e51c003e0051c832a560c706e107c306f350c706a10828403a1749183a1790002031d0002600eb0002032b00042f10001d,
0x9181b176a00651cc140071f09569e2ec83e191c003e0041c83065216a001e502a009e07c306f340c706614c070a8e21014006082040001c70004e2f680a3b3710004f376a003b23807a000f50004d5a0832c6590706c2086042002cc704111a4030003a0830461a80320036870e380af0004a065000470610003a35470433350704322d47041308b0004c17900020185000343010001f2ad0001531d000261590002215d0002b1610003100eb0002032b000403ab0009014b000802eb000300ab00012a10000f3910002e,
0x10000c50a956b0216a005e1f2a006d40082a5e3e08305643c8306d3f081e5a3d081a5242c80c693e870e583c870e5042870e6815900022161000311790002018500034054b00052e10001b33d0002a03cb000b2f10001d034b00073910002e018b000a32d00028,
0x91c3617ea00cd358852341e8052005bc842cd0a450c340850004e3628403e3708403a2cc7041159c87ac539c830455a087ac64a0832863a083046382a003e4bc9448d1cea003323807a000f50005154a820b255280eb3556a00b308b0004c0af0004a350704322d470413348704301a4030000610003a1c9000501a8032003547043349c83285065000472e10001b17900020319000252d90001a018b000a03cb000b3010001f2f10001d2bd0001629d0001348d0003202eb000300ab000119900017040b000d01cb000c1610003115d0002b2a10000f3910002e4910003538d0002c,
0x52000a4708e51eaa00c761ea00e55a4916c71749183b172a003936c83e391c003e0007c706b10aa50ca80830005234c7043154e820b359487ac359c87ac549c8328539c83045376a003b23807a000f50005154a820b255280eb3556a00b31c90005008b0004c0af0004a35470433350704322d470413348704301a4030000610003a1a80320006500047012b0006179000201810002d1850003432d0002800eb0002018b000a03cb000b02eb000300ab0001040b000d01cb000c1990001729d0001338d0002c48d000323950002f49500036,
0xa00e561c966e51749180b1c003e0051c832a5212a001e2b683e1b07c706b150c706a1214140072f69403b082040001c7000531cea0033376a003b59c87ac523807a000f50005154a820b254e820b355280eb3556a00b31c900050348704301a40300039c830451a80320049c832850af0004a065000470610003a35470433350704322d47041308b0004c179000202ad000152950001431d000261590002215d0002b161000313010001f00eb000219900017040b000d01cb000c02eb000300ab000129d0001348d0003238d0002c,
0x820e742491667172a0039626a00e761c966e541c966654149666336c83e391c003e00212a001e07c50e1959c87ac523807a000f470e583ea8305c3fa81e5e402a005e51c868a5214068000d10005408b0004c0af0004a49c832851a8032000650004739c830451a4030000610003a354704333507043234c70431314704232d470413040b000d1810002d1850003431d000263950002f32d000281590002215d0002b161000313010001f00eb0002012b00062f90001e03cb000b48d0003229d0001338d0002c00ab000102eb0003,
0x70a483aa966680ce066000828403e212a001e382a003e329000273010001f1590002215d0002b16100031,
0x70cb00ce066000aa854d3212a00935d6a00d319900017,
0x3e0007c706731c2a0067456a0073424904671a89329e14ea009a502a009e2100660042082e660cc70a4841470663410706623aa94068082040001c70005759497ac323b0005654a820b2214968b355280eb3556a00b30868426c1c89426c40870e6041870e641a002e0043a80c6d43ea006d36082e3600eb0002032b0004199000173010001f1590002215d0002b495000363950002f040b000d01cb000c339000292e10001b33d0002a018b000a1850003417900020,
0xa00d35d4954d31c49403e1eea002d382a003e59487ac323807a000f50005836082e3635480a332d4704131a002e0005d000554d470493199000173010001f179000201810002d1850003433d0002a15d0002b16100031495000363950002f2e10001b014b000802eb000300ab0001,
0x70ac259280cc30ce06600596856d3212a00935d6a00d303ab0009018b000a4950003619900017,
0x9046714ea009a426a00672100660042082e661c003e000cc70a48414706634107066207c706323aa94068082040001a002e001590002215d0002b00eb0002032b0004,
0x91647172a00b93a6a00472141660756c80ab91e8052004ec83e991c003e0023aa002d56870cb80a470ad207c706531ec954530aa854530ce066005d280cd33d70005a212a00935d6a00d31c50005b0868426c1c89426c40870e6041870e642d4704131a002e004ac8448939c830454cc704914d4704933530005942a8306c43a80c6d43ea006d1f0056004f08449a4d070492066b001005d000553a0830461a4030001cc044003950002f1810002d014b0008179000201850003433d0002a03ab000900eb0002032b0004018b000a19900017339000292a10000f3910002e2f10001d02eb000300ab000129d0001338d0002c2ad0001548d00032,
0x10005b08650c30408708600a68523231070622082040001c6a00d35d4954d30aa054001eea002d59487ac323807a000f50005c3530005942a8306c43a80c6d43ea006d1f0056001a002e001cc044001a4030003a0830464d4704934f08449a4d070492066b001005d00055018b000a03cb000b2d100019032b000419900017179000201810002d1850003433d0002a495000363950002f339000292f10001d02eb000300ab00012a10000f3910002e,
0x80c6942e8306d4290005943ea006d1a4030003a083046066b001005d00055018b000a32d0002833d0002a17900020185000342a10000f3910002e,
0x956f164e820f360c966e145481e7350c80aa144c80a713cc80c5150870ca044870e703c870e5058c80cc158870ac00ce0660065700018040b000d03cb000b014b000848d00032018b000a,
0xa00ce1549083d5c0830ce3788523c1e8052005b070aca0a470a5a0828403e37ea003d382a003e3f287ada23807a000f50005f0ce066005f2830de212a009e5009569e1f30005e36082e3635480a332cc704112d47041305d000551590002233d0002a339000292f90001e03ab00093010001f1810002d1850003415d0002b16100031603000242e10001b014b000802eb000300ab0001,
0x708c158e954d10aa05400012b0006,
0x66000cc70ac0212a001e58a956d01f2a002d23897ad01590002215d0002b161000313010001f179000201810002d1850003433d0002a,
0xa00c75a4902c714aa003c1c003e005a087ac659c87ac523807a0007c708cd0ab000060f470e505bea00cd3cb000621e8052000a4708a5214968ad51e844ad53ea00ad1ed000615ca81ed25ce81ed35d280cd35d6a00d33788403c1c4040000807062217c91c3231281a32353000604c08448e4bc8448d4a08208635870e3434870e3049c70885498708840af0005d4f08449a4d4704934d0704924cc704914c870490066b00103a08304639c830451a002e0005d000551cc0440015d0002b1810002d1610003118500034012b00061790002033d0002a03cb000b018b000a199000172f90001e032b00042d100019034b00072c1000122bd00016040b000d2a10000f2f10001d00ab000102eb00033910002e38d0002c29d00013,
0xa009e5008569e210066004c08448e0cc70a484a0820863aa9406842a82a6c49870c8440870e6041870e64066b00110820400043a80c6d43ea006d1f0056001590002215d0002b3010001f2c100012040b000d2a10000f054b000533d0002a018b000a1850003417900020,
0xa00631a89329e19c12c06502a009e1a70005b210066003a081e4641481e631c003e000868426c42a82a6c0cc70c343987084440c708614087086007c7086d4187086435a81a363529403a0aa054000a68523e3629403e37282e3e1eea002d382a003e23807a000f50006443a80c6d43ea006d1f0056001cc044004f08449a4d070492314706233409402e32082e2631070622082040001c6a00d35d4704d3066b0011063000631a002e0005d00055199000173010001f1590002215d0002b03cb000b2a10000f33900029054b0005012b0006034b00072f10001d179000201810002d1850003433d0002a16100031018b000a2c10001202eb000300ab0001032b000400eb0002,
0xa009a210066001a4130070cc70a481aaa007314c904573aa82a4c45481a73414706633e680a773ba8545c44c80a710868427c3fa9407c46081a7642081e663e081e560a822c3d39870e4444870e7045870e7441870e643d870e540f607a0047a81e7e23aa003e38081a3e3789403c35870e340af000653409402e32082e2631070622082040001c6a00d34f08449a5d4704d34d0704923d4704533cc70451066b001106300063466a00771cc044001a002e0005d000551590002215d0002b19900017054b0005034b000700eb0002032b0004014b00082f90001e03cb000b2e10001b48300033161000312c1000122a10000f2f10001d00ab000102eb0003,
0x14007216a001e1cf0005b2100660008650c30408708600cc70c304f083e9a0a68523207c7063234a81a324b070a8a310706223529403a082040001c6a00d35d4954d30aa0540037282e3e1eea002d382a003e59487ac323807a000f470e6c42a8306c43a80c6d43ea006d1a002e001a4030003a083046066b00101590002215d0002b161000313010001f018b000a03cb000b2d100019032b0004034b000703ab00092f10001d19900017179000201810002d1850003433d0002a495000363950002f339000292a10000f3910002e,
0x942cc598708c44b882a8c1caa00b30aa50ca84a870a88554820b30828403a35480a332d4704131a4030004987088454c80ab15490005134870e304cc7049137282e3e38281e7e47870e7c5ba968ec216a005e40081e5e3f870e5c0ae056001f3000674d4704934d07049263a80eed43c80c6d43870e6c08b00066066b001005d00055054b000519900017018b000a03cb000b040b000d2f10001d014b000801cb000c63f0002133d0002a16100031159000223010001f02eb000300ab000148300033,
0x50c940cc70ac2084706c3592956d2596956d35d280cd35d6a00d31c4040000807062231281a32353000683d480c533d081a523c870e502d4704131a002e0034870e300ae056001f3000674d4704934d070492066b001008b0006605d00055018b000a03cb000b03ab000900eb0002032b000419900017034b00073910002e02eb000300ab0001,
0x944ad1cf0006053ea00ad4c082a8e4f09569a51c82ea51ec954d34b070a8a50c706a15d6a00d30828403a1c49403a1a002e0049c708854a082086498708840ae056001f3000674d4704934d070492066b001008b0006659487ac337282e3e382a003e23807a000f50006905d0005533d0002a179000201810002d054b00052f10001d03ab000900eb0002199000173010001f1610003115d0002b3950002f495000362a10000f040b000d02eb000300ab0001012b0006,
0x3e0007c708cd1c2a00c75bea00cd012b000617900020,
0x6600212a001e0cc70ad2214152070a6052001eb0006b0aa854d35d280cd35d6a00d31c4040000807062231281a323530006a17c91c3e382a003e5a487ac759487ac323807a000f5000694a4902873a4902474a08208637870e3c14b0004534870e3049c70885498708840ae056001f3000674d4704934d070492066b00103a08304639c830451a002e0005d0005508b000661590002215d0002b161000313010001f03ab0009018b000a19900017032b0004034b0007495000363950002f040b000d2a10000f012b000600ab000102eb00033910002e38d0002c29d00013,
0x10005b1a412c061cc1400719ea00e3216a001e614866e3210066003a081e461c003e000868426c42a82a6c0cc70c34398708444087086007c7086d4187086435a9403c3529403a0aa054000a68523e37a81a3e37282e3e1eea002d382a003e23807a000f470e6c43a80c6d43ea006d4f08569a1f005600594704c3514706a308b000664b070a8a3409402e32082e2631070622082040001c6a00d35d4704d3066b00110630006c1a002e0005d00055199000171590002215d0002b161000313010001f03cb000b2a10000f33900029054b0005012b00062f90001e2f10001d034b0007179000201810002d1850003433d0002a018b000a2c10001202eb000300ab0001032b000403ab000900eb0002,
0x70e7c0f607a0047a81e7e23aa003e38081a3e37870e3c0af0006d3409402e32082e2631070622082040001c6a00d35d4704d3066b00110630006c08b000661a002e0005d0005503cb000b4830003315d0002b16100031034b00072c1000122a10000f032b00041990001700ab000102eb0003,
0x9024714aa003c3a6a004737882e3c1c003e0036870c3807c7084c086842581e8152060ce066003ba9545c3c9000070aa05400212a001e1eea002d05d0005539c830453a0830463ea8305c3fa81e5e402a005e214068000d10006e15d0002b1810002d16100031185000342f90001e2e90001c159000223010001f1790002033d0002a03cb000b2a10000f3910002e29d0001338d0002c,
0x91647172a00b93a6a004756c83eb91c003e0054c852b11e80520007c7084d0a470a523be9666d0ce06600214068001a40300039c830454cc7049152c844a950c868a10d10006e43ea006d3d297ad20aa854d05890000e23b0006f1cc044005ca81ed25d280cd35d6a00d31a002e004d4704934d0704924c870490066b001005d000553950002f1810002d012b000603ab000933d0002a02eb000303cb000b00ab0001018b000a19900017185000341790002032d0002830d0002348d0003229d0001338d0002c,
0xa00471e8052001c003e000a47086007c706503a49044740a942680860420014ea009a1caa0093211000700aa854d03ca97ad05890000e23b0006f5ca81ed25d280cd35d6a00d31a002e00214068000d10006e1a4030003a0830464c8704904d4704931cc044004f08449a4d070492066b001005d0005542a8306c43a80c6d43ea006d3950002f329000271590002215d0002b1990001703cb000b018b000a3390002933d0002a18500034179000202f10001d02eb000300ab00012a10000f3910002e,
0x70a5a0ce066000a68523e212a001e382a003e03ab00093010001f1590002215d0002b16100031,
0x70a483aa966680ce0660032900027,
0x3e0007c706731c2a006708684268424866674090000800eb0002032b000432900027,
0x42001caa00b308470660554852b340a940680a470a5a3a870a480cf00074456a0073324904273a4904471a89329e14ea009a502a009e21100073514820a332082e263147062331070622082040001c70007142a8306c43a80c6d43ea006d1a002e0050c868a11a4030003a0830463f28305e402a005e214068000d10006e4d4704931cc044004f08449a4d070492066b001005d000551990001703ab00093950002f3010001f1590002215d0002b040b000d2a10000f00eb0002032b000433900029018b000a33d0002a17900020185000342f10001d02eb000300ab0001161000313910002e30d0002348d00032,
0x40001c6a00d308070a485d481ed30ce066003aa954585cd00061212a009e1eea00ad5009569e53c868ad4c08448e4bc8448d4a08208649c70885498708840ae056001f3000751a002e003ea8305c3fa81e5e402a005e214068000d10006e4cc704914d470493066b001005d000551990001703cb000b2e90001c1590002215d0002b179000201810002d3010001f33d0002a2c1000122bd00016040b000d2a10000f012b000602eb000300ab00012f90001e16100031,
0xa002d1ec954d323807a00594706c30f470e4c086842683ba9666c4090000943a80c6d43ea006d179000201810002d1850003433d0002a00eb0002032b00043290002733900029018b000a,
0x1040414ea009a156a004e19ea00c34f081a9a1e8052004b08208a1c003e004e870c980a4708604a870c8807c706500aa854d040a942683c09424e086042003ca97ad059497ac35890000e0f607a001caa009323aa001e211000775ca81ed25d280cd35d6a00d31a002e00214068000d10006e1a4030003a0830464c8704904d0704924d470493066b001005d0005508b0007642a8306c43a80c6d43ea006d1590002215d0002b1610003119900017034b0007040b000d2b100010329000272c100012495000363950002f3010001f03cb000b018b000a3390002933d0002a185000341790002002eb000300ab00012a10000f3910002e,
0xa00b31c804200554852b3084706600a470a5a40a940680ce866683a870e480f607a0023aa001e21100073514706a3082040001c70007842a8306c43a80c6d43ea006d1a4030003f28305e402a005e214068000d10006e4d470493066b001005d0005508b000761990001703ab0009329000271590002215d0002b161000313010001f00eb0002032b000433900029018b000a33d0002a179000201850003402eb000300ab0001,
0x902c75a70006b14aa003c17c91c3a3788523c368852381e8052000a470a523d2956d20aa854d35d280cd35d6a00d31a002e004d47049359c87ac549c7088539c8304559087ac259487ac35a087ac64a082086498708843a08304637282e3e382a003e0ce06600212a001e23807a000f470e5c0ae056001f300079066b001005d0005508b000763fa81e5e402a005e214068000d10006e15d0002b1810002d16100031185000342f10001d339000292f90001e329000272e90001c03ab0009018b000a199000173010001f1590002203cb000b2a10000f3910002e040b000d3950002f495000364910003529d0001338d0002c012b000602eb000300ab0001,
0x852320a470a5a310706223529403a082040001c70007a0ce0660037282e3e212a001e382a003e23807a000f470e5c0ae056001f30007908b000763f28305e066b001005d000553fa81e5e402a005e214068000d10006e2d10001903ab0009032b00042f10001d3010001f1590002215d0002b1610003103cb000b,
0x844ad51c82ea553ea00ad49c708851ec054000ae50e440a850e5405d0005550c868a10d10006e0630007b33d0002a179000201810002d012b000601cb000c040b000d30d0002348d00032,
0xa002d1ec0540023807a000a870c300f470e4c34a81a323ba9666c352966720ce066003d07045245280a73456868f30d10006e3d47045331070622082040001c6a00d35d4704d3066b00110630007b1a002e0005d0005508b0007c43a80c6d43ea006d179000201810002d1850003433d0002a034b000733900029018b000a032b00041990001702eb000300ab0001014b000865700018,
0xa00b3554852b31a49305c0a4708643e8842581c80420041a9406c0aa8545c08470c8c3b870e4c4ba8569c0f607a004fa8209e23aa001e502a009e2110007d43a80c6d43ea006d1f0056003fa81e5e402a005e214068003c8704504d470493514820a331470623082040001c6a00d35d4704d3066b00110630007b1a002e0005d0005550c868a10d10006e08b0007c199000172f90001e2e90001c040b000d3010001f1590002215d0002b16100031018b000a33d0002a179000201850003430d0002348d00032032b000400eb000202eb000300ab000103cb000b,
0xa005b3f49185b1a812c07176a00a519ea00e31ec054003ec83e591c003e003ac80c490a870c3407c706b23a870a4835a81a361f30007d614966e31c814006552966f20ce066003629403e212a001e382a003e23807a0051c82ea50f470e5c49c708850af0007e08b0007c514820a332082e263147062331070622082040001c6a00d365280af35d4704d3594704c33d4704535d0704d23cc70451066b00110630007b3fa81e5e402a005e50c868a1214068000d10006e1a002e0005d00055179000201810002d19900017018b000a2ad00015032b0004034b00073010001f1590002215d0002b16100031012b0006040b000d2a10000f00eb000265700018014b000800ab000102eb000303cb000b48d0003230d00023,
0x2c000590007f,
0xa00eb19d00080,
0x68000d070ac2216a004759280cc33a490247596a00c314aa003c1a092e361c003e0037882c3c35081a3207c7084936870c3834870c301e8152060aa054003628403e1eea002d382a003e39c830453a0830463107042205eb000e0ce06600081000733ae9666942e8306d086842684090000942a8306c43a80c6d43ea006d03ab0009018b000a495000361990001719d0008015d0002b1810002d16100031185000342e10001b0590007f33900029034b0007012b00063010001f1790002033d0002a3290002732d0002802eb00032a10000f3910002e29d0001338d0002c,
0x91617172a00a92e6830572dc82c151ec054003d4706532d4706132cc706110a87084807e03e001c2a00e33e6a005761497ae32141660723b00082086842683aa9666841496663409000091a403000514704a3314704231cc0440052c844a950c704a1066b000f05eb000e42a8306c43a80c6d43ea006d179000201810002d19d000800590007f29d0001300eb0002032b000419900017329000273950002f3390002933d0002a018b000a1850003432d0002800ab000102eb0003,
0x91617172a00a92e6830572dc82c151ec054003d4706532d4706132cc706110a87084807e03e001c2a0063086842683aa8666841486663409000081a403000314704231cc0440052c844a950c704a1066b000f05eb000e42a8306c43a80c6d43ea006d179000201810002d19d000800590007f29d0001300eb0002032b000419900017329000273950002f3390002933d0002a018b000a1850003432d0002800ab000102eb0003,
0x708610a60520040e81e631eaa0047416a00631c003e0007c706533d682c573e6a0057012b000603cb000b1990001719d0008000eb0002032b00040590007f,
0xa00b81709164714c90447148902473a70008556870cb81a40300039c830453a0830463147042305eb000e15d0002b1810002d3950002f02eb000300ab00010590007f2a10000f3910002e29d0001338d0002c,
0xa004e1e805200154908b30a470a50556a00b33ca842583c08424e1c8042000850008655081ab254870cb01a4030003a083046510704a2514704a3066b000f05eb000e3ea8305c3fa81e5e402a005e1590002216100031199000172e90001c2c100012034b00072f90001e3010001f03cb000b0590007f02eb000300ab00012a10000f3910002e,
0x9068b4b6840ab152a005608070a5c536a00ab3e0854560a6508091ec054000a9000870cf000843fa81e5e3e6a0057402a005e214068000d070a864a28448e1a89329e4c282c9e502a009e211000831a4030003a083046514704a3066b000f1cc044001f0056000f650e2605eb000e4f08569a4b08448a49500036159000221610003119d000802e10001b034b00070590007f00eb000203cb000b3010001f03ab00092c10001215d0002b2f10001d2b1000104910003502eb000301cb000c00ab00012a10000f3910002e,
0xa00b3554908b31c804200156a004e08470660550852b21e80520040a940680a470a5e3a870a483c070a4e1a403000510704a2514704a3066b000f05eb000e42a8306c43a80c6d43ea006d08204000402a005e19900017159000221610003103ab00093390002933d0002a018b000a18500034179000200590007f02eb000300ab0001,
0x3e0007c706731c2a00630868426841486663409000080cd0008921406800456a00730d070a8e1a89329e4c282c9e502a009e21100073082040001c70008842a8306c43a80c6d43ea006d4f08569a4d0856921f0056003147042305eb000e1cc044004b08448a00eb0002032b00041990001719d00080329000273950002f03ab00093010001f0590007f1590002215d0002b33900029018b000a33d0002a17900020185000342f10001d491000352d1000192b10001002eb000300ab0001,
0xa00e3614866e31c003e0059481ec307c7084858c708c11990001719d0008003cb000b49500036012b0006,
0x68000d070a96216a00570a6852773e500084424916671a8932ad172a00a953ea00ad1ec054000a90008b3aa8666841c86665414866631a40300039c83045514704a33147042352c844a950c704a1066b000f05eb000e466a00771cc044000af0008a42a8306c43a80c6d43ea006d4e28449e502a009e2110008303ab000933d0002a179000201810002d19d000803290002731d000263950002f3010001f15d0002b1590002233900029018b000a1850003432d000280590007f00ab000102eb000329d0001338d0002c,
0x708c907e03e005ae830cd1c2a00c75bea00cd5a4902c717c91c3e14aa003c382a003e23807a000f470c904bc8448d3788523c1e80520059c80cc54ca82c9449c80e850a470a945a070ac659870ac449870a8405eb000e0af0008a012b0006179000203010001f15d0002b1810002d16100031185000342bd00016339000292f90001e018b000a0590007f01cb000c29d0001303ab0009,
0x932941ab000874c870c900f607a0023aa001e214068000d10008d1cc044004da8449c4fa8209e502a009e211000830cf0008c2d90001a1590002215d0002b161000313010001f2f90001e040b000d,
0xa008e1549087541c80c651e8052004c08448e45870e7441870e640a470a944a070a860af0008a4da8449c4fa8209e502a009e45ea0075174918ab536a00ab1a40300052c844a950c704a1514704a3066b000f05eb000e1cc044001590002215d0002b018b000a31d000262c10001203ab0009185000340590007f02eb000300ab000132d0002819d000802f90001e3010001f040b000d,
0x8402b08070a4e2b49060b3c28545e152a0056402a005e214068000d10008f336820ab0f607a00536a00ab23aa002d3e0854561ec054000a90008e0cf0008c211000831a4030003a083046314704231cc0440052c844a950c704a1066b000f05eb000e03ab00092b100010295000143010001f1590002216100031040b000d19d00080179000201810002d1850003433d0002a2e10001b32d000280590007f00ab000102eb00032a10000f3910002e,
0x10008b3aa8666832900027,
0x9083d37ea003d156a00ce23807a005c070ace0f470e64066b000f05eb000e33d0002a1810002d185000341590002203ab00090590007f,
0x70e543da8425c0f607a003fa81e5e23aa001e402a005e214068000d1000921e8052003789403c0a4708600847066035882c3440a9406841a9406c34870c303a870a483b870a4c0cf00091514704a3066b000f05eb000e211000730820400042a8306c2f90001e03cb000b3010001f1590002215d0002b161000310590007f319000253390002902eb000300ab0001,
0x8545e3c070a4e402a005e0cf00074456a0073214068003a491647324916271a8932ad0d10008f172a00a953ea00ad0f650c2a1ec054000a90009321100073082040001c70009042a8306c43a80c6d43ea006d1a40300039c83045314704231cc0440052c844a950c704a1066b000f05eb000e0af0008a3010001f03ab00091590002216100031199000173950002f31d0002633d0002a179000201810002d19d00080018b000a032b0004339000291850003432d000280590007f00ab000102eb000329d0001338d0002c,
0xa005621406800150906ab530840aa3e0830560d070a8653681eeb080706733d0706524a29569662c844e907e03e004e28449e42c80c691c2a00e3456956f3502a009e42900091614866e360c866e108650c902100660050c704a1510704a2514704a3066b000f05eb000e1cc044004b08448a1f30009459481ec358c708c10af0008a15900022161000312e10001b03ab000903cb000b6370008100eb0002032b00043010001f018b000a32d000281990001719d000806570001815d0002b49500036012b00062b100010491000350590007f02eb000300ab0001,
0xa003d23807a0037c80a3d0f50005f2fc82a1d35480a332ec93e192dc82c152d4706132cc7061137893e3c07e03e001c2a00e3614966e3212a009e5008449e4e082c964a070a86514704a3066b000f05eb000e0af0008a4d0956921f3000941810002d18500034014b0008054b00052ad000150590007f29d0001300eb0002032b0004339000291990001719d000801590002215d0002b3010001f03ab00092d1000194910003502eb000300ab0001,
0xa00b31c80420055480ab3084706504d480e933ca93e582d4706133a87084807e03e0019900017014b000801cb000c00eb0002032b0004,
0x9425c1caa00a33d870e541ec154070f607a0023aa001e210966e3616a00e31c1000973ea8305c3fa81e5e402a005e214068000d10009655081ab235081a32548956b035882c3434870c300cf0009559481ec358c708c11a403000508704a0510704a2514704a3066b000f3107042205eb000e0af0008a4d0956921f3000942f90001e1990001719d000801590002215d0002b161000313010001f03cb000b034b00070590007f3190002549500036012b00062d1000194910003502eb000300ab0001,
0x3e0007c706531c2a00a33d682c571c89425e3e6a0057402a005e214068000d10008f0f650c0b08650c9021006600514704a31cc044000af0008a3e0854563a0830463a491647172a00a91ec054000a90009852c844a950c704a1066b000f05eb000e1a40300039c8304500eb0002032b00041990001719d000800590007f3010001f1590002216100031006b0000018b000a03cb000b3950002f29d0001338d0002c32d0002800ab00011810002d179000202e10001b2a10000f3910002e02eb0003,
0x10009635081a3259480cc335870e3434870e3059070ac2066b000f3107042205eb000e0af0008a034b0007018b000a4950003603ab000902eb00030590007f,
0x8402b08070a4e2b49060b3c28545e152a0056402a005e214068000d10009a0cf00099336820ab536a00ab3e0854561ec054000a9000981a4030003a083046314704231cc0440052c844a950c704a1066b000f05eb000e03ab00092b100010295000143010001f1590002216100031040b000d19d000802e10001b32d000280590007f00ab000102eb00032a10000f3910002e,
0x3e0007c706731c2a00e3456956f3614866e308650c90514704a3066b000f05eb000e0af0008a1f300094082040001c70009b00eb0002032b00041990001719d0008065700018018b000a03cb000b0590007f02eb000300ab0001,
0x70e543da9425c0f607a001caa00a323aa003c1c10009714810202172a00a93ea8305c14ea00ba1ec9545e3fa81e5e57081aba402a005e55081ab2568956b83789403c21406800548956b03689403835882c343c070a4e0d10009a34870c300cf0009c59481ec358c708c11a403000514704a3528844a8508704a052c844a950c704a10af0008a4d0956921f30009408204000530940aa1c70009b4b08448a510704a2066b000f05eb000e2f90001e1990001719d0008015d0002b1810002d1610003118500034179000203010001f03cb000b034b0007159000222e90001c0590007f3190002503ab000949500036012b000602eb00032b100010491000352d10001932d0002800ab000132900027,
0x10009c59497ac30cc70a4e23b000723c28545e3f28305e402a005e214068000d070e7445aa00743409162e148902ab150906ab174918ab172a00a9536a00ab0f650c2a1ec054000a90009d530940aa3309402a082040001c70009b0af0008a52c844a94b08448a1cc044001a40300050c704a1510704a2514704a3066b000f3107042205eb000e495000363950002f03ab00093010001f15900022161000311850003433900029179000201810002d19d00080018b000a032b00042b10001032d000284910003502eb00030590007f00ab0001,
0xa00e31c003e0061487ae307c708490f470e4c3ae866693ba8666c41486663514704a3066b000f3147042305eb000e08b0009e43a80c6d42e8306d1990001719d00080012b000632d00028339000293950002f33d0002a018b000a02eb000300ab00010590007f,
0x3e0007c708481c2a00e33aa96668614966e31990001719d0008032900027,
0x708610a60520040e830651eaa00c541ea00651c003e0007c70693174102034d70004317c91c3e14aa003c3708403a3788403c08070a8e1cc9449e4c28569e502a009e211000a0152a00d65e0954d61eea002d382a003e59c80cc559487ac323807a004e082c9649c80e855a070ac659870ac40f470e6c4a070a8649870a84514704a3066b000f08b0009e4d08569242a8306c43a80c6d35882c3435081a3234870c300cf0009f43ea006d1f0056003107042205eb000e012b000631d00026179000201850003400eb0002032b00043010001f15d0002b1810002d161000312f10001d2f90001e03ab00091590002233d0002a018b000a495000363950002f0590007f01cb000c29d0001302eb0003034b000731900025339000292d1000194910003500ab0001,
0x9328c1ab000874a870c884ba8208e1cc14207086042004c30003c1caa00a323aa001e3bc80c4d1ec95458210966683b870e4c3a870e48514704a308b0009e42a8306c43a80c6d1c1000973ea8305c3fa81e5e402a005e214068000d1000a155081ab2548856b034870c300cf0009f43ea006d1f005600508704a0510704a2066b000f05eb000e4d0856921a4030002b900011040b000d2c1000121990001719d000801590002215d0002b161000313010001f018b000a2bd000162e90001c329000272d100019491000350590007f02eb0003034b000718500034179000202f90001e03cb000b3390002933d0002a00ab0001,
0x966e0212a001e5890000d23807a000f5000a260a80ce160e81ee3616a00e31c1000973ea8305c3fa81e5e402a005e214068000d1000a11a40300050c704a1514704a34d08569255081ab2548856b034870c300cf0009f43ea006d1f005600508704a0510704a2066b000f05eb000e1590002215d0002b161000313010001f018b000a03cb000b1990001719d000802f90001e0590007f02eb0003034b000718500034179000202d1000194910003500ab0001,
0x8569e4c070a8e502a009e0d2068002110007321700089082040001c7000a30cf0009f05eb000e4d08569242a8306c43a80c6d43ea006d1f0056003010001f03ab00091590002215d0002b3390002933d0002a018b000a18500034179000202d100019491000350590007f,
0xa005e4008545e214068003c081e4e0d070e6c3b870e4c0f607a0023aa002d1ec054000a9000a443a80c6d43ea006d1f005600066b000f08b0009e15900022161000313010001f03cb000b2c100012179000201810002d1850003433d0002a018b000a0590007f,
0xa00e31c003e00614866e307c50c98514704a3066b000f05eb000e08b0009e0af000a51990001719d00080018b000a03cb000b0590007f02eb000300ab0001,
0x708e10a60520060e81ee31eaa00c7616a00e31c003e0007c706934d6954d31eea002d5d682cd723807a005e6a00d70f470e6c1c50009343a80c6d43ea006d514704a35a4902c714b00045066b000f08b0009e5a070ac659c80cc559870ac40cf000a659481ec358c708c10af000a549c80e8549870a8405eb000e012b000603cb000b1990001719d0008000eb0002032b0004179000201810002d1850003433d0002a0590007f018b000a29d0001301cb000c4950003603ab000902eb000300ab0001,
0x3e001c2a00c707c706111e8052002ce80c510a42523d3c870e5000eb0002018b000a,
0x708e10a60520060e81ee31eaa00c7616a00e3514704a3066b000f05eb000e0af000a5012b000603cb000b1990001719d000800590007f02eb000300ab0001,
0x706112ce93e1907e03e001c3000a92ee80a3936e82c3d37ea003d23807a000f5000a83ce82c553de956d55de81ad75e6a00d739c8304536870e385a4902c714b00045066b000f08b0009e5a070ac659c80cc559870ac40cf000a659481ec358c708c10af000a549c80e8549870a8405eb000e1f3000a700eb00022ad00015014b00080590007f33d0002a1810002d18500034034b000729d0001301cb000c018b000a4950003603cb000b012b000603ab000938d0002c,
0xa00cf5c480ecf1e8052003c49024f3bc80c4d5c070ace0a430ade3c070a4e3b870a4c082040001c7000aa14b00045066b000f05eb000e08b0009e0cf000a659481ec358c708c10af000a501cb000c018b000a2bd0001603ab00094950003603cb000b012b00060590007f,
0x80a312cc7061134e93e3907e03e001c2a00e3614966e336e82c3d212a001e37ea003d23807a000f470e5c3fa81e5e402a005e214068000d1000ab34870c300cf000a659481ec358c708c1514704a3066b000f05eb000e08b0009e0af000a5014b000800eb000232d000281990001719d000800590007f33d0002a1590002215d0002b161000313010001f1810002d1850003403cb000b49500036012b000602eb000300ab0001,
0xa001e21415207210966e31f2a002d1eaa00c7616a00e323807a001c003e000f470c8807c708894aa8208a4ae8208b4b280e8b5a4902c72b49020b4b6840ab1c40400059c80cc559480cc349c80e8508650ca414b0004508050ca85a070ac659870ac459070ac249870a84514704a3066b000f05eb000e0af000a50ce50c8808b0009e536a00ab1ec054000a9000ac1a4030001590002215d0002b161000313010001f179000201810002d1850003433d0002a1990001719d00080012b0006040b000d2b10001001cb000c2ad00015018b000a4950003629d0001303cb000b03ab00090590007f02eb000300ab0001,
0x9068b152a00564b08208a1cc13e074a8708881f2a002d07e03e004b6840ab1c40400023807a001c2a00a308070a4e0f470e5c1c89425e3c28545e3fa81e5e402a005e214068000d1000ad536a00ab3e0854560ce50c881ec054000a9000ac0af000a508b0009e514704a305eb000e066b000f3a0830461a403000495000361590002216100031040b000d2b100010179000201810002d1850003433d0002a1990001719d0008003ab00093010001f03cb000b2e10001b018b000a00ab000102eb00030590007f3910002e2a10000f,
0xb0011063000ae,
0x704c0063000ae067000af,
0x704c1063000ae00ab0001067000af,
0x704c2063000ae02eb0003067000af,
0x704c3063000ae02eb000300ab0001067000af,
0xa00e1175000383789523c1eaa00c31c003e00179000201990001719d000800590007f2f90001e33900029595000b3,
0xa00d21501020314c1020217700039173000b414aa003c3789523c1eaa00c31c003e0007c706132d680c533d6856d35d6a00d33d0954525d0954d21eea002d1f0056004d08569215900022199000170590007f15d0002b1810002d1610003118500034339000292f90001e595000b319d0008000eb0002032b0004018b000a2d10001949100035591000b233d0002a179000203910002e,
0xa00631c003e004148666307c70632314706233529403a082040001c7000b560c968e137282e3e216a001e382a003e1a002e0023807a0005c70a860f470c944a2856964da8449c1a89329e4e28449e4fa8209e502a009e40c86661210066001f0056001cc044000d250e444f08449a4d0856921990001719d000803950002f032b000400eb00022f10001d58d000b13010001f1590002215d0002b1610003103ab0009063000ae2e10001b2f90001e040b000d38d0002c30d000232d1000194910003501cb000c,
0x968e0216a001e40870860210152060a6052001eaa00c31c003e0007c7061360a80ae12d69545360f000b51eea002d1f0056003d6856d35d6a00d3589000b01590002215d0002b161000313010001f19900017595000b319d0008000eb0002032b0004014b000858d000b13950002f179000201810002d1850003433d0002a,
0x152061eaa00c31eea00ad212a009e1c003e0053c844ad5008449e07c7065351c80aa54e081a960868426c4a08208649c80e8551870ca44d870c9441870e6449870c840f607a0023b000b73d6856d35d6a00d343a80c6d43ea006d1f0056000d250e441a002e0005c50e640cf000b619900017595000b319d00080179000201810002d1590002215d0002b33d0002a3010001f00eb0002032b0004014b0008034b000733900029040b000d2a10000f01cb000c29d00013063000ae067000af018b000a18500034,
0x82e3e37081a3a382a003e3309402a23807a0031070622368940380f500064082040001c7000b834870c3005c50e640cf000b60d250e443010001f034b000715d0002b161000312b100010032b00042e90001c063000ae01cb000c040b000d,
0x9060b2b681e4b152a00963ac708491c813e0607e03e003b68406b4e0856961c2a00e3436a006b08070a8e4a070a86614704e3414704631a812e0705e02e001a3000b74c28569e502a009e1eea002d0d206800216a001e23807a000f470e4c3ba8666c43a80c6d43ea006d1f00560008b000b9210066002b1000102950001403cb000b1590002215d0002b012b00062e10001b1990001719d0008003ab000900ab000102eb0003063000ae067000af3010001f161000313390002933d0002a018b000a18500034179000201810002d,
0x3e001c2a006307c706321a89328c4148666335282e3605c70a8e4a870a88314706231cc140073629403e082040001c7000ba0d206800216a001e382a003e4ba8569c23807a004c28569e4fa8209e0f470e4c502a009e3ba8666c2100660043a80c6d43ea006d1f00560008b000b91990001719d00080032b00042b9000113950002f2e10001b03ab000900eb00023010001f1590002215d0002b161000312f90001e040b000d067000af3390002933d0002a018b000a1850003417900020,
0x706b307e03e000828403a556954f31c2a00e335081a32614704e33107042237292e3e05e02e001a3000b71eea002d382a003e1f00560008b000b934870c300cf000bb00eb0002032b00042f10001d657000181990001719d00080034b000700ab000102eb0003063000ae067000af3010001f179000201810002d1850003433d0002a15d0002b16100031,
0x2e0005c704e31a2a00c3616a00e31c010604156a004e1e8052000a470a52152a00963d28425a1c80420008470c8c3f282c5e4ba8208e402a005e4c30003c4e081a96214068004a0820862109666c3c081e4e3bc80c4d4d870c940d070e6c49870c843b870e4c0f607a0023b000bc43a80c6d43ea006d1f00560008b000b90cf000bb00ab000102eb0003063000ae067000af19900017595000b319d00080159000221610003103ab000915d0002b2f10001d0590007f040b000d2c100012034b00072a10000f3390002903cb000b018b000a2bd0001633d0002a1850003417900020,
0x82ade5e082cd65a070ac65f0954da5d0954d205e82e3e1eea002d382a003e4f08569a23807a005b070aca4b070a8a0f470e6c4d08569243a80c6d43ea006d1f005600054b0005603000240590007f03ab0009591000b23010001f179000201810002d1850003433d0002a15d0002b161000312f10001d067000af018b000a2d10001949100035,
0x70a4c3ba9545c05e82e3e1eea002d382a003e2f90001e3010001f179000201810002d1850003433d0002a15d0002b16100031,
0xa00b51741180555c908b51c80420017ea004d156a004e08470c8c1e8052004ba8208e0a470a584c30003c51c80aa549c80e853ea82c5c3c081e4e3bc80c4d55870cb451870ca449870c843b870e4c0f607a0023b000bf3fa81e5e402a005e214068000d1000be37081a3a3309402a3107062236894038082040001c7000bd34870c300cf000bb08b000b91f0056001810002d17900020185000341590002216100031063000ae040b000d2c100012014b000801cb000c29d000130590007f03cb000b018b000a2bd00016067000af3010001f034b00072b100010032b00042e90001c,
0xa00d21501020314c1020217700039173000b407c706115d0954d22ce80e9114aa003c4d070a924c870a903789523c0a60520015900022199000170590007f00eb0002591000b201cb000c15d0002b1810002d161000311850003403ab0009339000292f90001e,
0x80a312cc7061134e93e3907e03e00014b000800eb000232d00028,
0x1000614cd000c11eaa00c35ce81ad35d6a00d31a002e0005c704e3616a00e31c1000c236e82c3d37ea003d34870e30595000b3034b000719900017067000af063000ae02eb000300ab000119d0008033d0002a0590007f185000341810002d,
0xa002d1f0152071ed000c31eaa00c31a002e0005c704e3616a00e31c1000c260c968e136e82c3d216a001e37ea003d2100660040c8666134870e30179000201810002d1850003433d0002a19900017595000b319d0008000ab000102eb0003063000ae067000af58d000b10590007f1590002215d0002b161000313010001f30d0002338d0002c,
0x1000c21c2a008536e80c791ec154071e8152071741020317c91c3e46e82c7d1f2a006d3828667e216a005e152a009646870e7837870e3c14b0004543c8426d4008425e1c80420008a8449c4e081a9641c80c653e081e564a08208649c80e8508470c9c4d870c9441870e643d870e5449870c840f607a0023b000c434870e300af000c04fa8209e502a009e21006600179000201810002d018b000a3010001f47f000370590007f1850003448300033159000221610003115d0002b067000af33d0002a2f90001e034b000731d0002603cb000b2e10001b040b000d2a10000f01cb000c29d00013063000ae,
0x8449c4d870c9408870e5c0f607a003fa81e5e23aa001e402a005e214068000d1000c54fa8209e502a009e210066000af000c02f90001e063000ae067000af03cb000b3010001f1590002215d0002b16100031040b000d,
0xa00d21501020314c1020217700039173000b407c706132d680e934d680cd314aa003c4d070a925d070ad260c708e13789523c0a6052001eaa00c35d6a00d31a002e0005c704e3616a00e31c1000c236e82c3d37ea003d0af000c034870c300cf000c615900022199000170590007f00eb0002032b000401cb000c018b000a15d0002b1810002d161000311850003403ab0009012b0006339000292f90001e595000b319d0008000ab000102eb0003063000ae067000af33d0002a,
0x706132d680e9307e03e004d680cd31c2a00c35d6a00d35d097ad21a002e001e8052004d081a923d081a5205c22e3d0a42523d4c870c903c870e500f607a0023b000c70af000c00cf000c600eb0002032b000401cb000c018b000a19900017595000b319d00080034b0007491000353910002e063000ae067000af,
0xa00d21501020314c1020217700039173000b407c706132d680c533d6956d35d0956d21f2a002d14aa003c3d070a521ec152063789523c0a6052001eaa00c35d6a00d31a002e0005c704e3616a00e31c1000c260c966e136e82c3d212a001e37ea003d15900022199000170590007f00eb0002032b0004018b000a595000b3591000b2179000201810002d1850003433d0002a15d0002b1610003103ab0009339000292f90001e19d0008000ab000102eb0003063000ae067000af58d000b13010001f,
0x1000c21c2a00e536e82c3d1741020361c966e537e80ebd14aa00bc212a009e57870cbc152a005659c97ac55008449e1cc0440051c80aa54e081a960868425c3e081e5639c80c454a08208649c80e8508870e5c51870ca44d870c943d870e5439870e4449870c840f607a0023b000c93fa81e5e402a005e50c868a1214068000d1000c834870c300cf000c60af000c0179000200590007f33d0002a57f0003001cb000c15d0002b1810002d15900022063000ae161000313010001f014b0008034b00072f90001e03cb000b2e10001b018b000a29d00013040b000d2a10000f067000af48d0003230d00023,
0xa00e31c1000c2614968e336e82c3d216a001e37ea003d1990001719d00080595000b30590007f33d0002a1590002215d0002b161000313010001f1810002d18500034,
0xa006d1f09569c43c8426d41c80c654b882a8c08470c9c41870e6449870c840f607a0023b000cb4fa8209e502a009e41486663210066003147062334870e300af000c04a870a88082040001c7000ca17900020185000342f90001e33d0002a018b000a31d00026054b0005063000ae067000af040b000d3010001f1590002215d0002b3950002f032b000400eb0002,
0x940eb614704e35b4902cb05e82e3e14aa003c382a003e6370008100ab000102eb0003063000ae067000af3010001f15d0002b1810002d1610003118500034,
0x906cb152a00b61c89427e5b6a00cb56082eb646082e7638082e3e1a002e004e081a9645081e721e805200550820b23e081e564a08208605c22e3d4d870c9444870e700a42523d54870cb03d870e5449870c840f607a0023b000cd5ac80cc95b070aca5a870ac80cf000cc37081a3a4ac80e893789403c35081a32368940384a870a8835870e3434870e300af000c03309402a31070622082040001c7000ca595000b315d0002b4830003319d000803010001f034b000703cb000b040b000d2e10001b2a10000f063000ae067000af018b000a03ab000901cb000c2ad000152f90001e2e90001c2b100010032b0004,
0x8425c3d870e5408470c9c0f607a004fa8209e23aa001e502a009e0af000c03fa81e5e402a005e214068000d1000ce2f90001e067000af063000ae040b000d3010001f1590002215d0002b1610003103cb000b,
0x80eb555870cb455ea00b50f607a0035c82c35174918cb23aa003d34c706315ac708c937c82c3d07e03e0036d000c25b6940eb1c2a00e334870c30614966e31c8140060ce06600213000cf514868a30d1000ce31470623082040001c7000ca0af000c001cb000c063000ae1810002d0590007f31d00026595000b31850003400eb0002012b000633d0002a637000811990001719d0008049500036032b0004,
0x54000a9000d0,
0x854522d1000193910002e0a9000d0,
0xa00ad1810002d179000201ed000d1,
0x80ead33d0002a01cb000c53f000d3,
0x7a000f470c8c23aa002d4ba8569c1f00560008650c844fa8209e502a009e21006600063000ae179000201810002d185000341ed000d133d0002a2f90001e3010001f040b000d15d0002b15900022067000af0a9000d003cb000b018b000a,
0x7066308204000417000cb1c7000c434870e300d206800216a001e2100660008650c840af000d500eb0002032b00041590002215d0002b161000313010001f067000af0a9000d003cb000b018b000a,
0x2e0005c704a11a2a00c350e932a51c4118051c0106041aaa0073176a0075152a00764549087345c9087546091c7645091c7241491c63156a008e17ea008d1e8052000a470a9051e844ad4ca844981cc0440008870e6c43a80c6d43ea006d45870e7444870e7041c866654ea82c9c1f09569c0d2868ac4c08208e4bc80e8d3e081e5639c80c454b870c8c3d870e5439870e440f607a0023b000d60af000d54fa8209e502a009e08650c8440c866612100660000ab0001067000af19900017595000b319d0008031d0002618500034161000313d1000d23950002f1590002215d0002b1ed000d1179000201810002d53f000d333d0002a2e90001c018b000a0590007f2f90001e53b000d433900029040b000d2c10001201cb000c2bd0001603cb000b2e10001b29d00013063000ae3010001f0a9000d038d0002c30d00023,
0xa005e2140680040082a5e0d070e6c3e082c563f08425a08a844ac3a081e4608470cac51870ca439870e440f607a0043a80c6d23aa002d43ea006d1590002216100031054b0005067000af0590007f3d1000d22f10001d53b000d43390002903cb000b2a10000f063000ae0cf000d7018b000a33d0002a179000201810002d185000341ed000d1,
0x56001f3000d8,
0x1000c950c708a1214152070a6052001eaa00c31a002e0005c704e3616a00e31c1000c236e82c3d37ea003d0cf000d7012b00060af000d91f3000d819900017595000b319d00080067000af063000ae02eb000300ab000133d0002a0590007f185000341810002d,
0x81a32310706223529403a082040001c7000da37282e3e05c704e3616a00e31c1000c2382a003e36e82c3d37ea003d034b0007032b00042f10001d3010001f00ab000102eb0003063000ae067000af1990001719d0008033d0002a0590007f185000341810002d1610003115d0002b,
0x2e0005c704e31a2a00c3616a00e300ab000102eb0003063000ae067000af19900017595000b319d00080,
0x906ab152a0056530840aa536a00ab3e070a56514704a3510704a21a412e0605e02e001a2a00531a89328c4b08208a3d485453080706304a8708882d4706131cc13e0707e03e001c3000dc0a7000021e9000034ba868ac212a001e214068000d070e3034b000db159000221610003119d000801ed000d103ab00090cf000d700ab000102eb0003067000af199000172b900011040b000d2b1000103950002f0a9000d00af000d900eb0002032b00041f3000d83010001f15d0002b3390002953b000d4,
0xa00a31c003e001a49304c514820a307c706303a870a48314706231c814006082040001c7000dd3ba8545c3fa81e5e212a001e402a005e2140680050c708a10d070e300a70000234b000db1990001719d000801ed000d12b900011040b000d0cf000d700eb0002032b00040a9000d02f90001e03cb000b3010001f1590002215d0002b16100031012b00060af000d9,
0x7a0023b000de,
0x70e540af000d9067000af0f7000df,
0x70ca40cf000d7063000ae0f7000df,
0x70cac53b000d40cf000d7063000ae0f7000df,
0x81e562e10001b03cb000b3d9000e0,
0x82aac53b000d4054b0005519000e1,
0x8425e3010001f085000e23e1000e3,
0xa005e1610003115900022401000e5,
0x6800217000e6,
0x968a83290002752b000e4217000e6,
0x152071f3000d8217000e6,
0x22e3d0f7000df067000af063000ae0cf000d70d3000e7,
0x708880af000d94ab000e8,
0x70a880d3000e74ab000e8,
0x2e0005d000ea,
0x3e0007d000eb,
0x4000081000ec,
0xa00c319d000801c5000ef595000b31e9000e9199000171c1000ee1a1000ed]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checkedB4 : runProof (geometry 8 ⟨1,4,0,0,0⟩ dataB4 witsB4)
    .empty 1 trackB4 = (0,0) := by
  decide +kernel

end SlotProof.Geo

/- From valid labelled cases to their checked refutations. -/
namespace SlotProof.Geo
open SimpleGraph

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem labelA_false (H R : SimpleGraph (Fin 8)) (high : Fin 8 → Prop)
    (core : Core H R) (rules : PairRules H R high) (a b c : Nat)
    (adm : (a,b,c) ∈ ([(1,1,1),(2,1,1),(3,1,1),(2,2,1)] : List (Nat × Nat × Nat)))
    (facts : LabelA H a b c) : False := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at adm
  rcases adm with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨0,1,1,1,0⟩ rfl facts
      dataA111 witsA111) _ checkedA111
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨0,2,1,1,0⟩ rfl facts
      dataA211 witsA211) _ checkedA211
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨0,3,1,1,0⟩ rfl facts
      dataA311 witsA311) _ checkedA311
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨0,2,2,1,0⟩ rfl facts
      dataA221 witsA221) _ checkedA221

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem labelB_false (H R : SimpleGraph (Fin 8)) (high : Fin 8 → Prop)
    (core : Core H R) (rules : PairRules H R high) (i : Nat) (lo : 1 ≤ i) (up : i ≤ 4)
    (facts : LabelB H i) : False := by
  interval_cases i
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨1,1,0,0,0⟩ rfl facts
      dataB1 witsB1) _ checkedB1
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨1,2,0,0,0⟩ rfl facts
      dataB2 witsB2) _ checkedB2
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨1,3,0,0,0⟩ rfl facts
      dataB3 witsB3) _ checkedB3
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨1,4,0,0,0⟩ rfl facts
      dataB4 witsB4) _ checkedB4

end SlotProof.Geo

/- Moving a book from one link to the links of its two shared vertices. -/
namespace Assignment61
open Finset SimpleGraph
open scoped Classical
variable {n : ℕ}

/-- At x, the edge yz and two nonadjacent tips a,b form two triangles. -/
structure Book61 (J : SimpleGraph (Fin n)) (x y z a b : Fin n) : Prop where
  xy : J.Adj x y
  xz : J.Adj x z
  xa : J.Adj x a
  xb : J.Adj x b
  yz : J.Adj y z
  ya : J.Adj y a
  yb : J.Adj y b
  za : J.Adj z a
  zb : J.Adj z b
  ne : a ≠ b
  tips : ¬ J.Adj a b

/-- Rooted finite test. In a nine-link we apply this only when j has
graph degree eight. Its link degree in either test is exactly four. -/
def BookSlots61 (J : SimpleGraph (Fin n)) : Prop :=
  ∀ i j k a b, Book61 J i j k a b →
    ((univ.filter (J.Adj i)).filter (J.Adj j)).card = 4 →
    ((univ.filter (J.Adj i)).card = 9 → (univ.filter (J.Adj j)).card = 8) →
    let V : Finset (Fin n) := {j,k,a,b}
    let W := (univ.filter (J.Adj i)) \ V
    (∀ r ∈ V, (W.filter (J.Adj r)).card ≤ 1) ∧
    ((univ.filter (J.Adj i)).card = 9 →
      ∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, J.Adj u v → (l u ↔ ¬ l v))

variable {J : SimpleGraph (Fin n)} {x y z a b : Fin n}

lemma Book61.atY (h : Book61 J x y z a b) : Book61 J y x z a b :=
  ⟨h.xy.symm,h.yz,h.ya,h.yb,h.xz,h.xa,h.xb,h.za,h.zb,h.ne,h.tips⟩

lemma Book61.atZ (h : Book61 J x y z a b) : Book61 J z x y a b :=
  ⟨h.xz.symm,h.yz.symm,h.za,h.zb,h.xy,h.xa,h.xb,h.ya,h.yb,h.ne,h.tips⟩

lemma Book61.four (h : Book61 J x y z a b) : ({y,z,a,b} : Finset _).card = 4 := by
  simp [h.yz.ne,h.ya.ne,h.yb.ne,h.za.ne,h.zb.ne,h.ne]

private def BookArm61 (J : SimpleGraph (Fin n)) (Q : Finset (Fin n)) (i : Fin n) :=
  (∀ r ∈ Q, i ≠ r → J.Adj i r) ∧
  (∀ r ∈ Q, i ≠ r → ∀ u ∉ Q, ∀ v ∉ Q,
    J.Adj i u → J.Adj r u → J.Adj i v → J.Adj r v → u = v) ∧
  (let U := (univ.filter (J.Adj i)) \ Q
   U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ a ∈ U, ∀ b ∈ U, J.Adj a b → (l a ↔ ¬ l b))

private lemma Book61.arm (h : Book61 J x y z a b) (slots : BookSlots61 J)
    (d : ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4)
    (q : (univ.filter (J.Adj x)).card = 8 ∨ (univ.filter (J.Adj x)).card = 9)
    (low : (univ.filter (J.Adj x)).card = 9 → (univ.filter (J.Adj y)).card = 8) :
    BookArm61 J {x,y,z,a,b} x := by
  let V : Finset (Fin n) := {y,z,a,b}
  let P := univ.filter (J.Adj x)
  have sub : V ⊆ P := by
    intro r hr
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [V,mem_insert,mem_singleton] at hr
    rcases hr with rfl|rfl|rfl|rfl
    · exact h.xy
    · exact h.xz
    · exact h.xa
    exact h.xb
  obtain ⟨few,shape⟩ := slots _ _ _ _ _ h d low
  refine ⟨?_,?_,?_⟩
  · intro r hr xr
    exact (mem_filter.mp (sub ((mem_insert.mp hr).resolve_left xr.symm))).2
  · intro r hr xr u hu v hv xu ru xv rv
    have i : r ∈ V := (mem_insert.mp hr).resolve_left xr.symm
    have m (w) (hw : w ∉ insert x V) (xw : J.Adj x w) (rw' : J.Adj r w) :
        w ∈ (P \ V).filter (J.Adj r) :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,xw⟩,
        fun e => hw (mem_insert_of_mem e)⟩,rw'⟩
    exact card_le_one.mp (few r i) _ (m u hu xu ru) _ (m v hv xv rv)
  have eq : P \ insert x V = P \ V := by
    ext u
    by_cases ux : u = x
    · subst u
      simp [P]
    simp [ux]
  change (P \ insert x V).card = 4 ∨
    ∃ l : Fin n → Prop, ∀ u ∈ P \ insert x V, ∀ v ∈ P \ insert x V, J.Adj u v → (l u ↔ ¬ l v)
  rw [eq]
  rcases q with q|q
  · left
    have size : P.card = 8 := q
    rw [card_sdiff_of_subset sub,size,h.four]
  exact .inr (shape q)

/-- The shared slots have the same degree after moving the root. In a
nine-link the new slot is the original degree-eight root. -/
theorem bookGlue61 (J : SimpleGraph (Fin n)) (x y z a b : Fin n)
    (low : (univ.filter (J.Adj x)).card = 8) (h : Book61 J x y z a b)
    (dy : ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4)
    (dz : ((univ.filter (J.Adj x)).filter (J.Adj z)).card = 4)
    (degrees : ∀ i j, J.Adj i j →
      (univ.filter (J.Adj i)).card = 8 ∨ (univ.filter (J.Adj i)).card = 9)
    (slots : BookSlots61 J) :
    ∃ T Q : Finset (Fin n), T.card = 3 ∧ Q.card = 5 ∧
    T ⊆ Q ∧ (∀ i ∈ T, ∀ j ∈ Q, i ≠ j → J.Adj i j) ∧
    (∀ i ∈ Q, ∀ j ∈ Q, J.Adj i j → i ∈ T ∨ j ∈ T) ∧
    (∀ i ∈ T, ∀ j ∈ Q, i ≠ j → ∀ u ∉ Q, ∀ v ∉ Q,
      J.Adj i u → J.Adj j u → J.Adj i v → J.Adj j v → u = v) ∧
    (∀ i ∈ T, let U := (univ.filter (J.Adj i)) \ Q
      U.card = 4 ∨ ∃ l : Fin n → Prop, ∀ u ∈ U, ∀ v ∈ U, J.Adj u v → (l u ↔ ¬ l v)) := by
  let T : Finset (Fin n) := {x,y,z}
  let Q : Finset (Fin n) := {x,y,z,a,b}
  have flip (i) :
      (univ.filter (J.Adj i)).filter (J.Adj x) = (univ.filter (J.Adj x)).filter (J.Adj i) := by
    ext r
    simp [and_comm]
  have ay := h.atY.arm slots (by rw [flip]; exact dy) (degrees _ _ h.xy.symm) (fun _ => low)
  have az := h.atZ.arm slots (by rw [flip]; exact dz) (degrees _ _ h.xz.symm) (fun _ => low)
  have eqy : ({y,x,z,a,b} : Finset _) = Q := by ext r; simp [Q]; tauto
  have eqz : ({z,x,y,a,b} : Finset _) = Q := by ext r; simp [Q]; tauto
  rw [eqy] at ay
  rw [eqz] at az
  have arm (i) (hi : i ∈ T) : BookArm61 J Q i := by
    simp only [T,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl
    · exact h.arm slots dy (.inl low) (by omega)
    · exact ay
    exact az
  have sub : T ⊆ Q := by
    intro i hi
    simp only [T,mem_insert,mem_singleton] at hi
    simp only [Q,mem_insert,mem_singleton]
    tauto
  have ends (i) (hi : i ∈ Q) (ni : i ∉ T) : i = a ∨ i = b := by
    simp only [Q,T,mem_insert,mem_singleton] at hi ni
    tauto
  refine ⟨T,Q,?_,?_,sub,fun i hi => (arm i hi).1,?_,
    fun i hi => (arm i hi).2.1,fun i hi => (arm i hi).2.2⟩
  · simp [T,h.xy.ne,h.xz.ne,h.yz.ne]
  · unfold Q
    rw [card_insert_of_notMem (show x ∉ ({y,z,a,b} : Finset _) by
      simp [h.xy.ne,h.xz.ne,h.xa.ne,h.xb.ne]),h.four]
  intro i hi j hj ij
  by_contra! notT
  rcases ends i hi notT.1 with rfl|rfl <;> rcases ends j hj notT.2 with rfl|rfl
  · exact J.irrefl ij
  · exact h.tips ij
  · exact h.tips ij.symm
  exact J.irrefl ij

/-- The rich-link test must supply a book with both shared vertices of
link degree four. This requirement is used once for each change of root. -/
def RichBook61 (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∃ y z a b, Book61 J x y z a b ∧
    ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4 ∧
    ((univ.filter (J.Adj x)).filter (J.Adj z)).card = 4
end Assignment61

/- Put a prescribed list first and sort remaining vertices by key. -/
namespace SlotProof.Geo
open Finset SimpleGraph
open scoped Classical
variable {n d h : ℕ}

lemma keySort (W : Finset (Fin n)) (size : W.card = d) (key : Fin n → ℕ) :
    ∃ e : Fin d → Fin n, Function.Injective e ∧ univ.image e = W ∧
      ∀ i j, i ≤ j → key (e i) ≤ key (e j) := by
  let code := fun x => key x * n + x.val
  have strict (x y : Fin n) (lt : key x < key y) : code x < code y := by
    have hi := Nat.mul_le_mul_right n (show key x + 1 ≤ key y from lt)
    unfold code
    rw [Nat.add_mul,one_mul] at hi
    omega
  have inj : Function.Injective code := by
    intro i j eq
    have same : key i = key j := le_antisymm
      (le_of_not_gt fun h => (strict j i h).ne eq.symm)
      (le_of_not_gt fun h => (strict i j h).ne eq)
    unfold code at eq
    rw [same] at eq
    exact Fin.ext (Nat.add_left_cancel eq)
  let V := W.image code
  have vs : V.card = d := (card_image_of_injective _ inj).trans size
  let r := V.orderEmbOfFin vs
  have pick (i : Fin d) : ∃ x ∈ W, code x = r i := mem_image.mp (V.orderEmbOfFin_mem vs i)
  choose e inW eq using pick
  have ei : Function.Injective e := fun i j h =>
    r.injective ((eq i).symm.trans ((congrArg _ h).trans (eq j)))
  refine ⟨e,ei,eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => inW i)) ?_,?_⟩
  · rw [card_image_of_injective _ ei,size,card_univ,Fintype.card_fin]
  intro i j le
  by_contra! lt
  have no := strict _ _ lt
  rw [eq,eq] at no
  exact no.not_ge (r.monotone le)

lemma layout (A W : Finset (Fin n)) (size : A.card = d) (p : Fin h → Fin n)
    (pin : Function.Injective p) (inc : univ.image p ⊆ A)
    (rest : A \ univ.image p = W) (key : Fin n → ℕ) :
    ∃ e : Fin d → Fin n, Function.Injective e ∧ univ.image e = A ∧
      (∀ i : Fin d, ∀ hi : i.val < h, e i = p ⟨i.val,hi⟩) ∧
      ((univ.filter (fun i : Fin d => h ≤ i.val)).image e = W) ∧
      (∀ i j : Fin d, h ≤ i.val → i ≤ j → key (e i) ≤ key (e j)) := by
  have ws : W.card = d - h := by
    rw [← rest,card_sdiff_of_subset inc,size,card_image_of_injective _ pin,card_univ,
      Fintype.card_fin]
  obtain ⟨s,si,all,order⟩ := keySort W ws key
  let e := fun i : Fin d => if hi : i.val < h then p ⟨i.val,hi⟩ else s ⟨i.val-h,by omega⟩
  have head (i : Fin d) (hi : i.val < h) : e i = p ⟨i.val,hi⟩ := dif_pos hi
  have tail (i : Fin d) (hi : h ≤ i.val) :
      e i = s ⟨i.val-h,by omega⟩ := dif_neg (not_lt.mpr hi)
  have hw (i : Fin d) (hi : h ≤ i.val) : e i ∈ W := by
    rw [tail _ hi,← all]
    exact mem_image_of_mem _ (mem_univ _)
  have hp (i : Fin d) (hi : i.val < h) : e i ∈ univ.image p := by
    rw [head _ hi]
    exact mem_image_of_mem _ (mem_univ _)
  have sep (i j : Fin d) (i1 : i.val < h) (j2 : h ≤ j.val) : e i ≠ e j := by
    intro eq
    exact (mem_sdiff.mp (show e j ∈ A \ univ.image p by rw [rest]; exact hw j j2)).2
      (eq ▸ hp i i1)
  have inj : Function.Injective e := by
    intro i j eq
    rcases lt_or_ge i.val h with a|a <;> rcases lt_or_ge j.val h with b|b
    · rw [head _ a,head _ b] at eq
      exact Fin.ext (congrArg (fun j : Fin h => j.val) (pin eq))
    · exact (sep i j a b eq).elim
    · exact (sep j i b a eq.symm).elim
    rw [tail _ a,tail _ b] at eq
    have : i.val - h = j.val - h := congrArg Fin.val (si eq)
    exact Fin.ext (by omega)
  have inside : univ.image e ⊆ A := by
    apply image_subset_iff.mpr
    intro i _
    rcases lt_or_ge i.val h with hi|hi
    · exact inc (hp _ hi)
    have m := hw _ hi
    rw [← rest] at m
    exact (mem_sdiff.mp m).1
  refine ⟨e,inj,eq_of_subset_of_card_le inside ?_,head,?_,?_⟩
  · rw [size,card_image_of_injective _ inj,card_univ,Fintype.card_fin]
  · apply Subset.antisymm (image_subset_iff.mpr (fun i hi => hw i (mem_filter.mp hi).2))
    intro z hz
    rw [← all] at hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    let j : Fin d := ⟨h+i.val,by omega⟩
    have hi : h ≤ j.val := Nat.le_add_right _ _
    refine mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hi⟩,?_⟩
    rw [tail _ hi]
    exact congrArg s (Fin.ext (by simp [j]))
  intro i j hi ij
  have hj : h ≤ j.val := hi.trans ij
  rw [tail _ hi,tail _ hj]
  exact order _ _ (Nat.sub_le_sub_right ij _)

lemma cutPlace (W : Finset (Fin d)) (hW : ∀ i, i ∈ W ↔ h ≤ i.val)
    (P : Fin d → Prop) (closed : ∀ i ∈ W, ∀ j ∈ W, i ≤ j → P j → P i)
    (i : Fin d) (wi : i ∈ W) :
    P i ↔ i.val < h + (W.filter P).card := by
  have hi := (hW i).mp wi
  let k : Fin d := ⟨h,by omega⟩
  constructor
  · intro pi
    have sub : Icc k i ⊆ W.filter P := by
      intro j hj
      obtain ⟨a,b⟩ := mem_Icc.mp hj
      have wj := (hW j).mpr a
      exact mem_filter.mpr ⟨wj,closed _ wj _ wi b pi⟩
    have bound := card_le_card sub
    rw [Fin.card_Icc] at bound
    change i.val + 1 - h ≤ _ at bound
    omega
  intro below
  by_contra no
  have sub : W.filter P ⊆ Ico k i := by
    intro j hj
    obtain ⟨wj,pj⟩ := mem_filter.mp hj
    exact mem_Ico.mpr ⟨(hW j).mp wj,lt_of_not_ge fun ij => no (closed _ wi _ wj ij pj)⟩
  have bound := card_le_card sub
  rw [Fin.card_Ico] at bound
  change _ ≤ i.val - h at bound
  omega

lemma extPull (e : Fin d → Fin n) (inj : Function.Injective e)
    (W : Finset (Fin n)) (im : (univ.filter (fun i : Fin d => h ≤ i.val)).image e = W)
    (P : Fin n → Prop) :
    (univ.filter (fun i : Fin d => h ≤ i.val ∧ P (e i))).card = (W.filter P).card := by
  rw [← card_image_of_injective _ inj,← im]
  congr 1
  ext z
  simp only [mem_filter,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,⟨hi,pi⟩,rfl⟩
    exact ⟨⟨i,hi,rfl⟩,pi⟩
  rintro ⟨⟨i,hi,rfl⟩,pi⟩
  exact ⟨i,⟨hi,pi⟩,rfl⟩

lemma rankBlock (e : Fin d → Fin n) (inj : Function.Injective e)
    (W : Finset (Fin n)) (im : (univ.filter (fun i : Fin d => h ≤ i.val)).image e = W)
    (key : Fin n → ℕ) (sorted : ∀ i j : Fin d, h ≤ i.val → i ≤ j → key (e i) ≤ key (e j))
    (P : Fin n → Prop)
    (before : ∀ a ∈ W, ∀ b ∈ W, P a → ¬P b → key a < key b)
    (i : Fin d) (hi : h ≤ i.val) :
    P (e i) ↔ i.val < h + (W.filter P).card := by
  let V := univ.filter (fun i : Fin d => h ≤ i.val)
  have mem (j : Fin d) : j ∈ V ↔ h ≤ j.val := by simp [V]
  have img (j) (hj : j ∈ V) : e j ∈ W := by
    rw [← im]
    exact mem_image_of_mem _ hj
  have closed (a) (ha : a ∈ V) (b) (hb : b ∈ V) (le : a ≤ b) (pb : P (e b)) :
      P (e a) := by_contra fun no =>
    (before _ (img _ hb) _ (img _ ha) pb no).not_ge (sorted a b ((mem a).mp ha) le)
  have m := cutPlace V mem (fun j => P (e j)) closed i ((mem i).mpr hi)
  unfold V at m
  rw [filter_filter,extPull e inj W im P] at m
  exact m

noncomputable def sides (J : SimpleGraph (Fin n)) (A W : Finset (Fin n)) :=
  ∑ a ∈ A, (W.filter (J.Adj a)).card

lemma sidesSymm (J : SimpleGraph (Fin n)) (A W : Finset (Fin n)) :
    sides J A W = sides J W A := by
  unfold sides
  simp only [card_filter]
  rw [sum_comm]
  exact sum_congr rfl (fun a _ => sum_congr rfl fun b _ => by rw [J.adj_comm a b])

lemma sidesSplit (J : SimpleGraph (Fin n)) (A C W : Finset (Fin n)) (sub : C ⊆ A)
    (eq : A \ C = W) :
    sides J A A = sides J C C + 2*sides J C W + sides J W W := by
  have add (V) : sides J A V = sides J W V + sides J C V := by
    rw [← eq]
    exact (sum_sdiff sub).symm
  rw [add A,sidesSymm J W A,add W,sidesSymm J C A,add C,sidesSymm J W C]
  omega

lemma sidesImage (J : SimpleGraph (Fin n)) (e : Fin d → Fin n)
    (inj : Function.Injective e) (U : Finset (Fin d)) :
    sides J (U.image e) (U.image e) = sides (J.comap e) U U := by
  unfold sides
  rw [sum_image (fun _ _ _ _ h => inj h)]
  refine sum_congr rfl fun i _ => ?_
  rw [← card_image_of_injective (U.filter _) inj]
  congr 1
  ext z
  simp only [mem_filter,mem_image]
  constructor
  · rintro ⟨⟨j,hj,rfl⟩,ij⟩
    exact ⟨j,⟨hj,ij⟩,rfl⟩
  rintro ⟨j,⟨hj,ij⟩,rfl⟩
  exact ⟨⟨j,hj,rfl⟩,ij⟩

lemma sidesOuter [NeZero d] (H : SimpleGraph (Fin d)) (k : ℕ) :
    let V := univ.filter (fun i : Fin d => k ≤ i.val)
    sides H V V = 2 * outer H k := by
  intro V
  let E := fun i j : Fin d => if k ≤ i.val ∧ i.val < j.val ∧ H.Adj i j then 1 else 0
  have eq : outer H k = ∑ i, ∑ j, E i j := by
    unfold outer
    rw [card_filter,Fintype.sum_prod_type]
  have flip : (∑ i, ∑ j, E j i) = ∑ i, ∑ j, E i j := sum_comm
  rw [eq,two_mul]
  conv_rhs => rhs; rw [← flip]
  rw [← sum_add_distrib]
  unfold sides V
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  rw [← sum_add_distrib,filter_filter,card_filter,ite_sum_zero]
  apply sum_congr rfl
  intro j _
  unfold E
  by_cases hi : k ≤ i.val
  · by_cases hj : k ≤ j.val
    · rcases lt_trichotomy i j with ij|ij|ij
      · simp [hi,hj,show i.val < j.val from ij,show ¬j.val < i.val from ij.not_gt]
      · subst j
        simp
      · simp [hi,hj,show j.val < i.val from ij,show ¬i.val < j.val from ij.not_gt,
          H.adj_comm i j]
    have : ¬i.val < j.val := by omega
    simp [hi,hj,this]
  by_cases hj : k ≤ j.val
  · have : ¬j.val < i.val := by omega
    simp [hi,hj,this]
  simp [hi,hj]

lemma outerPull [NeZero d] (J : SimpleGraph (Fin n)) (e : Fin d → Fin n)
    (inj : Function.Injective e) (W : Finset (Fin n))
    (im : (univ.filter (fun i : Fin d => h ≤ i.val)).image e = W) :
    sides J W W = 2 * outer (J.comap e) h := by
  rw [← im,sidesImage J e inj]
  exact sidesOuter _ _

lemma getSlot [NeZero d] (i : ℕ) (hi : i < d) : (Fin.ofNat d i).val = i :=
  Nat.mod_eq_of_lt hi

end SlotProof.Geo

/- The two central and two tip positions of a book. -/
namespace SlotProof.Geo
open Finset SimpleGraph Assignment61
open scoped Classical
variable {n d : ℕ} {J : SimpleGraph (Fin n)} {x y z a b : Fin n}

noncomputable def hood (J : SimpleGraph (Fin n)) (x : Fin n) := univ.filter (J.Adj x)
abbrev four (y z a b : Fin n) : Finset (Fin n) := {y,z,a,b}
noncomputable def outside (J : SimpleGraph (Fin n)) (x y z a b : Fin n) :=
  hood J x \ four y z a b
noncomputable def countAt (J : SimpleGraph (Fin n)) (W : Finset (Fin n)) (u : Fin n) :=
  (W.filter (J.Adj u)).card

def SepAt (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ y, J.Adj x y → ∃ a b, J.Adj x a ∧ J.Adj y a ∧ J.Adj x b ∧ J.Adj y b ∧
    a ≠ b ∧ ¬J.Adj a b

lemma swapTips (h : Book61 J x y z a b) : Book61 J x y z b a :=
  ⟨h.xy,h.xz,h.xb,h.xa,h.yz,h.yb,h.ya,h.zb,h.za,h.ne.symm,fun t => h.tips t.symm⟩

lemma swapMain (h : Book61 J x y z a b) : Book61 J x z y a b :=
  ⟨h.xz,h.xy,h.xa,h.xb,h.yz.symm,h.za,h.zb,h.ya,h.yb,h.ne,h.tips⟩

@[simp] lemma mem_hood {v} : v ∈ hood J x ↔ J.Adj x v := by simp [hood]

lemma bookIn (h : Book61 J x y z a b) : four y z a b ⊆ hood J x := by
  intro i hi
  rw [mem_hood]
  simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact h.xy
  · exact h.xz
  · exact h.xa
  exact h.xb

lemma mainSize (h : Book61 J x y z a b) : countAt J (four y z a b) y = 3 := by
  simp [countAt,four,h.yz,h.ya,h.yb,h.za.ne,h.zb.ne,h.ne,filter_insert,filter_singleton]

lemma tipSize (h : Book61 J x y z a b) : countAt J (four y z a b) a = 2 := by
  simp [countAt,four,h.ya.symm,h.za.symm,h.yz.ne,h.tips,filter_insert,filter_singleton]

lemma switched (y z a b : Fin n) : four z y a b = four y z a b := by
  ext i; simp [four]; tauto

lemma swapped (y z a b : Fin n) : four y z b a = four y z a b := by
  ext i; simp [four]; tauto

lemma splitCount (A C : Finset (Fin n)) (sub : C ⊆ A) (y) :
    countAt J A y = countAt J C y + countAt J (A \ C) y := by
  have eq : (A \ C).filter (J.Adj y) = A.filter (J.Adj y) \ C.filter (J.Adj y) := by
    ext i; simp; tauto
  unfold countAt
  rw [eq,card_sdiff_of_subset (filter_subset_filter _ sub)]
  have := card_le_card (filter_subset_filter (J.Adj y) sub)
  omega

lemma headCount (h : Book61 J x y z a b) :
    countAt J (hood J x) y = 3 + countAt J (outside J x y z a b) y := by
  rw [splitCount _ _ (bookIn h),mainSize h]
  rfl

lemma tipContact (h : Book61 J x y z a b) (sep : SepAt J x) :
    1 ≤ countAt J (outside J x y z a b) a := by
  have inner (i) (xi : J.Adj x i) (ai : J.Adj a i) (no : i ∉ outside J x y z a b) :
      i = y ∨ i = z := by
    have m : i ∈ four y z a b :=
      by_contra fun e => no (mem_sdiff.mpr ⟨mem_hood.mpr xi,e⟩)
    simp only [four,mem_insert,mem_singleton] at m
    rcases m with e|e|e|e
    · exact .inl e
    · exact .inr e
    · exact (ai.ne e.symm).elim
    exact (h.tips (e ▸ ai)).elim
  obtain ⟨i,j,xi,ai,xj,aj,ne,no⟩ := sep a h.xa
  apply card_pos.mpr
  by_cases p : i ∈ outside J x y z a b
  · exact ⟨i,mem_filter.mpr ⟨p,ai⟩⟩
  by_cases q : j ∈ outside J x y z a b
  · exact ⟨j,mem_filter.mpr ⟨q,aj⟩⟩
  rcases inner _ xi ai p with rfl|rfl <;> rcases inner _ xj aj q with e|e
  · exact (ne e.symm).elim
  · exact (no (e.symm ▸ h.yz)).elim
  · exact (no (e.symm ▸ h.yz.symm)).elim
  exact (ne e.symm).elim

lemma bookSplit (h : Book61 J x y z a b) (W) (eq : outside J x y z a b = W) :
    let A := hood J x
    let m := countAt J W y + countAt J W z + countAt J W a + countAt J W b
    sides J A A = 10 + 2*m + sides J W W ∧ sides J W A = m + sides J W W := by
  intro A m
  let B := four y z a b
  have expand (S) : sides J B S =
      countAt J S y + countAt J S z + countAt J S a + countAt J S b := by
    simp [B,four,sides,countAt,h.yz.ne,h.ya.ne,h.yb.ne,h.za.ne,h.zb.ne,h.ne,add_assoc]
  have ii : sides J B B = 10 := by
    have z3 := mainSize (swapMain h)
    have b2 := tipSize (swapTips h)
    rw [switched] at z3
    rw [swapped] at b2
    rw [expand]
    unfold B
    rw [mainSize h,tipSize h,z3,b2]
  have cross : sides J B W = m := expand _
  have sub : B ⊆ A := bookIn h
  constructor
  · rw [sidesSplit _ _ _ _ sub eq,ii,cross]
  rw [sidesSymm J W A]
  have part : sides J A W = sides J (A \ B) W + sides J B W := (sum_sdiff sub).symm
  change A \ B = W at eq
  rw [part,eq,cross,add_comm]

noncomputable def bookKey (J : SimpleGraph (Fin n)) (z a b : Fin n) (r : Nat) (j : Fin n) :=
  let bit' := fun v => if J.Adj v j then 1 else 0
  if r = 1 then 4*bit' a + 2*bit' b + bit' z
  else if r = 2 then 2*bit' a + bit' b
  else if r = 3 then bit' a
  else 4*bit' z + 2*bit' a + bit' b

lemma bookKey_le (J : SimpleGraph (Fin n)) (z a b : Fin n) (r : Nat) (j : Fin n) :
    bookKey J z a b r j < 8 := by
  simp only [bookKey]
  split_ifs <;> omega

variable [NeZero d] {W : Finset (Fin n)} {tag : Fin n → Nat} {r : Nat} {e : Fin d → Fin n}

structure Marked (J : SimpleGraph (Fin n)) (x y z a b : Fin n) (W : Finset (Fin n))
    (tag : Fin n → Nat) (r : Nat) (e : Fin d → Fin n) : Prop where
  inj : Function.Injective e
  all : univ.image e = hood J x
  tail : (univ.filter (fun i : Fin d => 4 ≤ i.val)).image e = W
  zero : e (Fin.ofNat d 0) = y
  one : e (Fin.ofNat d 1) = z
  two : e (Fin.ofNat d 2) = a
  three : e (Fin.ofNat d 3) = b
  sorted : ∀ i j : Fin d, 4 ≤ i.val → i ≤ j →
    8*tag (e i) + bookKey J z a b r (e i) ≤ 8*tag (e j) + bookKey J z a b r (e j)

lemma mark (h : Book61 J x y z a b) (size : (hood J x).card = d) (large : 4 ≤ d)
    (W) (eq : outside J x y z a b = W) (tag : Fin n → Nat) (r : Nat) :
    ∃ e : Fin d → Fin n, Marked J x y z a b W tag r e := by
  let p : Fin 4 → Fin n := ![y,z,a,b]
  have img : univ.image p = four y z a b := by
    rw [show (univ : Finset (Fin 4)) = {0,1,2,3} by decide]
    simp [p,four]
  have inj : Function.Injective p := by
    have on : Set.InjOn p (↑(univ : Finset (Fin 4)) : Set (Fin 4)) :=
      card_image_iff.mp (by rw [img,card_univ,Fintype.card_fin]; exact h.four)
    exact fun i j h => on (mem_univ _) (mem_univ _) h
  obtain ⟨e,ei,all,fix,w,sorted⟩ := layout (hood J x) W size p inj
    (by rw [img]; exact bookIn h) (by rw [img]; exact eq)
    (fun i => 8*tag i + bookKey J z a b r i)
  have get (i : Nat) (hi : i < 4) : e (Fin.ofNat d i) = p ⟨i,hi⟩ := by
    have val := getSlot i (hi.trans_le large)
    rw [fix _ (by omega)]
    exact congrArg p (Fin.ext val)
  refine ⟨e,ei,all,w,?_,?_,?_,?_,sorted⟩ <;> rw [get _ (by decide)] <;> rfl

lemma Marked.base (m : Marked J x y z a b W tag r e) (h : Book61 J x y z a b) :
    book (J.comap e) := by
  simp only [book,hit,SimpleGraph.comap_adj,m.zero,m.one,m.two,m.three]
  exact ⟨h.yz,h.ya,h.yb,h.za,h.zb,h.tips⟩

lemma Marked.ws (m : Marked J x y z a b W tag r e) (i : Nat) (hi : 4 ≤ i) (id : i < d) :
    e (Fin.ofNat d i) ∈ W := by
  rw [← m.tail]
  exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,by rw [getSlot i id]; exact hi⟩)

lemma Marked.prem (m : Marked J x y z a b W tag r e) (P : Fin n → Prop)
    (cut : ∀ u ∈ W, ∀ v ∈ W, P u → ¬ P v → tag u < tag v)
    (i : Nat) (hi : 4 ≤ i) (id : i < d) :
    P (e (Fin.ofNat d i)) ↔ i < 4 + (W.filter P).card := by
  have val := getSlot i id
  have rank := rankBlock e m.inj W m.tail
    (fun u => 8*tag u + bookKey J z a b r u) m.sorted P
    (by
      intro u hu v hv pu pv
      have := cut u hu v hv pu pv
      have := bookKey_le J z a b r u
      omega) (Fin.ofNat d i) (by omega)
  rw [val] at rank
  exact rank

lemma Marked.extCount (m : Marked J x y z a b W tag r e) (i : Nat) :
    ext (J.comap e) 4 i = countAt J W (e (Fin.ofNat d i)) :=
  extPull e m.inj _ m.tail (J.Adj (e (Fin.ofNat d i)))

lemma Marked.lex (m : Marked J x y z a b W tag r e)
    (l k s : Nat) (lo : 4 ≤ l) (hi : k ≤ d)
    (group : ∀ i : Nat, l ≤ i → i < k → tag (e (Fin.ofNat d i)) = s) :
    ordered (J.comap e) r l k := by
  have eq (i) : score (J.comap e) r i = bookKey J z a b r (e (Fin.ofNat d i)) := by
    simp only [score,bookKey,hit,SimpleGraph.comap_adj,m.two,m.three,m.one]
  intro i li ik
  have vi := getSlot i (show i < d by omega)
  have vj := getSlot (i+1) (show i+1 < d by omega)
  have cmp := m.sorted (Fin.ofNat d i) (Fin.ofNat d (i+1)) (by omega)
    (Fin.le_def.mpr (by rw [vi,vj]; omega))
  rw [group _ li (by omega),group _ (by omega) ik] at cmp
  rw [eq,eq]
  exact Nat.le_of_add_le_add_left cmp

end SlotProof.Geo

/- Four obstructions for a book in a link of order eight. -/
namespace SlotProof.Geo
open Finset SimpleGraph Assignment61
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {x y z a b : Fin n}

def ClearB (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ e : Fin 8 → Fin n, Function.Injective e → univ.image e = univ.filter (J.Adj x) →
    ∀ i : ℕ, 1 ≤ i ∧ i ≤ 4 → LabelB (J.comap e) i → False

/-- Every shared vertex of any book in an eight-link has one exterior
neighbour. B1 excludes zero and B2 excludes two, ordering inside the two
contact classes separately. -/
lemma sharedLow (size : (hood J x).card = 8) (clear : ClearB J x)
    (upper : ∀ i, J.Adj x i → countAt J (hood J x) i + 3 ≤ (hood J x).card)
    (h : Book61 J x y z a b) :
    countAt J (outside J x y z a b) y = 1 := by
  let W := outside J x y z a b
  have bound : countAt J W y ≤ 2 := by
    have u := upper _ h.xy
    rw [size,headCount h] at u
    unfold W
    omega
  have nz : countAt J W y ≠ 0 := by
    intro zero
    obtain ⟨e,m⟩ := mark h size (by decide) W rfl (fun _ => 0) 1
    apply clear e m.inj m.all 1 (by decide)
    refine ⟨m.base h,?_,by omega,fun _ => m.lex _ _ 0 (by decide) (by decide)
      (fun _ _ _ => rfl),by omega,by omega⟩
    intro j hj jl
    have f : ¬J.Adj y (e (Fin.ofNat 8 j)) := by
      intro see
      have pos : 0 < countAt J W y :=
        card_pos.mpr ⟨_,mem_filter.mpr ⟨m.ws j hj jl,see⟩⟩
      omega
    rw [hit,SimpleGraph.comap_adj,m.zero]
    simpa using f
  have ne : countAt J W y ≠ 2 := by
    intro two
    let tag := fun w => if J.Adj y w then 0 else 1
    obtain ⟨e,m⟩ := mark h size (by decide) W rfl tag 2
    have pin (j) (hj : 4 ≤ j) (jl : j < 8) :
        J.Adj y (e (Fin.ofNat 8 j)) ↔ j < 6 := by
      have p := m.prem (J.Adj y) (fun u _ v _ hu hv => by simp [tag,hu,hv]) j hj jl
      unfold countAt at two
      rw [two] at p
      exact p
    apply clear e m.inj m.all 2 (by decide)
    refine ⟨m.base h,?_,by omega,by omega,fun _ => ⟨?_,?_⟩,by omega⟩
    · intro j hj jl
      rw [hit,SimpleGraph.comap_adj,m.zero,pin j hj jl]
      simp
    · apply m.lex _ _ 0 (by decide) (by decide)
      intro j hj jl
      exact if_pos ((pin j hj (by omega)).mpr jl)
    apply m.lex _ _ 1 (by decide) (by decide)
    intro j hj jl
    exact if_neg (fun e => (not_lt.mpr hj) ((pin j (by omega) jl).mp e))
  change countAt J W y = 1
  omega

/-- B3 and B4 place the two central contacts at 4,4 or 4,5. -/
lemma tipLow (size : (hood J x).card = 8) (clear : ClearB J x)
    (upper : ∀ i, J.Adj x i → countAt J (hood J x) i + 3 ≤ (hood J x).card)
    (h : Book61 J x y z a b) :
    countAt J (outside J x y z a b) a ≤ 1 := by
  by_contra! many
  let W := outside J x y z a b
  have cy : (W.filter (J.Adj y)).card = 1 := sharedLow size clear upper h
  have cz : (W.filter (J.Adj z)).card = 1 := by
    have l := sharedLow size clear upper (swapMain h)
    unfold outside at l
    rw [switched] at l
    exact l
  let tag := fun w => if J.Adj y w then 0 else if J.Adj z w then 1 else 2
  obtain ⟨e,m⟩ := mark h size (by decide) W rfl tag 3
  have pin (j) (hj : 4 ≤ j) (jl : j < 8) :
      J.Adj y (e (Fin.ofNat 8 j)) ↔ j = 4 := by
    have p := m.prem (J.Adj y) (by
      intro u _ v _ hu hv
      simp only [tag,if_pos hu,if_neg hv]
      split <;> omega) j hj jl
    rw [cy] at p
    exact p.trans (by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (W.filter (J.Adj z)).card by omega)
  obtain ⟨iw,zw⟩ := mem_filter.mp hw
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (show w ∈ (univ.filter (fun j : Fin 8 => 4 ≤ j.val)).image e
    by rw [m.tail]; exact iw)
  have ge : 4 ≤ i.val := (mem_filter.mp hi).2
  have pinz (j) (hj : 4 ≤ j) (jl : j < 8) :
      J.Adj z (e (Fin.ofNat 8 j)) ↔ j = i.val := by
    have val := getSlot j jl
    constructor
    · intro adj
      have eq := card_le_one.mp cz.le _ (mem_filter.mpr ⟨m.ws j hj jl,adj⟩) _ hw
      exact val.symm.trans (congrArg Fin.val (m.inj eq))
    intro eq
    rw [show Fin.ofNat 8 j = i from Fin.ext (val.trans eq)]
    exact zw
  have le : i.val ≤ 5 := by
    by_contra! high
    have k : (Fin.ofNat 8 5).val = 5 := rfl
    have cmp := m.sorted (Fin.ofNat 8 5) i (by decide) (Fin.le_def.mpr (by omega))
    have ny := mt (pin 5 (by decide) (by decide)).mp (by decide)
    have nz := mt (pinz 5 (by decide) (by decide)).mp (by omega)
    have top := bookKey_le J z a b 3 (e i)
    simp only [tag,if_neg ny,if_neg nz,if_pos zw] at cmp
    split at cmp <;> omega
  apply clear e m.inj m.all (i.val-1) (by omega)
  refine ⟨m.base h,?_,fun _ => ⟨?_,?_⟩,by omega,by omega,fun _ => ?_⟩
  · intro j hj jl
    rw [hit,SimpleGraph.comap_adj,m.zero,pin _ hj jl]
    omega
  · intro j hj jl
    rw [hit,SimpleGraph.comap_adj,m.one,pinz _ hj jl]
    omega
  · rw [m.extCount,m.two]
    exact many
  apply m.lex _ _ 2 (by omega) (by decide)
  intro j hj jl
  have ny := mt (pin j (by omega) jl).mp (by omega)
  have nz := mt (pinz j (by omega) jl).mp (by omega)
  exact (if_neg ny).trans (if_neg nz)

theorem geometryLow (J : SimpleGraph (Fin n)) (x : Fin n)
    (size : (univ.filter (J.Adj x)).card = 8)
    (upper : ∀ i, J.Adj x i →
      ((univ.filter (J.Adj x)).filter (J.Adj i)).card + 3 ≤ (univ.filter (J.Adj x)).card)
    (clear : ClearB J x) (y z a b : Fin n) (h : Book61 J x y z a b) :
    let V : Finset (Fin n) := {y,z,a,b}
    let W := (univ.filter (J.Adj x)) \ V
    (∀ i ∈ V, (W.filter (J.Adj i)).card ≤ 1) ∧
      ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4 ∧
      ((univ.filter (J.Adj x)).filter (J.Adj z)).card = 4 := by
  intro V W
  have fy := sharedLow size clear upper h
  have fz := sharedLow size clear upper (swapMain h)
  have fa := tipLow size clear upper h
  have fb := tipLow size clear upper (swapTips h)
  unfold outside at fz fb
  rw [switched] at fz
  rw [swapped] at fb
  refine ⟨?_,(headCount h).trans (by rw [fy]),(headCount (swapMain h)).trans ?_⟩
  · intro i hi
    simp only [V,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl
    · exact fy.le
    · exact fz.le
    · exact fa
    exact fb
  unfold outside
  rw [switched,fz]
end SlotProof.Geo

/- A rich link of order eight without a book. After sorting a triangle
by its contact counts, sort the exterior into three disjoint intervals
and the unused positions. -/
namespace SlotProof.Geo
open Finset SimpleGraph Assignment61
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {x y z a b : Fin n}
variable {A C W : Finset (Fin n)}

def ClearA (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ e : Fin 8 → Fin n, Function.Injective e → univ.image e = univ.filter (J.Adj x) →
    ∀ u v w : ℕ, (u,v,w) ∈ ([(1,1,1),(2,1,1),(3,1,1),(2,2,1)] : List (ℕ × ℕ × ℕ)) →
      LabelA (J.comap e) u v w → False

def NoBookAt (J : SimpleGraph (Fin n)) (A : Finset (Fin n)) : Prop :=
  ∀ y ∈ A, ∀ z ∈ A, ∀ a ∈ A, ∀ b ∈ A, a ≠ b → J.Adj y z → J.Adj y a →
    J.Adj z a → J.Adj y b → J.Adj z b → False

lemma noBookAt (size : (hood J x).card = 8) (nf : J.CliqueFree 5)
    (clear : ClearB J x) (upper : ∀ i, J.Adj x i →
      countAt J (hood J x) i + 3 ≤ (hood J x).card)
    (no : ¬ RichBook61 J x) : NoBookAt J (hood J x) := by
  intro y hy z hz a ha b hb ne yz ya za yb zb
  have xy := mem_hood.mp hy
  have xz := mem_hood.mp hz
  have xa := mem_hood.mp ha
  have xb := mem_hood.mp hb
  by_cases ab : J.Adj a b
  · have cl : J.IsClique (({x,y,z,a,b} : Finset (Fin n)) : Set (Fin n)) := by
      simp only [coe_insert,coe_singleton]
      apply (show J.IsClique ({y,z,a,b} : Set (Fin n)) from ?_).insert
      · intro w hw _
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with rfl|rfl|rfl|rfl
        · exact xy
        · exact xz
        · exact xa
        exact xb
      apply (show J.IsClique ({z,a,b} : Set (Fin n)) from ?_).insert
      · intro w hw _
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
        rcases hw with rfl|rfl|rfl
        · exact yz
        · exact ya
        exact yb
      apply (show J.IsClique ({a,b} : Set (Fin n)) by simp [ab]).insert
      intro w hw _
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with rfl|rfl
      · exact za
      exact zb
    exact nf _ (J.isNClique_iff.mpr ⟨cl,by
      simp [xy.ne,xz.ne,xa.ne,xb.ne,yz.ne,ya.ne,yb.ne,za.ne,zb.ne,ne]⟩)
  have h : Book61 J x y z a b := ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,ab⟩
  exact no ⟨y,z,a,b,h,(geometryLow J x size upper clear y z a b h).2⟩

lemma triNecessary (cl : J.IsClique (C : Set (Fin n)))
    (sub : C ⊆ hood J x) (sep : SepAt J x)
    (i) (hi : i ∈ C) : 1 ≤ countAt J (hood J x \ C) i := by
  obtain ⟨u,v,xu,iu,xv,iv,ne,no⟩ := sep _ (mem_hood.mp (sub hi))
  apply card_pos.mpr
  by_cases cu : u ∈ C
  · exact ⟨v,mem_filter.mpr
      ⟨mem_sdiff.mpr ⟨mem_hood.mpr xv,fun cv => no (cl cu cv ne)⟩,iv⟩⟩
  exact ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_hood.mpr xu,cu⟩,iu⟩⟩

lemma triDistinct (size : C.card = 3) (cl : J.IsClique (C : Set (Fin n)))
    (sub : C ⊆ A) (plain : NoBookAt J A)
    (i) (hi : i ∈ C) (j) (hj : j ∈ C) (ne : i ≠ j)
    (w) (hw : w ∈ A \ C) (iw : J.Adj i w) (jw : J.Adj j w) : False := by
  have inc : ({i,j} : Finset _) ⊆ C := insert_subset hi (singleton_subset_iff.mpr hj)
  obtain ⟨a,m⟩ := card_pos.mp (show 0 < (C \ {i,j}).card by
    rw [card_sdiff_of_subset inc,size,card_pair ne]; decide)
  obtain ⟨ha,no⟩ := mem_sdiff.mp m
  simp only [mem_insert,mem_singleton,not_or] at no
  obtain ⟨wa,wc⟩ := mem_sdiff.mp hw
  exact plain _ (sub hi) _ (sub hj) _ (sub ha) _ wa (fun e => wc (e ▸ ha))
    (cl hi hj ne) (cl hi ha (Ne.symm no.1)) (cl hj ha (Ne.symm no.2)) iw jw

lemma triCounts (size : C.card = 3) (cl : J.IsClique (C : Set (Fin n))) :
    sides J C C = 6 := by
  have two (i) (hi : i ∈ C) : (C.filter (J.Adj i)).card = 2 := by
    have eq : C.filter (J.Adj i) = C.erase i := by
      ext j
      constructor
      · intro hj
        obtain ⟨m,e⟩ := mem_filter.mp hj
        exact mem_erase.mpr ⟨e.ne.symm,m⟩
      intro hj
      obtain ⟨ne,m⟩ := mem_erase.mp hj
      exact mem_filter.mpr ⟨m,cl hi m ne.symm⟩
    rw [eq,card_erase_of_mem hi,size]
  calc
    sides J C C = ∑ _ ∈ C, 2 := sum_congr rfl two
    _ = 6 := by simp [size]

noncomputable def runKey (J : SimpleGraph (Fin n)) (y z a : Fin n) (j : Fin n) :=
  if J.Adj y j then 0 else if J.Adj z j then 1 else if J.Adj a j then 2 else 3

lemma runPartition (W : Finset (Fin n))
    (yz : ∀ w ∈ W, J.Adj y w → J.Adj z w → False)
    (ya : ∀ w ∈ W, J.Adj y w → J.Adj a w → False)
    (za : ∀ w ∈ W, J.Adj z w → J.Adj a w → False) :
    let u := countAt J W y
    let v := countAt J W z
    let w := countAt J W a
    u + v + w ≤ W.card ∧
      ∀ e : Fin 8 → Fin n, Function.Injective e →
      (univ.filter (fun i : Fin 8 => 3 ≤ i.val)).image e = W →
      (∀ i j : Fin 8, 3 ≤ i.val → i ≤ j → runKey J y z a (e i) ≤ runKey J y z a (e j)) →
      ∀ i : Fin 8, 3 ≤ i.val →
        (J.Adj y (e i) ↔ i.val < 3+u) ∧
        (J.Adj z (e i) ↔ 3+u ≤ i.val ∧ i.val < 3+u+v) ∧
        (J.Adj a (e i) ↔ 3+u+v ≤ i.val ∧ i.val < 3+u+v+w) := by
  intro u v w
  let S := fun j => J.Adj y j ∨ J.Adj z j
  let T := fun j => S j ∨ J.Adj a j
  have sum2 : (W.filter S).card = u + v := by
    have eq : W.filter S = W.filter (J.Adj y) ∪ W.filter (J.Adj z) := by
      ext t; simp [S]; tauto
    rw [eq,card_union_of_disjoint]
    · rfl
    apply Finset.disjoint_left.mpr
    intro t ht jt
    exact yz t (mem_filter.mp ht).1 (mem_filter.mp ht).2 (mem_filter.mp jt).2
  have sum3 : (W.filter T).card = u + v + w := by
    have eq : W.filter T = W.filter S ∪ W.filter (J.Adj a) := by
      ext t; simp [T]; tauto
    rw [eq,card_union_of_disjoint, sum2]
    · rfl
    apply Finset.disjoint_left.mpr
    intro t ht jt
    obtain ⟨it,h⟩ := mem_filter.mp ht
    exact h.elim (fun p => ya t it p (mem_filter.mp jt).2)
      (fun p => za t it p (mem_filter.mp jt).2)
  refine ⟨sum3 ▸ card_le_card (filter_subset T W),?_⟩
  intro e inj im order i hi
  have block (P : Fin n → Prop)
      (cut : ∀ l ∈ W, ∀ r ∈ W, P l → ¬P r → runKey J y z a l < runKey J y z a r) :=
    rankBlock e inj W im (runKey J y z a) order P cut i hi
  have p : J.Adj y (e i) ↔ i.val < 3+u := block _ (by
    intro l _ r' _ yes no
    simp only [runKey,if_pos yes,if_neg no]
    split_ifs <;> omega)
  have q := block S (by
    intro l _ r' _ yes no
    unfold S at yes no
    unfold runKey
    split_ifs <;> first | omega | tauto)
  have t := block T (by
    intro l _ r' _ yes no
    unfold T S at yes no
    unfold runKey
    split_ifs <;> first | omega | tauto)
  rw [filter_congr_decidable W S _,sum2] at q
  rw [filter_congr_decidable W T _,sum3] at t
  have iw : e i ∈ W := by
    rw [← im]
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hi⟩)
  refine ⟨p,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro ze
    have := mt p.mpr (fun ye => yz _ iw ye ze)
    have := q.mp (.inr ze)
    omega
  · intro r'
    exact (q.mpr (by omega)).resolve_left (mt p.mp (by omega))
  · intro ae
    have no : ¬ S (e i) := fun h => h.elim (fun ye => ya _ iw ye ae) (fun ze => za _ iw ze ae)
    have := mt q.mpr no
    have := t.mp (.inr ae)
    omega
  intro r'
  exact (t.mpr (by omega)).resolve_left (mt q.mp (by omega))

lemma sortedTriangle (size : (hood J x).card = 8) (rich : 24 < sides J (hood J x) (hood J x))
    (sep : SepAt J x) (plain : NoBookAt J (hood J x))
    (clear : ClearA J x) (C) (card : C.card = 3)
    (sub : C ⊆ hood J x) (cl : J.IsClique (C : Set (Fin n))) : False := by
  let W := hood J x \ C
  have ws : W.card = 5 := by unfold W; rw [card_sdiff_of_subset sub,card,size]
  obtain ⟨p,pin,pc,sort⟩ := keySort C card (fun u => 5 - countAt J W u)
  have inC (i : Fin 3) : p i ∈ C := by rw [← pc]; exact mem_image_of_mem _ (mem_univ _)
  have desc (i j : Fin 3) (le : i ≤ j) : countAt J W (p j) ≤ countAt J W (p i) := by
    have bound (v) : countAt J W v ≤ 5 := (card_le_card (filter_subset _ _)).trans ws.le
    have := sort i j le
    have := bound (p j)
    omega
  let u := countAt J W (p 0)
  let v := countAt J W (p 1)
  let w := countAt J W (p 2)
  have low : 1 ≤ w := triNecessary cl sub sep _ (inC 2)
  have mid : w ≤ v := desc 1 2 (by decide)
  have top : v ≤ u := desc 0 1 (by decide)
  have dis (i j : Fin 3) (ij : i ≠ j) :=
    triDistinct card cl sub plain _ (inC i) _ (inC j) (pin.ne ij)
  obtain ⟨total,runs⟩ := runPartition W (dis 0 1 (by decide))
    (dis 0 2 (by decide)) (dis 1 2 (by decide))
  change u + v + w ≤ W.card at total
  obtain ⟨e,inj,im,head,tail,order⟩ := layout (hood J x) W size p pin
    (pc.symm ▸ sub) (by rw [pc]) (runKey J (p 0) (p 1) (p 2))
  have code : (u,v,w) ∈ ([(1,1,1),(2,1,1),(3,1,1),(2,2,1)] : List (ℕ × ℕ × ℕ)) := by
    simp
    omega
  apply clear e inj im u v w code
  have e0 : e (Fin.ofNat 8 0) = p 0 := head _ (by decide)
  have e1 : e (Fin.ofNat 8 1) = p 1 := head _ (by decide)
  have e2 : e (Fin.ofNat 8 2) = p 2 := head _ (by decide)
  have edge (i j : Fin 3) (ne : i ≠ j) := cl (inC i) (inC j) (pin.ne ne)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [hit,SimpleGraph.comap_adj,e0,e1]
    exact edge _ _ (by decide)
  · rw [hit,SimpleGraph.comap_adj,e0,e2]
    exact edge _ _ (by decide)
  · rw [hit,SimpleGraph.comap_adj,e1,e2]
    exact edge _ _ (by decide)
  · intro j hj jl
    have val := getSlot j jl
    have r := runs e inj tail order (Fin.ofNat 8 j) (by omega)
    rw [val] at r
    simp only [hit,SimpleGraph.comap_adj,e0,e1,e2]
    exact r
  · have inH (i) : e i ∈ hood J x := by
      rw [← im]
      exact mem_image_of_mem _ (mem_univ _)
    exact fun i j l k ne => plain _ (inH i) _ (inH j) _ (inH l) _ (inH k) (inj.ne ne)
  have split := sidesSplit J (hood J x) C W sub rfl
  have inner := triCounts card cl
  have fringe : sides J C W = u+v+w := by
    unfold sides
    rw [← pc,sum_image (fun _ _ _ _ h => pin h)]
    rw [Fin.sum_univ_three]
    rfl
  rw [inner,fringe,outerPull J e inj W tail] at split
  omega

theorem geometryRich (J : SimpleGraph (Fin n)) (x : Fin n)
    (size : (univ.filter (J.Adj x)).card = 8)
    (rich : 24 < ∑ i ∈ univ.filter (J.Adj x),
      ((univ.filter (J.Adj x)).filter (J.Adj i)).card)
    (tri : ∃ i j k, J.Adj x i ∧ J.Adj x j ∧ J.Adj x k ∧
      J.Adj i j ∧ J.Adj i k ∧ J.Adj j k)
    (nf : J.CliqueFree 5)
    (sep : ∀ i, J.Adj x i → ∃ a b, J.Adj x a ∧ J.Adj i a ∧ J.Adj x b ∧ J.Adj i b ∧
      a ≠ b ∧ ¬J.Adj a b)
    (upper : ∀ i, J.Adj x i →
      ((univ.filter (J.Adj x)).filter (J.Adj i)).card + 3 ≤ (univ.filter (J.Adj x)).card)
    (clearA : ClearA J x) (clearB : ClearB J x) : RichBook61 J x := by
  by_contra no
  have plain := noBookAt size nf clearB upper no
  obtain ⟨i,j,k,xi,xj,xk,ij,ik,jk⟩ := tri
  obtain ⟨cl,cs⟩ := J.isNClique_iff.mp (is3Clique_triple_iff.mpr ⟨ij,ik,jk⟩)
  exact sortedTriangle size rich sep plain clearA _ cs
    (insert_subset (mem_hood.mpr xi) (insert_subset (mem_hood.mpr xj)
      (singleton_subset_iff.mpr (mem_hood.mpr xk)))) cl

end SlotProof.Geo

open SimpleGraph Finset Assignment61 SlotProof.Geo
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
  intro n V J A P q M sep bound rich0 nf bk each
  obtain ⟨v,low,rich,tri⟩ := rich0
  have ca (x) : ClearA J x := by
    intro e inj eq a b c adm lab
    obtain ⟨R,sub,tf,no,lb,up,split,hard,rules⟩ := each x e inj eq
    have core : Core (J.comap e) R := ⟨Or.inl rfl,sub,tf,no,lb,up,split,hard⟩
    exact labelA_false _ R _ core rules a b c adm lab
  have cb (x) : ClearB J x := by
    intro e inj eq i limits lab
    obtain ⟨R,sub,tf,no,lb,up,split,hard,rules⟩ := each x e inj eq
    have core : Core (J.comap e) R := ⟨Or.inl rfl,sub,tf,no,lb,up,split,hard⟩
    exact labelB_false _ R _ core rules i limits.1 limits.2 lab
  constructor
  · obtain ⟨y,z,a,b,h,dy,dz⟩ := geometryRich J v low rich tri nf (sep v) (bound v) (ca v) (cb v)
    exact ⟨v,low,y,z,a,b,⟨h.xy,h.xz,h.xa,h.xb,h.yz,h.ya,h.yb,h.za,h.zb,h.ne,h.tips⟩,dy,dz⟩
  · intro i j k a b h _ size
    obtain ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩ := h
    have obj : Book61 J i j k a b := ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩
    exact (geometryLow J i size (bound i) (cb i) j k a b obj).1
