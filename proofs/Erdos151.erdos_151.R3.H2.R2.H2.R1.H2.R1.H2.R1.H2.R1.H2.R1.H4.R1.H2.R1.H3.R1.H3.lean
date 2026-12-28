import OMAReductions.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
-- Credit: @ThatServerGuy

/-!
Nine-vertex links. Order the exterior vertices by the three remaining incidences. Count their contacts and use the edge budget to check the remaining cases.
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
def data0114 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0xc0000000123,
0x180000000123,
0x300000000123,
0x600000000123,
0x18000000000133,
0x30000000000133,
0x60000000000133,
0xa0000000000133,
0xc0000000000133,
0x81e000000000000102,
0x201e000000000000102,
0x20001e000000000000102,
0x8000080e000000000000102,
0x8000200e000000000000102,
0x1816000000000000102,
0x2816000000000000102,
0x3016000000000000102,
0x401016000000000000102,
0x80202006000000000000102,
0x80600006000000000000102,
0x181a000000000000102,
0x281a000000000000102,
0x20081a000000000000102,
0x40081a000000000000102,
0x8000081a000000000000102,
0x8040080a000000000000102,
0x60200a000000000000102,
0x8060000a000000000000102,
0x80200812000000000000102,
0x80400812000000000000102,
0x403012000000000000102,
0x181c000000000000102,
0x281c000000000000102,
0x301c000000000000102,
0x8000280c000000000000102,
0x40300c000000000000102,
0x80001814000000000000102,
0x203014000000000000102,
0x401818000000000000102,
0x202818000000000000102,
0x602018000000000000102,
0x600080600002000000000000006,
0xa00080003004000000000000006,
0xc00080000818000000000000006,
0xe00080000806000000000000006,
0x1200000402808000000000000006,
0x1400000401014000000000000006,
0x160000040100a000000000000006,
0x1800000202012000000000000006,
0x1a0000020200c000000000000006,
0x1c00000201810000000000000006,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x20000000000000000000201000000647,
0x4000000000000000000040201000000647]

set_option maxRecDepth 50000 in
def wits0114 : List Nat := []

set_option maxRecDepth 50000 in
def track0114 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x842482a86000838860040,
0x854502c86001038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x868a03086002048860080,
0x87ac03886004048860080,
0x88f804886008068860100,
0x70006006b000000ab0001,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100003014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x10000901cb0009,
0x70102006b0000022b000a,
0x7010400ab0001022b000a,
0x7010600ab0001006b0000022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0x1a00034b000b,
0x100002034b000b,
0x81a13295000112cd00016034b000b,
0x1c00038b000c,
0x100004038b000c,
0x81c232950001130d00018038b000c,
0x1e0003cb000d,
0x10000603cb000d,
0x81e432950001138d0001a03cb000d,
0x2000040b000e,
0x10000a040b000e,
0x820832950001148d0001c040b000e,
0x2200044b000f,
0xb0043038b000c,
0xb0044038b000c,
0xb004503cb000d,
0xb004603cb000d,
0xb0047040b000e,
0xb0048040b000e,
0x10002e05cb0010,
0x2c0005900034,
0x82c1529d000102cd0001605900034,
0x82c162a10000e2d10002205900034,
0x100030060b0011,
0x2e0005d00038,
0x82e2529d0001030d0001805d00038,
0x82e262a10000e3110002505d00038,
0x10002f080b001405d00038,
0x3e0007d0003c,
0x83e1d2bd000132dd0003607d0003c,
0x83e1e2c10000f2e10003707d0003c,
0xa01e319d00035199000141c10003d,
0x50d100f4b001b0ccb00190b2058001f6a00ed63c840ed5bc842cd61c82ee559c830c560c80ae158c80cc1608708e0588708c0018b000803cb000d179000211890002d05d00038014b000748d0001c,
0x80b6178c80d418087096078870940014b0007018b0008,
0xa019e90098f9e21006600262a006d0cc508607008591e1f4058000b10004280e82363816a01635008569e1f0056000ad0004143c8406d41c8306541481c6340c80a61408708601a80320068c7050106a5040b3bc8424d39c830451cc044004bc8448d49c832854c08448e4a0832861590001715d00019179000211850002a1890002d010b0006034b000b0590003407d0003c6c1000203010003f044b000f1990001419d000351c10003d31d0003a038b000c39500029014b000738d0001a2c10000f2a10000e4910002b2bd0001329d0001048d0001c00ab0001032b000400eb0002006b000005d00038,
0xa00dd5fc97add21806a0023aa01230d4509204fc8569d1f0056000ac709a090a821a291280fa371481d2371081d2270c80b2170870920916a01a31ec0540017d000241890002d1990001419d000351c10003d010b0006034b000b0590003407d0003c2fd0003e040b000e01cb0009038b000c6910001d014b0007,
0x97d5e23ea00ad802a015e53c868ad214068000d0508a07008591e1f4058000b1000444008545e3fc8545d1ec054000a9000431a4030001a80320068c705016947050306a5040b33c8402d1c8042003bc8424d39c830453c08424e3a0830461cc044004bc8448d49c8328517900021181000271890002d159000171610001b010b0006034b000b0590003407d0003c6c1000203010003f2fd0003e2bd0001329d0001048d0001c2c10000f2a10000e3910002838d0001a31d0003a02eb000300ab0001032b000400eb0002006b000005d00038,
0xa00bd57c968bd23c07c00216a014e0f8509404fc8569d1f0056000ac709c098a821c27c08434e99280fc37a08314679481f4379081f4278c80d417887094068c70501694705031e805200181000271890002d15500015159000171610001b010b0006034b000b0590003407d0003c2fd0003e040b000e6c10002001cb00096a10001f03cb000d6910001d018b000802eb000300ab0001,
0x96b3e21aa00cd782a013e5bc87acd23807a000f4508c07008591e1f4058001e8052001790002117d000241890002d15d000191610001b010b0006034b000b0590003407d0003c6c1000203010003f,
0x9667d212a018347ea007d89488f8326008e0011c509803fc8545d1ec054000a9000460b300047996a01c33808523e37c8523d1e8052000a5000454bc8448d1a40300049c832856947050306a5040b1c40400033c8402d3408402e1c8042003bc8424d39c830451990001419d000351a1000391c10003d1850002a1890002d4950002c010b0006034b000b0590003407d0003c2fd0003e3010003f2bd0001329d0001038d0001a2c10000f3210003b31d0003a02eb000300ab0001032b000400eb0002006b000005d0003848d0001c,
0x56000ac709e01f2a016ea0a821e28408476ea1280fe38208316672082f268148236381081f6271081d2280d00042808709607087092041481c6340c80a6140870860155000151610001b040b000e01cb0009a170004005d000386a10001f044b000f03cb000d038b000c6910001d3950002938d0001a014b0007,
0xa01938d498f9321006600262a006d0cc508604d4856931f0056001f405800199000141a100039179000211850002a1890002d010b0006034b000b0590003407d0003c4950002c2d500023,
0x50a900d4b001d0ccb001c014b0007038b000c05d00038,
0x9667034870c303c870a500ce0660044a83e78212a019346a808798d49579346e82c7d1f2a006d47ea007d89488f8326008e0011d0004b0af0004a6d4859131f4058000b1000494408406e43c8406d4208306642c8406941c830654288406841081c6240c80a61408708601a40300068c70501694705031c40400007d0003c199000141a100039010b000605900034179000211850002a1890002d4950002c2d5000233210003b31d0003a038b000c39100028014b000738d0001a02eb000300ab0001,
0xb00290ce50d800ae409cf0fab003e0d0508a0018b000803cb000d07d0003c05900034034b000b010b0006,
0x96ba121aa005d88c88f8126008e0011d0004d90e823a3514868a350c868a1214068000d0508a03fc8545d3bc8424d39c83045916a01a31ec054001a4030001c80420017d000241850002a1890002d48d0001c044b000f4950002c3150002630d00018010b0006034b000b0590003407d0003c1c10003d19d00035199000142fd0003e2bd0001329d0001038d0001a,
0xb002c0ce50d80018b000803cb000d,
0x969a0216a005d8890000d26008e0011d0004f0f6b004121806a000d4509200ac709a090a821a291280fa371481d2371081d2270c80b21708709200b30004e916a01a33fc8545d1ec054000a90004c1a40300068c70501694705031c8042003a9000073ac842493bc8424d39c830453c08424e3a08304617d000241850002a1890002d010b0006034b000b0590003407d0003c040b000e01cb0009038b000c6910001d014b00071990001419d000351c10003d2fd0003e2c10000f2a10000e391000282bd0001329d0001038d0001a2ad0001202eb000300ab0001,
0x9667d212a018347ea007d89488f8326008e0011c509803fc8545d1ec054001e8052001990001419d000351a1000391c10003d1850002a1890002d4950002c010b0006034b000b0590003407d0003c2fd0003e,
0xb00320ce50b800ae409af0d6b00400f4508c0014b0007038b000c05d0003807d0003c05900034034b000b010b0006,
0x97dc123ea003d88c88f8126008e0011d0005298e823c359487ac358c87ac123807a000f4508c037c8523d33c8402d996a01c31e8052001c404000181000271850002a1890002d48d0001c044b000f4950002c3950002938d0001a010b0006034b000b0590003407d0003c1c10003d1a10003919d00035199000142fd0003e2bd0001331d0003a,
0xb00340ce50b80014b0007038b000c05d00038,
0x97bc023aa003d8890000d26008e0011d000540d2b003f23c07c000f8509400ac709c098a821c299280fc379481f4379081f4278c80d41788709400b3000530ab00051996a01c337c8523d1e8052000a50005008cb001808b000483bc8424d1c8042001a40300039c8304568c705016947050306a5040b1c40400033c8402d181000271850002a1890002d010b0006034b000b0590003407d0003c040b000e01cb000903cb000d6910001d018b00081990001419d000351a1000391c10003d2fd0003e2bd0001331d0003a02eb000300ab0001032b000400eb0002006b000005d0003829d0001038d0001a,
0x100033088b0016,
0x1000550810003108500056,
0x50d200f4b002a0d6b003a0fab003e11d0004d0ae409cf0d0508a0018b000803cb000d010b0006034b000b0590003407d0003c,
0x50c300f8b002d0f50004f0ce50d800b300058018b000803cb000d,
0x50c300f8b00270f4b0026018b000803cb000d,
0xb00380f650d100fa50c880d650a900cd0005a0b300058018b000803cb000d014b0007038b000c05d00038,
0xa00d35d497ad321806a0023aa012e0d4509204d4856931f0056000ad0005b7408412e72082f2671081d22708709200b3000583d4854531ec054001ac03400068b0013067000571c4040001d00460008cb0018199000141a1000391550001515d000191610001b010b0006034b000b0590003407d0003c4950002c2d5000236c10002005d000386a10001f038b000c6910001d39500029,
0x968e0216a011e5890000c23807a001590001715d000191610001b,
0xb003d0d4b00220f8b00230f70005d11eb003b210066000cc508600ac708e060a820e261280ee3616a00e37008591e1f40580041081c6241481c6340c80a6140870860010b0006034b000b0590003407d0003c040b000e01cb00091990001419d000351c10003d6c1000203010003f39500029038b000c38d0001a014b000739100028,
0x50a900d4b001a0ccb00190ae056001f2a016e8408476e8208316672082f2681081f6271081d2280870960708709200b30005e4408406e4208306641081c62408708600ab0005c1ac03400068b0013067000573c08424e3a0830461d00460008cb0018014b0007038b000c05d00038155000151610001b6a10001f03cb000d6910001d3210003b391000282c10000f2a10000e,
0x50b400d0b0036014b0007038b000c05d00038,
0xb00370d640b9f0f640d9f0d050ca00f9000600ceb003c0ae408ef11c509800b2508880a50005f014b0007038b000c05d00038018b000803cb000d010b0006034b000b0590003407d0003c,
0xb00330d250b400fab00390d6b004011d000520ae409af0f4508c0014b0007038b000c05d00038010b0006034b000b0590003407d0003c,
0x50a500d4b00300d0b002f014b0007038b000c05d00038,
0xb00380f650d100fa50c900d650a880cd000630b3000620ab000610a50005f018b000803cb000d014b0007038b000c05d00038,
0xa00b3554968b323c07c00216a014e0f8509404d4856931f0056000ad000647c08434e7a08314679081f42788709400b3000620ab00061354852331e8052000a50005f1d00460008cb00181a4030001ac03400068b0013067000571c8042001990001415500015159000171610001b010b0006034b000b0590003407d0003c4950002c2d5000236c1000206a10001f03cb000d6910001d31500026,
0x6a0021aa005d0d4b002e0fa50ca0214969a20d2869a291280ba371081d2289488f8389088f8226008e0070870920916a01a311d000590b3000583fc8545d1ec054001a4030001c8042003bc8424d39c8304517d000241850002a1890002d018b000803cb000d014b0007038b000c6910001d4950002c4910002b1990001419d000351c10003d2fd0003e2bd0001329d0001038d0001a,
0x9667034870c303c870a500ce0660044a83e78212a019346a808798d49579346e82c7d1f2a006d47ea007d89488f8326008e0011d0004b0af0004a6d4859131f4058001c40400007d0003c199000141a100039010b000605900034179000211850002a1890002d4950002c2d500023,
0x56000ac709e01f2a016ea0a821e28408436e7408412ea1280fe38208316672082f268148236381081f6271081d2280d0004280870960708709200b30006743c8406d42c8406941c8306541481c634288406840c80a61408708600ab000661a4030001c8042003a9000073ac842493bc8424d39c8304568c707016947070308e5060708900065155000151610001b040b000e6c10002001cb0009a170004005d000386a10001f044b000f03cb000d038b000c6910001d31d0003a39500029014b000738d0001a032b000400eb000202eb000300ab0001006b000007d0003c2bd0001329d000102ad00012,
0x97bc023aa003d8890000d26008e0011d000540d2b003f23c07c000f8509400ac709c098a821c299280fc379480d4379081f42788709400b3000620ab00051996a01c337c8523d1e8052000a5000686947070308e50607089000653bc8424d1c8042001a40300039c830451c40400033c8402d181000271850002a1890002d010b0006034b000b0590003407d0003c040b000e01cb0009018b000803cb000d6910001d1990001419d000351a1000391c10003d2fd0003e00eb0002032b0004006b000000ab000102eb00032bd0001331d0003a29d0001038d0001a,
0xb00420ccb00290f4b002b,
0x87ae0408710600f4b002a0d6b003a11d0006a60a81ee261280ce30fab003e514868a3510868a25090000b616a00e30ae409cf0d0508a01f40580003cb000d018b00084950002c315000264910002b311000251990001419d000351c10003d010b0006034b000b0590003407d0003c,
0xb00280ce50b90014b0007038b000c05d00038,
0xb003a0d4b00250d0b0024,
0x7103034a866700d650a900cd0006d44a81c7245280a73456a007326008e0011d0006c1a8933a4908709a03c9000083d0854523d48545371882f24708709200b30006b014b0007038b000c05d00038199000146990001e2d500023395000292d10002239100028,
0xa00d35d497ad321806a0023aa012e0d4509204d4856931f0056000ad0006e91a821a6922845ae7408412e72082f2671081d22708709200b30006b942a01ae3d4854531ec054001c4040001cc04400199000141a1000391550001515d000191610001b010b0006034b000b0590003407d0003c4950002c2d500023040b000e6c10002005d000386a10001f038b000c6910001d39500029,
0x50a900d4b001a0ccb0019014b0007038b000c05d00038,
0x50a500d4b001f0d0b001e014b0007038b000c05d00038,
0xb003d0f8b00210d4b00200d250b100cd000710ad0007005d00038038b000c014b0007,
0x1000720b30005e0ab0006f,
0xb00370d650ac00f6b00390f9000600ceb003c0ae408ef11c509800b250884014b0007038b000c05d00038010b0006034b000b0590003407d0003c,
0xb00310d250b100d650a900cd0006305d00038038b000c014b0007,
0xb00350d650ac00f6b003911d000540d2b003f0f8509400ad000750b30006207d0003c05900034034b000b010b000605d00038038b000c014b0007,
0x1000760ab00074,
0x1000770a5000731d00460008cb0017088b0016087000691ac03400068b001306700057,
0x100031084b001508300078,
0xb001206300079,
0x1000320650007a06300079]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0114 : runProof (geometry 9 ⟨2,0,1,1,4⟩ data0114 wits0114)
    .empty 1 track0114 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0115 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x4,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0xc0000000123,
0x180000000123,
0x300000000123,
0x600000000123,
0x18000000000133,
0x30000000000133,
0x60000000000133,
0xa0000000000133,
0xc0000000000133,
0x181e000000000000102,
0x281e000000000000102,
0x301e000000000000102,
0x8000180e000000000000102,
0x8000280e000000000000102,
0x8040200e000000000000102,
0x201816000000000000102,
0x401816000000000000102,
0x80001816000000000000102,
0x202816000000000000102,
0x80002816000000000000102,
0x80401016000000000000102,
0x80203006000000000000102,
0x80601006000000000000102,
0x381a000000000000102,
0x20181a000000000000102,
0x40181a000000000000102,
0x8000181a000000000000102,
0x20281a000000000000102,
0x8020081a000000000000102,
0x8040081a000000000000102,
0x20301a000000000000102,
0x40301a000000000000102,
0x60280a000000000000102,
0x8040280a000000000000102,
0x8060080a000000000000102,
0x20181c000000000000102,
0x40181c000000000000102,
0x8000181c000000000000102,
0x20281c000000000000102,
0x8000281c000000000000102,
0x20301c000000000000102,
0x40301c000000000000102,
0x60201c000000000000102,
0x8040300c000000000000102,
0x203814000000000000102,
0x80003814000000000000102,
0x80201814000000000000102,
0x203818000000000000102,
0x403818000000000000102,
0x601818000000000000102,
0x600080600002000000000000006,
0xa00080003004000000000000006,
0xc00080000818000000000000006,
0xe00080000806000000000000006,
0x1200000402808000000000000006,
0x1400000401014000000000000006,
0x160000040100a000000000000006,
0x1800000202012000000000000006,
0x1a0000020200c000000000000006,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x20000000000000000000201000000647,
0x4000000000000000000040201000000647]

set_option maxRecDepth 50000 in
def wits0115 : List Nat := [0x3043160103,
0x1801505483210,
0x2843170102,
0x1801306483210]

set_option maxRecDepth 50000 in
def track0115 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x83e182a8600082c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x842482a86000838860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x844882a86000848860080,
0x856902c86001048860080,
0x868a03086002048860080,
0x968a03086002048860080,
0x87ac03886004048860080,
0x97ac03886004048860080,
0x98f804886008068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0007,
0x100001010b0007,
0xa00014b0008,
0x100005014b0008,
0xc00018b0009,
0x100007018b0009,
0xe0001cb000a,
0x10000b01cb000a,
0x70102006b0000022b000b,
0x7010400ab0001022b000b,
0x7010600ab0001006b0000022b000b,
0x7010800eb0002022b000b,
0x7010a00eb0002006b0000022b000b,
0x7010c00eb000200ab0001022b000b,
0x7010e00eb000200ab0001006b0000022b000b,
0x1a00034b000c,
0x100002034b000c,
0x81a13295000182cd0001d034b000c,
0x1c00038b000d,
0x100006038b000d,
0x81c232950001830d0001f038b000d,
0x1e0003cb000e,
0x10000803cb000e,
0x81e432950001838d0002103cb000e,
0x2000040b000f,
0x10000c040b000f,
0x820832950001848d00023040b000f,
0x2200044b0010,
0xb004c038b000d,
0xb004d038b000d,
0xb004e03cb000e,
0xb004f03cb000e,
0xb0050040b000f,
0xb0051040b000f,
0xc000018900037185000341590001e1550001c054b000503cb000e018b0009006b000000eb0002032b0004,
0xc0001a88b0006054b0005044b001001cb000a018b0009014b0008010b0007006b000000ab000100eb0002022b000b02eb0003032b0004,
0xc000218900037181000311590001e1550001c054b0005040b000f01cb000a006b000000ab000102eb0003,
0xc0003a88b0006054b0005044b001001cb000a018b0009014b0008010b0007006b000000ab000100eb0002022b000b02eb0003032b0004,
0x10003805cb0011,
0x2c0005900042,
0x10000305900042,
0x82c1529d000172cd0001d05900042,
0x82c162a1000142d10002c05900042,
0x10003a060b0012,
0x2e0005d00047,
0x82e2529d0001730d0001f05d00047,
0x82e262a1000143110002f05d00047,
0x100039080b001505d00047,
0x3e0007d0004b,
0x10000407d0004b,
0x83e192ad000192cd0001d07d0004b,
0x83e1a2b1000152d10002c07d0004b,
0x83e1d2bd0001a2dd0004507d0004b,
0x83e1e2c1000162e10004607d0004b,
0xa01e319d000431990001b1c10004c,
0x80fa190e80de170c80b21a08709e0908709a0708709200b2058001f6a00ed63c840eda0e823e35bc842cd61c82ee561481ce359c830c559481ec360c80ae158c80cc1608708e0588708c049c8328568c7050106a5040b01cb000a018b0009014b00081790002b18900037044b0010a170005205d00047038b000d03cb000e4950003648d0002300ab0001032b000400eb0002006b00000590004229d00017,
0x80b6178c80d418087096078870940014b0008018b0009,
0xa019e90098f9e21006600262a006d0cc508607008591e1f4058000b10005480e82363816a01635008569e1f0056000ad0005343c8406d41c8306541481c6340c80a61408708601a80320068c7050106a5040b3bc8424d39c830451cc044004bc8448d49c832854c08448e4a0832861590001e15d000201790002b1850003418900037010b0007034b000c0590004207d0004b6c10002a30100051044b00101990001b19d000431c10004c31d00049038b000d39500033014b000838d000212c1000162a100014491000352bd0001a29d0001748d0002300ab0001032b000400eb0002006b000005d00047,
0xa00dd5fc97add21806a0023aa01230d4509204fc8569d1f0056000ac709a090a821a291280fa371481d2371081d2270c80b2170870920916a01a31ec0540017d0002e189000371990001b19d000431c10004c010b0007034b000c0590004207d0004b2fd00050040b000f01cb000a038b000d69100024014b0008,
0x97d5e23ea00ad802a015e53c868ad214068000d0508a07008591e1f4058000b1000564008545e3fc8545d1ec054000a9000551a4030001a80320068c705016947050306a5040b33c8402d1c8042003bc8424d39c830453c08424e3a0830461cc044004bc8448d49c832851790002b18100031189000371590001e16100022010b0007034b000c0590004207d0004b6c10002a301000512fd000502bd0001a29d0001748d000232c1000162a1000143910003238d0002131d0004902eb000300ab0001032b000400eb0002006b000005d00047,
0xa00bd57c968bd23c07c00216a014e0f8509404fc8569d1f0056000ac709c098a821c27c08434e99280fc37a08314679481f4379081f4278c80d417887094068c70501694705031e80520018100031189000371550001c1590001e16100022010b0007034b000c0590004207d0004b2fd00050040b000f6c10002a01cb000a6a10002603cb000e69100024018b000902eb000300ab0001,
0x96b3e21aa00cd782a013e5bc87acd23807a000f4508c07008591e1f4058001e8052001790002b17d0002e1890003715d0002016100022010b0007034b000c0590004207d0004b6c10002a30100051,
0x9667d212a018347ea007d89488f8326008e0011c509803fc8545d1ec054000a9000580b300059996a01c33808523e37c8523d1e8052000a5000574bc8448d1a40300049c832856947050306a5040b1c40400033c8402d3408402e1c8042003bc8424d39c830451990001b19d000431a1000481c10004c185000341890003749500036010b0007034b000c0590004207d0004b2fd00050301000512bd0001a29d0001738d000212c1000163210004a31d0004902eb000300ab0001032b000400eb0002006b000005d0004748d00023,
0x56000ac709e01f2a016ea0a821e28408476ea1280fe38208316672082f26814823638108236271081d2280d00054808709607087092041081c6241481c6340c80a61408708601550001c16100022040b000f01cb000aa170005205d000476a100026044b0010038b000d691000243950003338d00021014b000839100032,
0xa01938d498f9321006600262a006d0cc508604d4856931f0056001f4058001990001b1a1000481790002b1850003418900037010b0007034b000c0590004207d0004b495000362d50002d,
0x50a500d4b001e0d0b001d014b0008038b000d05d00047,
0xb001f0fa50c900d650a900cd0005d018b000903cb000e014b0008038b000d05d00047,
0x9667034870c303c870a500ce0660044a83e78212a019346a808798d49579346e82c7d1f2a006d47ea007d89488f8326008e0011d0005e0af0005c6d4859131f4058000b10005b4408406e43c8406d4208306642c8406941c830654288406841081c6240c80a61408708601a40300068c70501694705031c4040001c8042003a9000093ac842493bc8424d39c830453c08424e3a08304607d0004b1990001b1a100048010b0007059000421790002b1850003418900037495000362d50002d3210004a31d00049038b000d39100032014b000838d000212c1000162a1000142bd0001a29d000172ad0001902eb000300ab0001,
0xb00320d686ba10ce50d8088c98f8111e08e000ae409cf50c868a10fab004890e823a3514868a30d0508a0916a01a31ec054001a4030001c804200018b000903cb000e48d000231c10004c19d000431990001b044b0010315000304950003607d0004b05900042034b000c010b000730d0001f,
0x50d8011e88fa10cc70b5070c96b210d606a0021aa005d261000607ca831547da81f567e28435e90e823a3802a015e514868a350c868a1214068000d0508a07008591e6e0859166d8859143fc8545d3bc8424d39c83045916a01a31ec054001a4030001c804200018b000903cb000e30d0001f17d0002e1850003418900037044b00101590001e16100022495000363150003048d00023010b0007034b000c0590004207d0004b6c10002a301000516a1000262e100046699000252d9000441c10004c19d000431990001b2fd000502bd0001a29d0001738d00021,
0x869a00d070f688890001311e08e00,
0x88fa011c70f60509000100d206800216a005d2610006280a8436882a8316c83a81f6e0f6b004b21806a00842a016e0d4509201f0056000ac709a090a821a27408412e91280fa37388412c72082f2671481d237288412871882f2471081d2270c80b21708709200b300061916a01a33fc8545d1ec054000a90005f1a40300068c70501694705031c8042003bc8424d39c8304508cb001917d0002e185000341890003703cb000e1550001c16100022010b0007034b000c0590004207d0004b040b000f6c10002a01cb000a6b90002905d000476a100026038b000d6a9000276990002569100024014b00081990001b19d000431c10004c2fd000502bd0001a29d0001738d0002102eb000300ab0001,
0x9667d212a018347ea007d89488f8326008e0011c509803fc8545d1ec054001e8052001990001b19d000431a1000481c10004c185000341890003749500036010b0007034b000c0590004207d0004b2fd00050,
0x70b4078a80d410ce50b8078e98fc111e08e0058c87ac10d6b004a98e823c359487ac30f4508c0996a01c31e8052001c404000018b0009014b0008038b000d05d000471c10004c1a10004819d000431990001b044b0010395000334950003607d0004b05900042034b000c010b000738d0002148d00023,
0xb003c11e88fc10d250b4078c97d410fa07c0023ea003d2610006598e823c30d6b004a59487ac358c87ac123807a000ae409af0f4508c037c8523d33c8402d996a01c31e8052001c404000014b0008038b000d05d0004738d00021181000311850003418900037044b0010495000363950003348d00023010b0007034b000c0590004207d0004b1c10004c1a10004819d000431990001b2fd000502bd0001a31d00049,
0x87bc00f4b003f0ce50b808890001311e08e00788709400d2b00490f8509400ac709c0014b0008038b000d05d0004707d0004b05900042034b000c010b0007,
0x88fc011c70f68589000120f607a0023aa003d2610006782a82f6c83a81d6e0d2b004923c07c00842a016e0f8509401f0056000ac709c098a821c27c08434e99280fc37b88434c7a08314679481f437988314479081f4278c80d41788709400b3000660ab00064996a01c337c8523d1e8052000a50006308b0005a3bc8424d1c8042001a40300039c8304568c705016947050306a5040b1c40400033c8402d18100031185000341890003705d00047038b000d1550001c16100022010b0007034b000c0590004207d0004b040b000f6c10002a01cb000a6b9000296a10002603cb000e6990002569100024018b00091990001b19d000431a1000481c10004c2fd000502bd0001a31d0004902eb000300ab0001032b000400eb0002006b000029d0001738d00021,
0x10003d088b0017,
0x1000680810003b08500069,
0x97d5e23ea00a3802a015e514868a3214068000d0508a04008545e1ec054001a4030001ac03400068b00140670006a1c8042003c08424e3a0830461f4058007008591e1990001b19d000431c10004c1590001e161000224950003631500030010b0007034b000c0590004207d0004b301000516c10002a2c1000162a10001439100032,
0x97ae023aa011e5090000f214068001590001e15d0002016100022,
0x968e0216a011e5890001123807a000f470f640d30006c81a823668228476e11eb004521006600842a016e0cc508601f0056000ac708e060a820e24408406e61280ee34208306641481c6341081c6240c80a61408708600ab0006b616a00e37008591e1f4058001ac03400068b00140670006a3c08424e3a0830461d0046001590001e15d0002016100022044b00101550001c010b0007034b000c0590004207d0004b040b000f01cb000a3210004a038b000d3950003339100032014b000838d000211990001b19d000431c10004c6c10002a301000512c1000162a100014,
0x50c300f8b002e0f4b002d0ce50d80018b000903cb000e,
0x50d300f4b002c018b000903cb000e,
0xb002a0fa50ca00d2b00440d50006f11d0006e018b000903cb000e,
0x710710fa50c880d650a900cd0007044e8407946e82e7d47ea007d26008e0011d0006e0b30006d08cb00193fc8545d3bc8424d39c830453ec854593ac84249022b000b018b000903cb000e014b0008038b000d05d0004718500034189000372ed0004e2ad0001938d000212fd000502bd0001a29d00017,
0xa00d35d497ad321806a0023aa012e0d4509204d4856931f0056000ad000713d4854531ec054001ac03400068b00140670006a1c4040001d0046007408412e72082f2671081d22708709200b30006d08cb00191990001b1a1000481550001c15d0002016100022010b0007034b000c0590004207d0004b495000362d50002d395000336c10002a6a10002605d0004769100024038b000d,
0x50a500d4b001b0d0b001a014b0008038b000d05d00047,
0x710710fa50c900d650a900cd0007344e956f164e81af361481ee351481ca360c80ae158c80cc150c80aa1608708e0588708c0508708a00ae056001f2a016e8408436e820831668108236241081c6280870960408708600ab000727408412e72082f2671081d22708709200b30006d656a00f31d00460008cb00191ac03400068b00140670006a022b000b018b000903cb000e014b0008038b000d05d00047034b000c4950003648d000231550001c16100022044b0010391000326c10002a6a100026691000241990001b,
0xa005d2140680026098fa00d050ca050870ca00f870da03fc8545d3bc8424d39c8304517d0002e1850003418900037018b000903cb000e2fd000502bd0001a29d0001738d00021,
0xa006d1f49599389488f8326008e008d6a019311c50d8043c8666d210066000cd000750f6b004b21806a000d4509204d4856931f0056000ac709a090a821a291280fa371480b2371081d2270870920916a01a30b3000611ec054001a4030001c40400033c8402d1c8042003bc8424d39c8304568c707016947070308e50607089000741790002b1850003418900037495000361990001b1a100048018b000903cb000e010b0007034b000c0590004207d0004b2d50002d040b000f01cb000a014b0008038b000d6910002419d000431c10004c032b000400eb000202eb000300ab0001006b00002bd0001a29d0001738d0002131d00049,
0x9667034870c303c870a5044a83e780ce0660046a80879212a019346e82c7d8d4957931f2a006d47ea007d89488f8326008e0011d0005e0af0005c6d4859131f4058001a4030001c4040001c8042006947070308e5060708900074428840683a90000942c840693ac8424943c8406d41c8306540c80a61408708600ab000763bc8424d39c8304507d0004b010b00071990001b1a100048059000421790002b1850003418900037495000362d50002d2bd0001a29d0001738d0002131d00049014b00082ad00019032b000400eb000202eb000300ab0001006b0000,
0x56001f2a016e0ac709e08408436ea0a821e27408412e82083166a1280fe372082f26810823628148236371081d228087096080d00054708709200b30007741481c6341081c6240c80a61408708600ab0007668c7070108e506070890007402eb000300ab0001006b000007d0004b00eb000238d00021014b0008391000323950003369100024038b000d044b00106a10002605d00047a170005201cb000a6c10002a040b000f161000221550001c,
0x956b31f2a014e556a00b3514868a3214068007c087d4e23c07c000d0b00400f650d200f8710711a4030001ac03400068b00140670006a1c8042003c08424e3a0830461550001c1590001e161000221990001b49500036315000306c10002a018b000903cb000e022b000b2c1000162a10001439100032,
0xa012e1f0956d359487ac323807a005d6a00d30f450ac074086b2e21806a000d50007944e8427946e82e7d1d00460047ea007d08c707030ceb004626008e00697000640ae408ef11c509800b2508843fc8545d3d4854531ec054001a4030001ac03400068b00140670006a1c4040003408402e1c8042003bc8424d39c830451e8052003548523337c8523d33c8402d36c852390a50007832c840291550001c15d000201610002249500036395000331990001b1a100048014b0008038b000d05d000476c10002a185000341890003700eb0002032b0004010b0007034b000c0590004207d0004b2fd000502d50002d2ed0004e2ad0001930d0001f2bd0001a31d000493150003029d0001738d000212c1000163210004a,
0xa00c321896b3e1d004600782a013e08c7070159487ac323807a0068f000660f4508c07008591e1f4058001c4040001e8052003808523e3408402e1990001b19d000431a1000481c10004c15d000201610002200eb00024950003639500033010b0007034b000c0590004207d0004b6c10002a301000512c1000163210004a,
0x50a500d4b00380d0b0036014b0008038b000d05d00047,
0xb00430f4b00370f871071022b000b,
0xb00350fab00430d250a500f450ad00d50007d44e8427946e8307d47ea007d26008e0011d0007c37c8523d33c8402d36c8523932c840290b30007b0ab0007a0a5000781ac03400068b00140670006a014b0008038b000d05d0004718500034189000372ed0004e2ad0001930d0001f2fd000502bd0001a31d00049,
0xb003b0f650d100fa50c900d650a880cd0007e08a5060308c7070369680d4379680fc3990823c259081ec2988709c0588708c0996a01c31e8052001c40400079081f42788709400b30007b0a5000781ac03400068b00140670006a0ab0007a018b000903cb000e014b0008038b000d05d00047054b000507d0004b006b000000eb0002032b000401cb000a044b001049100035691000241c10004c1a10004819d000431990001b,
0x88fc011c70f64589000120f607a0023aa003d2610006798a821c299280fc379480d436947070308e0460081a81d661d2a00b38228416e0d2b004923c07c00554968b3216a014e842a016e0f8509404d4856931f0056000ad0007f7c08434e7a08314679081f42788709400b30007b0ab0007a996a01c337c8523d354852331e8052000a5000781c8042001a4030001ac03400068b00140670006a1c40400033c8402d181000311850003418900037040b000f01cb000a018b000900eb0002032b0004038b000d1990001b1550001c1590001e16100022010b0007034b000c0590004207d0004b495000362d50002d6c10002a6a10002603cb000e6910002419d000431a1000481c10004c2fd00050315000302bd0001a31d00049,
0xa011e210966e023807a00588710c00f4b00331590001e15d0002016100022,
0x87ae0408710600f4b00310d6b004411d00081214068005090000f,
0x10006c4090000a210066000cd00082,
0x10008360a81ee261280ce30fab0048514868a3510868a2616a00e30ae409cf0d0508a07008591e1f40580003cb000e018b00094950003631500030491000353110002f1990001b19d000431c10004c010b0007034b000c0590004207d0004b6c10002a30100051,
0x10003f7e087d56214068006e081b160f8b002e0d0b002b6d870f141a4030001c4040001cc044001ec054003e0854563a083046930845aa910823a2908709a051081ca2508708a0088b00177308412a71081d22708709200b3000841d00460008cb0018087000801ac03400068b00140670006a19d00043034b000c6a1000266b10002869100024038b000d49100035044b00102e1000462a10001439100032,
0x81f526d081b127d2835567c870b506c870b107e30003f0d6b0044214068001a403000068b00140670006a1c40400008cb00181cc04400088b0017087000801ec054003e0854563a08304603cb000e034b000c6910002419d000432e1000462a10001439100032,
0x81ad35d6a00d359487ac35cc80cd121806a004cc808910f4b00295c870ad00d4b00284c870a900d30008611d000851c404000930845aa910823a2908709a051081ca2508708a0088b00177308412a71081d22708709200b3000841d00460008cb0018087000801ac03400068b00140670006a034b000c1990001b1a1000484950003639500033018b0009010b000748d000236b10002869100024038b000d49100035044b0010,
0x50c0b0f8b00300f4b002f0d250b100d650a900cd000870b3000841d00460008cb0018087000801ac03400068b00140670006a006b000000eb0002032b0004014b0008038b000d05d00047,
0xa00d35d497ad321806a0023aa012e0d4509204d4856931f0056000ad000887408412e72082f2671081d22708709200b3000841ac03400068b00140670006a1c4040001d00460008cb0018087000801ec054003d4854531990001b1a1000481550001c15d0002016100022010b0007034b000c0590004207d0004b495000362d50002d6c10002a05d000476a100026038b000d6910002439500033,
0x9667545f0003e212a018e148902579a0933c68c09338e3e6a00571aaa00531c4040001cc04400088b00171d00460008cb001807d0004b1550001c1590001e15d000206c10002a1990001b1a100048,
0x956b956f000401f2a01469b0943ca150906ab148902ab1caa00a3536a00ab1f4959567e30003f93096baa21b0008a99097bc223aa003d7a087d4679087d4223c07c00530868aa52c868a90f850b40514868a3214068001a4030001ac03400068b00140670006a1c4040003308402a1cc044004ac844891d00460008cb00181ec054003d4854533dc8545539c830453e0854563a0830461e80520037c8523d33c8402d35c8523536c8523932c8402926008e0089088f828b088f8a11c509800a5000894b08448a088b0017087000800590004205d000471550001c1590001e161000221c10004c1990001b19d000431810003118500034189000376a1000266910002439100032014b0008038b000d49500036315000302b100015491000356b10002807d0004b034b000c010b00072ed0004e2ad0001930d0001f2dd0004531d000492fd000502bd0001a2e1000462a10001429d0001738d000212d50002d3950003348d000233110002f,
0x956d31f2a012e5d6a00d323807a0074086b2e21806a000f4b00420d4b004159481ec358c80cc158870ac01550001c15d00020161000221990001b1a1000486c10002a4950003603cb000e48d00023018b0009,
0xb00400d650ac00f6b00430f90008c0d30008b0ceb00460ae408ef11c509800b2508840a5000893d4854531ec054001ac03400068b00140670006a1c4040003408402e1d00460008cb001808700080014b0008038b000d05d00047010b0007034b000c0590004207d0004b395000332d50002d2c1000163210004a,
0xb001c0d250b100d650a900cd0007305d00047038b000d014b0008,
0x10008e0b2058001f6a00e361481ee351481ca360c80ae158c80cc150c80aa1608708e0588708c0508708a01990001b19d000431c10004c03cb000e038b000d49500036014b0008018b000948d00023,
0x87ae0508710a00f4b002640870860,
0xa012e1ec954d259087ac223807a005d280cd30f4b00275d6a00d30fab004721806a000d5000907408412e72081d2671870f240d30006c60a820e261280ee311eb004521006600616a00e30cc508607008591e1f4058001c40400041081c6241481c6340c80a61408708601f0056004d0856924d4856930ad0008f1ac03400068b00141550001c15d00020161000224910003539100032018b00091990001b1a1000486c10002a038b000d6a100026040b000f01cb000a19d000431c10004c010b0007034b000c0590004207d0004b301000512d50002d495000362d10002c3950003338d00021014b0008,
0x50e0711cb00240f4b00230ce50b100d650a50006b000000ab000102eb0003014b0008038b000d05d00047,
0xa003d37c8083d23807a0026008e0023c07c0037882a3c35882e340f4b002011cb00220f8b002136870c3834870c30181000311850003418900037010b0007054b000505d000472d900044,
0x88f9011cb00256c870d100fab00470d470b908ca847988ea8239a8f300041210066000cd000930d3000928208316672082f268108236271081d2280870960708709200b3000914f08569a4e8856984c90000e1f0056000ad0008f41081c62408708601a4030001ac03400068b00140670006a33c8402d1cc044004a90000d4b08448a088b00171d00460008cb0018087000800ab0008d044b00101a1000481c10004c05d000476a100026038b000d691000242f10004f2e90004d391000322b100015491000352bd0001a31d00049,
0xb004311cb00380f4b00370f850b500ce50b100d650a48014b0008038b000d05d00047,
0xb00430f4b00340f8b003511d0007c,
0xb00430f8b003a0f4b003911c50b900d650a900cd0009605d00047038b000d014b0008,
0x1000970d300095,
0x9593e1f6a00c3782a013e74086b2e21806a0023807a000d4b003e0f4b003f59481ec358c80cc158870ac01990001b19d000431a1000481c10004c15d00020161000226c10002a4950003603cb000e48d00023018b0009,
0xb003d0d650ac00f6b004311d000991c4040001e8052003808523e3408402e0b30007b014b0008038b000d05d00047301000512c1000163210004a,
0x968b956f00040216a014e1489029b9b0943ca7c09434e4f6a009b1caa00931a4030001c4040001e80520036c8523932c840297a0831461f0056004d4856934ec856994ac844894f08569a210066008b088f8a4b08448a088b001799097bc223aa003d26008e0023c07c0037c8523d33c8402d89088f8211c50b800cd0009a0d2b00490f8509400ad000981d00460008cb00180870008079081f42788709400b30007b0a5000941ac03400068b00140670006a0ab0008d0590004205d000471550001c1590001e161000226c10002a1a1000481990001b6910002403cb000e49100035038b000d014b000807d0004b034b000c010b00072fd000502bd0001a31d000491890003718500034181000312b1000156b1000282f10004f2ed0004e2ad0001948d000232d50002d495000366a10002630d0001f,
0x9547545f0003e1eea018e148902679a0933c68c09338e426a00671aaa00631f49599a8f30004182096b6621b0009b99097bc223aa003d8b088f8a89088f8226008e0011c50b8041c866654208666641486663210066000cd0009a0d2b004923c07c004f08569a0f8509401f0056000ad000987a08314679081f42788709400b30007b35c8523537c8523d1e8052000a5000940ab0008d1d0046004b08448a1cc0440008cb0018088b00170870008033c8402d1a40300039c830453a0830461ac03400068b00140670006a07d0004b1550001c1590001e15d000206c10002a1c10004c1990001b19d000431a1000481810003118500034189000376b1000286910002449100035014b0008038b000d05d0004731d000493210004a39500033315000302f10004f010b0007034b000c059000426a10002603cb000e2dd000452fd000502b1000152bd0001a2a1000143910003229d0001738d00021,
0x10003b084b00160830009c,
0xb00130630009d,
0x10003c0650009e0630009d]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0115 : runProof (geometry 9 ⟨2,0,1,1,5⟩ data0115 wits0115)
    .empty 1 track0115 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0213 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0x3c0000000023,
0x5c0000000023,
0x1c0000000123,
0x380000000123,
0x700000000123,
0x18000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xa0000000000133,
0xc0000000000133,
0x1e000000000000102,
0x200e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x816000000000000102,
0x1016000000000000102,
0x2016000000000000102,
0x200016000000000000102,
0x80000016000000000000102,
0x1806000000000000102,
0x2806000000000000102,
0x3006000000000000102,
0x201006000000000000102,
0x401006000000000000102,
0x80001006000000000000102,
0x202006000000000000102,
0x80002006000000000000102,
0x81a000000000000102,
0x201a000000000000102,
0x40001a000000000000102,
0x280a000000000000102,
0x40080a000000000000102,
0x8000080a000000000000102,
0x20200a000000000000102,
0x40200a000000000000102,
0x2812000000000000102,
0x200812000000000000102,
0x201012000000000000102,
0x202012000000000000102,
0x402012000000000000102,
0x600012000000000000102,
0x81c000000000000102,
0x101c000000000000102,
0x201c000000000000102,
0x280c000000000000102,
0x300c000000000000102,
0x40100c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x2814000000000000102,
0x80000814000000000000102,
0x3014000000000000102,
0x201014000000000000102,
0x80001014000000000000102,
0x202014000000000000102,
0x80002014000000000000102,
0x1818000000000000102,
0x2818000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x401018000000000000102,
0x202018000000000000102,
0x402018000000000000102,
0x401810000000000000102,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits0213 : List Nat := []

set_option maxRecDepth 50000 in
def track0213 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x868a03086002048860080,
0x87ac03886004048860080,
0x86b203086002068860100,
0x87d403886004068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x7040300ab000102eb0003,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100003014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x10000701cb0009,
0x70102006b0000022b000a,
0x7010600ab0001006b0000022b000a,
0x7010800eb0002022b000a,
0x7010a00eb0002006b0000022b000a,
0x7010c00eb000200ab0001022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0x100002034b000b,
0x81a13295000102cd00013034b000b,
0x100004038b000c,
0x81c232950001030d00015038b000c,
0x10000603cb000d,
0x81e432950001038d0001703cb000d,
0x100008040b000e,
0x820832950001048d00019040b000e,
0xb0053038b000c,
0xb0054038b000c,
0xb005503cb000d,
0xb005603cb000d,
0xb0057040b000e,
0xb0058040b000e,
0x10002a060b0012,
0x10002e05f00028,
0x2c000590002f,
0x82c162a10000d2d1000200590002f,
0x10002c064b0013,
0x1000320630002a,
0x2e0005d00033,
0x82e262a10000d3110002205d00033,
0x100029080b001505d00033,
0x3e0007d00036,
0x83e1a2b10000e2d10002007d00036,
0x83e1e2c10000f2e10003107d00036,
0x5100b11cb001f0f8b001e0d4b001d0b0b001c006b000000eb0002032b0004,
0x5100b11cb002a0f8b00290d250a50006b000000eb0002032b0004014b0007038b000c05d00033,
0x50e070d0b002711cb002c0f4b002b006b000000ab000102eb0003,
0xb00210b30003b0d250a500d50003c0ad0003a014b0007038b000c05d00033,
0x510090f8b003111cb00320ce50a90044b000f00eb0002014b0007038b000c05d00033,
0x50c840ccb00300f8b00340d70003e0ae409cf068b00140670002c018b000803cb000d010b0006034b000b0590002f07d00036,
0x50c840ccb00360f8b003a018b000803cb000d,
0xb002e0d650a900ccb002d0ae056001f2a012e23807a000f5000407408412e72082f2671081d22708709200b30003f1ec054000a90003d068b00140670002c014b0007038b000c05d000331550001215d00016161000186c10001f6a10001b6910001a,
0x88f8188e87dc111cb00420f8b00410d686b3e782a013e23807a007008591e0ae508440f4508c058c704c10670002c48d0001915d00016161000186c10001f30100039010b0006034b000b07d000360590002f00ab0001,
0xb00450ce50b8011e88fc178c80d41788709400b30004258c704c13808523e3408402e98e823c3996a01c31e8052001c404000594704c30670002c014b0007038b000c05d00033018b000802eb000300ab0001044b000f1c1000371a10003419d0003019900011301000392c10000f32100035,
0xb004f0d250b400fa87dc188c88f810b24096f0ae408ef11c509800a90004398e823c3996a01c31e8052000a50004168c7070108e5060758c704c1594704c30670002c1c404000014b0007038b000c05d0003348d00019010b0006034b000b0590002f07d00036044b000f1990001119d000301a1000341c10003700eb0002006b000000ab000102eb0003,
0x868e30d0b0027616a00e30d70003b1f405800594704c31ac03400068b00140670002c41481c6340c80a61408708601990001119d000301c10003739500025038b000c38d00017014b000702eb000300ab0001,
0x40bcf0d4b00220d0b00210ccb00200b30004505d00033038b000c014b0007,
0x50c050f8b002f0ccb002d0ae056001f2a012e7408412e72082f2623807a0071081d220f500040708709200b30003f1ec054000a9000460670002c1d00460008cb001b08b0004403cb000d00ab00011550001215d00016161000186c10001f05d000336a10001b038b000c6910001a,
0xa013e78096b3e23807a0021aa00c37008591e0f4508c01f405800594704c31ac03400068b00140670002c1e80520015d00016161000181990001119d000301a1000341c1000376c10001f30100039010b0006034b000b0590002f07d0003602eb000300ab0001,
0xb00430ce50a840d250a440670002c0b3000483808523e3408402e0a5000471d00460008cb001b08b000441c404000014b0007038b000c301000392c10000f32100035,
0x50b100d0b00460ccb00440d7000490b3000483808523e3408402e0a5000471d00460008cb001b08b000441c404000014b0007038b000c05d00033301000392c10000f32100035,
0xb004b0ce50a840d250a440670002c0b3000483808523e3408402e1d00460008cb001b08b000441c4040000ae408ef0a90004a0a500047014b0007038b000c07d000360590002f034b000b010b0006301000392c10000f32100035,
0x50c840ccb004c0f8b00510d70004b0ae408ef0a90004a0b3000483808523e0a5000471d00460008cb001b08b000440670002c1c4040003408402e018b000803cb000d010b0006034b000b0590002f07d00036301000392c10000f32100035,
0x10002d088b0019,
0x5100311cb002a0f8b00290d50003c0d2868e00ad0003a40870860588704c0088b001760a81ce261280ae3616a00e31f4058001ac03400068b00141d00460008cb00180830004c0850004d594704c3590704c20670002c006b000002eb0003038b000c00ab0001014b00071c10003719d0003019900011,
0x510030f8b00310d4b003011cb00320ce866e0508708a00ae508280a90004e588704c060a81ce261280ae3616a00e31f4058001ac03400068b00141d00460008cb00180830004c0850004d594704c3590704c20670002c006b0000010b0006034b000b0590002f02eb0003038b000c00ab0001014b00071c10003719d0003019900011,
0x941281c6a00c37090000b21806a00594704c31ac03400068b00140670002c1d00460008cb00180830004c0850004d1f4058001e80520072a82f2c73a81d2e7428533e782a013e23807a000f4508c00a50004f7008591e6a90001c1990001119d000301a1000341c1000376b90001e05d000336c10001f038b000c301000391610001815d0001607d000360590002f034b000b010b000602eb000300ab0001,
0x10000950a866e00d0b003f0ccb003e0d7000500aa508840ae508440a50004f60a81ce261280ae3616a00e31f405800588704c0590704c2594704c31ac03400068b00140670002c1d00460008cb00180830004c0850004d010b0006034b000b07d00036038b000c014b00071990001119d000301c10003702eb000300ab0001,
0x50e0511cb00240f4b00230d0b00210ad0003a068b00140670002c088b00170830004c0850004d0b300051040b000e00ab0001,
0x906db152a01265f0856da5d4856d31f005600594704c31c8042001cc044005b0844ca088b00170830004c590704c272082f2671081d22708709201ec054003d4854533f08545a3b08424a23807a000f5000400a9000520b3000510850004d0670002c1550001215d00016161000181c1000372f1000382b10000e391000242d500021395000256a10001b05d000336910001a038b000c02eb000300ab0001,
0x50c050f8b002f0ccb002d0f5000400a9000520b3000510850004d0670002c03cb000d00ab0001,
0xa00db21806a005f5000530d4509200ad000540a9000521ac03400068b00140670002c1a100034010b0006034b000b0590002f07d00036,
0x9043714ea01ca366a00379b088fca26008e0023807a0011cb00480f4b00471c8042001cc044005b0844ca088b0017590704c20670002c3b08424a1d00460008cb00180830004c1e80520035485233360852360a5000557b08434a79081f42788709400b3000510850004d155000121590001419d000301a1000346b10001d6910001a03cb000d2e100031321000352d500021315000232b10000e3910002402eb0003,
0xb00450ce50a0911e50e440d10005623c07c000f850940088b00170830004c0850004d0b3000510a500055038b000c05d0003300eb000201cb0009040b000e010b0006034b000b0590002f07d00036,
0x50a0b0d0b003c0ccb003b0af000570b3000510a50005505d00033006b000000eb0002032b0004,
0x50e050d0b00460acb003d11cb004a0f4b00490d700058088b00170830004c0850004d0b300051040b000e00ab0001,
0xb004f0d250a0b0fa50c840670002c0850004d0b3000510ae408ef0a9000590a50005505d00033006b000000eb0002032b0004018b000803cb000d07d000360590002f034b000b010b0006,
0x9043714ea01ca366a00379b087dca23c07c0023807a000f8b004e0f4b004d1c8042001cc044005b0844ca590704c20670002c3b08424a1d00460008cb00180b3000511e80520035485233360852360ae408ef26008e008b088f8a11c509800a9000590a5000554b08448a088b00170830004c0850004d155000121590001419d000301a1000342b10000e491000266b10001d07d000360590002f034b000b010b00062e100031321000352d500021315000233910002402eb0003,
0xb00510d70005a0fa50c840cd0005b0ae408ef0a9000590a5000550b3000510850004d0670002c018b000803cb000d010b0006034b000b0590002f07d00036,
0x30000610005c,
0x830462a10000d391000240610005c,
0xb001005d000330590002f0610005c,
0xb001105d000330590002f0610005c,
0x705800670005f06b00060,
0x705820670005f02eb000306b00060,
0x7050302eb000300ab000106b00060,
0x705830670005f02eb000300ab000106b00060,
0xb001a08e5100508640daf11cb002a0f8b00290f4b0028044b000f00ab0001018b000803cb000d0610005c,
0x10002b084b00160610005c,
0x400008100066,
0x1000650ccb00250d250a50014b0007038b000c05d0003308100066,
0x9425e40287d5e1caa01a30f8b0031802a015e914869a30ce40bcf214068003e0854560ae409cf0d0508a01ec054000a90006871486b237008591e301000391990001119d000301a50005d1c100037159000141610001889500064014b0007038b000c05d00033081000663a10005e2e100031010b0006034b000b0590002f07d0003669500063315000236c10001f,
0xa011e214068002100660023807a000d0b00270ccb00260f4b002b1590001415d0001616100018,
0x50c0b0f4b00330ccb00300f8b00340ae409cf0a90006a0d7000697008591e0610005c006b000000eb0002032b0004010b0006034b000b0590002f07d00036301000396c10001f,
0xb00400d250b400fa87dc359487ac3996a01c30ae409af0aa508840f4508c01e8052000a50006b014b0007038b000c05d00033081000668950006449500027395000251990001119d000301a1000341c1000371c500067010b0006034b000b0590002f07d000360670005f,
0x50a500d0b0021014b0007038b000c05d00033081000660b30006c,
0x40bcf0d0b00370ccb0036014b0007038b000c05d00033081000660b30006c,
0x50a900ccb002d0ae056001f2a012e23807a000f50006e1ec054000a90006d7408412e72082f2671081d2270870920014b0007038b000c05d00033081000660b30006c1550001215d00016161000186c10001f6a10001b6910001a,
0x50c0b0a8b00220ccb00350f8b00390f4b00380b30006c032b000400eb0002006b00000610005c,
0x1000700d70006f,
0x52000a500071,
0xa01c31c5000671c1000371a10003419d00030199000111e900072,
0x80dc389500064018b000899700073,
0x81fc28910006203cb000d99300074,
0x87dc00f8b00525890000a0d240b9f0ce50a840f450ac08890006198b000750b30006c014b0007038b000c05d000330a500071081000660670005f,
0x87bc00f4b0049788709408890006198b000750d7000760b30006c,
0x408ef0a50007107d000360590002f034b000b010b00060a900077,
0xb00500b30006c0d7000760af00078,
0xb00510b30006c0d7000760af00078,
0x87bc098b00075889000610f500079,
0x10000c0f90007a78b0007b]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0213 : runProof (geometry 9 ⟨2,0,2,1,3⟩ data0213 wits0213)
    .empty 1 track0213 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0214 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x4,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0x3c0000000023,
0x5c0000000023,
0x1c0000000123,
0x380000000123,
0x700000000123,
0x18000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xc0000000000133,
0x81e000000000000102,
0x101e000000000000102,
0x201e000000000000102,
0x20001e000000000000102,
0x40001e000000000000102,
0x8000001e000000000000102,
0x180e000000000000102,
0x280e000000000000102,
0x20080e000000000000102,
0x300e000000000000102,
0x20200e000000000000102,
0x1816000000000000102,
0x2816000000000000102,
0x200816000000000000102,
0x80000816000000000000102,
0x3016000000000000102,
0x201016000000000000102,
0x401016000000000000102,
0x80001016000000000000102,
0x80200016000000000000102,
0x203006000000000000102,
0x403006000000000000102,
0x80003006000000000000102,
0x601006000000000000102,
0x80201006000000000000102,
0x80401006000000000000102,
0x80202006000000000000102,
0x181a000000000000102,
0x281a000000000000102,
0x20081a000000000000102,
0x40081a000000000000102,
0x8000081a000000000000102,
0x301a000000000000102,
0x40101a000000000000102,
0x60001a000000000000102,
0x20280a000000000000102,
0x40280a000000000000102,
0x8000280a000000000000102,
0x60080a000000000000102,
0x8040080a000000000000102,
0x20300a000000000000102,
0x60200a000000000000102,
0x201812000000000000102,
0x80200812000000000000102,
0x601012000000000000102,
0x281c000000000000102,
0x20081c000000000000102,
0x40081c000000000000102,
0x8000081c000000000000102,
0x301c000000000000102,
0x20101c000000000000102,
0x40101c000000000000102,
0x8000101c000000000000102,
0x20201c000000000000102,
0x380c000000000000102,
0x8000280c000000000000102,
0x40300c000000000000102,
0x401814000000000000102,
0x80001814000000000000102,
0x202814000000000000102,
0x80002814000000000000102,
0x203014000000000000102,
0x80003014000000000000102,
0x80201014000000000000102,
0x3818000000000000102,
0x201818000000000000102,
0x401818000000000000102,
0x202818000000000000102,
0x402818000000000000102,
0x203018000000000000102,
0x403018000000000000102,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits0214 : List Nat := [0x1801303483210,
0x3849150103,
0xa46c43176102,
0x1800b03483210,
0x947441167102,
0x947443167102,
0x3845150103]

set_option maxRecDepth 50000 in
def track0214 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x83e182a8600082c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x868a03086002048860080,
0x9110128c6000168860100,
0x859102c86001068860100,
0x86b203086002068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0007,
0x100001010b0007,
0xa00014b0008,
0x100005014b0008,
0xc00018b0009,
0x100008018b0009,
0xe0001cb000a,
0x10000b01cb000a,
0x70102006b0000022b000b,
0x7010400ab0001022b000b,
0x7010600ab0001006b0000022b000b,
0x7010800eb0002022b000b,
0x7010a00eb0002006b0000022b000b,
0x7010c00eb000200ab0001022b000b,
0x7010e00eb000200ab0001006b0000022b000b,
0x1a00034b000c,
0x100002034b000c,
0x81a13295000162cd0001b034b000c,
0x1c00038b000d,
0x100006038b000d,
0x81c232950001630d0001d038b000d,
0x1e0003cb000e,
0x10000903cb000e,
0x81e432950001638d0001f03cb000e,
0x2000040b000f,
0x10000c040b000f,
0x820832950001648d00021040b000f,
0x2200044b0010,
0xb0063038b000d,
0xb0064038b000d,
0xb006503cb000e,
0xb006603cb000e,
0xb0067040b000f,
0xb0068040b000f,
0xc0000a88b0006054b0005044b001001cb000a018b0009014b0008010b0007006b000000ab000100eb0002022b000b02eb0003032b0004,
0xc000118900035185000321810002f161000201550001a054b0005038b000d014b0008006b000000eb0002032b0004,
0xc0002189000351810002f17d0002c161000201590001c1550001a054b0005040b000f03cb000e01cb000a018b0009006b000000ab000102eb0003,
0xc0003a88b0006054b0005044b001001cb000a018b0009014b0008010b0007006b000000ab000100eb0002022b000b02eb0003032b0004,
0xc0004189000351850003217d0002c15d0001e1550001a054b0005040b000f03cb000e01cb000a018b0009006b000000ab000102eb0003,
0xc0005189000351850003217d0002c15d0001e1590001c1550001a054b0005040b000f03cb000e01cb000a018b0009006b000000ab000102eb0003,
0xc000618900035185000321810002f15d0001e1550001a054b0005038b000d014b0008006b000000eb0002032b0004,
0x100038060b0013,
0x10004305f00036,
0x2c0005900044,
0x10000305900044,
0x82c1529d000152cd0001b05900044,
0x82c162a1000112d10002a05900044,
0x10003a064b0014,
0x10004906300038,
0x2e0005d0004a,
0x10000705d0004a,
0x82e2529d0001530d0001d05d0004a,
0x82e262a1000113110002d05d0004a,
0x100037080b001605d0004a,
0x3e0007d0004f,
0x10000407d0004f,
0x83e192ad000172cd0001b07d0004f,
0x83e1a2b1000122d10002a07d0004f,
0x83e1c2b9000132d90004607d0004f,
0x83e1d2bd000182dd0004707d0004f,
0x83e1e2c1000142e10004807d0004f,
0xa01e319d00045199000191c100050,
0x50b100d0b001d0ccb001c014b0008038b000d05d0004a,
0xa01152140680023807a000d0b00250f4b00260d650a90210066001c40400017d0002c1810002f18500032014b0008038b000d05d0004a,
0x50a500d4b00230d0b00220cf0005905d0004a038b000d014b0008,
0x10005a174918eb636a00eb6dc859151f4058000b10005862c840e961481ce360c80ae1608708e058c704c1594704c31ac03400068b00150670003a19d000452dd00047038b000d014b000802eb000300ab0001,
0x7a000f4b003623aa011511e50e440d650a50214068001c4040001cc0440017d0002c1810002f1850003201cb000a040b000f014b0008038b000d05d0004a,
0x955537d687bd31eea002d8d488f9326008e0079487d4323c07c0023807a0011cb00320f8b00310f4b003033c8402d9d6a01d31c404000179000291810002f1850003218900035395000311a10004b199000192bd0001831d0004d,
0x9306d1a6a019343ea006d8d488f9326008e001c40400033c8402d199000191a10004b1790002918500032189000352bd0001831d0004d,
0x9329d1aaa01634fea009d81487d6323c07c000f8b003511f0005e71486b2321806a000d50005d0d30005c210066000cc508606d4859131f4058001cc0440041481c6340c80a61408708601f0056004d4856934ec856994ac844892fd000551990001919d000451c10005017d0002c1810002f189000353150002e010b0007034b000c0590004407d0004f2d50002b2ed000522ad0001748d000214950003439500031038b000d38d0001f014b0008,
0x50b100d0b002e0ccb002a11e88fc3996a01c31e89533575ea013523807a000f470e4439a8354479a80d4579e82f6579481f4371c82f2580c80b6178c80d4170c80b218087096078870940708709200b30005f594704c31c40400069c83505068b00150670003a81ea01651f0056001cc04400014b0008038b000d05d0004a1990001919d000451a10004b1c1000501810002f18500032018b000903cb000e1790002929d0001502eb000300ab0001,
0xa009d4fc9329d210066001aaa01630ccb002781486b630d250a5021806a0079487d4323c07c000d470b100f870d146ca82d140b2859156da8091541481c6340c80a614087086017d0002c1810002f189000352fd000551990001919d000451c100050014b0008038b000d05d0004a3950003105900044699000232dd00047010b000738d0001f,
0x7a000f4b003423aa011e11f0005e214968eb0d2868eb21006600636a00eb0cc508607008591e6d4859131f4058001f0056004d4856931590001c15d0001e1610002019d00045010b0007034b000c0590004407d0004f6c100028301000562d50002b49500034,
0x96b30348710306c870b100d606a0074a83f3821aa00db76a82d3c5f4954db77a81b3e1eea012e782a013e23807a000f470e4439a8354479a81f467a282f6682282b6e7408412e8308416a7b08434a7388412c72082f2681081d6279081f427288412871882f2471081d228087096078870940708709200b3000624f49189b4349186b5b4918cb177000606dd00061842a016e4ec856994d4856931f0056000ad0005b42c8406941481c6340c80a6140870860594704c31ac034001c8042001cc044004ac844895ac844c958c704c13ac842496947070369c8350568c7070108e50607068b00150670003a07d0004f1a10004b05900044034b000c1550001a15d0001e1610002003cb000e6a10002405d0004a054b00056c1000286b1000266b900027038b000d691000226a900025699000232ed00052495000342d50002b39500031014b000838d0001f29d0001500eb000202eb000300ab0001006b0000032b00042ad0001748d00021,
0x80ec559897ac439c80c4549870c8439870e4459e82cd50f607a005de82add23aa012e5fea00dd74086b2e21806a005ec856d95cc856d10d4509201f00560058c704c10670003a1ec054003cc8545101cb000a018b000929d0001505900044054b00051550001a15d0001e1610002017d0002c189000356c100028010b0007034b000c07d0004f2cd0001b38d0001f00ab0001,
0x7a000f4b004523aa01150fa50c840d650a90210066001c4040001c80420017d0002c1810002f18500032018b000903cb000e014b0008038b000d05d0004a,
0x9305d1a6a01a33fea005d91488fa326008e002fd000551990001919d000451c10005017d0002c1850003218900035,
0x932ad1aaa015353ea00ad7d487d5323c07c001c40400033c8402d199000191a10004b179000291810002f189000352bd0001831d0004d,
0x10006671486b2321806a000d4b004011cb004351481ca350c80aa1508708a03150002e49500034038b000d48d00021014b0008,
0x918eb1770006562c866e9614866e30cd000680fb0006721406800636a00eb0d0508a06dc859156d4859131f405800594704c31ac034001c8042001cc044006947070369c8350568c7070108e50607068b00151ec054003d48545351481ca352c840a950c80aa1508708a00af000643ec854590a9000635ac844c958c704c10670003a3ac842493408402e4ac8448919d00045010b0007034b000c0590004407d0004f2dd000472d50002b2ad0001748d00021014b00082c1000143210004e38d0001f00ab00012ed0005249500034038b000d3950003129d0001500eb000202eb0003006b0000032b0004,
0x50a900ccb00370d4b003c014b0008038b000d05d0004a,
0x10006621806a0011cb003b0d4b00380ce50b10214068000d10006a71481d2370c80b21708709200b30006951481ca350c80aa1508708a00af000643ec854591ec054000a9000633408402e1c8042005ac844c958c704c10670003a3ac8424968c707016947070308e50607014b0008038b000d05d0004a4950003448d000212ed00052032b000400eb000202eb000300ab0001006b000007d0004f2ad0001738d0001f2c1000143210004e,
0x50a500d0b00560d4b00580ce50b8011e88fc178c87d410f8509400b25084458c704c198e823c3996a01c31e8052001c404000594704c30670003a014b0008038b000d05d0004a38d0001f010b0007034b000c0590004407d0004f02eb000300ab0001044b00101c1000501a10004b19d0004519900019,
0x87d4178e88fc10f8b005411c70f3038d0001f,
0x88fc111cb005378c87d410ce50b010f850b400d10006d74a81d327528413a0d686b3e77282f3e782a013e23807a000f4508c47008591e6f08591a6d08591258c704c13808523e3408402e98e823c3996a01c31e8052001c404000594704c30670003a0af0006c38d0001f038b000d05d0004a022b000b014b000815d0001e16100020010b0007034b000c07d0004f6c100028301000566b1000262f100053691000222d10002a02eb000300ab0001044b00101c1000501a10004b19d00045199000192c1000143210004e,
0x80dc188c80f81988709c0888709800b30006e0af0006c98e823c3996a01c31e8052001c404000594704c30670003a018b000901cb000a02eb000300ab0001044b00101c1000501a10004b19d0004519900019,
0x70e740f607a0045a80c750d250b4023aa003d45e8427d0fa87dc123c97dc147ea007d88c88f8126008e000ae5090111c509800a90006f98e823c3996a01c335c8523537c8523d1e8052000a50006b68c7070108e5060758c704c1594704c30670003a1c40400033c8402d018b0009014b0008038b000d05d0004a1810002f185000321890003548d00021034b000c0590004407d0004f022b000b010b0007044b00101990001919d000451a10004b1c10005031d0004d2dd000472fd0005500eb0002006b000000ab000102eb00032bd00018,
0x5100b0d4b003011cb00340f8b00330f607a0023aa011e214968e30d2868e321006600616a00e30cc508607008591e1f405800594704c31ac03400068b00150670003a41481c6340c80a6140870860006b000000eb0002032b00041590001c15d0001e161000201990001919d000451c100050010b0007034b000c0590004407d0004f6c1000283010005639500031038b000d38d0001f014b000802eb000300ab0001,
0x96b30348710306c870b100d606a0074a81b3221aa00d375283f3a5d4954d377282d3e1eea012e782a013e23807a000f470e4c3ba8354c7ba81f4e7c282f6e7408412e8308416a7b08434a7308412a72082f2681081d627a88434879081f4271081d228087096078870940708709200b300071594704c31ac03400068b00150670003a1c4040001d00460008cb001b08b000704d485693842a016e1f005600034b000c199000191a10004b07d0004f059000441550001a15d0001e1610002003cb000e6c10002805d0004a6b1000266a100024038b000d6a900025691000222d50002b4950003402eb000300ab0001,
0xa013e7809593e23807a001f6a00c30f450ac474086b2e21806a00594704c31ac03400068b00150670003a1c4040001e8052003808523e3408402e15d0001e161000201990001919d000451a10004b1c100050014b0008038b000d6c100028301000562c1000143210004e02eb000300ab0001,
0xa003e26008e0023807a0011cb005a0f4b005915d0001e16100020,
0x9314e1a6a00b37c2a014e554868b3214068000d1000740d7000737b087d4a23c07c001650000e0f8509400b25084468f0006f3808523e354852331e8052000a5000724d4856931f0056001ac03400068b00150670003a3408402e1c8042003b08424a1d00460008cb001b08b000706c100028199000191550001a1590001c161000206b100026010b0007034b000c0590004407d0004f301000563150002e2d50002b495000342b100012391000302c1000143210004e,
0xa00e361481ce31f40580060c80ae10b100058608708e058c704c1594704c31ac03400068b00150670003a1990001919d000451c100050038b000d014b000802eb000300ab0001,
0xa013e78096b3e23807a0021aa00c30f4508c47008591e1f405800594704c31ac03400068b00150670003a1e80520015d0001e161000201990001919d000451a10004b1c100050010b0007034b000c07d0004f6c1000283010005602eb000300ab0001,
0x50b100d0b004d0ccb00490b3000770d7000733808523e0a5000760af000751c4040003408402e1d00460008cb001b08b00070014b0008038b000d05d0004a301000562c1000143210004e,
0xa00d321806a005d4856d30d450920594704c31ac03400068b00150670003a3d485453199000191a10004b010b0007034b000c0590004407d0004f2d50002b3950003102eb000300ab0001,
0x87d4c3b870e4c0f8b00427ba81f4e0f607a007c28555e23aa011e802a015e210966e30ce866e321406800616a00e30d0508a07008591e1f405800594704c31ac03400068b00150670003a1d00460008cb001b51481ca350c80aa1508708a06b90002703cb000e6c1000281590001c15d0001e161000201990001919d000451c100050010b0007034b000c0590004407d0004f3010005649500034038b000d48d00021014b000802eb000300ab0001,
0x956d31f2a012e5d6a00d323807a0021806a007408412e0f4b00390d4b003872082f260ce50b1071081d220d10006a708709200b30007a594704c31ac03400068b00150670003a1ec054003d4854530af000790a9000781d00460008cb001b08b000701c4040001550001a15d0001e16100020199000191a10004b6c10002805d0004a6a100024014b0008038b000d691000222d50002b3950003102eb000300ab0001,
0x50c840f8b00620ccb005c018b000903cb000e,
0xa003d23807a0023c07c000f4b005f0f850b400ce50b100d10007c26008e0011c509800b2508880d70007337c8523d0a50007b0af000790a9000781d00460008cb001b08b000700670003a1c40400033c8402d1810002f1850003218900035014b0008038b000d05d0004a010b0007034b000c0590004407d0004f2fd000552bd0001831d0004d,
0x10003b088b001a,
0x9023714b0003d3609523635c952351eb0003c068b00150670003a366a00371c8042001cc04400088b00181d00460008cb00190830007d0850007e07d0004f3210004e2e10004831d0004d2dd0004719d000451a10004b1c100050,
0x10003e8309416a1e89523314810202172a00991c6a0093356a003314ea009a1a4931668230007f164911e3a10969e2614968e31a89329d216a001d4fea009d99088fc29b088fca26008e0023c07c0023807a0021806a002100660011cb002e0f8b002d0f4b002c0d4b002b0ccb0027594704c31ac03400068b00151c8042001cc044005b0844ca590704c20670003a3b08424a1f0056004d4856934ec856994ac844894f08569a4b08448a088b001841481c6340c80a614087086081081d628087096072082f2671081d22708709207b08434a79081f42788709400b3000711d00460008cb00190830007d0850007e0590004405d0004a3150002e2d50002b17d0002c1810002f189000351a10004b199000191590001c15d0001ea17000572fd00055185000326b1000266910002203cb000e6a100024038b000d3950003138d0001f014b00082f1000532b100012491000332ed000522ad0001748d00021495000343910003002eb000300ab0001,
0xa011e7009591e23807a00210066001f6a00e30f4b002f0ccb002a614868e311e50e44214068000d10008041481c6340c80a610b30007140870860594704c31ac03400068b00150670003a088b00181d00460008cb00190830007d0850007e1590001c15d0001e161000206c100028301000561990001919d000451c10005001cb000a040b000f038b000d39500031014b000838d0001f02eb000300ab0001,
0x9023714b0003d366a003726098fca9b30003c068b00151c8042001cc044005b0844ca088b0018590704c20670003a3b08424a1d00460008cb00190830007d0850007e07d0004f19d000451a10004b1c1000502b1000123910003002eb0003,
0x10003e8309416a9b098fca14810202172a00991c6a0093262a003314ea009a1a493166164911630f470c94816a01634da8449c1a89329d4fa80e9d4fea009d8108676241486663210066001ac03400068b00151c8042001cc044005b0844ca590704c20670003a1d00460008cb00194d4856934ec856994ac844894f08569a4b08448a088b00180830007d3548523379087d4221806a0071086b2272086b26823000827b087d4a3b08424a0850007e23c07c000f8509403608523635c852351e8052000a5000811f0056000590004405d0004a17d0002c1810002f189000351a10004b199000191590001c15d0001e19d000451c1000502f9000542fd0005501cb000a395000313150002e2dd0004731d0004d2e1000483210004e07d0004f034b000c010b00072b100012391000306b1000266a1000243110002d691000222d50002b2f100053491000332ed000522ad0001748d000214950003402eb0003,
0x9043714ea01ca366a00379b088fca26008e0011cb00560cf000831c8042001cc044005b0844ca088b0018590704c20670003a1d00460008cb00190830007d1e80520035485233360852360b25084423c07c007b087d4a0f8509400a5000813b08424a0850007e1550001a1590001c19d000451a10004b2b100012391000306b10002607d0004f05900044034b000c010b00072e1000483210004e2d50002b3150002e02eb0003,
0x823668230003c81887d6442081c669b088fca3a081e4641870e6411cb005b39870e440f607a0023b0008471886b24068b001508cb00191cc044005b0844ca088b00180830007d590704c20670003a1f0056001e8052000b2508447b087d4a0f8509400a5000813b08424a0850007e044b001019d000451a10004b1c100050038b000d03cb000e2a100011699000233190004c2b100012391000306b10002607d0004f05900044034b000c010b000702eb0003,
0x9043714ea01ca366a00379b088fca26008e0023807a0011cb005a0f4b00590d7000851c8042001cc044005b0844ca088b0018590704c20670003a1d00460008cb00190830007d1e80520035485233360852360b25084423c07c007b087d4a0f8509400a5000813b08424a0850007e1550001a1590001c19d000451a10004b2b100012391000306b10002607d0004f05900044034b000c010b00072e1000483210004e2d50002b3150002e02eb0003,
0x9314e1a6a00b37c2a014e554868b3214068000d1000867b087d4a23c07c000f850940354852331e8052000a5000814d4856931f0056001ac03400068b00150670003a1c8042003b08424a1d00460008cb00190830007d0850007e6c100028199000191550001a1590001c161000206b100026010b0007034b000c0590004407d0004f3150002e2d50002b495000342b10001239100030,
0x941281c6a00c37090001021806a00594704c31ac03400068b00150670003a1d00460008cb00190830007d0850007e6a9000251990001919d000451a10004b1c10005002eb000300ab0001,
0x968e0216a011e4090000a210066001590001c15d0001e16100020,
0x966e0212a011e5090000d214068000d0b00520cf000890d70008872a81d2a7328533a77282f3e782a013e23807a000f4508c41e8052000a4708e060a81ce261280ae3616a00e37008591e6f08591a1f405800588704c0590704c2594704c31ac03400068b00150670003a1d00460008cb00190830007d0850007e0af000871590001c15d0001e16100020038b000d6b10002605d0004a010b0007034b000c07d0004f014b00081990001919d000451c1000506c100028301000562f10005302eb000300ab0001,
0xa001d26008e0023c07c0023807a0021806a00214068002100660011cb00210f8b00200f4b001f0d4b001e0d0b001d0ccb001c2fd0005518900035185000321810002f17d0002c,
0xa003726008e0023c07c0023807a0011cb00500f8b004f0f4b004e1c8042001cc044001d00460008cb00193649043714ea01ca1e8052009b0845ca99081fc2988709c08908218288870980088b00180830007d7b08434a79081f42788709400850007e36085236354852330a50008b0af000870b30008a2d50002b3150002e2e1000483210004e6b1000266910002203cb000e040b000f1a10004b19d000451590001c1550001a,
0xa003726008e0023c07c0023807a0011cb004c0f8b004b0f4b004a1c8042001cc044001d00460008cb00193649043714ea01ca1e8052009b0845ca99081fc2988709c08908218288870980088b00180830007d7b08434a79081f42788709400850007e36085236354852330a50008b0af000870b30008a2d50002b3150002e2e1000483210004e6b1000266910002203cb000e040b000f1a10004b19d000451590001c1550001a,
0xa011e23807a007009591e0f4b00511f6a00e30d650a0b21006600614866e30cd0008d514868a3214068000d10008c0a50008b0b30008a0af00087594704c31ac03400068b00150670003a1d00460008cb00190830007d0850007e1590001c15d0001e161000206c100028301000561990001919d000451c10005005d0004a006b000000eb0002032b0004495000343150002e02eb000300ab0001,
0x9402e1c700079343000645ac844c9088b001858c704c10670003a1d00460008cb00190830007d3ec854590a90008e3ac842490850007e3210004e2c1000142ed000522ad0001738d0001f00ab0001,
0x87d540f8b00423d870e547da81f560f607a007e28435e23aa011e0ce866e3802a015e210966e3514868a321406800616a00e30a6508840d0508a07008591e6e0859166d8859141f405800594704c31ac03400068b00150670003a1d00460008cb00190830007d0850007e0a90008e0af0008f03cb000e1590001c15d0001e16100020495000343150002e1990001919d000451c100050010b0007034b000c07d0004f059000446c100028301000566a1000242e100048699000232d90004602eb000300ab0001,
0x50c840ccb00370f8b003d0670003a0850007e0a90008e0af0008f0b300090018b000903cb000e,
0x9338e1aaa00738c2a018e45486673210066001ac03400068b00150670003a1cc044001d00460008cb00191ec054003d4854538b08458a89082182888709800b300090088b00180830007d0850007e35481a3334c8083134870e300af0008f1e80520026008e0011c509800a5000910a90008e6c100028199000191550001a1590001c15d0001e07d0004f05900044034b000c010b00073150002e30d0001d6b10002669100022040b000f2d50002b39500031,
0xa003723807a003649043714ea01ca9b087dca23c07c000f8b005e0f4b005d0cf0009226008e0011c509801e8052000a50009135481a3336081a3634c8083135870e3434870e301c8042001cc044005b0844ca590704c20670003a3b08424a1d00460008cb00190a90008e8b08458a89082182888709800b3000900af0008f088b00180830007d0850007e1550001a1590001c19d000451a10004b010b0007034b000c0590004407d0004f3150002e3210004e30d0001d6b10002669100022040b000f2b1000123910003002eb0003,
0xa011e7009591e23807a001f6a00e30f4b003e614866e30fa50c8421006600594704c31ac03400068b00150670003a1d00460008cb00190830007d0850007e0a90008e0af0008f0b30009021406800514868a30d1000931590001c15d0001e161000206c100028301000561990001919d000451c100050018b000903cb000e3150002e4950003402eb000300ab0001,
0x1000401489025ba30941ea930941aa3f6a005b1c6a00531ac03400068b00151cc044001d00460008cb00191ec054003d4854533ec854593ac842493f08545a0a90008e9b087dca8b08458a5b0844ca088b00180830007d3b08424a0850007ea10967e2212a001d23c07c0026008e0011cb003b21806a000d4b0038214068000d10009323807a000f4b003999087dc20f8b003a0cf00094590704c20670003a91081da2908709a089082182888709800b3000900af0008f0590004405d0004a1a10004b1990001969100022040b000f038b000d02eb00032fd0005518900035185000321810002f17d0002c2b100012391000306b1000262f1000532ed000522ad0001738d0001f2d50002b39500031,
0x9023714b000423609523635c952351eb0003f920933a61ab00095366a003726008e009b087dca23c07c0023807a0011cb003b0f8b003a0f4b00390cf0009472082f2691081da271081d22908709a070870920068b00151c8042001cc044005b0844ca590704c20670003a3b08424a1d00460008cb00191ec054000a90008e8b08458a89082182888709800b3000900af0008f088b00180830007d0850007e07d0004f3210004e2e10004831d0004d2dd0004719d000451a10004b1c10005005d0004a6a100024038b000d691000226b100026040b000f2b1000123910003002eb0003,
0x956f164e81af31f2a010e44c86671614866e360c866e12100660058c704c1594704c3656a00f31d00460008cb00190830007d0850007e1ac03400068b00150670003a1ec054003cc854510a90008e2140680050c868a1514868a30d1000931e80520034c852310a500096034b000c1550001a1590001c15d0001e161000206c1000282cd0001b30d0001d3150002e4950003448d0002138d0001f1990001902eb000300ab0001,
0x100041930941aa148902db1c6a00c39b097dca5f0956da5ec956d91f49591e23ea001d1f2a010e702a011e594704c35ac844c958c704c15b0844ca590704c21d00460008cb00191ec054003ec854593ac842493f08545a3b08424a8b08458a088b00180830007d0850007e214068001e80520026008e0011c509800a5000960a90008e23807a0091086ba2510868a20d10009389082182888709800b3000900af0008f5f6a00db21806a001ac03400068b00150670003a0590004405d0004a1990001919d000451a10004b1c1000506c1000283010005617d0002c1810002f18500032189000352fd000551550001a1590001c15d0001e1610002069100022040b000f3110002d4910003307d0004f034b000c010b00076b1000262f1000532b100012391000302ed000522ad0001738d0001f02eb000300ab0001,
0x9023714b00042366a003723c97dca9b30003f068b00151c8042001cc044005b0844ca590704c20670003a3b08424a1d00460008cb00191ec054008b08458a89082182888709800b3000900af0008f088b00180830007d0850007e1e80520035c852353608523626008e0011c509800a5000960a90008e07d0004f19d000451a10004b1c10005005900044034b000c010b00072e1000483210004e2dd0004731d0004d6b10002669100022040b000f2b1000123910003002eb0003,
0xa0073454966731a8933a62130009891086ba272086b261ac03400068b00150670003a1cc04400088b00181d00460008cb00190830007d0850007e3d48545389082182888709800b3000900af0008f510868a20d1000933548523326008e0011c509800a5000960a90008e9230009923807a00199000196a1000243210004e07d0004f05900044034b000c010b00072d50002b3150002e3110002d4910003369100022040b000f39500031,
0x9043714ea01ca366a00379b087dca23c07c000f8b00600d70009a0cf0009723807a001c8042001cc044005b0844ca590704c20670003a3b08424a1d00460008cb00198b08458a89082182888709800b3000900af0008f088b00180830007d0850007e1e805200354852333608523626008e0011c509800a5000960a90008e1550001a1590001c19d000451a10004b07d0004f05900044034b000c010b00072e1000483210004e2d50002b3150002e6b10002669100022040b000f2b1000123910003002eb0003,
0xb005f0ce066000d606a00212a018e21aa005d8c088f8e3fc83e5d4c08448e3bc8424d3dc808554a08208639c80c453d870e5449870c8439870e440f70009b26008e0011c509801e8052000a500096214068000d1000930b3000900af0008f1ec054000a90008e088b00180830007d0850007e0670003a1550001a1590001c15d0001e17d0002c18500032189000356c10002807d0004f2c1000142bd00018010b0007040b000f2a100011018b000929d00015034b000c05900044,
0x30000610009c,
0x8304529d0001538d0001f0610009c,
0x830462a100011391000300610009c,
0xb001105d0004a059000440610009c,
0xb001205d0004a059000440610009c,
0x70580067000a006b000a1,
0x70582067000a002eb000306b000a1,
0x70581067000a000ab000106b000a1,
0x7050302eb000300ab000106b000a1,
0x70583067000a002eb000300ab000106b000a1,
0xa01c399487dc31e8052000f8b00550a4b00271990001919d000451a10004b1c100050895000a6,
0x50ac00d4b00570a4b0029014b0008038b000d05d0004a,
0x100039084b00170610009c,
0x4000081000a9,
0x840292ad0001730d0001d081000a9,
0x8402d2bd0001831d0004d081000a9,
0x8402e2c1000143210004e081000a9,
0xa01d31a10004b199000191c5000aa,
0x7108449a98f8411e08e0089a8458c262a006d088b001a8ba8218e43c9426d086042008c28579e1caa0193902a019e41c86665210066008d4859930cc508607008591e1f4058001f0056004d48569306b000a1699000236b900027179000291850003218900035040b000f6c10002833d000ac199000191a10004b1a50009d1c5000aa1590001c15d0001e39d0009e31d0004d895000a6010b0007034b000c0590004407d0004f301000562d50002b49500034,
0xa001d26008e0023c07c0021806a00214969a011cb002e0f8b002d0d4b002b7087092090a867e00a605200a0a81de21eaa01c3a1280be399480dc399087bc298887bc079081f4278870940210066000d250b1023807a0017d0002c1810002f18500032189000352fd00055889000a2038b000d1990001919d000451a10004b1c1000501c5000aa014b0008a1700057018b0009895000a6891000a303cb000e69100022081000a905d0004a,
0x86b2e742a012e0d4509201ec054000a9000b023807a001f0056000b3000af6c100028341000ad1550001a15d0001e16100020010b0007034b000c0590004407d0004f,
0x50ac00d4b00590a4b002c081000a905d0004a038b000d014b0008,
0x9329d1aaa01634ec844991cc044004fea009d81487d6308850c8823c07c0071486b2321806a000f8b00480d4509200a6408ef0a9000b20f7000b10d250b1041486663210066001f0056004cc856910b3000af2fd000551990001919d000451c1000502ed0005217d0002c1810002f18900035018b000903cb000e0610009c695000a53150002e010b0007034b000c0590004407d0004f014b0008038b000d05d0004a081000a9395000312cd0001b48d00021,
0xa01c31e80520099487dc30a4b00280f850b500d650a500d1000a7081000a905d0004a038b000d014b0008895000a61c5000aa1c1000501a10004b19d0004519900019,
0x86b2e742a012e0d4509201ec054000a9000b459487ac323807a001f0056000b3000af0cf000b36c100028341000ad1550001a15d0001e16100020010b0007034b000c0590004407d0004f4950003439500031,
0x9425d3fea005d1caa01a326008e002140680091486ba321806a0011cb00470d0b004651481ca30d4509200a6408ef3dc854551ec0540050c80aa10a9000a850870ca00f7000b50cf000b30b3000af2fd0005517d0002c18500032189000351990001919d000451a50009d1c100050895000a6038b000d49500034010b0007034b000c0590004407d0004f39d0009e2dd00047014b000848d00021081000a9,
0xa01c399487dc31e8052000f8b00540a4b00250aa508a00d206800216a011e59487ac323807a007008591e210066000d650a901990001919d000451a10004b1c1000501c5000aa895000a60af000b6010b0007034b000c0590004407d0004f1590001c15d0001e161000204950003439500031081000a905d0004a038b000d014b0008301000566c100028,
0x10006752c844a91cc044003d4854531ec054002140680050c80aa108850c880a8b00260d0b0044508708a00f8b00450a6508c00f7000b70d650a901f4058006d485913081000a932d000ab395000312d50002b014b000848d00021018b000903cb000e0610009c0af000b6010b0007034b000c0590004407d0004f038b000d05d0004a695000a5,
0x52001eaa01c30a4b002399487dc30d686b300f870d3034870c306c90000f0cf000b859487ac374a8413876a81d3a77282f3e782a013e23807a007008591e6f08591a6e8859181990001919d000451a10004b1c1000501c5000aa0af000b6895000a62e9000516a900025081000a92f1000536b100026038b000d301000566c10002805d0004a1610002015d0001e3950003149500034,
0xa005d26008e003fc9425d11cb00431caa01a30fa87de191486ba390c86ba121806a0017d0002c18500032189000352fd000550af000b61990001919d000451a50009d1c100050895000a688d000a4,
0x957d31f2a002d7d487d5399487dc323c07c0026008e000f8b004011cb00410d7000baa0e823e3614966e360c966e1212a011e514868a350c868a1214068000a6508840d0508a03dc854553d4854531ec054000a9000b959487ac358c87ac123807a001f4058007008591e6d4859130cf000b89d7000ae179000291810002f185000321890003533d000ac895000a60af000b6044b0010a17000571590001c15d0001e16100020495000343150002e48d0002130d0001d010b0007034b000c07d0004f067000a00590004439d0009e2dd00047395000312d50002b38d0001f695000a5301000566c100028,
0x9435e1caa01a3802a015e7e087d5691486ba31ec05400514868a3214068003e081a560f8b00420d4b003f0a8b00240d0508e03d870e540a6508c00f7000bb0cf000b87008591e6e0859161990001919d000451a50009d1c1000501590001c16100020895000a6495000343150002e034b000c3a10009f0af000b6010b00070590004407d0004f067000a06c100028301000566a1000242e100048,
0x50c090f8b00620f4b00610a8b004d0d250b100d650a9003cb000e0610009c00eb00020af000b60b3000bc014b0008038b000d05d0004a081000a9,
0xa001d210967e326008e0099487dc323c07c00914869a32140680011cb003b0f8b003a0d0b003723807a0059487ac321806a0071486b2317d0002c1810002f18500032189000352fd00055a1700057895000a60cf000bd0af000b60b3000bc3150002e695000a53950003149500034,
0x87dc30f8b005e996a01c30d240b9f1e8052000a5000be59487ac3895000a60af000b60b3000bc0cf000bd1990001919d000451a10004b1c1000501c5000aa014b0008038b000d05d0004a081000a93950003149500034,
0xa01c399487dc31e8052000f8b00600a4b00380d7000bf59487ac31990001919d000451a10004b1c1000501c5000aa895000a60af000b60b3000bc0cf000bd4950003439500031,
0xb00390b3000bc0af000b60cf000bd0f7000c0,
0xb005f0cf000bd0b3000bc0af000b60f7000c0,
0x50ac00f7000c0081000a905d0004a038b000d014b00080a5000c10d5000c2]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0214 : runProof (geometry 9 ⟨2,0,2,1,4⟩ data0214 wits0214)
    .empty 1 track0214 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0223 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x4,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0x3c0000000023,
0x5c0000000023,
0x1c0000000123,
0x380000000123,
0x700000000123,
0xe8000000000033,
0x38000000000133,
0x58000000000133,
0x98000000000133,
0x70000000000133,
0xb0000000000133,
0xd0000000000133,
0x1e000000000000102,
0x80e000000000000102,
0x200e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x816000000000000102,
0x1016000000000000102,
0x2016000000000000102,
0x200016000000000000102,
0x80000016000000000000102,
0x80000806000000000000102,
0x3006000000000000102,
0x201006000000000000102,
0x401006000000000000102,
0x80001006000000000000102,
0x202006000000000000102,
0x80002006000000000000102,
0x600006000000000000102,
0x80200006000000000000102,
0x81a000000000000102,
0x101a000000000000102,
0x20001a000000000000102,
0x40001a000000000000102,
0x180a000000000000102,
0x280a000000000000102,
0x20080a000000000000102,
0x40080a000000000000102,
0x8000080a000000000000102,
0x40100a000000000000102,
0x20200a000000000000102,
0x40200a000000000000102,
0x8000200a000000000000102,
0x60000a000000000000102,
0x8020000a000000000000102,
0x8040000a000000000000102,
0x1812000000000000102,
0x200812000000000000102,
0x400812000000000000102,
0x80000812000000000000102,
0x201012000000000000102,
0x401012000000000000102,
0x600012000000000000102,
0x80200012000000000000102,
0x80400012000000000000102,
0x81c000000000000102,
0x101c000000000000102,
0x201c000000000000102,
0x40001c000000000000102,
0x8000001c000000000000102,
0x180c000000000000102,
0x280c000000000000102,
0x40080c000000000000102,
0x8000080c000000000000102,
0x300c000000000000102,
0x40100c000000000000102,
0x8000100c000000000000102,
0x20200c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x2814000000000000102,
0x200814000000000000102,
0x80000814000000000000102,
0x3014000000000000102,
0x201014000000000000102,
0x401014000000000000102,
0x80001014000000000000102,
0x202014000000000000102,
0x80400014000000000000102,
0x80400804000000000000102,
0x203004000000000000102,
0x403004000000000000102,
0x80003004000000000000102,
0x601004000000000000102,
0x80201004000000000000102,
0x80402004000000000000102,
0x1818000000000000102,
0x2818000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x80000818000000000000102,
0x3018000000000000102,
0x201018000000000000102,
0x401018000000000000102,
0x202018000000000000102,
0x402018000000000000102,
0x201808000000000000102,
0x202808000000000000102,
0x402808000000000000102,
0x80002808000000000000102,
0x600808000000000000102,
0x80200808000000000000102,
0x203008000000000000102,
0x403008000000000000102,
0x601008000000000000102,
0x602008000000000000102,
0x3810000000000000102,
0x201810000000000000102,
0x401810000000000000102,
0x202810000000000000102,
0x402810000000000000102,
0x80400810000000000000102,
0x203010000000000000102,
0x403010000000000000102,
0x601010000000000000102,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits0223 : List Nat := [0x8d7841557103,
0x1800b03483210,
0x967441967102]

set_option maxRecDepth 50000 in
def track0223 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x820822906000248860080,
0x868a03086002048860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0007,
0x100001010b0007,
0xa00014b0008,
0x100004014b0008,
0xc00018b0009,
0x100007018b0009,
0xe0001cb000a,
0x10000a01cb000a,
0x70102006b0000022b000b,
0x7010400ab0001022b000b,
0x7010600ab0001006b0000022b000b,
0x7010a00eb0002006b0000022b000b,
0x7010e00eb000200ab0001006b0000022b000b,
0x100002034b000c,
0x81a13295000112cd00016034b000c,
0x1c00038b000d,
0x100005038b000d,
0x81c232950001130d00018038b000d,
0x1e0003cb000e,
0x10000803cb000e,
0x81e432950001138d0001a03cb000e,
0x2000040b000f,
0x10000b040b000f,
0x820832950001148d0001c040b000f,
0x2200044b0010,
0xb0086038b000d,
0xb0087038b000d,
0xb008803cb000e,
0xb008903cb000e,
0xb008a040b000f,
0xb008b040b000f,
0xc00001890002d1850002a181000271590001715500015054b0005040b000f038b000d01cb000a014b0008006b000000eb0002032b0004,
0xc0001a88b0006054b0005044b001001cb000a018b0009014b0008010b0007006b000000ab000100eb0002022b000b02eb0003032b0004,
0xc00021890002d1850002a17d0002415d0001915500015054b0005040b000f03cb000e01cb000a018b0009006b000000ab000102eb0003,
0x100030060b0013,
0x10003705f0002e,
0x2c0005900038,
0x10000305900038,
0x82c1529d000102cd0001605900038,
0x82c162a10000d2d10002205900038,
0x100032064b0014,
0x10003d06300030,
0x2e0005d0003e,
0x10000605d0003e,
0x82e2529d0001030d0001805d0003e,
0x82e262a10000d3110002505d0003e,
0x5100711cb00210f8b00200d4b001f0b0b001d006b000000ab000102eb0003,
0x50a180d0b002b0ccb0027014b0008038b000d05d0003e,
0xb002a0fa510090d250e4411d00044068b001506700032088b00180ad0004308cb00190830002f044b001000eb000201cb000a040b000f05d0003e,
0x50e050d0b002811cb002d0f4b002c040b000f00ab0001,
0xb00230d250e440b30004511d000440d5000460ad00043088b001808cb00190830002f01cb000a040b000f05d0003e,
0x50c050f8b003f0f4b003e0ccb003803cb000e00ab0001,
0x50a180d0b00390ccb00370fa51009014b0008038b000d05d0003e044b001000eb0002,
0x50c840ccb00350f8b003b0d70004911d000480ae50828068b001506700032084b00170830002f0a900047018b000903cb000e010b0007034b000c0590003805d0003e,
0x50c050f8b00480f4b00470ccb004303cb000e00ab0001,
0x50e050d0b00400acb00300f470ca4040b000f00ab0001,
0x50e440d0b00450acb00330fa50c840cd0004c51a88fa411d0004b91a821a6922845ae74082f2e72082f2673081d2a71882f2471081d2272870928708709200b30004a942a01ae1ec054000a90004706700032084b0017088b00180830002f01cb000a040b000f018b000903cb000e05d0003e6c1000216a10001f038b000d6b1000206990001e6910001d1550001515d00019,
0x9314e1a6a00b37c2a014e554868b3214068001f0056004d4856936c1000211990001415500015159000171610001b2d5000234950002c,
0x906cb152a01365b6a00cb23807a0076086b3621806a000f4b00670d4b0065594704c31ac03400068b00151c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b001736082c36350706320830002f1e8052000a50004d1f4058006e08591615d000191610001b19d000391a10003f2e10003c6a10001f3210004205900038032b000405d0003e2b10000e3910002802eb000300ab0001,
0x50a180d4b00570ccb0051014b0008038b000d05d0003e,
0x10004e7b087d4a23c07c006b100020,
0x50a180d4b00680ccb00620fb000510ad000500d10004f1ac03400068b001506700032354706331c8042003b08424a084b00171d00460008cb00190830002f1e8052000a50004d014b0008038b000d05d0003e2b10000e39100028032b000400eb0002,
0x868b40d0b00634d870c940f607a0055a820b623aa003756280eb73649043714ea01ca566a00b79b087dca0d65100723c07c00354706331c8042001cc044005b0844ca590704c2067000323b08424a084b00171d00460008cb001935882c343487063036082c36350706321e8052000a50004d26008e008b088f8a11d000524b08448a088b00180830002f040b000f01cb000a155000151590001719d000391a10003f006b000000ab000102eb00032b10000e4910002b05d0003e6b1000203210004205900038032b0004319000403910002800eb0002,
0x906cb152a01365b6a00cb23807a0076086b3621806a000f4b00660d4b0064594704c31ac03400068b00151c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b001736082c36350706320830002f1e8052000a50004d1f4058006e0859160fb0005315d000191610001b19d000391a10003f2e10003c6a10001f3210004205900038032b000405d0003e2b10000e3910002802eb000300ab0001,
0x50a180d4b00560ccb00500ae50e440d1000540fb0005311d00052088b00180830002f014b0008038b000d05d0003e01cb000a040b000f,
0x1000510f8b00610d0b005f0acb004d,
0x868b40d0b005d4d870c9455a820b60f607a0056280eb723aa0037566a00b71cc0440035882c343487063026008e003649043714ea01ca9b088fca11d000561d00460008cb00191c8042001ac03400068b00157b081f4a7a8709480b3000555b0844ca088b0018590704c2067000323b08424a084b00171e8052000a50004d36082c3635070632354706330830002f040b000f01cb000a032b000400eb000205d0003e32100042059000381a10003f19d0003915900017155000152b10000e3910002802eb00036b10002003cb000e31900040,
0x50e440d0b005e0acb004c0fa07c0023f0005711d000560b3000551ac03400068b001506700032088b0018354706331c8042003b08424a084b00171d00460008cb00190830002f1e8052000a50004d01cb000a040b000f05d0003e2b10000e39100028032b000400eb0002,
0x906cb152a01365b6a00cb23807a0076086b3621806a000f4b00780d4b0076594704c31ac03400068b00151c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b001736082c36350706321e8052000a50004d1f4058000ae508280830002f0a9000586e08591615d000191610001b19d000391a10003f2e10003c6a10001f05d0003e05900038034b000c010b000732100042032b00042b10000e3910002802eb000300ab0001,
0xa003723807a00364904370f4b007414ea01ca0d6510079b088fca26008e0011d000597b087d4a0ce50c8423c07c00354706331c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b00171d00460008cb001936082c36350706321e8052000a50004d0ae508280830002f0a900058155000151590001719d000391a10003f006b000000ab000102eb00036b100020018b000903cb000e05d0003e05900038034b000c010b000732100042032b00042b10000e3910002800eb0002,
0xa013423807a00174918cb150906cb148902cb0f4b00775b6a00cb0ce50a1875886b3421806a00594704c31ac03400068b00151c8042001cc044005ac844c958c704c13ac842495b0844ca088b0018590704c2067000323b08424a084b001735882c34348706301e8052000a50004d1f4058000ae508280830002f0a9000586d8859140fb0005a15d000191610001b181000271850002a19d000391a10003f014b0008038b000d05d0003e2d90003a6990001e05900038034b000c010b0007319000402b10000e3910002802eb00032ad0001238d0001a00ab0001,
0x956f31f2a010e45486673614866e32100660023807a000ccb00750f4b007c0d70005b514868a321406800594704c335470633656a00f31d00460008cb00191ac03400068b0015067000321e8052000a50004d1ec054003d4854530ae508280830002f0a9000580fb0005a155000151590001715d000191610001b6c1000214950002c3150002605d0003e05900038034b000c010b00072d5000233950002919900014032b000400eb000202eb000300ab0001,
0x906cb152a01365b6a00cb23807a0076086b3621806a000f4b007b0d4b007a0d30005c0fb0005a6e0859160ae508281f405800594704c31ac03400068b00151c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b001736082c36350706320830002f1e8052000a50004d0a90005815d000191610001b19d000391a10003f6a10001f2e10003c010b0007034b000c0590003832100042032b000405d0003e2b10000e3910002802eb000300ab0001,
0x9412e742a012e1c6a00d323807a0072086b2621806a000f4b007e0d4b007d5d4856d30d3000511f005600594704c31ac03400068b0015354706331c8042003b08424a1d00460008cb00191e8052000a50004d1ec054003d4854530b30005d0ce50c84084b00170830002f0a900058067000326c1000211550001515d000191610001b199000141a10003f6a10001f3210004205d0003e03cb000e018b00092d500023395000292b10000e39100028032b000400eb000202eb000300ab0001,
0x90437366a003714ea01ca23807a009b088fca26008e000f4b006b11cb006d0af0005e7b087d4a0ce50c8423c07c00354706331c8042001cc044005b0844ca088b0018590704c2067000323b08424a084b00171d00460008cb001936082c36350706320830002f1e8052000a50004d0a9000580b30005d155000151590001719d000391a10003f6b100020018b000903cb000e3210004205900038032b000405d0003e2b10000e3910002802eb000300eb0002,
0xb00820ce866e011e50e445090000c588704c0088b00180b30005d0fb0005f60a81ce2612852f265280af35d4856d3594704c33d485453656a00f31d00460008cb00190830002f1ac03400068b00150a50004d5d0856d23d0854520a900058590704c20670003201cb000a040b000f02eb0003038b000d2d100022391000281990001405d0003e014b00082d5000233950002900ab0001,
0x968e0216a010e409000092100660023807a000ccb007f0f4b00850d30006060a81ce2612852f265280af35d4856d35d0856d21f005600588704c0590704c2594704c3656a00f31d00460008cb00190830002f1ac03400068b0015067000321e8052000a50004d1ec054003d0854523d4854530a9000580b30005d0fb0005f155000151590001715d000191610001b6c100021038b000d014b00082d500023395000292d100022391000281990001405d0003e02eb000300ab0001,
0x50a180ccb006c0d4b00720d0b00700af000610fb0005f0b30005d05d0003e038b000d014b0008,
0x5100b0d4b002c11cb002f006b000000eb0002032b0004,
0x5100911cb002b0d4b00280d206800216a011e23807a000f500063210066000cc508600aa409cf0a6409af068b0015067000327008591e30083e1e07d00062044b001000eb00021590001715d000191610001b010b0007034b000c059000382c10000f2e10003c6c100021,
0x50a0b0d4b00570ccb00510a4b002105d0003e006b000000eb0002032b0004,
0xa011e2100660023807a000ccb004f0f4b00550d65100b11d00065214068001590001715d000191610001b006b000000eb0002032b0004,
0xb001a08250a9008b000330d4b003c0ccb003808700048014b0008038b000d05d0003e,
0xa011e23807a00210066000f4b003a0ccb00350d65100b11d000670a64096f0a90006621406800068b0015067000327008591e30083e1e07d000620af000641590001715d000191610001b006b000000eb0002032b0004010b0007034b000c059000382c10000f2e10003c6c100021,
0x5100911cb00540d4b00520aa508a00d3000680af00064068b00150670003207d00062044b001000eb0002010b0007034b000c05900038,
0xa011e23807a0021406800210066000f4b002e0d0b002a0cc508600aa409cf0a6509407008591e30083e1e1590001715d000191610001b010b0007034b000c059000382c10000f2e10003c6c100021,
0x50a090a4b00200d4b00560ccb0050038b000d05d0003e00eb0002,
0xa011e23807a00210066000f4b003d0ccb00370a64096f0a90006b214068007008591e30083e1e0af0006a1590001715d000191610001b010b0007034b000c059000382c10000f2e10003c6c100021,
0x508a00a8b00530d30006c0af0006a05900038034b000c010b0007,
0x10006d0fb0006907d00062,
0xa001d26008e0023807a0011cb00260f4b00250a650a0921806a002fc83e1d07d000620b30006e214068002100660017d00024181000271850002a1890002d038b000d05d0003e00eb00022bd000132dd0003b,
0x9591e1f6a00e3702a011e1d00460023807a0008c50b080f4b00600a4b00240d70006f614866e321006600594704c31ac03400068b0015067000321c003e0030083e1e07d000620b30006e21406800514868a36c1000211990001419d000391590001715d000191610001b014b0008038b000d05d0003e315000264950002c2c10000f2e10003c02eb000300ab0001,
0x46001d30005108cb001c3b08424a1c80420008a50e0508250a4408450a48354852331e80520011cb005b0f4b005a0d4b00590a4b00220cf000701ac03400068b0015067000320b30006e23c07c00391000282b10000e040b000f00ab0001014b0008038b000d05d0003e315000262d500023,
0xb001a08b0003308250b1008650c84067000320b30006e014b0008038b000d05d0003e018b000903cb000e,
0x460008cb001c1d2a00d30828412e1c49412e742a012e08a50e0523807a0011cb00430f4b00410cf0007272086b2621806a005d4854d30d4509200a6408ef1ec054000a900071594704c31ac03400068b00150670003207d000620b30006e1f0056004d485693199000141a10003f6c1000211550001515d000191610001b040b000f00ab00016a10001f32100042010b0007034b000c059000382d5000234950002c02eb0003,
0x88fa37147072391680de3514968a308eb0016a10969e2216a001d0850003381086b6299088fc226008e0023807a0008250a8421806a0008850a88410866622100660011cb005f0f4b005d0d4b005c0a4b00230ccb0058590704c2067000322fc83e1da16a01e31c003e0007d000620b30006e23c07c0079087d4200eb0002032b0004018b00094950002c3150002617d00024181000271850002a1890002d014b0008038b000d05d0003e39100028311000256910001d19d00039199000142bd000132dd0003b02eb0003,
0x8412e742a012e080b001a08b0003323807a0008650c8472086b260f4b00440ccb00400d4509200a6408ef1ec054000a9000740d3000731f0056000670003207d000620b30006e6c1000211550001515d000191610001b018b000903cb000e6a10001f32100042010b0007034b000c05900038,
0x1000700ccb00490b30006e23c07c000af00075,
0x10003414c904371489023708ab001619d000391a10003f,
0x1000361509065b1489025b3f6a005b1a8933a6923000359b0945ca1cea0037365000771d00460008c7072371688fa3916a01a3a10967e21a49305d3fea005d212a001d3f08425a3ec842597b08434a1c80420023807a0026008e0091086ba272086b2608250a4421806a0008450a483608523635c85235354852331e8052000f4b006b11cb006d0d4b006a0a4b00300cf000723d4854533d0854523cc854511ec054000a900076514868a3510868a2214068001ac03400068b00151c003e002ec83e192f083e1a2fc83e1d07d0006223c07c0079087d4299087dc289082182888709800af000750b30006e590704c2067000320590003805d0003e1a10003f19d0003900eb0002032b00041990001417d000241850002a1890002d181000276b1000206a10001f32100042014b0008038b000d2e10003c31d000412dd0003b315000262d50002339500029391000282d10002238d0001a2cd000164950002c4910002b3110002502eb00036910001d040b000f2bd000132b10000e2ad00012,
0x10003308850a8808650c050a8b004a0a4b00310ccb00690f4b006f0d4b006e0d3000780af000750b30006e014b0008038b000d05d0003e03cb000e00ab0001,
0x50a0b0ccb006c0d4b00720a4b00330b30006e0fb0007905d0003e006b000000eb0002032b0004,
0xa00e31d0046001f49591e08cb001c702a011e23807a0008a50e44614866e308250b10210066000f4b004611cb00480ccb00420a6509400ad0007a514868a321406800594704c31ac03400068b0015067000321c003e0030083e1e07d000620b30006e0fb000791990001419d000396c1000211590001715d000191610001b01cb000a040b000f014b0008038b000d05d0003e010b0007034b000c059000384950002c315000262c10000f2e10003c02eb000300ab0001,
0x509400a4b00450acb00700d30007b0fb000790b30006e07d00062010b0007034b000c05900038,
0xb001105d0003e059000380610007c,
0xb001205d0003e059000380610007c,
0x705820670007d02eb000306b0007e,
0x7050302eb000300ab000106b0007e,
0x705830670007d02eb000300ab000106b0007e,
0x50c2808240b9f0f4b006b0d4b006a0a8b00490a4b0030018b000903cb000e0610007c014b0008038b000d05d0003e,
0x50a0b0d4b00710a4b003205d0003e006b000000eb0002032b0004,
0x80be3a1086be20d4b004b61087ae299487bc399087bc20aa50c280f500083a16a01e31c003e0007cb001708250b1008650c90410866620cd0008279087d4279487d43510868a2014b0008895000818910007f018b000903cb000e0610007c1990001419d00039038b000d05d0003e39100028311000254910002b39500029695000806910001d,
0x8412e742a012e08050c2823807a001ec054006c1000211550001515d000191610001b018b000903cb000e0610007c,
0x10003108450a4808250ac00a4b00410f70008572086b261f0056000ad000840610007c014b0008038b000d05d0003e6a10001f32100042,
0x10002f08050c2807e509200f4b00800d7000860ad0008405d0003e018b000903cb000e0610007c010b0007034b000c05900038,
0x10003108240b9f08450a4805d0003e038b000d014b00080610007c,
0x1000880d4b00590a4b00220ab00087,
0x9329d1aaa01634fea009d81486b6321806a0023c07c0079487d431990001419d0003917d00024181000271890002d3950002969500080,
0x509200a8b00600d70008a4ec856992fc83e1d2ec83e191c003e004ac844890f650f051cc0440007cb0017088b001a0870003108250b1041486663210066000cd000891f0056000ad00084315000263950002905d0003e038b000d014b00080610007c06b0007e022b000b00ab0001040b000f48d0001c2ad000122cd000162bd000132dd0003b05900038034b000c010b0007,
0x10008572086b261f0056000f4b007e0d4b007d0acb00690a8b00580d30008b6a10001f32100042,
0x50c2808250a900a8b004a0f4b006f0d30008b0cd0008c018b000903cb000e0610007c014b0008038b000d05d0003e,
0xb001707e5090108250ac00a4b00440f650c0908640d3f0d30008b0cd0008c0ad0008d034b000c05900038022b000b014b0008038b000d05d0003e03cb000e0610007c00eb0002018b0009,
0x10008a4ec856992fc83e1d2ec83e191c003e004ac844891cc0440007c50c1808850a880f4b005d0a4b00230ab0008e1f0056000ad0008d0d30008b21006600414866630cd0008c2dd0003b2bd000132cd000162ad0001248d0001c018b000903cb000e0610007c014b0008038b000d05d0003e3150002639500029,
0x50c0b0a8b005c0f4b00830d70008f0cd0008c0d30008b032b000400eb0002006b00000610007c,
0x1000880d4b00810a4b00420fb00090,
0x50e070f4b00460acb003311cb00480fb00090088b001a0870003108250b100cd00091006b000000ab000102eb00030610007c05d0003e038b000d014b0008,
0xb00720ae509400d650a0b0a50009207cb00170870003108250b100cd000910fb00090010b0007034b000c0590003805d0003e006b000000eb0002032b00040610007c014b0008038b000d,
0xb001708250a8407e5094008650d100a4b00450ccb007f0acb00700f4b00850d4b00840610007c03cb000e018b000905900038034b000c010b00070670007d038b000d014b0008,
0x1000940d3000930fb00090,
0x859162e10003c6a10001f0b100095,
0x859132d500023695000800b100095,
0xa01d39d4855d38d4957931c40400099487bc31f30008508050c280f4b00360a8b001e79487d43199000141a10003f895000816d500097018b000903cb000e0610007c3950002969500080,
0x50868087000310830002f07e5086005d0003e0610007c0b10009505900038034b000c010b0007,
0x1000980a70008872086b260af000996a10001f32100042,
0x10002f08050c2807e4096f0f4b00740a8b004f0a4b00350d70009a0af0009905d0003e018b000903cb000e0610007c010b0007034b000c059000380b100095,
0x97be323aa011ea16a01e370083f1e1c003e0081486b6391486ba307c50a1821406800514868a321006600414866631590001715d000191610001b1990001419d000396e1000966c10002189500081014b0008038b000d05d0003e31500026395000294950002c,
0x7a0023aa011e0f4508c070083f1e07cb001708240adf21406800210066001590001715d000191610001b010b0007034b000c059000380b1000956e1000966c100021014b0008038b000d05d0003e,
0x50c090f4b003a0a8b001f0a70009d08650c900d70009c0cd0009b79487d4303cb000e0610007c00eb0002018b00093950002969500080,
0x10003108240adf084508480610007c014b0008038b000d05d0003e010b0007034b000c059000380b100095,
0x83f1e702a011e07c50c1823807a0021406800210066000cd0009b6e1000966c1000211590001715d000191610001b018b000903cb000e0610007c,
0x10002f0805082807e409cf0b10009505900038034b000c010b000705d0003e,
0x1000a10a8b002c0f7000a00a70009f0ad0009e0d70009c0cd0009b79487d433950002969500080,
0x10002f08050c2807e4096f0f4b00730a4b00340a8b004e0af000990d3000a205d0003e018b000903cb000e0610007c010b0007034b000c059000380b100095,
0xb00540aa508a011e5100707cb001708cb001b08250a900d3000a208650c900cd000a3010b0007034b000c059000380b100095006b000000ab000102eb0003014b0008038b000d05d0003e0610007c03cb000e018b0009,
0x50c0b0a8b00520f4b00790d7000a40d3000a20cd000a30610007c006b000000eb0002032b0004,
0x969e3216a011ea16a01e370083f1e1c003e0099487bc307c50c1823807a0079487d43210066000cd000a31590001715d000191610001b1990001419d000396e1000966c10002189500081018b000903cb000e0610007c3950002969500080,
0x1000310845084808250ac00a4b00290f7000a681486b6379487d430d3000a2414866630cd000a30ab000a10ad000a50610007c010b0007034b000c059000380b100095014b0008038b000d05d0003e315000263950002969500080,
0x5084808640daf0a4b00280f4b00630d7000a70ab000a10ad000a50cd000a30d3000a2010b0007034b000c059000380b100095018b000903cb000e0610007c,
0x10006d0b1000950fb000a8,
0x10002f05d0003e07f000a9,
0x1000310610007c083000aa,
0xb001707f000a9087000ab083000aa]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0223 : runProof (geometry 9 ⟨2,0,2,2,3⟩ data0223 wits0223)
    .empty 1 track0223 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0313 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0x1c0000000023,
0x2c0000000023,
0x4c0000000023,
0x3c0000000123,
0x780000000123,
0x18000000000133,
0x28000000000133,
0x48000000000133,
0x88000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xc0000000000133,
0x1e000000000000102,
0x200e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x816000000000000102,
0x1016000000000000102,
0x200016000000000000102,
0x80000016000000000000102,
0x1806000000000000102,
0x2806000000000000102,
0x80000806000000000000102,
0x3006000000000000102,
0x201006000000000000102,
0x401006000000000000102,
0x80001006000000000000102,
0x202006000000000000102,
0x600006000000000000102,
0x80200006000000000000102,
0x40001a000000000000102,
0x280a000000000000102,
0x20080a000000000000102,
0x40080a000000000000102,
0x8000080a000000000000102,
0x40100a000000000000102,
0x20200a000000000000102,
0x60000a000000000000102,
0x8040000a000000000000102,
0x1812000000000000102,
0x80000812000000000000102,
0x201012000000000000102,
0x401012000000000000102,
0x80400012000000000000102,
0x80200802000000000000102,
0x80400802000000000000102,
0x601002000000000000102,
0x80401002000000000000102,
0x80600002000000000000102,
0x81c000000000000102,
0x201c000000000000102,
0x20001c000000000000102,
0x180c000000000000102,
0x280c000000000000102,
0x40080c000000000000102,
0x8000080c000000000000102,
0x300c000000000000102,
0x40100c000000000000102,
0x8000100c000000000000102,
0x20200c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x200814000000000000102,
0x80000814000000000000102,
0x3014000000000000102,
0x201014000000000000102,
0x80001014000000000000102,
0x202014000000000000102,
0x80002014000000000000102,
0x80200014000000000000102,
0x80001804000000000000102,
0x80002804000000000000102,
0x203004000000000000102,
0x80003004000000000000102,
0x80202004000000000000102,
0x2818000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x201018000000000000102,
0x401018000000000000102,
0x202018000000000000102,
0x402018000000000000102,
0x401808000000000000102,
0x403008000000000000102,
0x602008000000000000102,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2010000000000000000020000800000547,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits0313 : List Nat := []

set_option maxRecDepth 50000 in
def track0313 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x854502c86001038860040,
0x856902c86001048860080,
0x86b203086002068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100004014b0007,
0xc00018b0008,
0x100007018b0008,
0xe0001cb0009,
0x7010600ab0001006b0000022b000a,
0x7010a00eb0002006b0000022b000a,
0x7010c00eb000200ab0001022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0x100002034b000b,
0x81a132950000f2cd00014034b000b,
0x1c00038b000c,
0x100005038b000c,
0x81c232950000f30d00016038b000c,
0x1e0003cb000d,
0x81e432950000f38d0001803cb000d,
0x2000040b000e,
0x2200044b000f,
0xb0068038b000c,
0xb0069038b000c,
0xb006a03cb000d,
0xb006b03cb000d,
0xb006c040b000e,
0xb006d040b000e,
0xb00130670002b0630002905f00027,
0x2c000590002d,
0x1000030590002d,
0x82c1529d0000e2cd000140590002d,
0x82c162a10000b2d10001e0590002d,
0x5100711cb00210f8b00200d4b001f0b0b001e006b000000ab000102eb0003,
0xb002a0d250e440f650e240630002901cb0009040b000e,
0x906eb152a0116636a00eb23807a0021406800210066006e0859161f4058000f4b002f0d0b002c0ccb00280b0b002511f000330ad00032614704e31ac03400068b001408cb00181c4040001c8042001cc04400630844ea088b0017610704e20670002b4308426a084b001641070462063000293308402a080b00151590001515d000171610001919d0002e6a10001a2e1000312b10000c3110002102eb000300ab0001,
0x952b01eaa010e4c9000091f005600210066000acb00380ccb003f0fa50c2423807a00508704a00670002b063000291ec05400155000131590001515d00017161000196c10001d018b000803cb000d,
0x50c840f8b00420ccb003e018b000803cb000d,
0x68000d0b0041217000350fa50c240f5000360670002b06300029018b000803cb000d,
0x93f1e1c2a00e3702a011e6e0859161f405800210066000b0b00300ccb00330fa50c2423807a00214068000ae50e44088b001711d0003754a854f064a81af2652808f3656a00f31d00460008cb00181ac03400068b0014614704e3610704e2608704e00670002b063000290a900034084b00166c10001d1990001219d0002e1590001515d00017161000196a10001a2e100031018b000803cb000d02eb0003034b000b00ab0001010b0006040b000e01cb0009,
0x50c840f8b00370ccb00320f7000380ae50e44088b001711d0003754a854f064a81af2652808f3656a00f31d00460008cb00181ac03400068b0014614704e3610704e2608704e00670002b063000290a900034084b0016018b000803cb000d01cb0009040b000e02eb0003034b000b00ab0001010b000619900012,
0x50e240f4b00400acb00350fa50ca40d30003911d0003754a854f00a900034608704e0084b0016088b001764a81af2652808f3656a00f31d00460008cb00181ac03400068b0014614704e3610704e20670002b0630002901cb0009040b000e018b000803cb000d02eb0003034b000b00ab0001010b000619900012,
0x954d01eea010e4c9000091f005600210066000acb004f0ccb005a155000131590001515d00017161000196c10001d,
0x906eb152a0116636a00eb210066006e0859161f4058000ccb00470b0b00440ae50e4411d0003b588704c01c4040001c8042001cc04400630844ea088b00174308426a084b0016410704623308402a1e8052005ca852f0608704e064a81af2652808f3656a00f31d00460008cb00181ac03400068b0014614704e3610704e20670002b214068000d650a440a50003a080b0015063000291590001515d000171610001919d0002e6a10001a2e10003101cb0009040b000e038b000c014b000702eb0003034b000b00ab0001010b0006199000122b10000c31100021,
0x50e440acb004d11cb005d0f607a0023b0003c0d650a4406300029080b0015088b00170a50003a01cb0009040b000e014b0007038b000c,
0x50a840ccb00590d4b005c014b0007038b000c,
0x50a840d4b004a0ccb0046014b0007038b000c,
0xb005b0d650a840f650e240cc50e640ad0003f11d0003e0d30003d0670002b06300029080b0015088b00170a50003a014b0007038b000c01cb0009040b000e,
0x7a000f4b006723aa010e0fa50c84210066000cc70b4479a8434c7ba81f4e7c2a014e0d650a4421406800080b0015084b00161e8052001ec054000ae856d01f0956d03c9000080a900040588704c05ca852f00a50003a608704e064a81af2652808f3656a00f31d00460008cb00181ac03400068b0014614704e3610704e20670002b06300029155000131590001515d00017161000196c10001d018b000803cb000d6b90001c014b0007038b000c02eb0003034b000b00ab0001010b000619900012,
0x50a840ccb00650d4b00660fa50ca40d3000410ae856d03c9000080a9000405ca852f00a50003a64a81af2652808f3656a00f31d00460008cb0018084b0016080b0015608704e0610704e2614704e3588704c01ac03400068b00140670002b06300029014b0007038b000c018b000803cb000d034b000b010b00061990001202eb000300ab0001,
0xa011e210066007008591e0ccb00280b0b00251590001515d00017161000196c10001d,
0x6600212a011e0ccb00227009591e0b2058001590001515d00017161000196c10001d,
0x510090f8b00200d4b001f0b0b001e0af00033088b001d08e046001d2a00e31f50004411d00043614704e31ac03400068b00140670002b063000291c003e0030083e1e07d00042044b000f00eb00021990001219d0002e2c10000d2e10003102eb000300ab0001,
0x5100b0d4b002d0b0b002411cb002f0f8b002e0f607a0023b00045068b00140670002b06300029006b000000eb0002032b0004,
0xb001b08e0460008250a051d2a00e30d4b00571f49591e0b28591e702a011e21006600614704e31ac03400068b00140670002b063000291c003e0030083e1e07d000420a50004621406800038b000c00ab00011990001219d0002e6c10001d1590001515d00017161000192c10000d2e10003102eb0003,
0x508600b0b00520acb00490cf0004707d00042010b0006034b000b0590002d,
0x96b2321aa001d6947070371687d6323c07c0008e046000f870d141d2a00e36da83f1c1f49591e6fa81b1e702a011e41470463614704e31ac03400068b00140670002b063000291c003e002fc83e1d30083e1e07d000423150002217d0002018100023185000251890002600eb0002032b00041990001219d0002e6b90001c6c10001d034b000b1590001515d00017161000192c10000d2e1000312bd000112dd0003002eb000300ab0001,
0x8434e084b001c7a087d467c2a014e08a50e440f8509401f0056000630002907d00042214068001e8052006c10001d6a10001a15500013159000151610001901cb0009040b000e010b0006034b000b0590002d,
0x510090b0b00430f8b00480d4b00470af0004a3a081e4639870a440ce066002130004981688fe326008e0011d00048614704e3068b00140670002b06300029a16a01e31c003e0007d000420a50004621406800044b000f00eb000203cb000d2a10000b19d0002e1990001202eb000300ab0001,
0x10004a0acb004511cb00583a081e460b2508c439870e440f607a0023b0004b0a500046214068000670002b0630002907d0004203cb000d2a10000b010b0006034b000b,
0x510090b0b002311cb002c0f8b002b0d4b0029044b000f00eb0002,
0x508440b0b00550acb004c07d000420a50004d0d30004c068b00140670002b06300029010b0006034b000b,
0x50a84080b001a0d4b00530ccb005008a50e240b25084407d000420a50004d0d30004c068b00140670002b0630002911d0004e014b0007038b000c01cb0009040b000e010b0006034b000b,
0x10002a084b0019,
0xb00540f70004f0b2508440ad0003f0a50004d0d30004c068b00140670002b0630002907d0004208100050010b0006034b000b,
0x10002c088b001c,
0x409cf0b0b003d0acb003807d000420a900051010b0006034b000b0590002d,
0xa00d31d0046001a092f2e08cb001d73086b2a21806a00742a012e5d4856d308a50e440d4509201f005600594704c31ac03400068b00140670002b0630002907d000421c4040003308402a081000501ec054003d4854530a900051199000126c10001d6b10001b1550001315d000171610001901cb0009040b000e010b0006034b000b0590002d2d50001f395000242b10000c3110002102eb000300ab0001,
0xa011e7008591e210066000b0b00300ccb00330af0005411d000530fa50c2423807a0030083e1e07d000420a9000510850005206300029214068001590001515d00017161000196c10001d018b000803cb000d2c10000d2e100031,
0x509200acb00360d606a0021aa005d3fc83e5d3bc8424d3dc8545526008e0039c80c4511d0003639870e440f7000550670002b07d000420a900051085000520630002921406800010b0006034b000b0590002d17d0002018500025189000262bd000112dd00030018b000829d0000e,
0x50c840f8b00640ccb005e0d650a440ae509010b2508840a5000560670002b07d00042081000500a9000510850005206300029018b000803cb000d014b0007038b000c034b000b0590002d022b000a010b0006,
0x509400a4b003c0acb00620fa50ca40b2508a00d300057085000520a90005107d000420670002b06300029010b0006034b000b0590002d018b000803cb000d,
0x2e0005d00058,
0x10000605d00058,
0x82e2529d0000e30d0001605d00058,
0x82e262a10000b3110002105d00058,
0xb00100590002d05d00058,
0xb00110590002d05d00058,
0xb00120590002d05d00058,
0x1000520630005d,
0x704c10630005d00ab00010670005e,
0x704c30630005d02eb000300ab00010670005e,
0x705c306b0005f0630005d02eb000300ab00010670005e,
0x705400630005d06b0005f,
0x705420630005d02eb000306b0005f,
0x705c00670005e0630005d06b0005f,
0x705c20670005e0630005d02eb000306b0005f,
0x7050100ab000106b0005f,
0x705c10670005e0630005d00ab000106b0005f,
0x7050302eb000300ab000106b0005f,
0x705830670005e02eb000300ab000106b0005f,
0x420008500060,
0x8434a6b10001b0850006079100065,
0x100028080b001505d00058,
0x3e0007d0006e,
0x83e1d2bd000112dd0003007d0006e,
0x83e1e2c10000d2e10003107d0006e,
0xa01e319d0002e199000121c10006f,
0x80be399500063014b0007a1700072,
0x81de399500063038b000ca1700072,
0x81de299100067038b000ca1300073,
0xa011e2100660023807a007008591e0ccb00270f4b002d0b0709600d686be180a869e060c868e12140680040c80a61408708601590001515d00017161000196c10001d30100071a0f0007498d00069a0b000759890006658d0006138d00018014b0007,
0xa001d214968e32100660026008e0023c07c0023807a0061686be321806a000ccb002611cb002c0f8b002b0f4b002a0d4b00290d30007641481c6340c80a614087086038d00018014b000739500024038b000c99500063a1700072595000622fd0007018900026185000251810002317d00020,
0x86b340d4b004f6d870f14358852340a5000770670005e2d90002f3190005a,
0x86b340d4b004e6d870d140fa07c0023ea003d26008e0011d0007875aa01340ae50f0523807a003588523437c9403d35c852351cc044001489030b1509070b1749190b6b68458b8b6843cb9b6a01cb088b001a6ac8470908cb001b082040001c6a01c31e8052000a5000770630005d18100023185000251890002615d00017161000191c90006c040b000e00ab0001022b000a06b0005f6950006a2ad0001068d000681c10006f995000631a10005919d0002e199000128950006b085000606b10001b2fd000702dd0003031d0005b2d90002f3190005a,
0x50a0b0d4b00560ccb00510b2508c40f7000790a50007705d00058006b000000eb0002032b0004010b0006034b000b07d0006e0630005d0670005e,
0x859340b0b005571870f24358852340a5000770d30007a0670005e2d90002f3190005a,
0x509400acb004b0a5000770d30007a010b0006034b000b0590002d07d0006e,
0x8e0011d0007b262a003775aa01341cc044001d0046001489030b1509070b1749190b6b68458b8b6843cb9b6a01cb6ac8470908cb001b3649043714ea01ca9b0845ca088b001a082040001c6a01c31e80520036085236354852330a50007723c07c000f90007c1c90006c15d000171610001918100023185000252d50001f315000222e1000313210005c1a10005919d0002e1590001515500013991000677b10006d1c10006f99500063199000126950006a2ad0001068d000688950006b085000606b10001b,
0x508c40b0b00540f607a0023b0007d0d30007a0a500077010b0006034b000b07d0006e0630005d0670005e,
0x54000a90007e,
0xa003d23c07c0037c9403d26008e000f8b00601c6a01c335c8523511c509840ae509040b2508841e80520023807a000ce50d041810002318500025189000262fd000701990001219d0002e1a100059995000631c10006f31d0005b2dd00030010b0006034b000b07d0006e0670005e06b0005f0a90007e0850006003cb000d018b0008,
0x409cf0b0b003a0acb00340a90007e07d0006e0590002d034b000b010b0006,
0xa001d2109676023c07c007090000a21806a000f8b00330d4b00312140680080a869e023807a0026008e0011d000810a7000800ce50d0417d000201810002318500025189000262fd00070789000640a90007e0850006006b0005f03cb000d018b000898900066a0b00075,
0x8412e080b001a72086b26742a012e08a50e440d4509201f0056000ad0008211d000810a7000800ce50d0423807a006c10001d6a10001a3210005c1550001315d00017161000191ed0007f01cb0009040b000e0630005d010b0006034b000b0590002d07d0006e0a90007e018b000803cb000d06b0005f08500060,
0x50a090ccb005f0d4b00630ae509040b2508840f700083038b000c05d0005800eb0002010b0006034b000b07d0006e0a90007e06b0005f0670005e,
0x509200acb00360a90007e07d0006e0590002d034b000b010b0006,
0x1000850d606a0021aa005d26008e0011d000360a7000843fc83e5d3bc8424d3dc8545539c80c4539870e440f7000832140680017d0002018500025189000260a90007e085000600670005e07d0006e2bd000112dd00030018b000829d0000e,
0x508a00a90007e07d0006e0590002d034b000b010b00060d300086,
0xb00390a7000800ce50d040b3000870d300086018b000803cb000d06b0005f085000600a90007e,
0xb00610d3000860b3000870f700088,
0xb003b0d3000860b3000870f700088,
0x5090506b0005f022b000a00ab00010a90007e07d0006e034b000b0ad000890a50008a]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0313 : runProof (geometry 9 ⟨2,0,3,1,3⟩ data0313 wits0313)
    .empty 1 track0313 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0322 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0x2000000113,
0x1c0000000023,
0x2c0000000023,
0x4c0000000023,
0x3c0000000123,
0x780000000123,
0x78000000000033,
0xb8000000000033,
0xf0000000000033,
0x38000000000133,
0x58000000000133,
0x68000000000133,
0xc8000000000133,
0x70000000000133,
0xe0000000000133,
0xe000000000000102,
0x16000000000000102,
0x806000000000000102,
0x1006000000000000102,
0x2006000000000000102,
0x200006000000000000102,
0x400006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x200a000000000000102,
0x20000a000000000000102,
0x40000a000000000000102,
0x8000000a000000000000102,
0x812000000000000102,
0x1012000000000000102,
0x2012000000000000102,
0x200012000000000000102,
0x400012000000000000102,
0x80000012000000000000102,
0x2802000000000000102,
0x200802000000000000102,
0x80000802000000000000102,
0x201002000000000000102,
0x202002000000000000102,
0x402002000000000000102,
0x600002000000000000102,
0x80200002000000000000102,
0x80400002000000000000102,
0x1c000000000000102,
0x80c000000000000102,
0x100c000000000000102,
0x200c000000000000102,
0x40000c000000000000102,
0x8000000c000000000000102,
0x814000000000000102,
0x1014000000000000102,
0x2014000000000000102,
0x1804000000000000102,
0x2804000000000000102,
0x3004000000000000102,
0x202004000000000000102,
0x80002004000000000000102,
0x818000000000000102,
0x1018000000000000102,
0x2018000000000000102,
0x2808000000000000102,
0x401008000000000000102,
0x202008000000000000102,
0x402008000000000000102,
0x1810000000000000102,
0x2810000000000000102,
0x80000810000000000000102,
0x201010000000000000102,
0x401010000000000000102,
0x202010000000000000102,
0x402010000000000000102,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x10000000000000000000100800000547,
0x2010000000000000000020000800000547,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits0322 : List Nat := []

set_option maxRecDepth 50000 in
def track0322 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x81c222906000230860020,
0x852302c86001030860020,
0x80c4128c6000138860040,
0x842482a86000838860040,
0x866603086002038860040,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x70205006b000002eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x7010600ab0001006b0000022b000a,
0x7010a00eb0002006b0000022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0x1a00034b000b,
0x100002034b000b,
0x1c00038b000c,
0x100003038b000c,
0x1e0003cb000d,
0x2000040b000e,
0x2200044b000f,
0xb0057038b000c,
0xb0058038b000c,
0xb005903cb000d,
0xb005a03cb000d,
0xb005b040b000e,
0xb005c040b000e,
0xb0013067000220630002005f0001e,
0x2c0005900024,
0x82c1529d0000a2cd0000f05900024,
0x82c162a1000082d10001805900024,
0x100021084b0018,
0x50e0711cb00250f4b00230d0b00210acb001e006b000000ab000102eb0003,
0x50c050f8b003a0f4b00390ccb003403cb000d00ab0001,
0xb00350d250e440f650e240630002001cb0009040b000e,
0x5100b0f8b002a0d4b00280b0b00260af0002b11d0002a0a900029068b00140670002206300020006b000000eb0002032b0004,
0x50c070ccb004c0f8b004f0f4b004e006b000000ab000102eb0003,
0xb004d0fa50c240d250a440f450ac40d50002d0ae50909067000220630002008eb00170a50002c018b000803cb000d014b0007038b000c034b000b0590002400eb0002022b000a,
0x5100b11cb00400f8b003f0d4b003e0b0b003b006b000000eb0002032b0004,
0xb004811e50e440d650a4401cb0009040b000e014b0007038b000c,
0x50a840ccb00440d4b00460d3000300ad0002f0ab0002e0a50002c068b00140670002206300020014b0007038b000c,
0x510070f8b002a0d4b00280b0b0026006b000000ab000102eb0003,
0x50c070ccb00320f8b00370f4b0036006b000000ab000102eb0003,
0x50c840ccb00330f8b00380f607a0023aa012e74092f2e1a2a00d373086b2a21806a000d5000331f0056000ad0003211d0002a0a6852f05d4854d35c8854d01ec05400608704e0588704c0594704c31c4040003308402a64a81af2652808f3656a00f31d0046001ac03400068b0014614704e3610704e20670002206300020018b000803cb000d1550000e15d00011161000136c1000161990000d6b10001502eb0003034b000b00ab0001010b00062b1000093110001a,
0xa010e214068002100660023807a000d0b00460ccb00450f4b00471550000e1590001015d00011161000136c100016,
0xb00440ce50a840d250a440d5000351ec95470349000041e805200408704601f0056000ad0002f068b00140670002206300020014b0007038b000c,
0x5100711cb00250f8b00240d4b00220b0b001f0a70003644a856f00ad0002f0ab0003464a81af2652808f3656a00f31d0046004d4706934c87069008cb001b08b00031608704e0610704e2614704e31ac03400068b0014067000220630002008100028006b000000ab000102eb0003034b000b010b00061990000d00eb0002032b0004,
0x100023088b001a0870003706300020,
0x50a440d0b004a0d50002d0b2508880ae50909014b0007038b000c010b0006034b000b0590002400eb0002022b000a,
0x409cf0b0b00300acb002a0fa87dc399686be30d5000330a700039614704e3594704c30670002206300020a16a01e31c003e008947078308eb001608ab001507d0003808100021010b0006034b000b05900024032b000400eb000219d000251990000d02eb000300ab0001,
0x50a050d4b00430d0b00420ccb00410b25084407d00038081000210ad0002f0ab0003a068b00140670002206300020038b000c00ab0001010b0006034b000b,
0x5100b11cb00250f8b00240d4b00220b0b001f0a70003b0ab0003a068b00140670002206300020006b000000eb0002032b0004,
0x50a050d4b004b0d0b004a0ccb00490ae50901080b001c0b2058001f6a00e31d00460008cb001d08b000230870003c1ac03400068b00141c003e0007d00038614704e30670002206300020038b000c00ab0001034b000b05900024022b000a02eb000319d000251990000d,
0xa001d26008e0023c07c0023807a0021806a00214068002100660011cb00310f8b00300f4b002f0d4b002e0d0b002d0ccb002c2fc83e1d0b2058001f6a00e31d00460008cb001d08b000230870003c1ac03400068b00141c003e0007d00038614704e3067000220630002017d000191810001b1850001c1890001d02eb000300ab000119d000251990000d2bd0000c2dd00026,
0x856f0449000360ad0002f0ab0003d0a50003e64a81af2652808f3656a00f31d004600080b001c08cb001d08b000230870003c1ac03400068b0014614704e3610704e2608704e002eb000300ab00011990000d010b0006034b000b,
0x10003f0670002206300020,
0x2e0005d00040,
0x82e262a1000083110001a05d00040,
0xb00100590002405d00040,
0xb00110590002405d00040,
0xb00120590002405d00040,
0x704c00630004306700044,
0x704c10630004300ab000106700044,
0x705c306b000450630004302eb000300ab000106700044,
0x705420630004302eb000306b00045,
0x705c0067000440630004306b00045,
0x705c2067000440630004302eb000306b00045,
0x705430630004302eb000300ab000106b00045,
0x50c070ccb00510f8b00560f4b00550b2409e70ad0002d006b000000ab000102eb0003010b0006034b000b05900024,
0xb001507d0001f05d00040,
0x50a090d0b004a0ccb0049038b000c05d0004000eb0002,
0x97ac439870e4449870c8459a82acc0f607a005ba904cd23aa013614ea01ca1509074b9b0845ca7b6845cb5ac844c95a8844c81cc044009b6a01cb1c8042003a9000063ac842497b08434a0670004406300043054b000515d00011161000131550000e1590001019d000251a1000417950004c9910004b9950004858d00047589000466b100015791000492ad0000b38d00012,
0x5088808b000505bea00cd760859361f4058001e8052003608523621806a0072086b260d50004d010b0006034b000b059000241790001717d000191890001d321000426a1000142e100027,
0xb005211e50e440ce50a18088b00190830001f01cb0009040b000e06300043014b0007038b000c05d00040,
0x50c070ccb00500f8b00540f4b00530d30005207e509050ad0004f0b3000510d50004d06b00045022b000a034b000b02eb000300ab0001006b0000,
0xa01c31c4040001c003e00080b001c07cb001a08b00023087000531e8052001990000d19d000251a1000419950004806300043,
0xb002d0b2508280d250e440830004e11d0002a0a700054010b0006034b000b0590002401cb0009040b000e06300043,
0xb00190830001f05d00040,
0x50c050f8b00300f4b002f0ccb002c0a70005403cb000d00ab0001,
0x10005607e409cf08b000550b100057010b0006034b000b05900024,
0x50c050f8b002a0f4b00290ccb00270af000580a70005403cb000d00ab0001,
0x10000740a868e00d0b002d0ccb002c60a86be00b2409cf0d4509200a700054a0a81de2a1280be3a16a01e31c003e0007cb001a08b0002308700059589000469890004a010b0006034b000b059000249910004b038b000c99500048014b000719d000251990000d06300043,
0x10003211cb002b0af0005a08cb001d08b00023087000590a70005406300043,
0x50a090d4b00430d0b00420ccb0041038b000c05d0004000eb00020ab0005b,
0x1000505bea00cd76086b3621806a001e805200360852361f4058006e0859160b10005c1790001717d000191890001d2e1000276a10001432100042,
0x50e070d0b004611cb00480f4b00470d70005d0890005607e508440b10005c006b000000ab000102eb00030ab0005b010b0006034b000b06300043,
0x50a090d4b003e0d0b003d0ccb003c0af0005e0ab0005b00eb000205d00040038b000c,
0xa001d2fc83e1d26008e0023c07c0023807a0021806a00214068002100660007d0005611cb00250f8b00240f4b00230d4b00220d0b00210ccb002008b0002917d000191810001b1850001c1890001d2dd000262bd0000c0ab0005b,
0x10005c0a500060,
0x10005f0a500060,
0x50848087000620a50006005900024034b000b010b00060b100061,
0x1000230630004308700062,
0xb003c0ab0005b0af00063,
0xb003e0ab0005b0af00063,
0x50a880d5000660a50006005d00040038b000c014b000708b000640cd00065]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0322 : runProof (geometry 9 ⟨2,0,3,2,2⟩ data0322 wits0322)
    .empty 1 track0322 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data0412 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x200000113,
0x400000113,
0x800000113,
0x1000000113,
0xc0000000023,
0x140000000023,
0x240000000023,
0x440000000023,
0x18000000000133,
0x28000000000133,
0x48000000000133,
0x88000000000133,
0x90000000000133,
0xa0000000000133,
0xc0000000000133,
0x1006000000000000102,
0x2006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x200a000000000000102,
0x40000a000000000000102,
0x80000802000000000000102,
0x600002000000000000102,
0x80400002000000000000102,
0x80c000000000000102,
0x80000804000000000000102,
0x201004000000000000102,
0x818000000000000102,
0x2808000000000000102,
0x400808000000000000102,
0x80000808000000000000102,
0x3008000000000000102,
0x402008000000000000102,
0x80000810000000000000102,
0x202010000000000000102,
0x80002010000000000000102,
0x601000000000000000102,
0x8000000000000000000080400000447,
0x10000000000000000000100800000547,
0x20000000000000000000201000000647]

set_option maxRecDepth 50000 in
def wits0412 : List Nat := []

set_option maxRecDepth 50000 in
def track0412 : List Nat := [0x2a00054b0005,
0xb0030038b000b,
0xb003103cb000c,
0xb0032040b000d,
0x50a540d4b001a0d0b0019080b001608e046001d2a00f3654704f31ac03400068305f3067000040630000305f00002014b0007038b000b02eb000300ab000119900001,
0x50e640acb001d11cb0020088b001808e046001d2a00f3654704f31ac03400068305f3067000040630000305f0000201cb0009040b000d02eb000300ab000119900001,
0x50e340f4b002111cb00220fa50c840cd000060a900005084b0017088b001808e046001d2a00f3654704f31ac03400068305f3067000040630000305f0000201cb0009040b000d018b000803cb000c02eb000300ab000119900001,
0x508840b0b00260a8b002307cb001508e046001d2a00f3654704f31ac03400068305f3067000040630000305f000020a500007010b0006034b000a02eb000300ab000119900001,
0xb002c11e50e640b2508640ad0000807cb0015088b001808e046001d2a00f3654704f31ac03400068305f3067000040630000305f0000201cb0009040b000d010b0006034b000a02eb000300ab000119900001,
0xb002d0f650e240b25084407cb0015088b00180d650a840cd000090a500007080b001608e046001d2a00f3654704f31ac03400068305f3067000040630000305f0000201cb0009040b000d010b0006034b000a02eb000300ab000119900001038b000b014b0007,
0x50c940f8b002b084b00170d650a840cd000090a500007080b001608e046001d2a00f3654704f31ac03400068305f3067000040630000305f00002018b000803cb000c02eb000300ab000119900001038b000b014b0007,
0xb002e11f0000a0b2508440ad0000b0d650a840cd000090a500007080b001607cb001508e046001d2a00f31ac03400654704f3068305f302eb000300ab000119900001038b000b014b0007034b000a010b0006,
0x10000c067000040630000305f00002,
0x2c000590000d,
0xb000e0590000d,
0xb000f0590000d,
0xb00100590000d,
0xb00110590000d,
0x705e3063000100670001105f0000f02eb000300ab000106b00012,
0xa01e319d0000e19900001a1500013,
0x3e001c300014,
0xb001207f00015,
0xb001307f00015,
0xb001407f00015,
0xb001507f00015,
0x50ca40f8b002f0a8b00250670001105f0000f0850001703cb000c018b0008,
0x10001a0d250e440f650e2405f0000f0630001008900018040b000d01cb0009,
0x510070f8b00280d4b00270b0b00260af0001b08d00019006b000000ab000102eb0003,
0x510070f8b001f0b0b001c0a650a840af0001b0cd0001c08d00019006b000000ab000102eb0003014b0007038b000b0670001108100016,
0x50b040d0b002a0a4b001e0d70001d0cd0001c0af0001b014b0007038b000b06b0001208100016,
0x5080b0b0b002c0a8b00240a4b00200590000d006b000000eb0002032b000411f0001e,
0xb001b0aa50d840a650b8411f0001e018b000803cb000c0670001106b0001208500017014b0007038b000b08100016,
0xb002911f0001e0cf00020,
0x10001f0ad000210cf00020]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked0412 : runProof (geometry 9 ⟨2,0,4,1,2⟩ data0412 wits0412)
    .empty 1 track0412 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data1113 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x3e00000013,
0x600000113,
0xc00000113,
0x1800000113,
0x3000000113,
0xc0000000123,
0x180000000123,
0x300000000123,
0x18000000000133,
0x30000000000133,
0x90000000000133,
0xa0000000000133,
0x1e000000000000102,
0x80e000000000000102,
0x200e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x816000000000000102,
0x1016000000000000102,
0x2016000000000000102,
0x400016000000000000102,
0x80001006000000000000102,
0x80200006000000000000102,
0x81a000000000000102,
0x201a000000000000102,
0x20001a000000000000102,
0x40001a000000000000102,
0x40200a000000000000102,
0x8040000a000000000000102,
0x200812000000000000102,
0x600012000000000000102,
0x81c000000000000102,
0x101c000000000000102,
0x201c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x3014000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x600080600002000000000000006,
0xa00080003004000000000000006,
0xc00080000818000000000000006,
0xe00080000806000000000000006,
0x1200000402808000000000000006,
0x1400000401014000000000000006,
0x160000040100a000000000000006,
0x1800000202012000000000000006,
0x1a0000020200c000000000000006,
0x1c00000201810000000000000006,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x100000000000000000001000000647,
0x20000000000000000000201000000647]

set_option maxRecDepth 50000 in
def wits1113 : List Nat := []

set_option maxRecDepth 50000 in
def track1113 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x80e8128c6000148860080,
0x70006006b000000ab0001,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x100001010b0006,
0x100003014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x10000601cb0009,
0x7010e00eb000200ab0001006b0000022b000a,
0xb003d038b000c,
0x1a0003500014,
0x10000203500014,
0x81a132950000a2cd0000d03500014,
0xb004003cb000d,
0x1c0003900018,
0x10000403900018,
0xb003e05cb001003900018,
0x2c000590001b,
0x82c162a1000072d1000160590001b,
0xb003f080b001303900018,
0x5100711cb001b0f8b001a0d4b00190b0b0017006b000000ab000102eb0003,
0xb003c0f4b00210d0b002011eb00350cc50860010b0006035000140590001b,
0x97ad323aa012d5d6a00d373c86b2d21806a000d4509204d4856931f0056001a002e0007d0001e1c40400033c8402d31c82e251ec05400179000151990000c010b0006035000140590001b2d5000172bd0000b29d0000930d0000e,
0x96b3e21aa00c3782a013e59487ac323807a000f4508c07008591e1f4058001a002e001c003e0030083e1e07d0001e1e8052001990000c19d0001c15d0000f16100011010b0006035000140590001b6c1000132c1000082e10001d,
0x50a840ccb002f0d4b00300d2b00390aa509010f850940014b000703900018035000140590001b022b000a010b0006,
0x50a900d4b002c0ccb002a014b000703900018,
0xb00330f4b00310f8b00320ceb003611c509800a9000240af000230b3000223808523e30083e1e07d0001e1c4040003408402e32082e26010b0006035000140590001b2c1000082a1000073110001a2e10001d,
0x50b100d0b001d0ccb001c014b000703900018,
0x1000213d48545318001e0039481e4318402000494820836bc7030d1ac034000682021a1d00460008c20223046b000b2d500017022b000a032b000400eb0002006b0000039000180350001402eb000300ab00012950000a48d0001238d00010,
0x1000260b3000200ab0002707d0001e,
0x50a900d4b00230ccb0022014b000703900018,
0xb00340d4b002611cb00270fab00380d0508a00b1000290a90001f0af000280a70002539481e43494820831ac034000682021a1d00460008c20223046b000b07d0001e010b0006035000140590001b022b000a032b000400eb0002006b00000390001802eb000300ab00012950000a48d0001238d00010,
0xb0042084b00140830002a066504030682021a046b000b054b00050590001b006b0000022b000a02eb000300ab00010390001803500014,
0xb0044064b0012,
0x10002b05cb00410610002c,
0x40d9f0f4b00310f8b00320ceb003611c509800a9000240af0002307d0001e084b001608e046001d3000251ac03400494704830665040339481e43018b0008010b0006035000140590001b2950000a38d0001002eb000300ab0001006b0000054b0005,
0x96b3e21aa00cd782a013e5bc87acd23807a000f4508c07008591e1f4058000b10002e3bc8424d084b001608e046001d30002549470483066504031ac0340039481e434bc7028d18802200044b000f0430002d39c830451e8052003808523e3408402e32082e2630083e1e07d0001e1790001517d0001915d0000f16100011010b0006035000140590001b6c1000132bd0000b00ab000102eb0003054b0005006b00002c1000082e10001d2a1000073110001a29d0000938d00010032b00042950000a,
0x50a820ccb002f0d4b00300d2b00390aa509040f85094007d0001e014b0007010b0006035000140590001b,
0xb00330f4b00310f8b00320ceb003611c509800a9000240af0003007d0001e010b0006035000140590001b,
0xb003311cb002e0f8b002d0d6b003a0ae409af0aa508820f4508c00b10003106b0002f0430002d07d0001e010b0006035000140590001b,
0xb00370ccb00280f8b00290f6b003b0d4509200ad000290a90002607d0001e010b0006035000140590001b,
0x1000200aa409cf010b0006035000140590001b,
0x50a900d4b00190ccb00180af000340b10003307d0001e014b000703900018,
0xb00340d4b002611cb00270fab00380d0508a00a9000350af000340b1000330a70003207d0001e010b0006035000140590001b,
0xb0042084b001408300036,
0x50a820ccb002f0d4b00300d2b00390aa509010f85094007d0001e014b0007035000140590001b022b000a010b0006,
0xb00330f4b00310f8b00320ceb003611c509800a9000240af0003807d0001e010b0006035000140590001b,
0xb003311cb002e0f8b002d0d6b003a0aa508820ae508440f4508c00b10003907d0001e010b00060590001b03500014,
0xb00340d4b002611cb00270fab00380d0508a00af000340a9000350b1000330a70003a07d0001e010b0006035000140590001b,
0xb00370ccb002f0d4b00300d2b00390aa509010f850940035000140590001b022b000a010b0006,
0x50a0b0d4b002c0d0b002b0ccb002a0af0003c07d0001e006b000000eb0002032b0004,
0xb00330f4b00310f8b00320ceb003611c509800a90003d0af0003c07d0001e010b0006035000140590001b,
0xb003311cb002e0f8b002d0d6b003a0aa508820ae508440f4508c00b10003e07d0001e010b00060590001b03500014,
0xb00370f8b001f0d4b001e0ccb001c,
0xb00370ccb00280f8b00290f6b003b0d4509200a900040010b0006035000140590001b,
0x50c050f8b00250f4b00240ccb00220a8b00170af0004107d0001e084b00140830003b0a70003f063000370430002d00ab0001,
0xb00340d4b002611cb00270fab00380d0508a00a90001f0af000340b1000420a70003f08cb00150830003b0630003707d0001e0430002d010b0006035000140590001b,
0xb0041060b001105f00043,
0xb000e03f00044,
0xb00430410004503f00044]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked1113 : runProof (geometry 9 ⟨2,1,1,1,3⟩ data1113 wits1113)
    .empty 1 track1113 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data1114 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x3e00000013,
0x600000113,
0xc00000113,
0x1800000113,
0x3000000113,
0xc0000000123,
0x180000000123,
0x300000000123,
0x500000000123,
0x18000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0x81e000000000000102,
0x101e000000000000102,
0x201e000000000000102,
0x20001e000000000000102,
0x40001e000000000000102,
0x8000001e000000000000102,
0x180e000000000000102,
0x280e000000000000102,
0x40080e000000000000102,
0x8000080e000000000000102,
0x300e000000000000102,
0x40100e000000000000102,
0x8000100e000000000000102,
0x20200e000000000000102,
0x60000e000000000000102,
0x8020000e000000000000102,
0x1816000000000000102,
0x200816000000000000102,
0x80000816000000000000102,
0x3016000000000000102,
0x401016000000000000102,
0x202016000000000000102,
0x80002016000000000000102,
0x600016000000000000102,
0x80400016000000000000102,
0x80003006000000000000102,
0x80401006000000000000102,
0x80202006000000000000102,
0x80600006000000000000102,
0x181a000000000000102,
0x281a000000000000102,
0x8000081a000000000000102,
0x301a000000000000102,
0x20101a000000000000102,
0x40101a000000000000102,
0x20201a000000000000102,
0x40201a000000000000102,
0x8020001a000000000000102,
0x8040001a000000000000102,
0x40280a000000000000102,
0x8040080a000000000000102,
0x60200a000000000000102,
0x8060000a000000000000102,
0x201812000000000000102,
0x80200812000000000000102,
0x601012000000000000102,
0x80600012000000000000102,
0x181c000000000000102,
0x281c000000000000102,
0x20081c000000000000102,
0x40081c000000000000102,
0x8000081c000000000000102,
0x20101c000000000000102,
0x40101c000000000000102,
0x8000101c000000000000102,
0x20201c000000000000102,
0x40201c000000000000102,
0x8000201c000000000000102,
0x40280c000000000000102,
0x8000280c000000000000102,
0x40300c000000000000102,
0x8000300c000000000000102,
0x201814000000000000102,
0x80001814000000000000102,
0x203014000000000000102,
0x80003014000000000000102,
0x401818000000000000102,
0x202818000000000000102,
0x402818000000000000102,
0x200080603800000000000000006,
0x600080600002000000000000006,
0xa00080003004000000000000006,
0xc00080000818000000000000006,
0xe00080000806000000000000006,
0x1200000402808000000000000006,
0x1400000401014000000000000006,
0x160000040100a000000000000006,
0x1800000202012000000000000006,
0x1a0000020200c000000000000006,
0x1c00000201810000000000000006,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x100000000000000000001000000647,
0x20000000000000000000201000000647]

set_option maxRecDepth 50000 in
def wits1114 : List Nat := []

set_option maxRecDepth 50000 in
def track1114 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x83e182a8600082c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x80e8128c6000148860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100005014b0007,
0xc00018b0008,
0x100007018b0008,
0xe0001cb0009,
0x10000901cb0009,
0x70102006b0000022b000a,
0x7010600ab0001006b0000022b000a,
0x7010800eb0002022b000a,
0x7010c00eb000200ab0001022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0xb0069038b000c,
0x1a0003500020,
0x10000203500020,
0x81a132950000f2cd0001403500020,
0xb006c03cb000d,
0x1c0003900024,
0x10000603900024,
0x81c232950000f30d0001603900024,
0xb006a05cb001003900024,
0x2c0005900028,
0x10000305900028,
0x82c162a10000a2d10002205900028,
0xb006b080b001403900024,
0xb005e11cb001e0f8b001d0f4b001c0d4b001b0d0b001a0ccb0019,
0x10002d0b2058001f6a00e361481ce359481ec360c80ae158c80cc1608708e0588708c0494820831ac034000682021a1d00460008c20223046b000b1990001219d0002903900024014b0007018b000848d0001a022b000a032b000400eb0002006b00000350002002eb000300ab00012950000f,
0x81d6279081f428087096078870940039000246910001b,
0x87ae00f4b0034508710a040870860,
0x97d6123ea009370c86b2121806a000d50003060a820e261280ee311eb006121006600616a00e30cc508601f4058000b10002f80e847698128476a82e8356d8328356e83ea016d842a016e4d4856931f0056000ad0002e4408406e43c8406d4308406a42082e6642c8406941c82e6541481c6341081c6240c80a614087086039481e43184020004948208368c703011ac034000682021a1d00460008c20223046b000b1a002e001c003e0007d0002c1a4030001c4040001c8042003ac842493b08424a3bc8424d39c830453c08424e3a083046391000081990001230d0001601cb000919d00029010b000603500020059000281790002115500013161000192d50002303900024014b000738d000182c10000d2a10000a2bd0001129d0000e2b10000b2ad00010022b000a032b000400eb0002006b000002eb000300ab00012950000f48d0001a,
0x97d5e23ea00a3802a015e514868a3214068000d0508a07008591e1f4058001c003e0030083e1e1ec054001990001219d00029159000151610001931500027010b000603500020059000286c10001f2c10000d2e10002b,
0xa00d35d497ad321806a0023aa012d4d4856930d4509201f0056001a002e0007d0002c1ec0540019900012179000212d500023010b00060350002005900028,
0xb003c0f650d20018b0008,
0xb006011cb00380d0b00360ce50a900d5000340af0003373c8472d71c8352570c80b21708709200b3000324008545e3d4854530a90003118001e0039481e43184020004948208368c703011ac034000682021a1d00460008c20223046b000b30083e1e07d0002c1a4030001c40400033c8402d31c82e251c8042003c08424e3a08304639100008014b0007039000242d5000232c10000d2a10000a2bd0001129d0000e30d000162e10002b022b000a032b000400eb0002006b00000350002002eb000300ab00012950000f48d0001a38d00018,
0x96b3e21aa00c3782a013e59487ac323807a000f4508c07008591e1f4058001a002e001c003e0030083e1e07d0002c1e8052001990001219d0002915d0001716100019010b000603500020059000286c10001f2c10000d2e10002b,
0xa00b3554968b323c07c00216a014d4d4856930f8509401f0056001e80520035485233199000121790002117d000252d500023010b0006035000200590002831500027,
0x50d100ccb00490f4b0050018b0008,
0xb00480ce50a900d250a500d5000380af000377bc8474d79c8354578c80d41788709401840200068c703011a4030001c8042003bc8424d39c830450b3000363808523e3408402e32082e2630083e1e07d0002c0a5000351c4040001d00460008c202231ac034000682021a046b000b4948208339481e43014b000703900024018b00082950000f38d0001848d0001a022b000a02eb000300ab0001006b000003500020032b000400eb00022c10000d2e10002b2a10000a311000262bd0001129d0000e,
0xb005c0f650d20018b0008,
0xb005b0fa40d9f0d240b9f0f450ac00d50003a0ceb006211c509800ae509030a9000390b3000363808523e0a50003539481e43494820831ac034000682021a1d00460008c20223046b000b30083e1e07d0002c1c4040003408402e32082e26018b0008014b000703900024010b00060350002005900028006b0000022b000a2c10000d2a10000a311000262e10002b032b000400eb000202eb000300ab00012950000f48d0001a38d00018,
0xb00330fab00630d250a500d50003060a820e261280ee311eb006141481c630cc5086041081c6240c80a610ad0002e408708603910000839481e43616a00e31f4058001ac034000682021a1d00460008c20223046b000b1c003e0007d0002c014b00070390002401cb0009010b0006035000200590002838d0001819d00029022b000a032b000400eb0002006b000002eb000300ab0001199000122950000f,
0xb00680f4b00420ccb0040,
0xb004111eb00600ce50a900d50003d0fab00640ae409cf0d0508a00a90003c07d0002c014b000703900024010b00060350002005900028,
0x40f7b0d0b002c11cb002f0f4b002e01cb0009,
0xb00630ccb00290f8b002d0d250a500d50003f0ad0002e1c003e0007d0002c0b30003e014b000703900024,
0x50c0b0ccb00370f8b003d0f4b003c006b000000eb0002032b0004,
0xb006011cb00380d0b00360ce50a900d5000410af000333d4854530a90004073c8472d71c8352570c80b21708709200b30003e18001e0039481e43184020004948208368c703011ac034000682021a1d00460008c20223046b000b1c40400033c8402d31c82e25088b00180870003b014b0007039000242d5000232bd0001129d0000e30d00016022b000a032b000400eb0002006b00000350002002eb000300ab00012950000f48d0001a38d00018,
0xb005f11cb005a0f4b0059,
0xb005811eb005f0ce50a840f450ac00d5000430d2b00650f85094007d0002c014b000703900024010b00060350002005900028,
0xb005f11cb00520f8b00510f4b0050,
0xb00480ce50a900d250a500d5000450af0004403900024014b0007,
0xb005f0f4b005c0f8b005d,
0xb005b0fab005f0d250a480f450ac00d5000470ceb006211c509800ae509030a9000460b3000363808523e0a5000420870003b3408402e1c40400039481e43494820831ac034001d00460008c2022332082e2630083e1e07d0002c066504030682021a046b000b014b000703900024010b00060350002005900028006b0000022b000a2c10000d02eb000300ab0001054b00052e10002b2a10000a31100026032b000400eb00022950000f48d0001a38d00018,
0xb006e084b001508300048,
0xb0070064b0012,
0x10004905cb006d0610004a,
0x50e060d0b002c11cb002f0f4b002e0ad0002d01cb000902eb0003,
0xb00630ccb00290f8b002d0d250a500d50004c088b00180868436e842a016e820831661f0056008110002f0ad0002d7408412e72082f2671081d2270870920014b00070390002415500013161000196c10001f6a10001c6910001b,
0xb00460fab00630d250b10014b000703900024,
0xb00600d0b004411cb00450cf0004e0f6b00670d45092007d0002c010b00060350002005900028,
0xb006011cb00380d0b00360ce50a900d5000410af0004f0a90004d03900024014b0007,
0xb00680f4b00340d0b0032,
0xb00330fab00630d250a500d50005111eb00610cc5086007d0002c014b000703900024010b00060350002005900028,
0xb00680d0b00230ccb00200f4b0026,
0xb001f0ce50a900d250a500d5000530af0005203900024014b0007,
0xb004111eb00600ce50a900d50003d0fab00640ae409cf0d0508a00a9000540b10005007d0002c014b000703900024010b00060350002005900028,
0xb005811eb005f0ce50a820f450ac00d5000430d2b00650f85094007d0002c014b000703900024010b00060350002005900028,
0xb00480ce50a900d250a500d5000450af0005603900024014b0007,
0xb005b0fab005f0d240b9f0f450ac00d5000470ceb006211c509800ae408ef0a90005707d0002c014b000703900024010b00060350002005900028,
0xb00550fab005f0d240adf11c50b80014b000703900024,
0xb005f0f870d3011cb00540cf0005974a8413876a82f3c77a81d3e782a013e0d6b006623807a000ae409af0aa508820f4508c07008591e6f88591c6e8859180b1000580a5000550430004b2e9000042f883e1c30083e1e07d0002c0390002415d0001716100019010b000603500020059000286c10001f6b90001e6a90001d2c10000d2e10002b2b90000c2d90002a,
0xb006e084b00150830005a,
0x50e0a0d0b002c11cb002f0f4b002e0ad0002d01cb0009032b0004,
0xb00630ccb00290f8b002d0d250a500d50005c0ad0002d014b000703900024,
0x50b100d0b00390ccb0037014b000703900024,
0xb006011cb00380d0b00360ce50a900d50005e0af0004f03900024014b0007,
0x10005f0a90005d,
0xb004111eb00600ce50a900d50003d0fab00640ae409cf0d0508a00a9000540b10006007d0002c014b000703900024010b00060350002005900028,
0xb005f0f8b005311cb00540cf00059,
0x1000620d6b00660aa508820ae508440f4508c00b1000580a50006107d0002c064b0012010b00060590002803500020,
0x50e0b0f4b00300d0b002d11cb0031006b000000eb0002032b0004,
0x40f7d11cb002b0f4b002a0d0b00290ceb00630f9000640d50004c01cb0009,
0xb00680f4b00350d0b00330fab00630d50005111eb00610cc508600b100065010b00060350002005900028,
0x5100911cb00280f8b00270d5000530b10002d00eb0002,
0x5100911cb00250f8b00240d5000530b10002d00eb0002,
0x5100911cb00220f8b00210ceb00680d1000680f5000670d5000530b10002d0af0006600eb0002,
0xb00600d0b004611cb0047,
0xb00600d0b004411cb00450ceb00630f90006a0f6b00670d4509200b250828010b00060350002005900028,
0x50c070ccb00370f8b003d0f4b003c006b000000ab000102eb0003,
0x50c050f8b003f0f4b003e00ab0001,
0x50c050f8b003b0f4b003a0d2b006011d0006d0d50006c00ab0001,
0xb006011cb00380d0b00360cf0006e0d50006c,
0xb00680f4b00430ccb004111eb00600d50003d0fab00640d0508a00b10006f0af0006b0a900069044b000f07d0002c064b0012068b0013084b0015088b0016083000630630005b0430004b010b00060350002005900028,
0xb005f11cb00580f4b00570ceb00630d5000430d2b00650f8509400b250844010b00060350002005900028,
0xb005f11cb004f0f8b004e0f4b004d,
0xb005f11cb004c0f8b004b0f4b004a0ce50a0b0d1000720d500045006b000000eb0002032b0004,
0xb005f11cb00560f8b0055,
0xb005f0f8b005311cb00540ceb00680d1000740d6b00660f4508c00b1000730af0007107d0002c010b00060350002005900028,
0xb005f0f8b005b0f470e720d2b006045280a730d500047456a00730ceb006226008e0011c509800ae408ef0b2508823d4854530a9000750a5000701d0046001cc0440008cb0017088b0016083000631ac034001a803200068b0013064b00120630005b07d0002c39481e430430004b014b000719900012010b000603500020059000282d5000232950000f38d00018,
0xb006d060b001105f00076,
0xb000e03f00077,
0xb006f0410007803f00077]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked1114 : runProof (geometry 9 ⟨2,1,1,1,4⟩ data1114 wits1114)
    .empty 1 track1114 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data1213 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x4,
0x215,
0x400,
0x500,
0x600,
0x700,
0x800,
0x3e00000013,
0x600000113,
0xc00000113,
0x1800000113,
0x3000000113,
0x5c0000000023,
0x6c0000000023,
0x1c0000000123,
0x380000000123,
0x580000000123,
0x18000000000133,
0x28000000000133,
0x48000000000133,
0x88000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xa0000000000133,
0x1e000000000000102,
0x80e000000000000102,
0x100e000000000000102,
0x200e000000000000102,
0x20000e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x816000000000000102,
0x1016000000000000102,
0x2016000000000000102,
0x200016000000000000102,
0x400016000000000000102,
0x80000016000000000000102,
0x1806000000000000102,
0x80000806000000000000102,
0x3006000000000000102,
0x401006000000000000102,
0x80001006000000000000102,
0x202006000000000000102,
0x600006000000000000102,
0x80200006000000000000102,
0x80400006000000000000102,
0x81a000000000000102,
0x101a000000000000102,
0x201a000000000000102,
0x20001a000000000000102,
0x40001a000000000000102,
0x8000001a000000000000102,
0x280a000000000000102,
0x20080a000000000000102,
0x40080a000000000000102,
0x8000080a000000000000102,
0x300a000000000000102,
0x40100a000000000000102,
0x8000100a000000000000102,
0x20200a000000000000102,
0x40200a000000000000102,
0x60000a000000000000102,
0x8020000a000000000000102,
0x8040000a000000000000102,
0x1812000000000000102,
0x2812000000000000102,
0x200812000000000000102,
0x80000812000000000000102,
0x3012000000000000102,
0x201012000000000000102,
0x401012000000000000102,
0x202012000000000000102,
0x80002012000000000000102,
0x600012000000000000102,
0x80200012000000000000102,
0x80400012000000000000102,
0x3802000000000000102,
0x401802000000000000102,
0x202802000000000000102,
0x80200802000000000000102,
0x80400802000000000000102,
0x80201002000000000000102,
0x80401002000000000000102,
0x80202002000000000000102,
0x80402002000000000000102,
0x80600002000000000000102,
0x81c000000000000102,
0x101c000000000000102,
0x201c000000000000102,
0x180c000000000000102,
0x280c000000000000102,
0x40080c000000000000102,
0x8000080c000000000000102,
0x300c000000000000102,
0x40100c000000000000102,
0x8000100c000000000000102,
0x20200c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x2814000000000000102,
0x200814000000000000102,
0x80000814000000000000102,
0x3014000000000000102,
0x201014000000000000102,
0x401014000000000000102,
0x80001014000000000000102,
0x202014000000000000102,
0x80002014000000000000102,
0x401804000000000000102,
0x80001804000000000000102,
0x202804000000000000102,
0x80002804000000000000102,
0x80003004000000000000102,
0x80201004000000000000102,
0x80401004000000000000102,
0x80202004000000000000102,
0x80402004000000000000102,
0x1818000000000000102,
0x2818000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x3018000000000000102,
0x201018000000000000102,
0x401018000000000000102,
0x80001018000000000000102,
0x202018000000000000102,
0x402018000000000000102,
0x80002018000000000000102,
0x80001808000000000000102,
0x80201008000000000000102,
0x80401008000000000000102,
0x80202008000000000000102,
0x80402008000000000000102,
0x80201010000000000000102,
0x80401010000000000000102,
0x80202010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2010000000000000000020000800000547,
0x100000000000000000001000000647,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits1213 : List Nat := [0x1002383173201,
0x1801d09483210,
0x2c4e140103,
0x1802d11473201,
0x24ca649165102,
0x1001383283210,
0x1001385283210,
0x254aa49156102,
0x1002385173201]

set_option maxRecDepth 50000 in
def track1213 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x842482a86000838860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x868a03086002048860080,
0x87ac03886004048860080,
0x86b203086002068860100,
0x87d403886004068860100,
0x88f804886008068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0008,
0x100001010b0008,
0xa00014b0009,
0x100004014b0009,
0xc00018b000a,
0x100006018b000a,
0xe0001cb000b,
0x10000a01cb000b,
0x70102006b0000022b000c,
0x7010400ab0001022b000c,
0x7010600ab0001006b0000022b000c,
0x7010800eb0002022b000c,
0x7010a00eb0002006b0000022b000c,
0x7010c00eb000200ab0001022b000c,
0x7010e00eb000200ab0001006b0000022b000c,
0xc0000199000171590001a15500018054b000501cb000b006b000000ab000100eb000202eb0003032b0004,
0xc0001a88b0006054b000501cb000b018b000a014b0009010b0008006b000000ab000100eb0002022b000c02eb0003032b0004,
0xc00021610001e15d0001c1590001a054b0005010b0008006b000000eb0002032b0004,
0xc0003054b000501cb000b006b000000ab000100eb000202eb0003032b0004,
0xc00041610001e15500018054b0005018b000a014b0009006b000000ab000102eb0003,
0xc000519900017054b000501cb000b018b000a014b0009010b0008006b000000ab000100eb0002022b000c02eb0003032b0004,
0xc000619900017054b000501cb000b018b000a014b0009010b0008006b000000ab000100eb0002022b000c02eb0003032b0004,
0xc00071610001e15500018054b0005018b000a014b0009006b000000ab000102eb0003,
0xc00081990001715d0001c15500018054b000501cb000b006b000000ab000100eb000202eb0003032b0004,
0xb0091038b000e,
0x1a0003500030,
0x10000203500030,
0x81a13295000142cd0001903500030,
0xb009403cb000f,
0x1c0003900034,
0x10000503900034,
0x81c232950001430d0001b03900034,
0xb0095060b001405eb009203900034,
0xb0098064b0015062b0095,
0xb0093080b001703900034,
0x5100711cb00260f8b00250d4b00230b0b0020006b000000ab000102eb0003,
0x5100b11cb00310f8b00300d4b002f0d2868e3616a00e31f4058001ac03400006b000000eb0002032b000419900017,
0x50b100d0b00280ccb00270b30003c41481c6340c80a614087086039481e4319c02c001d00460008c20223594704c3066b0013062b0012059000380682021a046b000d1c003e0007d0003a05d00039014b00090390003438d0001d022b000c02eb000300ab0001006b000003500030032b000400eb000229500014,
0xb003d0f607a000ce866e323aa011d210966e3514868a321406800616a00e36fc8591d0ae409cf0d0508a01f40580018001e0019c02c0018402000494820836bc7030d1ac034001d00460008c20223594704c3066b0013062b00120682021a046b000d1c003e002fc83e1d07d0003a05d000392dc82c150590003817d000353150003719900017010b0008035000302bd0001629d000132cd00019022b000c02eb000300ab0001006b000003900034032b000400eb00022950001448d0001f,
0x50c070ccb00480f8b004e0f4b004d006b000000ab000102eb0003,
0xa00d35d4856d321806a000acb00360d4b00490ce50b100d10003f0b30003e3d4854530a90003d39481e431ac034001d00460008c202231a002e00594704c3066b0013062b001205d00039059000380682021a046b000d1c40400019900017014b0009039000342d500033022b000c02eb000300ab0001006b000003500030032b000400eb00022950001438d0001d,
0x50a900ccb007e0d4b0082014b000903900034,
0xb007f0ce50b100d650a440d1000410b24096f0ae5090107d0003a014b000903900034010b000803500030022b000c,
0x50a840ccb006b0d4b006f014b000903900034,
0xb006c0ce50b100d650a500d100043014b000903900034,
0xa013e78096b3e23807a0021aa00c37008591e0f4508c41f4058000b1000440ab000423808523e1e80520019c02c001a002e00594704c31c003e0030083e1e07d0003a2e082c161c4040003408402e32082e2615d0001c1610001e199000176c100026010b0008035000302c1000122a100010311000362d10003202eb000300ab0001,
0xb0099088b001e,
0x50c840ccb007e0f8b0084066b001308500046062b001205d00039059000380682021a046b000d018b000a022b000c02eb000300ab0001006b00000390003403500030,
0xb00870d650a0b0fa50c84066b001308500046062b00120682021a046b000d0d1000470b24096f0ae509010590003807d0003a05d00039006b000000eb0002032b0004018b000a022b000c03500030010b000802eb000300ab000103900034,
0x91637366a0037172a01c923807a009ac87dc923c07c000f4b00800f8b00810cf000488ac88f8926008e000b24096f0ae5090111c5098019c02c006ac703091a002e0007d0003a1c8042001e8052003548523335c8523531c82e252dc82c151cc044004ac844895ac844c9088b001c083000451d00460008c202231ac0340058c704c1066b00133ac8424908500046062b001205d00039059000380682021a046b000d1790003117d00035010b000803500030022b000c2ad0001538d0001d02eb000300ab0001006b000003900034032b000400eb000248d0001f29d000132cd0001930d0001b2d50003331500037,
0x50e050acb006011cb00740f4b00730d650a0b00ab0001006b000000eb0002032b0004,
0x9043714ea01ca366a00379b088fca26008e0023c07c0023807a0011cb00720f8b00710f4b0070155000181590001a,
0x50e050acb005e11cb006e0f4b006d0cf0004a00ab0001,
0x10004c0d10004b7b08474a79081f427887094019c02c001a002e001c8042001e805200354852333608523632082e262e082c161cc044005b0844ca088b001c083000451d00460008c202231ac03400590704c2066b00133b08424a08500046062b001205d00039059000380682021a046b000d391000070ab00049691000202b100011022b000c02eb000300ab0001006b00000390003403500030032b000400eb00022a1000102d100032311000362d50003331500037,
0x966e0212a011d5090000b2140680017d00035,
0x5100b11cb00670f8b00660d4b00650d30004e60a81ce261280ae323807a00616a00e36fc8591d0ae409af0f4508c41f4058000b10004d0ab0004918001e0019c02c00184020006bc7030d1ac034001d00460008c20223588704c0590704c2594704c3066b0013062b00120682021a046b000d1c003e002fc83e1d07d0003a05d000392dc82c1505900038006b000000eb0002032b000403900034014b000919900017010b0008035000302bd0001629d000132cd00019022b000c02eb000300ab0001,
0x80a6341081c624170003c408708600ab0003e3910000739481e4319c02c001d00460008c20223594704c3066b0013062b0012059000380682021a046b000d1c003e0007d0003a05d000390a70004f014b000903900034022b000c02eb000300ab0001006b000003500030032b000400eb00022950001438d0001d,
0x50e0711cb002c0f4b002a0d0b00280ad0003b006b000000ab000102eb0003,
0x50e050acb003611cb004b0f4b004a00ab0001,
0x50e060f4b00510acb003a11cb00530fa50c840cd000520d10003f0a9000510b300050088b001c083000400a70004f08500046066b0013062b001205d0003908c202230682021a046b000d0590003801cb000b02eb0003018b000a006b000000eb0002032b0004022b000c00ab00010350003003900034,
0xb001d08e5100508250a5011cb00640f8b00630d4b00620ce06600212a011e23807a0070083f1e0ae409af0f4508c007d0003a044b0011043000536e0859162e082c16059000382140680000ab0001014b0009039000341590001a15d0001c1610001e6c100026010b0008035000302a1000102d1000326a100022,
0xb0096084b001b,
0x50e0b11cb00780acb00620f4b0077006b000000eb0002032b0004,
0x1020214f0002714aa01cc9b8931cc172a00e91a6a0033152a01161d0046001cc044009a8843c862c842e91c80420008cb001a088b0019084b00181c093f1e07e83f1e702a011e98887bc07890000e23c07c0060c87ae123807a008b888f8c8a888f888890000f26008e000f8b00690f4b006811cb006a19c02c004a8702884b87028c18802200044b00111e805200354852331f4058006e0859162e082c16059000382140680040c704611a8032001ac03400068b00161c40400052c840a950c868a14ac7028904300053210066000cd000560d650a4408100055064b0015062b009505f000540350003003900034155000181590001a1790003117d000351990001715d0001c1610001e6c1000266b9000256a900023014b0009032b0004006b000030d0001b48d0001f00ab00012a1000102d1000326a1000222d5000333150003702eb0003,
0x10203176a009514b0002921896b6279087d4223c07c008128476a0f8b007d83300028152a011611e50e0b23807a0018001e003910000719c02c0018802200044b0011214068001a8032001c404000210066000cd000561f0056004dc8569549c70285043000532dc82c15059000381c8042004308426a3308402a1cc04400088b00191d00460008cb001a17d0003503500030691000201590001a15d0001c1610001e006b000000eb0002032b00042b1000113110003629d000132cd0001902eb0003,
0xa019c8f893f9c1489026b1c2a0063436a006b8d888f948b888f8c26008e0011cb007c0f7000581d0046001cc044004308426a42c8426908cb001a088b0019084508484d88569407e409af1f0056000ad00057210066000cd000560d650a443308402a32c84029081000551ac034001a80320040c704614107046241470463068b0016064b0015062b009505f0005418001e0019c02c00498702844b87028c043000531f4058006d8859142d9000036e0859162e082c16059000381590001a15d0001c17d00035199000176b900025010b000803500030014b000903900034311000362b10001130d0001b2ad0001500ab000102eb00032a1000102d1000326a10002269900021032b0004,
0xb001d08e5100508250a9011cb00670f8b00660d4b00650ccb00610ae409af07d0003a05900038044b0011043000530d30005900ab0001014b000903900034010b000803500030,
0x5100911cb00670f8b00660d4b006500eb0002,
0x87dc40f8b007559870ac40ce0660099a843cc212a01949baa01cc1749186b1509066b1489026b436a006b8d888f948b888f8c89888f8426008e0018001e0019c02c004b87028c1f4058006d885914414704631c4040001a803200064b00151ac034001f0056004d8856940ad0005b068b0016044b001149870284043000532d900003059000381c80420042c8426932c8402940c704614308426a3308402a0810005541070462062b00951590001a15d0001c17d0003515500018179000316b9000256990002102eb00032b1000113110003600ab00012ad0001530d0001b032b0004,
0x10002ba90b000714810202a8f0002a172a00e962c968e92170002814ea016a8308676a210066007b087d4a23c07c005ac87ac923807a0073086b2a21806a000ccb00760f8b007b0f4b007a0d4b007911f0005c1d0046001cc0440042c842693b08424a3ac842491c80420008cb001a088b0019084508484dc8569507e409af1f0056000ad0005b1ac034001a8032003308402a32c840291c40400040c70461068b0016064b001508100055062b009505f0005a0d3000593910000719c02c002dc82c1549c702854ac7028918802200044b0011043000531e8052001f4058006e0859162e082c1605900038039000341790003117d0003503500030155000181610001e6b1000242b10001138d0001d2ad00015010b00083110003630d0001b00ab00012a1000102d1000326a100022032b0004006b000002eb000329d000132cd00019,
0x50c240f8b008d0f4b008c018b000a,
0x50c070f4b008a0f8b008b0ccb00890d250a440d50005e11e08e00262a0073454854731ac034001a80320041470463068b0016064b0015062b00951d0046001cc0440005f0003a08cb001a084b0018080b00170ae5080a0885088807e4096f0a90005d0590003835485233006b000000ab000102eb0003014b00090390003419900017010b0008032b0004035000302d50003331500037,
0x50a0b0d4b00600ccb005e006b000000eb0002032b0004,
0x50a0b0d4b00730ccb006d006b000000eb0002032b0004,
0x50a0b0d4b00740ccb006e11e50e070f500061088b001c082840bd57ea00bd23c07c004fc8569d55c856b50f8509400ad000602fc83e1d51c82ea535c82e3507d0003a18001e002dc82c150590003849c702854bc7028d18802200044b00110430005334c852310b30005f50c868a1006b000000eb0002032b000400ab000102eb0003010b0008035000302bd0001630d0001b48d0001f2cd0001929d00013,
0x50e0b0acb006011cb00740f4b00730d650a44064b001508100055062b009505f000620b30005f006b000000eb0002032b0004014b000903900034,
0x102021730002c14aa018c9b8931cc1ec954731a6a003314ea016a456a00731ac0340083087d6a1a803200176a0095068b00161d0046001cc044009a8843c84308426a1c8042007308412a065000433308402a1c40400006250c1805f0003a08cb001a088b0019084b0018080b00171c093e9d07e83e9d4fea009d98888fc0810867624108666241486663210066004dc856951f0056008b888f8c8a888f8826008e0023c07c005890000c23807a0071086b2221806a000ccb006b0acb005f11cb00720f8b00710f4b00700d4b006f0d30006379081f427887094018001e003910000739481e4319c02c002dc82c150590003849c702854a8702884b87028c4bc7028d18802200044b0011043000531e805200354852330b30005f1790003117d00035155000181590001a15d0001c199000171610001e6b100024311000362b100011018b000a315000376b9000256a900023691000202d500033032b000402eb0003006b000029d000132cd000192950001438d0001d,
0xa01c814c9043714890237170916379a887bc8366a003723807a007a887d4823c07c000f4b00800f8b00811c8042003a900008084b001b1cc04400088b001c1d00460008cb001d155000181590001a1790003117d000356a900023,
0x50c070f8b00870f4b00860d650a0b0cd00065084b001b1e805200354852331a002e00006b000000ab000102eb000300eb0002032b00042d50003331500037,
0xb007f0d640b9f0ce50b100810006603900034014b0009,
0x1000678a888f8826008e000ae5090111c5098036082e3635c82e3507d0003a19c02c002dc82c152e082c16059000384a8702880430005334c85231350852320b30005f0a9000646a90002303500030022b000c010b00082d100032311000362cd0001930d0001b032b00042a10001029d00013,
0x7a0023aa010e0f4b00902100660011e08e000cc70b44262a007379a8434c1cc044007ba81f4e1d004600088b0019084b00187c2a014e08c5090807e509201f005600059000381e8052000b30005f1ec05400214068000d650a44081000551a803200064b00151ac03400068b00164548547341470463062b009505f000680a90006435485233155000181590001a15d0001c1610001e6c100026199000176b900025010b0008035000302d5000333150003702eb000300ab000103900034014b0009,
0xa00731d0046001cc0440008cb001f088b001e08650c2426008e000f8b00870f4b008611cb00880af00069454854731ac034001a8032000d650a4441470463068b0016064b001508100055062b009505f00068354852330b30005f0a90006419900017018b000a014b00090390003400ab000102eb00032d50003331500037,
0x50c05084b001b0ccb007e0f8b00840f4b0083083000410ae5090107d0003a059000380b30005f0a9000640d30006a00ab000103500030022b000c,
0x50c240f8b008f0f4b008e11e08e00262a00731cc044001d004600088b0019084b001808c5090807e408ef059000380b30005f0d30006a1a803200064b00151ac03400068b00164548547341470463062b009505f0006b0a90006435485233018b000a19900017010b0008035000302d5000333150003702eb000300ab0001,
0xa00731d0046001cc0440008cb001f088b001e26008e0008650c2411cb00850f8b00840f4b00830af0006c454854731ac034001a80320041470463068b0016064b0015062b009505f0006b0d30006a0a9000640b30005f3548523319900017018b000a00ab000102eb0003315000372d500033,
0x83e9d07cb00194fea009d4dc8569508a50e0623c07c0021806a00210066000acb002011cb002c0f8b002b0f4b002a0d4b00290d0b00280ccb002718001e002dc82c150590003849c702854bc7028d18802200044b0011043000530a70006d17d0003501cb000b02eb0003032b0004006b000029d000132cd00019,
0xa009d21806a0023c07c000d4b00320f8b00330f607a0023aa011e210066004fc83e9d0cc5086070083f1e18001e004bc7028d18802200044b00110a70006d6e0859160b10006e2e082c164dc8569549c70285043000532dc82c150590003817d000351590001a15d0001c1610001e010b0008035000306c10002629d000132cd0001902eb0003006b00002a1000102d1000326a100022032b0004,
0x510030d4b003211cb00340f8b0033006b0000,
0x100028210066008308436a81087d620f8b00350ccb002e73086b2a71086b2211e50e070d50005823807a000f5000701a803200068b0016064b0015062b00951cc044001c8042003308402a1c40400005f0003a08cb001a088b0019084b0018080b001707f0006f1f00560019c02c00044b00110430005341081c62408708600a70006d391000076e0859160b10006e2e082c1605900038214068006b1000246910002031100036006b000000ab000102eb00032b1000112a1000102d1000326a10002203900034,
0x83f1e702a011e07cb001a23807a002100660008f0003b0f4b00240ccb00210af00071214068000a70006d6e0859160b10006e2e082c16059000386c1000261590001a15d0001c1610001e2a1000102d1000326a100022,
0x83e9d07cb001a4fea009d210066004dc8569508e5100723c07c0021806a000ccb002d0acb002211cb00310f8b00300d4b002f0d3000720b10006e18001e002dc82c150590003849c702854bc7028d18802200044b0011043000530a70006d17d00035006b000000ab000102eb0003032b000429d000132cd00019,
0xa009d2100660023c07c000ccb004a0f8b005118001e0018802200044b0011043000530a70006d17d00035,
0x50c070f8b00530ccb004b11e50e07088b001c084b001b0828412e742a012e23807a000f50007421806a004fc83e9d0d45092072082f2607d0003a4bc7028d1ec054000a90007371081d22708709200a70006d1f0056004dc8569549c70285043000532dc82c1505900038006b000000ab000102eb00036c1000261550001815d0001c1610001e010b0008035000306a10002229d000132cd000196910002003900034032b0004,
0x102021730002d14aa01ac93892fac1a2a005314ea016a176a00951d0046001cc044008308436a1c80420008cb001a088b0019084b00181c093e9d07e83e9d4fea009d21806a002100660092888fa88b888f8c26008e0081087d6223c07c000d4b004f0ccb004a11cb00520f8b005118001e0019c02c004b87028c4bc7028d18802200044b00111ec054003d4854530a90007339481e431f0056004dc8569549c702852dc82c150590003821406800410704621c404000528840a85090000b4a87028804300053728841287308412a0810005571081d22708709200a70006d1a803200064b00151ac03400068b0016062b009505f00075179000311550001815d0001c199000171610001e17d000356b9000256b10002469100020039000346a900023032b000402eb000329d000132cd00019006b00002d5000332950001438d0001d,
0x83e9d07cb00184fea009d08650c2423c07c0021806a00210066000f8b00530d4b00500ccb004b11e50e0b0f500076064b0015062b009505f0007518001e004bc7028d18802200044b00110a70006d0a9000734dc8569549c70285043000532dc82c150590003817d00035018b000a006b000000eb0002032b000429d000132cd0001902eb0003,
0x83e9d4fea009d07cb00182100660023c07c0021806a000870003f0ccb00480f8b004e0d4b004c0d3000774dc8569518001e002dc82c150590003849c702854bc7028d18802200044b0011043000530a70006d0a90007317d00035032b000402eb0003006b000029d000132cd00019,
0x911e3a10921e2614920e3166a001e186a001da16a01e330083e1e2fc83e1d1c003e00a0888fe007cb001881087d6260887ae080887d6060c866e126008e0008650c0523c07c0058c87ac123807a0021806a00214068004108666241486663409000092100660050c80aa111cb003b0f8b003a0f4b00390d4b00380d0b00370ccb0036508708a00af0007871081d227087092018001e003910000739481e4319c02c002dc82c152e082c160590003818802200044b0011043000530a70006d0a9000731590001a15d0001c1610001e17d00035199000172c1000122bd0001600ab000148d0001f38d0001d3110003631500037014b000903900034691000202a1000102d10003229d000132cd0001929500014,
0x10002ea90b000714810202a8f0002a172a00e962c97ae923b0002814ea016a83087d6a23c07c0018001e0019c02c0018802200044b00111ec054001f4058006e0859162e082c161f0056004dc8569549c702852dc82c151c4040001c8042001cc04400088b00191d00460008cb001a1a803200064b00151ac03400068b00164308426a4107046242c8426940c70461062b009505f0003a084b001807e409cf2140680052c868a94ac702890430005332c8402921806a0073086b2a3308402a08050828059000380a9000730b10007921006600039000341790003103500030155000181610001e2b10001131100036010b00086b1000242ad0001530d0001b032b0004006b000000ab000102eb000329d000132cd000192a1000102d1000326a100022,
0xa01ac1489026b93892fac436a006b1a2a005392888fa88b888f8c26008e0018001e0019c02c004b87028c1ec054003d48545339481e431f4058001f0056001c4040001cc04400088b00191d00460008cb001a1a803200064b00151ac03400068b00164308426a410704623308402a42c8426940c70461062b009505f0003a32c8402908050828084b001821406800528868a84a8702880430005321806a0072886b283287082807e409cf0a900073059000380b1000790a70006d1550001815d0001c17900031199000176b90002503500030010b00086a900023032b00042ad0001530d0001b00ab00012b1000113110003602eb00032d5000332950001438d0001d,
0x10007a0ccb00570f8b005d0a70006d11f0007b,
0x1020314b00029176a009523c97d6a152a011683300028210066000ccb00580fa50c2423807a000f50007c11f0007b73086b2a21806a0018001e0019c02c0018802200044b00110a70006d6e0859162e082c161f0056004dc8569549c70285043000532dc82c151c4040001c8042001cc04400088b00191d00460008cb001a068b00161a803200064b00154308426a41070462062b009505f0003a3308402a08050828084b001807e409cf0a900073059000380b100079214068000350003017d000351590001a15d0001c1610001e018b000a6b100024010b00082b1000113110003602eb000329d000132cd00019006b00002a1000102d1000326a100022,
0xa018c1489026b1e895273436a006b456a00738b888f8c26008e0018001e0019c02c004b87028c043000531ec054003d48545339481e431f4058001f0056001cc04400088b00191d00460008cb001a414704631a803200064b00151ac03400068b00164308426a410704623308402a42c8426940c70461062b009505f0003a32c8402908050828084b001807e409cf0a900073059000380b100079155000181590001a15d0001c1790003117d00035199000176b90002503500030010b00082ad0001530d0001b00ab00012b1000113110003602eb00032d5000332950001438d0001d032b0004,
0x50c240f8b005c0f4b005b0a70006d0a900073084b001805f0003a018b000a,
0x66000ccb00562130007e0f650e0611d0007f0d70007d0a70006d088b001907e409cf0a900073059000380b10007901cb000b02eb000303500030010b0008,
0x50c240f8b005a0f4b00590a70006d084b001805f0003a07e409cf0a900073059000380b1000790d300080018b000a03500030010b0008,
0x510070f8b00550d4b00540ce066002130007e11d000810d30008008cb001a07e409cf059000380a70006d0a9000730b100079006b000000ab000102eb0003010b000803500030,
0xb001606250c8205e50a90084b001f080b001d06a5100908e51007044b0011043000530a9000730b1000790af00082018b000a014b00090390003400eb0002006b000000ab000102eb0003,
0x83f1e07cb0018702a011e08650c0723807a000f4b004611f000830a70006d0a9000736e0859160b1000792e082c16059000380af00082210066006c1000261590001a15d0001c1610001e006b000000ab000102eb00032a1000102d1000326a100022,
0x1020214f0002f14aa018c93892fac1e8952731a2a0053456a00731a803200172a00e91ac03400152a0116064b00151d0046001cc0440062c842e906850d0506240cbf1c804200928841a852c840a91c40400005f0003a08cb001a088b0019084b0018080b00171c093f1e07e83f1e702a011e90888fa08b888f8c8a888f8826008e0060c87ae123807a0011cb00470f4b00450fb000847090000d21806a0018001e0019c02c004a8702884ac702894b87028c18802200044b0011043000531ec054003d4854530a9000731f4058006e0859160b1000792e082c160590003850c80aa1508708a00af000820a70006d2100660040c866614148666339481e430350003003900034155000181590001a15d0001c1790003117d00035199000171610001e00ab0001022b000c018b000a6c1000266b9000256a900023315000372950001438d0001d30d0001b48d0001f014b00092a1000102d1000326a1000222d500033032b000402eb0003006b0000,
0x83f1e07cb0018702a011e08650c0723807a000f8b00440f4b00430d700085210066000a70006d0a9000736e0859160b1000792e082c16059000380af000826c1000261590001a15d0001c1610001e006b000000ab000102eb00032a1000102d1000326a100022,
0x82ea505c50c2451e840ad084b001f080b001d53ea00ad08e5100723c07c0011cb003f0f8b003e0f4b003d0d4b003c18001e0049c702854bc7028d18802200044b0011043000531ec054000a9000731f4058000b10007950c80aa1508708a00af000820a70006d018b000a17900031006b000000ab000102eb000348d0001f014b0009032b0004,
0x10008311cb00420f8b00410d4b00400d206800217000860cd000870af000820a70006d,
0xb001003f00088,
0xb00970410008903f00088]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked1213 : runProof (geometry 9 ⟨2,1,2,1,3⟩ data1213 wits1213)
    .empty 1 track1213 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data1222 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x325,
0x400,
0x500,
0x600,
0x700,
0x800,
0x3e00000013,
0x600000113,
0xc00000113,
0x1800000113,
0x3000000113,
0x5c0000000023,
0x6c0000000023,
0x1c0000000123,
0x380000000123,
0x580000000123,
0x700000000123,
0xe8000000000033,
0x38000000000133,
0x58000000000133,
0x98000000000133,
0x68000000000133,
0xa8000000000133,
0x70000000000133,
0xe000000000000102,
0x16000000000000102,
0x806000000000000102,
0x1006000000000000102,
0x2006000000000000102,
0x200006000000000000102,
0x400006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x100a000000000000102,
0x200a000000000000102,
0x20000a000000000000102,
0x40000a000000000000102,
0x8000000a000000000000102,
0x812000000000000102,
0x1012000000000000102,
0x200012000000000000102,
0x400012000000000000102,
0x80000012000000000000102,
0x80000802000000000000102,
0x3002000000000000102,
0x401002000000000000102,
0x80001002000000000000102,
0x202002000000000000102,
0x80002002000000000000102,
0x600002000000000000102,
0x80200002000000000000102,
0x80400002000000000000102,
0x1c000000000000102,
0x80c000000000000102,
0x100c000000000000102,
0x200c000000000000102,
0x40000c000000000000102,
0x8000000c000000000000102,
0x814000000000000102,
0x1014000000000000102,
0x2014000000000000102,
0x200014000000000000102,
0x80000014000000000000102,
0x2804000000000000102,
0x400804000000000000102,
0x80000804000000000000102,
0x3004000000000000102,
0x401004000000000000102,
0x80001004000000000000102,
0x202004000000000000102,
0x80002004000000000000102,
0x600004000000000000102,
0x80200004000000000000102,
0x80400004000000000000102,
0x818000000000000102,
0x1018000000000000102,
0x2018000000000000102,
0x200018000000000000102,
0x400018000000000000102,
0x2808000000000000102,
0x400808000000000000102,
0x80000808000000000000102,
0x401008000000000000102,
0x202008000000000000102,
0x402008000000000000102,
0x80002008000000000000102,
0x600008000000000000102,
0x80200008000000000000102,
0x1810000000000000102,
0x200810000000000000102,
0x80000810000000000000102,
0x201010000000000000102,
0x401010000000000000102,
0x80001010000000000000102,
0x202010000000000000102,
0x600010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x2010000000000000000020000800000547,
0x100000000000000000001000000647,
0x20000000000000000000201000000647,
0x4020000000000000000040001000000647]

set_option maxRecDepth 50000 in
def wits1222 : List Nat := [0x2346a4d156102,
0x2386c4e146103]

set_option maxRecDepth 50000 in
def track1222 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x854502c86001038860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0007,
0x100001010b0007,
0xa00014b0008,
0x100003014b0008,
0xc00018b0009,
0x100005018b0009,
0xe0001cb000a,
0x10000901cb000a,
0x70102006b0000022b000b,
0x7010600ab0001006b0000022b000b,
0x7010a00eb0002006b0000022b000b,
0x7010e00eb000200ab0001006b0000022b000b,
0xc00001610001815d0001615500012054b0005018b0009014b0008006b000000ab000102eb0003,
0xc00011610001815d0001615900014054b0005018b0009010b0007006b000000eb0002032b0004,
0xb0067038b000d,
0x1a0003500020,
0x10000203500020,
0x81a132950000e2cd0001303500020,
0xb006a03cb000e,
0x1c0003900024,
0x10000403900024,
0xb006b060b001305eb006803900024,
0xb006f064b0014062b006b,
0x50e0711cb00250f4b00230d0b00210acb001e006b000000ab000102eb0003,
0x50c050f8b00300f4b002f0ccb002d00ab0001,
0x50c050f8b002b0f4b002a0ccb00270ae508280b10002a0a9000290590002700ab0001010b000703500020,
0x968e0216a010e4090000821006600155000121590001415d00016161000186c10001d,
0x50e060d0b005f11cb00610cf0002c23807a001f00560001cb000a02eb0003,
0x50c840ccb00600f8b00660f70002d60a852f064a81cf265280af35d4856d35d0856d25c8856d00b25080b656a00f31d00460008c202231ac03400588704c0590704c2594704c3066b0012062b0011059000270682021a046b000c1e8052000a50002b088b0019084b0018082b006905d000281ec054003c9000073d085452391000063d48545339481e43018b000903900024014b0008006b000000eb0002032b00042d5000232950000e38d000172d100022022b000b02eb000300ab00010350002019900011,
0x50a0b0d4b005b0d0b00590fa50c050a50002b088b0019084b0018082b0069006b000000eb0002032b000400ab000103900024,
0x5100b0f8b00570d4b00560b0b005111cb0058006b000000eb0002032b0004,
0xb005d0f70002f0fa50c840cd000300af0002e066b0012059000270682021a046b000c084b0018082b006905d00028018b000903900024022b000b02eb000300ab0001006b000003500020,
0x50e060d0b004a11cb005001cb000a02eb0003,
0x50a0b0d4b00430d0b0042006b000000eb0002032b0004,
0x5100b11cb004b0d4b0049006b000000eb0002032b0004,
0xb004d11e50e050d650a0b0d1000340b1000330f90003200ab0001006b000000eb0002032b0004,
0x5100b0d4b00460b0b004111cb00480cf000350f900032006b000000eb0002032b0004,
0x5100b0d4b004c0b0b004411cb004f0f8b004e006b000000eb0002032b0004,
0x50a0b0d4b003e0d0b003d0ccb003c0af00036032b000400eb0002006b0000,
0x1000380f5000370ab000310a50002b088b0019084b0018082b00690682021a046b000c05d0002803900024022b000b02eb000300ab0001006b000003500020,
0xb0017084b0070,
0x1000330ccb00410b2409af010b000703500020,
0x5100b11cb00250f8b00240d4b00220b0b001f006b000000eb0002032b0004,
0x50a880d4b003e0ccb003c0af0003b0a50003c014b000803900024,
0xb001d08250b100870002a0d0b002e0ccb002d0b2409cf0a6408ef0a90003d08b0003a062b001108c2022307d0003905d000280682021a046b000c05900027014b000803900024010b000703500020022b000b02eb000300ab0001006b0000032b000400eb0002,
0xb00530d650a880b24096f014b000803900024010b000703500020,
0x5100b11cb002c0f8b002b0d4b00290b0b00260a70003f0cd000300af0003e0a90003d08b0003a07d00039062b001105d0002808c202230682021a046b000c05900027006b000000eb0002032b0004022b000b00ab000102eb00030350002003900024,
0xb004d11e50e070d650a0b0d1000340f9000320f5000370b100033006b000000ab000102eb000300eb0002032b0004,
0x5100511cb004b0f8b004a0d250a1808cb001a082b006900ab0001014b000803900024,
0x40f7d0d0b004911cb004d0f4b004c0d700042064b001606b000410b100033088b0019082b006901cb000a03900024,
0x510070f8b00470d4b00460b0b004111cb0048006b000000ab000102eb0003,
0xb003e0d7000420af000430b1000330cd000440a50002b062b006c08cb001a088b0019084b0018082b0069044b00100430004003900024,
0x50a0b0d4b003e0d0b003d0ccb003c0af0003b032b000400eb0002006b0000,
0xa009d23c07c0021806a00210066004fc8569d0f8b00240d4b00220ccb00200acb001e0a7000462fc83e1d07d0004518001e002dc82c15059000274bc7028d18802200044b00100430004017d000252bd00010032b000402eb0003006b000029d0000d2cd00013,
0x50c050f8b00630f4b006200ab0001,
0x7a000f4b006523aa010e0d650a0b214068000d100048210066001ec054001e8052001f0056000b25080b059000270a50002b088b0019084b0018082b00690a900047155000121590001415d00016161000186c10001d006b000000eb0002032b000403900024,
0x50e060f4b00600d0b005f11cb00610cf000490b25080b059000270a9000470a50002b088b0019084b0018082b006901cb000a02eb0003006b000000eb0002032b000403900024,
0x510050d4b005a0b0b005411cb005e0f8b005d00ab0001,
0x510070f8b00570d4b00560b0b005111cb00580cf0002f0f50004b0af0004a08cb001a082b0069044b0010043000400a900047006b000000ab000102eb000303900024,
0xb001d08a50e0608250b100870002a11cb00310f4b002f0d0b002e0ccb002d0b2409cf0a6408ef059000270a90004707d0004c01cb000a02eb0003014b000803900024010b000703500020,
0x50a0b0d4b00530d0b00520b24096f006b000000eb0002032b0004010b000703500020,
0xa011e23807a00214068007008591e0f4b002a0d0b00280b0b00260a70004e2100660030083e1e2e082c161590001415d00016161000186c10001d2c10000c2a10000a2d100022,
0x4096f0a4b00270b0b00510cf0004f03500020010b0007,
0x1000500af0004d07d0004c0a90004705900027,
0x1000340f8b004a,
0xb004d11e50e0b0d650a070d100052080b006d0845084805900027064b00140f5000370a50003c068b0015062b006b05f00051006b000000eb0002032b000400ab000102eb0003010b000703500020,
0x50e0b11cb00450d0b0042006b000000eb0002032b0004,
0xb004811e50e0b0cf000530d1000520b100054064b00140f500037068b0015062b006b05f00051006b000000eb0002032b0004,
0x5100b11cb00400f8b003f0d4b003e0b0b003b0af00055068b0015062b006b05f00051006b000000eb0002032b0004,
0x5100b11cb00350f8b0034006b000000eb0002032b0004,
0xb00380fa510090f650e0b044b001004300040064b00140d1000570a65080a059000270a900056068b0015062b006b05f0005100eb0002006b0000032b0004010b0007,
0xa01161c8942e91501020362ea00e9176a00f119c02c000590002718802200044b0010043000401ac03400068b0015062b006b05f000511590001415d00016161000181790002119900011,
0xa00951c89436a17410203832a016a152a016214c102021730005918001e0019c02c0018802200044b00101a803200064b00144dc8569549c702852dc82c151f4058001c40400021806a0073086b2a3308402a52c868a94ac702890430004032c840290805082823c07c0081087d6271086b224107046264c952f11eaa010e1ec054001f00560060c87ae140c7046150c868a15cc87ad14cc856913cc854511c093f1e702a011e23807a00214068000d100057068b0015062b006b6e0859162e082c161cc04400088b001b1d00460008cb001c08650c240f8b003a0f4b003911f000580a65080a05f0005107e409cf0a9000560590002717d0002515500012161000181990001103500020010b0007032b0004018b00096c10001d2a10000a2d1000226a10001b15d00016159000142cd0001338d0001748d0001930d0001500ab000102eb0003311000266910001a2ad0000f006b00002b10000b6b10001c29d0000d,
0xb0006a970001fa930001e1490005a08cb001c088b001b08650c2423c07c0023807a000f8b003a0f4b003911f0005852c868a9214068000d10005773086b2a21806a0018001e004ac7028918802200044b0010064b0014068b0015062b006b05f000511ec054001f0056004dc8569549c70285043000402dc82c151f4058000a65080a07e409cf6e0859162e082c1632c840293308402a08050828059000270a900056210066000350002017d000250390002417900021018b00096b10001c2b10000b31100026010b00072ad0000f30d000152a10000a2d1000226a10001b032b000429d0000d2cd0001302eb0003006b0000,
0x50e0b0d0b003311cb00370f4b0036006b000000eb0002032b0004,
0xb00320cf0005b11f000580d50005c0a65080a05900027064b0014062b006b05f000510a900056010b0007032b0004,
0x50e0b11cb00310f4b002f0d0b002e006b000000eb0002032b0004,
0xb006d084b001805f00051,
0x44001cea0073088b001b26008e000870004811cb00641a8032001ac03400068b001545485273414704633d48545339481e4307e408ef1d00460008c509080a50005e0b30005d064b0014062b006b05f00051059000270a9000561990001103500020010b00072d5000232950000e38d0001702eb000300ab0001,
0x7a000f4b006523aa010e0d650a07214068000d100060210066001ec054001f0056001e8052000810005f07e408ef0a50005e0b30005d064b0014062b006b05f000510a90005605900027155000121590001415d00016161000186c10001d006b000000ab000102eb000303500020010b0007,
0x50e0b0f4b00600d0b005f11cb00610cf000610b30005d064b0014062b006b05f00051006b000000eb0002032b0004,
0x5100b11cb002c0f8b002b0d4b0029068b0015062b006b05f000510af00062006b000000eb0002032b0004,
0x7c000f8b005923ea008d0d250a4421806a0018001e004bc7028d18802200044b0010043000401ec05400210066000cd000300af00062068b0015062b006b05f000511f4058001e8052000810005f07e4096f0a5000630a900056059000271790002117d00025014b00080390002403500020010b0007032b000402eb0003006b0000,
0x46001d2a007308cb001c26008e0008650c2411cb005c0f8b005b0f4b005a0d7000641cc044000885088807e4096f454852730a50006305900027414704631a803200064b00141ac03400068b0015062b006b05f000513d4854530a90005639481e430af0006219900011018b0009010b0007035000202d5000232950000e38d0001702eb000300ab0001,
0x83e9d4dc956954fea009d07d0005f1f2a010e23c07c0023807a0008250a4421806a00214068001e8052000f8b00550f4b00540d4b00530d0b00520a4b00260b300065210066000cd000300af000621ec054000a900056068b0015062b006b05f0005118802200044b00104bc7028d49c70285043000402dc82c150590002718001e0017d00025155000121590001415d00016161000186c10001d014b000803900024006b000002eb0003032b00042cd0001329d0000d,
0xb000f03f00066,
0xb006e0410006703f00066]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked1222 : runProof (geometry 9 ⟨2,1,2,2,2⟩ data1222 wits1222)
    .empty 1 track1222 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data1312 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x3e00000013,
0x600000113,
0xc00000113,
0x1800000113,
0x3000000113,
0x2c0000000023,
0x4c0000000023,
0x540000000023,
0x640000000023,
0x3c0000000123,
0x18000000000133,
0x28000000000133,
0x48000000000133,
0x88000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xa0000000000133,
0xc0000000000133,
0xe000000000000102,
0x16000000000000102,
0x1006000000000000102,
0x2006000000000000102,
0x200006000000000000102,
0x400006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x200a000000000000102,
0x20000a000000000000102,
0x40000a000000000000102,
0x8000000a000000000000102,
0x812000000000000102,
0x1012000000000000102,
0x200012000000000000102,
0x400012000000000000102,
0x80000012000000000000102,
0x80000802000000000000102,
0x401002000000000000102,
0x80001002000000000000102,
0x202002000000000000102,
0x80002002000000000000102,
0x600002000000000000102,
0x80200002000000000000102,
0x80400002000000000000102,
0x1c000000000000102,
0x80c000000000000102,
0x100c000000000000102,
0x200c000000000000102,
0x40000c000000000000102,
0x8000000c000000000000102,
0x814000000000000102,
0x1014000000000000102,
0x2014000000000000102,
0x200014000000000000102,
0x80000014000000000000102,
0x80000804000000000000102,
0x3004000000000000102,
0x201004000000000000102,
0x401004000000000000102,
0x80001004000000000000102,
0x202004000000000000102,
0x80002004000000000000102,
0x80200004000000000000102,
0x80400004000000000000102,
0x818000000000000102,
0x1018000000000000102,
0x2018000000000000102,
0x200018000000000000102,
0x400018000000000000102,
0x2808000000000000102,
0x400808000000000000102,
0x80000808000000000000102,
0x3008000000000000102,
0x201008000000000000102,
0x401008000000000000102,
0x80001008000000000000102,
0x202008000000000000102,
0x402008000000000000102,
0x80002008000000000000102,
0x80200008000000000000102,
0x80400008000000000000102,
0x1810000000000000102,
0x2810000000000000102,
0x200810000000000000102,
0x80000810000000000000102,
0x201010000000000000102,
0x401010000000000000102,
0x80001010000000000000102,
0x202010000000000000102,
0x80002010000000000000102,
0x80200010000000000000102,
0x80400010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x1008000000000000000010000400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2010000000000000000020000800000547,
0x100000000000000000001000000647,
0x20000000000000000000201000000647]

set_option maxRecDepth 50000 in
def wits1312 : List Nat := []

set_option maxRecDepth 50000 in
def track1312 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x852302c86001030860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x854502c86001038860040,
0x80e8128c6000148860080,
0x856902c86001048860080,
0x7000a006b000000eb0002,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100003014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x10000801cb0009,
0x7010c00eb000200ab0001022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0xb0069038b000c,
0x1a0003500018,
0x10000203500018,
0x81a132950000b2cd0000f03500018,
0xb006d03cb000d,
0x1c000390001c,
0x81c232950000b30d000110390001c,
0xb0014066b0071062b006e05eb006a0390001c,
0x50e0711cb00250f4b00230d0b00210acb001f006b000000ab000102eb0003,
0x50c050f8b00380f4b00370ccb003100ab0001,
0xb00360fa50c840f650e240cc50e6405eb0011062b0012066b00130590001f0682021a046b000b11d000210a900020088b0017084b0016018b000801cb0009022b000a02eb000300ab0001006b00000390001c03500018,
0x5100b0f8b002a0d4b00280b0b00260af0002211d000210a9000200682021a046b000b084b0016088b0017006b000000eb0002032b0004022b000a02eb000300ab00010390001c03500018,
0x50c050f8b005d0f4b005c0ccb005400ab0001,
0x5100b0f8b00530d4b00520b0b004d0ce06600212a018d8bc9338d1aaa00738ac88f8926008e0011d000240ae856d0454854733c9000071ec0540018001e006ac703096bc7030d41470463588704c0084b00161cc044004ac84489088b00171e8052005ca852f0608704e064a81af2652808f3614704e3656a00f31d00460008c202231ac03400610704e2062b001205eb0011066b00130590001f0682021a046b000b354852330a500023006b000000eb0002032b00041790001917d0001d1990000d2d50001b3150001e022b000a02eb000300ab00010390001c03500018010b00062ad0000c48d00015,
0x50a060d4b004a0d0b00480ccb0044014b000702eb0003,
0xb00460d250e440f650e2401cb0009,
0x5100b0f8b003d0d4b003c0b0b00390af0002711d000260ab000250a500023088b0017080b001505eb0011062b00120590001f0682021a046b000b006b000000eb0002032b0004022b000a02eb000300ab00010390001c03500018,
0xa010e1e8952b023807a0021406800210066004c9000091f0056000f4b002e0d0b002d0ccb002c0acb00261550000e1590001015d00012161000146c100017,
0xa010e23807a0021406800210066000f4b00500d0b004e0ccb004d1f0956b00ae408ef349000041e8052000a50002954a854f01ec054001550000e1590001015d00012161000146c100017010b000603500018,
0xb001a08250a0708b000270d4b00410d0b00400ccb003f0acb003911cb00430a4b00200ab0002a0b2058001f6a00e31c003e0007d0002864a81af2652808f3508704a0608704e0614704e3610704e2066b0013062b001205eb001119c02c000590001f656a00f31d0046001ac0340008c202230682021a046b000b0390001c022b000a032b000400eb0002010b0006035000181990000d02eb000300ab0001006b0000,
0x510070d4b00340f8b0036006b000000ab000102eb0003,
0xb00320fa50c240d250e06088b001705eb006b080b001511d00021084b0016018b000801cb000902eb00030390001c,
0x10002c0b0b002e,
0xb002a0af0002d0fa50c240f50002e11d0002105eb006b08cb0018084b0016080b0015018b00080390001c,
0xb001908250a1405a409cf087000210d4b00350d0b00330ccb00310b0b003007d0002f014b00070390001c010b000603500018,
0xb006a05a409cf05c5082403500018010b00060390001c,
0xb001c08650c0708a50e060f8b002f0f4b002e0d0b002d0ccb002c0b30003111d0003007d0002f006b000000ab000102eb000301cb0009,
0xb001d08e5100708650c0711cb002b0f8b002a0f4b00290d4b00280ccb00270b0b00260af0003202eb000300ab0001006b0000,
0x50a060d4b00660d0b00640ccb0061014b000702eb0003,
0xb00630fa50c240d250e06084b0016088b001705eb006b11d000340b25080b058b006c080b00150a500033018b000801cb000902eb0003032b000400eb0002006b00000390001c,
0x50a060d4b00650d0b00620ccb00600f7000350b25080b058b006c080b00150a500033014b000702eb0003006b000000eb0002032b00040390001c,
0xb001908650c14083000340f8b00680f4b00670ccb0061018b0008,
0xa00731d0046001cc0440008cb001d088b001c1990000d,
0x50a440d4b005f0d0b005e0ce06600212a018c1489025b3f68407b3f08425a3ec84259080b006f08500038476a007b8b888f8c26008e0011d000371a80320045470473064b0014062b006e1ac0340005eb006a0685090405a509010b2508072f083e1a2ec83e1907d0003618001e004b87028c0430002b1ec054003cc854513d085452391000061e8052000a500033014b00070390001c1550000e1590001015d000121790001917d0001d6b90001600ab000102eb0003010b000603500018022b000a006b00002d10001a2b10000a2cd0000f2ad0000c38d00013032b0004,
0x50a060d4b005a0d0b00570ccb0053014b000702eb0003,
0x50a440d0b00560d4b00590f650c240f90003a062b006e05eb006b084b0016080b00150a5000330af00039014b00070390001c018b0008,
0xb001908250a07087000240d4b005b0d0b00580ccb00540a5000330af00039006b000000ab000102eb0003,
0xb00590f650c240d650a440f90003a080b006f062b006e0a5000330af00039018b0008014b00070390001c,
0x50c840f8b00510ccb004d066b00100b250882058b006a0430002b0a5000330af0003907d0003b018b0008010b00060390001c,
0x50c240f4b00560f90003a0d30003d080b006f05f0003e0a5000330af00039018b0008,
0x34001af0003806850b05454866730ccb00521a8032000d651005064508843548523326008e0008cb001d0f90003a080b00190390001c00ab0001022b000a010b0006035000182d50001b3150001e,
0x50a070d4b004f0ccb004d0b300040080b0019006b000000ab000102eb0003,
0x510070b0b004e0d4b00550d3000410f90003a08cb001d080b00190870003f11d0003c07d0003b0af000390a5000333d48545339481e43044b000f0430002b006b000000ab000102eb00032d50001b2950000b38d00013,
0x5100508cb001e11cb00250f8b00240d4b00220b0b002008b00020044b000f0430002b0ab0004200ab0001,
0xb00490d650a440f650e06088b001711d000260a5000430ab00042062b006e05eb006b080b0015014b00070390001c01cb000902eb0003,
0xb00400b2510070f8b00470d4b00450d30004411d0002608cb0018080b00150ab000420a500043006b000000ab000102eb0003,
0xb001908650c1405a409af083000260f8b004c0f4b004b0ccb00440b0b00430ab000420a50004307d00045018b0008010b000603500018,
0xb006a05cb006e05a409af060508440a50004307d000450390001c010b000603500018,
0xb001a08a50e0708240bdb006b000000ab000102eb0003014b00070390001c,
0xb00400d3000480f4b00420d4b00410ccb003f0b30004711d000460ab000420a500043,
0xb001b08e5100508240bdb11cb003e0f8b003d0d4b003c0d0b003b0ccb003a0b0b00390af000490a5000430ab00042044b000f0430002b00ab0001014b00070390001c,
0xb000e03f0004a,
0xb00700410004b03f0004a]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked1312 : runProof (geometry 9 ⟨2,1,3,1,2⟩ data1312 wits1312)
    .empty 1 track1312 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data2113 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x1e00000013,
0x2e00000013,
0xe00000113,
0x1c00000113,
0x3800000113,
0xc0000000123,
0x180000000123,
0x280000000123,
0x480000000123,
0x300000000123,
0x600000000123,
0x18000000000133,
0x48000000000133,
0x88000000000133,
0x30000000000133,
0x50000000000133,
0x90000000000133,
0x60000000000133,
0xc0000000000133,
0x1e000000000000102,
0x80e000000000000102,
0x200e000000000000102,
0x40000e000000000000102,
0x8000000e000000000000102,
0x1016000000000000102,
0x2016000000000000102,
0x200016000000000000102,
0x80000016000000000000102,
0x2806000000000000102,
0x80000806000000000000102,
0x3006000000000000102,
0x201006000000000000102,
0x401006000000000000102,
0x80001006000000000000102,
0x202006000000000000102,
0x80002006000000000000102,
0x600006000000000000102,
0x80200006000000000000102,
0x81a000000000000102,
0x201a000000000000102,
0x20001a000000000000102,
0x40001a000000000000102,
0x280a000000000000102,
0x20080a000000000000102,
0x40080a000000000000102,
0x8000080a000000000000102,
0x300a000000000000102,
0x40100a000000000000102,
0x20200a000000000000102,
0x40200a000000000000102,
0x60000a000000000000102,
0x8020000a000000000000102,
0x8040000a000000000000102,
0x1812000000000000102,
0x200812000000000000102,
0x80000812000000000000102,
0x201012000000000000102,
0x401012000000000000102,
0x600012000000000000102,
0x80200012000000000000102,
0x80400012000000000000102,
0x3802000000000000102,
0x401802000000000000102,
0x80001802000000000000102,
0x202802000000000000102,
0x80002802000000000000102,
0x80200802000000000000102,
0x403002000000000000102,
0x601002000000000000102,
0x602002000000000000102,
0x80402002000000000000102,
0x81c000000000000102,
0x101c000000000000102,
0x201c000000000000102,
0x20001c000000000000102,
0x180c000000000000102,
0x280c000000000000102,
0x20080c000000000000102,
0x40080c000000000000102,
0x300c000000000000102,
0x20100c000000000000102,
0x40100c000000000000102,
0x20200c000000000000102,
0x40200c000000000000102,
0x8000200c000000000000102,
0x1814000000000000102,
0x2814000000000000102,
0x200814000000000000102,
0x80000814000000000000102,
0x3014000000000000102,
0x201014000000000000102,
0x401014000000000000102,
0x80001014000000000000102,
0x202014000000000000102,
0x80002014000000000000102,
0x80200014000000000000102,
0x3804000000000000102,
0x80002804000000000000102,
0x203004000000000000102,
0x403004000000000000102,
0x80003004000000000000102,
0x602004000000000000102,
0x80402004000000000000102,
0x1818000000000000102,
0x2818000000000000102,
0x200818000000000000102,
0x400818000000000000102,
0x80000818000000000000102,
0x401018000000000000102,
0x202018000000000000102,
0x402018000000000000102,
0x600018000000000000102,
0x202808000000000000102,
0x402808000000000000102,
0x80002808000000000000102,
0x403008000000000000102,
0x602008000000000000102,
0x80402008000000000000102,
0x3810000000000000102,
0x201810000000000000102,
0x80002810000000000000102,
0x80200810000000000000102,
0x80400810000000000000102,
0x203010000000000000102,
0x403010000000000000102,
0x601010000000000000102,
0x80401010000000000000102,
0x80202010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x2000000000000000000020100800000547,
0x100000000000000000001000000647,
0x20100000000000000000200000000647,
0x4000100000000000000040200000000647]

set_option maxRecDepth 50000 in
def wits2113 : List Nat := [0x224d150102,
0x244e140103,
0x1001983283210,
0x1001983282310]

set_option maxRecDepth 50000 in
def track2113 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x82c14298600042c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x82e242986000430860020,
0x80c4128c6000138860040,
0x854502c86001038860040,
0x866603086002038860040,
0x80e8128c6000148860080,
0x856902c86001048860080,
0x868a03086002048860080,
0x86b203086002068860100,
0x87d403886004068860100,
0x88f804886008068860100,
0x70006006b000000ab0001,
0x7000a006b000000eb0002,
0x7000c00ab000100eb0002,
0x7000e00ab0001006b000000eb0002,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x70209006b0000032b0004,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100004014b0007,
0xc00018b0008,
0x100007018b0008,
0xe0001cb0009,
0x10000a01cb0009,
0x70102006b0000022b000a,
0x7010400ab0001022b000a,
0x7010600ab0001006b0000022b000a,
0x7010a00eb0002006b0000022b000a,
0x7010c00eb000200ab0001022b000a,
0x7010e00eb000200ab0001006b0000022b000a,
0xc00001610001f15d0001d15500019054b0005014b0007006b000000ab000102eb0003,
0xc00011610001f15d0001d1590001b054b0005010b0006006b000000eb0002032b0004,
0xc000219900018054b000501cb0009018b0008014b0007010b0006006b000000ab000100eb0002022b000a02eb0003032b0004,
0xc000319900018054b000501cb0009018b0008014b0007010b0006006b000000ab000100eb0002022b000a02eb0003032b0004,
0xb008e03cb000d,
0x10002b03ab008b,
0x1a000350002c,
0x1000020350002c,
0x81a13295000152cd0001a0350002c,
0xb0091040b000e,
0x10003003eb008e,
0x1c0003900031,
0x10000503900031,
0x81c232950001530d0001c03900031,
0xb008c05cb001003900031,
0x2c0005900035,
0x10000305900035,
0x82c1529d000142cd0001a05900035,
0x82c162a1000102d10002e05900035,
0xb008d080b001603900031,
0x50a900d4b00200ccb001f014b000703900031,
0xa012323807a001ec954dd0f4b002a5fea00dd0d250a5071486b2321806a005bc702cd18802200044b000f1c003e001f0056004fc8569d0ad0003b4bc7028d042b00912fc83e1d07d0003a1990001819d0003617d00032014b000703900031315000342bd000172dd00038032b000402eb0003006b0000,
0x40f7d0d0b002911cb002e0f4b002d0d70003c0ad0003b1a8032001cc0440001cb0009,
0x7a000f4b003623aa01230ce50a901f0956dd0ae856dd5fea00dd71486b2321806a005bc702cd18802200044b000f042b00911c003e0007d0003a1990001819d00036014b00070390003117d0003231500034032b000402eb0003006b0000,
0x50c820ccb00350f8b003c0ae509200d70003e3fc8545d1ec054000a90003d3bc7024d042b00912fc83e1d07d0003a1a4030001a8032006947050306a5040b1c8042001cc04400018b0008010b00060350002c0590003502eb000300ab0001032b000400eb0002006b00002bd000172dd00038,
0x508600b0b00600acb00560ce50a820d250a5007d0003a010b00060350002c05900035014b000703900031,
0x50b100d0b00640ccb0061014b000703900031,
0xa013e78096b3e23807a0021aa00cd7008591e0f4508c21f4058005bc702cd18802200044b000f042b009130083e1e1e80520015d0001d1610001f1790002d17d000326c100026010b0006059000352c1000132e100039032b000402eb0003006b0000,
0x1000410d700040,
0xb00720ce50a820d250a420ae509010a9000430b3000423808523e3408402e32082e2630083e1e042b009107d0003a014b0007022b000a059000350350002c2c1000132e1000392a10001031100033,
0x50c820ccb00730f8b00790d7000440ae509010a9000430b3000423808523e042b009130083e1e07d0003a3408402e32082e26018b00080350002c05900035022b000a2c1000132a100010311000332e100039,
0x7a000f4b003623aa012e0ce50a901f0956d00ae856d03c9000081ec0540074086b2e3408402e32082e261550001915d0001d1610001f014b0007039000312c1000132a100010311000336c100026,
0x510070b0b002311cb002c0f8b002b0d250a500ab000465ca83ed85ea82cdc5fa808dd5fea00dd21806a00588702c05a8702c85b8702cc5bc702cd18802200044b000f042b009107d0003a006b000000ab000102eb0003014b00070390003105900035010b000617d00032032b0004,
0x50c8a0ccb00350f8b003c0ae50920018b0008032b0004010b00060350002c05900035,
0x50e0a0d0b002911cb002e0f4b002d0ad0003b0ab000480d70004708cb001d08b0003f0a700045042b009107d0003a01cb0009032b0004,
0xb0093088b001c,
0x87dc40f8b007a89888f840ae5090111c5098049870284598702c4042b0091699000220350002c05900035022b000a010b000602eb0003,
0x50a090d0b00650ccb00620ab0004b99a823c69a2847ce5c097ace3c08424e5a097ac64c08448e3a0830464a08328639070e4249070c820f607a0023aa0133754959330b2058001f6a00cd71486b2321806a005bc702cd18802200044b000f042b009107d0003a1a4030001a8032006947050306a5040b1c80420008cb001b1cc04400088b001a083000490850004a354852339c2a01ce1e8052000390003100eb00022c1000132a100010199000181790002d17d00032315000341590001b155000192d50002f02eb000300ab0001032b0004006b000005900035,
0x50c820ccb00730f8b00790b2508820ae50901018b0008010b0006059000350350002c022b000a,
0xa01131c49403e214068002100660023807a00383000426d4859130d0b005a0ccb00570f4b005d0b0b00541a002e0030083e1e07d0003a3608523632082e26199000182d50002f2e1000392a100010311000332c100013,
0x50e0a0f4b00680d0b006411cb00690b2508420ad0004e0ab0004d0d70004c042b009107d0003a1a4030001a8032006947050306a5040b1c8042001cc04400088b001a083000490850004a01cb0009032b0004010b00060590003502eb000300ab000100eb0002006b0000,
0x88f82892869a211cb003e49070c820d070a980f607a004ea854d823aa01235ea82cdc0ae856dd1f0956dd5fa808dd91280fa35fea00dd71486b2371086b2221806a005a8702c85b8702cc5bc702cd18802200044b000f042b00911cc04400088b001a916a01a31ec05400691000211990001819d0003605900035010b000601cb000917d000323150003431100033032b000402eb0003006b0000,
0x50c820ccb00350f8b003c0ae509200d7000503fc8545d3bc7024d042b00911c003e002fc83e1d1a4030001c804200018b0008010b00060350002c059000352bd000172dd00038032b000402eb0003006b0000,
0x5100711cb00220f8b00210b0b001e006b000000ab000102eb0003,
0x50e420d0b002a11c70f420f607a007928676223aa012381280d630cc70a501ec954d0816a01633ca856d04c90000b1f0056000ad000525ca83ed85ea82cdc5fa808dd5fea00dd71486b2371086b2221806a00588702c05a8702c85b8702cc5bc702cd18802200044b000f042b00911c003e001a8032001c8042000850004a1cc0440001cb00091990001819d00036018b000805900035010b000617d00032315000346910002131100033032b000402eb0003006b0000,
0x40f7d0d0b00290acb002011cb002e0f4b002d0d70005301cb0009,
0x1000540ab000510a70004f08cb001b088b001a083000490850004a6947050306a5040b1a80320007d0003a1a40300000ab000102eb000305900035006b000000eb0002032b0004,
0x50c860ccb00720f8b0077018b000802eb0003,
0x90237366a003714aa01cc23807a009b887dcc23c07c000f4b00740f8b00750ce50a0b0d1000561d0046001cc0440008cb001b088b001a0d50004d083000451c8042005b8702cc067000551e80520035c8523531c82e253608523632082e260ae509010b25088226008e008b888f8c11c5098007d0003a4b87028c042b0091155000191590001b1790002d17d00032006b000000eb0002032b000402eb00036b900025059000350350002c010b0006022b000a2e1000392a100010311000332dd0003829d0001430d0001c,
0x50c0b0ccb00730f8b00790f4b00780d700044080b0019087000570b2508820ae50901042b009107d0003a006b000000eb0002032b0004010b0006059000350350002c022b000a,
0x50a0b0ccb00520d0b0053006b000000eb0002032b0004,
0xa010e2100660023807a000ccb00600f4b0065214968b30d2868b3556a00b323c07c001ec954d04d4856930f8509404c90000b1f0056000ad000595ca83ed85ea82cdc0b2058005fa808dd1f6a00cd5fea00dd21806a00588702c05a8702c85b8702cc5bc702cd18802200044b000f042b009107d0003a1a403000494704831ac03400068b0015067000551e805200354852330ab000581c8042001d00460008cb001b08300045155000191590001b15d0001d1610001f6c100026199000182d50002f010b00060350002c059000351790002d17d000323150003402eb000300ab0001032b0004006b0000,
0xa011e214068002100660023807a007008591e0d0b005a0ccb00570f4b005d0b0b00541590001b15d0001d1610001f6c100026,
0xa00b3554868b30d0b006423c07c004d4856930b2508420f8509400ad0005b0d70005a1d00460008cb001b083000451c80420030083e1e07d0003a1a403000494704831ac03400068b001506700055354852330ab00058199000182d50002f010b0006059000350350002c3150003402eb000300ab00012c1000132e100039,
0x1000420b1000413808403e0d700044080b00190870005c0ab000583608523632082e2630083e1e07d0003a2e1000392c1000132a10001031100033,
0x50c0a0f8b00340f4b00330ccb0031018b0008032b0004,
0xa011e23807a00210066000f4b003d0ccb00370fa07c0023ea00a37008591e1f4058000b10005e1d0046001c8042002140680008cb001b084b001951481ca30d070a980830004650c80aa14ea854d85ca83ed8508708a05ea82cdc0ae856dd5fa808dd5fea00dd21806a00588702c05a8702c85b8702cc5bc702cd18802200044b000f042b00911c003e0030083e1e1a403000494704831ac03400068b0015067000550a70005d1ec054003fc8545d3bc7024d2fc83e1d07d0003a1590001b15d0001d1610001f1990001819d000366c10002603900031014b000748d0002005900035010b000617d000322bd000172dd00038032b000402eb0003006b000000ab00012c1000132e100039,
0x50c0b0f4b003b0ccb00350f8b003c0ae509200d70005f07d0003a0a70005d006b000000eb0002032b0004010b00060350002c05900035,
0x5100b11cb00220f8b00210b0b001e006b000000eb0002032b0004,
0xb001a08a50e0608250a5011cb00260f4b00250d0b002301cb000902eb0003014b000703900031,
0x5100b11cb00300f8b002f006b000000eb0002032b0004,
0x5100b11cb002c0f8b002b0d206800216a011e23807a000f5000637008591e0b100062210066000cc70a503ca856d00ad000615ca83ed85ea82cdc5fa808dd5fea00dd21806a00588702c05a8702c85b8702cc5bc702cd18802200044b000f042b009130083e1e07d0003a068b0015067000550a70005d0ab00060006b000000eb0002032b00041590001b15d0001d1610001f6c10002605900035010b000617d000322c1000132e10003902eb0003,
0xa011e21406800210066007008591e23807a000d0b00290ccb00270b0b00240f4b002d0d7000640ab000600a70005d30083e1e07d0003a1590001b15d0001d1610001f6c1000262c1000132e100039,
0xb0092064b0014,
0x5100b11cb002c0f8b002b006b000000eb0002032b0004,
0x1020214b0002714ea012a1a4030001a803200064b0012172a00e918802200044b000f042b00911ac03400068b001305f000650610006603900031059000351790002d1550001915d0001d1610001f19d00036,
0x1020314b00028176a00d55dc954d51ef00068152a01161d0046001cc0440062c840e97308412a1c40400008cb0018088b0017080b001607e83f1e702a011e210066000ccb002860c868e111e50e0b214068000d10006723807a000f5000636e0859161f40580058c702c159c702c55ac702c918802200044b000f1c8042000850004a064b001240c80a614087086021806a0071086b221f0056004dc856950ad00061068b001305f000650610006649c70285042b00910350002c17d000321590001b15d0001d1610001f6b1000246c100026006b000000eb0002032b00046a1000232e1000392dd0003802eb0003311000336910002138d0001e014b0007,
0x50e0b11cb00260f4b00250d0b00230b3000690ad00061064b0012068b001305f0006506100066006b000000eb0002032b0004,
0x50e0a0d0b00290acb002011cb002e0f4b002d0d70006a064b001205f000650610006601cb0009032b0004,
0x10203152a011614b00028210966e05090000c21406800588702c01c8042000850004a064b001205f00065061000661cc04400088b0017176a00d51c40400018802200044b000f042b00911d00460008cb00181590001b15d0001d1610001f0350002c17d00032,
0x10203152a011614b00028214968e04090000921006600588702c01c8042000850004a064b001205f00065061000661cc04400088b0017176a00d51c40400018802200044b000f042b00911d00460008cb00181590001b15d0001d1610001f0350002c17d00032,
0x5100b11cb004a0f8b00490cf0006d0d30006c60a840e862a80ae962f000685ac702c9068b00131ec054001f0056005dc856d559c702c53dc8545539c7024507e83e984c90000b4ea854d85ea82cdc5a8702c84a8702887308412a08070a1c2fa8569c4b87028c4fa854dc5fa808dd5fea00dd21806a0018802200044b000f5bc702cd5b8702cc042b00910a90006b05f000650610006671086b221f4058006e085916006b000000eb0002032b0004014b00072e1000396a1000236b100024311000336910002102eb0003010b000617d00032059000352dd00038,
0xb004d0ce866e011e50e425090000c588702c0042b0091064b001205f000650610006601cb0009,
0x87d620f8b004f41070e620d30006f8128436a832a016a60a81ce214c904c761280ae359497ac35a097ac659097ac23a08304639480c434a08328649480e8339070e4249070c820f607a0023b0006e616a00e31f4058001a8032000850004a064b00121ac03400068b00131f0056001c093e98088b00177308412a71086b225a681ad75e6a00d71d00460008cb001807e83e984c90000b4ea854d85ea82cdc5a8702c84a8702881c40400008070a1c2fa8569c4b87028c4fa854dc5fa808dd5fea00dd18802200044b000f5bc702cd5b8702cc05f000650610006621806a005dc856d559c702c5042b00913dc854550a90006b39c70245155000191610001f19d0003603900031014b00072a100010018b00082950001501cb0009199000182dd0003802eb0003006b00000350002c032b0004010b000617d00032059000356b1000243110003369100021,
0x50c0a0f8b00470ccb0042018b0008032b0004,
0x50c0b0ccb00400f8b00440d250e4211d00071064b001205f00065061000660a90006b006b000000eb0002032b000401cb0009,
0x50c820ccb00410f8b00450f7000720b300070088b001707e83e984c90000b4a8702880850004a064b001205f00065061000664ea854d85ea82cdc5fa808dd5fea00dd21806a0018802200044b000f5bc702cd5b8702cc5a8702c8042b00910a90006b018b0008032b000402eb000305900035006b0000010b000617d00032,
0x1020314b00028176a00d55dc956d51f300068152a011662c866e92100660059c702c55ac702c918802200044b000f042b00911c8042000850004a064b001205f00065061000661ec054003dc8545539c702451c404000080b00161cc04400088b00171d00460008cb00180350002c17d000321590001b15d0001d1610001f2dd0003802eb0003006b0000032b0004,
0x5100b11cb00380f8b0037006b000000eb0002032b0004,
0x10007452c840a97308412a080b001607e83f1e702a011e214068000d0b003a0fa50c0a23807a004ac70289042b009121806a0071086b2250c80aa1508708a01f4058006e085916210066000cd000750b10005e0a90006b0af00073068b001305f00065061000666b1000246c1000261590001b15d0001d1610001f018b0008032b00042e1000396a10002348d00020014b00073110003369100021006b0000,
0xb003d0fa50c820f7000760cd000750b10005e0af00073042b0091068b00130850004a064b001205f00065061000660a90006b018b0008,
0x50c0b0ccb004c0f8b0051006b000000eb0002032b0004,
0x50c0b0ccb00480f8b004e0d250e4211d00078064b001205f0006506100066088b001707e509200a90006b0d700077006b000000eb0002032b000401cb0009059000350350002c010b0006,
0x50c820ccb004b0f8b0050042b00910850004a064b001205f00065061000660a90006b0d700077018b0008,
0x50c0b0ccb00350f8b003c0af000790f50007a0d7000770a90006b06100066006b000000eb0002032b0004,
0x83f1e07cb0016702a011e08250a0721406800210066006c1000261590001b15d0001d1610001f006b000000ab000102eb0003,
0xa00331d0046001cc0440008cb0018088b00171a4030001a8032001ac03400068b00131c8042000850004a064b001205f0006506100066354852330a50007b199000182d50002f31500034,
0xa00331d0046001cc0440008cb001b08870e2a0828402b33280a2b33683e3b07d0007d2b49020b14aa01cc376a003b9b888fcc26008e0023c07c0011cb00670f8b00665b8702cc042b00911a4030001a8032001ac034001c8042001e805200354852330a50007b7b88434c7988354478870940068b0013398702440850004a064b001205f00065061000661990001831500034014b00072b1000112ad00016155000191590001b1790002d17d000326b90002502eb00032d50002f032b0004,
0xb00630cf0007c11e50e0b0d10007e23807a00064b001205f00065061000660b2058006e0959161f6a00cd21806a0018802200044b000f1e8052000a50007b5bc702cd042b0091006b000000eb0002032b00042e1000396a10002302eb000317d000321790002d,
0xb001a08250a0708a50e420ccb00620d0b006511cb006a0f70007f064b001205f00065061000660b2058001f6a00cd21806a0018802200044b000f1e8052000a50007b5bc702cd042b0091006b000000ab000102eb000301cb0009032b000417d000321790002d,
0x102021730002914aa01cc044b000f042b00911a403000068b00131a8032001c8042000850004a064b001205f00065061000661e8052000a50007b1790002d17d00032155000191590001b,
0x97dc023f0007d8890000f26008e00588702c0042b0091,
0xb00890d30007c0fa50c0a061000660b2058006e0959161f6a00cd21806a0018802200044b000f1e8052000a50007b5bc702cd042b009123807a00018b0008032b00042e1000396a10002302eb0003006b000017d000321790002d,
0x98fc02630007d7890000e23c07c000f8b00850cf0008311f0008298a835c499a847cc9bb0008114ea012a23807a00588702c0598702c45b8702cc1a403000068b00131a803200064b001205f00065061000660b205800750959321f6a00cd1e8052005bc702cd350852321f0056001ec054007308412a71086b221cc04400088b0017176a00d51c404000080b001607e5090121806a0018802200044b000f5dc854d559c702c54dc8569549c70285042b00911d00460008c509090a9000800a50007b1550001915d0001d1610001f19d00036022b000a00eb0002059000350350002c2dd0003802eb0003006b000017d000326b10002431100033691000212d10002e032b00041790002d,
0xb00880d250a070fa50c820850004a064b001205f00065061000660b2058001f6a00cd21806a0018802200044b000f1e8052005bc702cd042b0091080b001607e509010a9000800a50007b0f700084006b000000ab000102eb0003018b0008022b000a059000350350002c032b000417d000321790002d,
0x50e420d0b008211cb00840cf000850f700084088b001707e509010a900080064b001205f00065061000660b2058001f6a00cd21806a0018802200044b000f1e8052000a50007b5bc702cd042b009101cb00090350002c05900035022b000a032b000402eb0003006b000017d000321790002d,
0x10007c0ccb00520d0b0053,
0xb00770d30007c0fa50c0a061000660a90008723807a000af000866e0959160b2058001f6a00cd21806a0018802200044b000f1e8052005bc702cd042b00910a50007b018b0008032b000402eb0003006b000017d000321790002d2e1000396a100023,
0xa00331d0046001cc0440008cb001b088b001a0828402b2b49020b33683e3b14aa01cc07d0007d9b887dcc376a003b23c07c008b888f8c26008e000f8b007511cb00760cf0008823807a004b87028c5b8702cc1a4030001a8032001ac03400068b00131c8042000850004a064b001205f0006506100066354852330b2058001f6a00cd21806a0018802200044b000f1e8052000a50007b5bc702cd042b00910af0008619900018315000342b1000112ad00016155000191590001b1790002d17d000326b900025032b000402eb0003006b00002d50002f,
0x50c820ccb00740f8b007a0a8b00550f7000890af000860b2058001f6a00cd21806a005bc702cd18802200044b000f042b00910850004a064b001205f00065061000661e8052000a50007b018b00081790002d17d00032032b000402eb0003006b0000,
0x102031770002a14aa01cc9b898fcc2630007d7b887d4c23c07c00172a00e90f8b0071152a011662c868e911e50e0b214068003b87024c5ac702c95b8702cc18802200044b000f042b00911a4030001a8032001ac03400068b00131c8042000850004a064b001205f00065061000661e8052000a50007b0d70008a23807a0008cb00181c404000080b00161cc04400088b00171790002d17d00032155000191590001b6b90002519d0003615d0001d1610001f006b000000eb0002032b000402eb0003,
0x10007d26008e0023c07c0011cb006f0f8b006e0d30008b42c8406975096b32080b001621aa00cd6e0859166d08591207e409af1f4058003ac702495bc702cd18802200044b000f042b00911e805200350852320a50007b0d70008a23807a002100660040c866611790002d17d000326a1000232e100039691000212d10002e010b00060350002c0590003530d0001c38d0001e31100033032b000402eb0003006b0000,
0x50e0a0d0b006411cb0069064b001205f00065061000660d70008a01cb0009032b0004,
0x50e0b11cb006c0d0b006b0cf0008c0b10008d064b001205f00065061000660d70008a006b000000eb0002032b0004,
0x68000d0b0087216a010e0fa50c0a21006600061000661e8052000d70008a23807a001f0056001ec054000b2409e70a90008e0a50007b155000191590001b15d0001d1610001f6c100026018b0008032b0004059000350350002c010b0006,
0x50e0a0d0b008111cb00830cf0008f0b2409e70a90008e064b001205f00065061000660a50007b0d70008a01cb0009032b0004010b00060350002c05900035,
0x10007d26008e0007e83e1e23c07c0011cb005f3030005b0f8b005e0d70008a23807a000af000902e1000392c100013,
0x102031770002a14aa01cc9b897dcc75096b32152a011623f0007d21aa00cd172a00e9214068008b888f8c26008e006e0859166d0859121f40580062c868e90d0b007e11cb00800b0b007942c866690fa50c0a210066003ac702494b87028c5ac702c95b8702cc5bc702cd18802200044b000f1a4030001a8032001ac03400068b00131c8042001e8052003508523223807a000af0009008cb00181c40400032c84029080b00161cc04400088b001707f0004d0a9000910850004a064b001205f000650a50007b061000660d70008a042b00911790002d17d00032155000191590001b15d0001d1610001f19d000366b9000256a1000232e100039691000212d10002e018b0008032b00042ad0001630d0001c3110003302eb0003006b0000,
0x10007d23c07c0026008e000f8b007c11cb007d0cf0009207f0004d0a9000910af0009023807a00042b00910850004a064b001205f00065061000660a50007b0d70008a,
0xa014e214068007c087d4e0d0b006d0f8b00701e8052000a50007b0d70008a3c08424e3a08304639070e420f700093042b00910850004a064b001205f0006506100066155000191590001b1610001f6c1000262c1000132a100010,
0x50e4211cb008a0d0b0086088b00170b2409e707e509010a9000941f005600064b001205f00065061000660a50007b0d70008a0f70009301cb0009010b00060350002c05900035022b000a,
0x50c820f8b007f0ccb007b0a8b005d0af000950f7000930d70008a0850004a064b001205f0006506100066042b0091018b0008,
0x1e0003d00096,
0x81e432950001538d0001e03d00096,
0xb000b039000310350002c03d00096,
0xb000c039000310350002c03d00096,
0x70288032b000404300099,
0x7028c032b000402eb000304300099,
0x7028d032b000402eb0003006b000004300099,
0x7038104300099006b00000470009a,
0x7038904300099032b0004006b00000470009a,
0x2021a022b000a02eb000300ab0001006b00000470009a,
0x20223022b000a032b000400eb0002006b00000470009a,
0x7038d04300099032b000402eb0003006b00000470009a,
0x3400069000a0,
0x460008d000a1,
0xb008f060b001103d00096,
0x2e0005d000a5,
0x10000605d000a5,
0x82e2529d0001430d0001c05d000a5,
0x10003a05d000a5,
0x3e0007d000a9,
0x83e1c2b9000122d90003707d000a9,
0x83e1d2bd000172dd0003807d000a9,
0x83e1e2c1000132e10003907d000a9,
0x91637366a0037172a01c926008e001c8042009ac843c911cb00671cc04400084b001998c87dc123c07c000d250a0908850a8a083000400f85094035c85235354852331e8052000a5000620b28599d8fea019d2100660023807a0058c87ac14fc8569d1d1000a41790002d17d0003219d000361a1000a68ad0009f88d0009e0390003105d000a500eb0002014b0007032b000404300099010b00060350002c0590003507d000a931d000a82dd00038315000342d50002f8bd000a2181000972fd000ac4bd0009d38d0001e48d00020,
0xb001a08a50e060830004011cb00630d0b00600a5000620b2508600cf000ae07d000a9059000350350002c010b00060430009905d000a502eb000301cb0009,
0x50c060ccb00400f8b00440d250f02064b0014062b0090088b001a084b00190828412e742a012e0b2409cf0a6509011ec054000a9000af1f00560072082f2671086b2223807a00018b000802eb000301cb00090470009a03d000966c1000261550001915d0001d1610001f010b000607d000a90350002c05900035022b000a6a100023311000336910002105d000a5,
0x50a090d0b005c0ccb00590fa5100711c7108349681ec3596a00c31c49413c77a81d3e758859347008591e6f88591c1f405800358852341e8052000b1000590a50006121806a0071882f247090000d58c87ac1782a013e23807a000af000b00390003105d000a500eb000208d000a1006b000000ab000102eb0003022b000a0470009a03d00096199000181ad000a319d000361d1000a41c1000aa1a1000a66c100026301000ad6b9000252f9000ab319000a72d900037069000a01610001f15d0001d38d0001e48d0002069900022,
0xa00532140680026008e001a8032001c4940a80d0b003a11cb003f064b0014508708a01cc044000fa50c06062b00900a605200088b001a084b00191eaa018d08250a902100660021806a000af000b03d48545352a82eac53a80aad53e86bad93ea01ad1ec054000a9000b1199000181ad000a31a1000a61d1000a44a90009b018b000802eb000303d000961790002d17d00032181000978bd000a2014b00070390003105d000a54b90009c4bd0009d2d50002f39500098,
0xb00380a650980010b00060350002c0590003507d000a9,
0x1000750b0b00310af000b00cf000b2069000a0,
0xa00731a8032001cc04400064b0014088b001a062b009008240b9f08450a48454966730d0b0072212a018d0b250882354852331e8052000a5000b426008e0011d000b30cf000b23d4854531ec054000a9000b10af000b0395000982d50002f3150003407d000a90590003504300099010b00068bd000a21810009717d000321790002d05d000a503900031014b000703d000961d1000a41ad000a319900018,
0x50a090d0b00650a5000620b28599d8fea019d210066000f7000b54fc8569d0390003105d000a500eb00028bd000a217d00032181000972fd000ac4bd0009d,
0x508600b0b00620cf000b60f7000b5010b00060350002c0590003507d000a9,
0xa00731a8032001cc0440006450c84088b001a084b0019454952731eaa018d26008e0008240bcf414866632100660011cb00460f8b00450d0b00430ccb00410b2409cf3d4854530a6509011ec054000a9000b70f7000b5199000181ad000a31d1000a4018b000803d000961790002d17d00032181000978bd000a2014b00070390003105d000a53950009831500034010b000607d000a90350002c059000352d50002f022b000a,
0x50a090d0b005b0ccb00580a5000610f7000b50af000b80390003105d000a500eb0002069000a0,
0x5100b0b0b003311cb003e0f8b003d0f7000b50af000b8069000a0006b000000eb0002032b0004,
0x66000ccb0074212a018d0b2508821e8052000a5000ba1ec054000a9000b90af000b80f7000b51790002d17d00032181000978bd000a2010b0006043000990590003507d000a9,
0x50e06088b001a0d0b006411cb0069083000410aa5092001cb000902eb00030d7000bb05d000a5059000350350002c07d000a9010b0006,
0xa019d210066008fc8599d0cc508600b1000bc4fc8569d17d00032181000978bd000a2010b00060350002c0590003507d000a94bd0009d2fd000ac,
0xa011e7008591e214068000b0b00320d0b00390a6052001eaa018d23807a001ec054000a90005b0af000bd1590001b15d0001d1610001f6c100026301000ad0d7000bb1790002d17d00032181000978bd000a2,
0x508820b0b00730a4b00350ce06600213000be0a90005b0af000bd010b0006043000990590003507d000a90d7000bb301000ad,
0x409af0b0b00680a4b002d0aa50920010b000607d000a90350002c059000350d7000bb0f7000bf,
0xb005d0f7000bf0d7000bb0af000c0,
0xb003b0d7000bb0f7000bf0af000c0,
0xb00780d7000bb0f7000bf0af000c0,
0x508820a9000c107d000a90590003504300099010b00060a5000c20b1000c3]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked2113 : runProof (geometry 9 ⟨2,2,1,1,3⟩ data2113 wits2113)
    .empty 1 track2113 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data2212 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x320,
0x400,
0x500,
0x600,
0x700,
0x800,
0x1e00000013,
0x2e00000013,
0xe00000113,
0x1c00000113,
0x3800000113,
0x1c0000000123,
0x2c0000000123,
0x4c0000000123,
0x380000000123,
0x700000000123,
0x18000000000133,
0x28000000000133,
0x48000000000133,
0x88000000000133,
0x50000000000133,
0x60000000000133,
0xc0000000000133,
0xe000000000000102,
0x16000000000000102,
0x806000000000000102,
0x1006000000000000102,
0x2006000000000000102,
0x200006000000000000102,
0x400006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x200a000000000000102,
0x20000a000000000000102,
0x40000a000000000000102,
0x8000000a000000000000102,
0x812000000000000102,
0x1012000000000000102,
0x2012000000000000102,
0x200012000000000000102,
0x400012000000000000102,
0x80000012000000000000102,
0x80000802000000000000102,
0x3002000000000000102,
0x401002000000000000102,
0x202002000000000000102,
0x600002000000000000102,
0x80200002000000000000102,
0x80400002000000000000102,
0x1c000000000000102,
0x200c000000000000102,
0x40000c000000000000102,
0x8000000c000000000000102,
0x814000000000000102,
0x1014000000000000102,
0x2014000000000000102,
0x200014000000000000102,
0x80000014000000000000102,
0x80000804000000000000102,
0x3004000000000000102,
0x201004000000000000102,
0x401004000000000000102,
0x80001004000000000000102,
0x202004000000000000102,
0x80002004000000000000102,
0x818000000000000102,
0x200018000000000000102,
0x400018000000000000102,
0x2808000000000000102,
0x400808000000000000102,
0x80000808000000000000102,
0x202008000000000000102,
0x402008000000000000102,
0x1810000000000000102,
0x200810000000000000102,
0x80000810000000000000102,
0x201010000000000000102,
0x401010000000000000102,
0x80002010000000000000102,
0x600010000000000000102,
0x80200010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x1008000000000000000010000400000447,
0x80000000000000000000800000547,
0x10000000000000000000100800000547,
0x100000000000000000001000000647,
0x20100000000000000000200000000647,
0x4000100000000000000040200000000647,
0x4020100000000000000040000000000647]

set_option maxRecDepth 50000 in
def wits2212 : List Nat := []

set_option maxRecDepth 50000 in
def track2212 : List Nat := [0x8081128c600012c860010,
0x81a12290600022c860010,
0x80a2128c6000130860020,
0x81c222906000230860020,
0x80c4128c6000138860040,
0x81e422906000238860040,
0x87ac03886004048860080,
0x70205006b000002eb0003,
0x7040300ab000102eb0003,
0x7020d02eb0003006b0000032b0004,
0x2a00054b0005,
0x800010b0006,
0x100001010b0006,
0xa00014b0007,
0x100003014b0007,
0xc00018b0008,
0x100005018b0008,
0xe0001cb0009,
0x7010e00eb000200ab0001006b0000022b000a,
0xb005b03cb000d,
0x10001403ab0057,
0x1a0003500015,
0x10000203500015,
0x81a13295000092cd0000d03500015,
0xb005d040b000e,
0x10001903eb005b,
0x1c000390001a,
0x1000040390001a,
0x81c232950000930d0000f0390001a,
0xb005a080b00150390001a,
0x50e0711cb00230f4b00210d0b001f0acb001c006b000000ab000102eb0003,
0x6a000d4b002c21aa00dd0b2508245fc856dd5bc702cd18802200044b000f042b005d3fc8545d3bc7024d2fc83e1d2dc808152d870a1405eb005807d0001e17d0001b010b0006035000152bd0000a29d000080390001a032b000402eb0003006b0000,
0x5100911cb00290f8b00280d4b00260b0b00240af000200a90001f044b000f042b005d068b001205eb005800eb00020390001a,
0x50c820ccb00500f8b0055018b0008,
0x50e0a0d0b004f11cb005101cb0009032b0004,
0x68000d0b0053216a010e0fa50c06210066000cd0002323807a000f5000220b2508071f005600060b0010064b001105eb005807d0001e1e8052001ec054001550000c1590000e15d00010161000126c100013018b000802eb0003006b000000ab00010390001a,
0x50c060f8b00490ccb00470f500022018b000802eb0003,
0x50a070d4b003d0d0b003c0ccb003b006b000000ab000102eb0003,
0x50c070ccb004a0f8b004e0f4b004d0d606a0021aa00cd1f4058000b1000250af000245bc702cd18802200044b000f042b005d060b001005eb00581e805200006b000000ab000102eb00031790001617d0001b0390001a032b0004,
0x50e0a0d0b00410acb003811cb00460f4b00450d606a0021aa00cd1f4058000b1000260ab000271e8052005bc702cd18802200044b000f042b005d064b001105eb005801cb0009032b00041790001617d0001b0390001a02eb0003006b0000,
0x50c060f8b00280f4b00270ccb00250af00020018b000802eb0003,
0x50a140d4b00200d0b001f0ccb001e0ab000290a7000280390001a014b0007,
0xb005f088b001a,
0x50e030acb003711cb003f0f4b003e0d0b003c006b0000,
0x50e0a0d0b00410acb003811cb00460f4b00450d606a0021aa00cd1f4058000b10002c0ab000271e8052000a500021088b00190830002a0850002b064b001105eb00585bc702cd18802200044b000f042b005d01cb0009032b00041790001617d0001b0390001a02eb0003006b0000,
0xb005111e50e070ce50a07006b000000ab000102eb0003,
0x50c070ccb004f0f8b0053006b000000ab000102eb0003,
0xb00540d70002e11e50e070d10002f006b000000ab000102eb0003,
0x50e46063000220d0b005211cb00560f700030088b0017080b001507e408ef042b005d0590002d01cb000902eb0003010b000603500015,
0x50c060f8b00490f4b00480ccb00470af0003102eb0003018b0008,
0x50c070ccb004a0f8b004e0f4b004d0d606a0021aa00cd0ae5080a1f4058000b1000325bc702cd18802200044b000f042b005d0590002d1e805200006b000000ab000102eb00031790001617d0001b010b0006032b0004,
0x50c0a0f8b00490f4b00480ccb0047060b00600b2508820ae50901088b001a07cb001608700033042b005d0590002d018b0008032b0004010b000603500015022b000a,
0xb001908a50e06083000260acb003711cb003f0f4b003e0d0b003c01cb000902eb0003,
0xb001707e409af08a50e060d0b00410acb003811cb00460f4b00450d606a0021aa00cd1f4058000b1000350ab000341e8052005bc702cd18802200044b000f042b005d0590002d010b00060350001501cb000902eb00031790001617d0001b032b0004006b0000,
0xb001a08a50e0608650c070acb002411cb002f0f8b002e0f4b002d0d0b002b0ccb002a01cb000902eb0003006b000000ab0001,
0x50c060f8b00360ccb0030018b000802eb0003,
0x510070f8b00320d4b00310d250e0611d000380b100037006b000000ab000102eb000301cb0009,
0x510050d4b003311cb00350f8b00340f70003908cb0018088b0017084b001607e409cf044b000f042b005d0590002d0b1000370a70003600ab0001010b000603500015,
0xb0014066b005e06a5100906250c0a11cb00290f8b00280f4b00270d4b00260ccb00250af0003a0b100037044b000f042b005d0a70003600eb0002018b0008032b0004,
0xb001b08e5100508b0001f11cb00230f8b00220d4b00200b0b001d0ab0003b0a700036044b000f00ab0001,
0x10003c042b005d,
0x1e0003d0003d,
0x10000603d0003d,
0x81e432950000938d0001103d0003d,
0xb000b0390001a0350001503d0003d,
0xb000c0390001a0350001503d0003d,
0x2021a022b000a02eb000300ab0001006b000004700042,
0x20223022b000a032b000400eb0002006b000004700042,
0x7038d04300041032b000402eb0003006b000004700042,
0x340006900043,
0x460008d00044,
0xa00f31d1000471990000b1ad00046,
0x81ec24907068258900007592868e2612856f208a50e060f4b00500d0b004f0acb004711cb005103d0003d032b000401cb000902eb0003,
0xb005a080b001505a409e707e5080702eb000300ab0001006b000003500015010b00060390001a,
0x510030f8b004b0d4b004a11cb004c0af0004a0b10004965280ef34549667345096672410966620ce06600212a018d3d4854533d0854521ec054001e80520035085232354852330690004308d00044006b000001cb0009657000483910003f3110001c1790001617d0001b1810003e8bd00045395000402d5000182d1000173150001d,
0xb0013062b005c06650f0205e50a0b0d4b00460d0b00440ccb00400ab0004b03d0003d01cb000904700042006b000000eb0002032b0004,
0x510030f8b00430d4b00410d250e0611d0004c0b1000350ab0004b0690004308d00044006b000001cb000902eb0003,
0xb005c05eb00580605084405a409af03500015010b00060390001a03d0003d,
0x50a440d4b00450d0b0042062b005c0f70004d05eb0059088b0017080b001507f0004e0b1000350ab0004b014b00070390001a03d0003d,
0x5100311cb003a0f8b00390d4b00380af0004f0b100035006b000008d0004406900043,
0x1000500ab0004b,
0xb005805c5082405a409cf03500015010b00060390001a,
0x5100b0d4b003311cb00350f8b003406900043006b000000eb0002032b00040a700051,
0x100039088b0017084b001607f000520f5000530b10003708d000440a700051,
0x5100311cb00290f8b00280d4b00260af000540b1000370690004308d00044006b00000a700051,
0xb001d0a7000510ab00055,
0xb00200a7000510ab00055,
0xb00220a7000510ab00055,
0xb00230a7000510ab00055,
0x51003006b000008d0004411d000590b100056069000430f9000580d500057]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked2212 : runProof (geometry 9 ⟨2,2,2,1,2⟩ data2212 wits2212)
    .empty 1 track2212 = (0,0) := by
  decide +kernel

set_option maxRecDepth 50000 in
def data3112 : List Nat := [0x100,
0x200,
0x300,
0x210,
0x310,
0x400,
0x500,
0x600,
0x700,
0x800,
0xe00000013,
0x1600000013,
0x2600000013,
0x240000000123,
0x280000000123,
0x300000000123,
0x18000000000133,
0x60000000000133,
0xe000000000000102,
0x16000000000000102,
0x2006000000000000102,
0x200006000000000000102,
0x80000006000000000000102,
0x1a000000000000102,
0x80a000000000000102,
0x20000a000000000000102,
0x40000a000000000000102,
0x812000000000000102,
0x1012000000000000102,
0x200012000000000000102,
0x400012000000000000102,
0x80000012000000000000102,
0x80000802000000000000102,
0x3002000000000000102,
0x401002000000000000102,
0x80001002000000000000102,
0x202002000000000000102,
0x80002002000000000000102,
0x600002000000000000102,
0x80200002000000000000102,
0x1c000000000000102,
0x1014000000000000102,
0x2014000000000000102,
0x818000000000000102,
0x200018000000000000102,
0x400018000000000000102,
0x1810000000000000102,
0x2810000000000000102,
0x3010000000000000102,
0x201010000000000000102,
0x401010000000000000102,
0x202010000000000000102,
0x402010000000000000102,
0x80002010000000000000102,
0x40000000000000000000400000447,
0x8000000000000000000080400000447,
0x1000000000000000000010080400000447,
0x80000000000000000000800000547,
0x10080000000000000000100000000547,
0x2000080000000000000020100000000547,
0x100000000000000000001000000647,
0x20100000000000000000200000000647]

set_option maxRecDepth 50000 in
def wits3112 : List Nat := []

set_option maxRecDepth 50000 in
def track3112 : List Nat := [0x81a12290600022c860010,
0xa00014b0006,
0xc00018b0007,
0xe0001cb0008,
0x70102006b0000022b0009,
0x7010600ab0001006b0000022b0009,
0x7010e00eb000200ab0001006b0000022b0009,
0x302fd042b003c03eb003903ab0036006b000002eb0003032b0004,
0x1a0003500008,
0x10000103500008,
0x50e0a0acb00170f4b001d0d0b001c11cb001f01cb0008032b0004,
0x50e0b11cb00350f4b0033006b000000eb0002032b0004,
0xb000f06250c0b0670000c0a8b002a0ccb002f0f8b00340f4b0033006b000000eb0002032b0004,
0xb003a06050a4605e50a4203eb0039014b000602eb0003,
0xb000f06250c0b0670000b0a8b00130f8b001e0f4b001d0ccb001b032b000400eb0002006b0000,
0xb003d064b000f,
0xb003b08450a4a0830000e0d50000d0a50000f0b2058001f6a00ed18802200044303ed63c702ed042b003c05cb003a0610001003eb0039014b0006032b000402eb0003006b000017900009,
0x50a8208050c2a0a8b00290ccb002e0f8b00320f4b00310d4b00300a50000f0b2058001f6a00ed18802200044303ed63c702ed042b003c05cb003a0610001003eb0039014b0006018b0007032b000402eb0003006b000017900009,
0x50c0b0f8b002d0f4b002c0ccb002b0a8b00280af000110d100012061000100b2058001f6a00ed18802200044303ed63c702ed02eb000317900009032b000400eb0002006b0000,
0x100013042b003c03eb0039,
0x1c0003900014,
0xb000a0350000803900014,
0xb000b0350000803900014,
0xb000c0350000803900014,
0xa01dd17d00015,
0x7024c032b000402eb000303f00016,
0x10001003f00016,
0x702cc03f00016032b000402eb000304300017,
0x703cc0470001803f00016032b000402eb000304300017,
0x703cd0470001803f00016032b000402eb0003006b000004300017,
0x2021a022b000902eb000300ab0001006b000004700018,
0xa01cd17d00015179000099bd0001e,
0x809dd9ff00019010b00059bd0001e,
0x52001eb00020,
0x10000f0a700022,
0x859dc9fb000219b90001d0b100023,
0x859122d10000a691000050b100023,
0xb00140d640bcf0aa409cf0cc5086007cb0038058b00370a700022014b000603900014010b0005035000080b100023,
0x50e0b11cb00250f4b0024006b000000eb0002032b00040a700022,
0x50d820ccb00200a8b0016084b001111e50e0b08a50f0201cb0008032b000400eb0002006b00000a70002204700018043000170610001b018b0007,
0x5100b11cb00270f8b00260f7000280d5000270a700022032b000400eb0002006b00000b1000230690001f,
0x7a0023aa011e0f4b001570083f1e210066000aa5082807cb00100cc70a58083000263ea82c5c6e082d1605cb000e058b000d06700029214068003fa856dc1590000215d00003161000040a7000226c100007010b0005035000080b1000233b90001a6d1000256a1000065fb000245b90001c,
0x5100b11cb00230f8b00220d4b00210690001f0b100023006b000000eb0002032b00040a700022,
0x10002a0d10002b,
0xb00180a7000220af0002c,
0xb00190a7000220af0002c,
0xb001a0a7000220af0002c,
0xb00120a7000220af0002c,
0x50c0a032b00040f90002f0f50002e0610001b018b00070cd0002d0a900030]

set_option maxRecDepth 80000 in
set_option maxHeartbeats 50000000 in
theorem checked3112 : runProof (geometry 9 ⟨2,3,1,1,2⟩ data3112 wits3112)
    .empty 1 track3112 = (0,0) := by
  decide +kernel

end SlotProof.Geo

/- From valid labelled cases to their checked refutations. -/
namespace SlotProof.Geo
open SimpleGraph

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1200000 in
theorem labelC_false (H R : SimpleGraph (Fin 9)) (high : Fin 9 → Prop)
    (core : Core H R) (rules : PairRules H R high) (y c d f : Nat)
    (range : 1 ≤ d ∧ d ≤ c ∧ 1+y+c+d ≤ 6 ∧ 10 ≤ 1+y+c+d+2*f ∧ 6+y+c+d+f ≤ 13)
    (facts : LabelC H high y c d f) : False := by
  have finite : ∀ (u : Fin 4) (v : Fin 5) (w : Fin 3) (z : Fin 6),
      1 ≤ w.val ∧ w.val ≤ v.val ∧ 1+u.val+v.val+w.val ≤ 6 ∧
      10 ≤ 1+u.val+v.val+w.val+2*z.val ∧ 6+u.val+v.val+w.val+z.val ≤ 13 →
      (u.val = 0 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 4) ∨
      (u.val = 0 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 5) ∨
      (u.val = 0 ∧ v.val = 2 ∧ w.val = 1 ∧ z.val = 3) ∨
      (u.val = 0 ∧ v.val = 2 ∧ w.val = 1 ∧ z.val = 4) ∨
      (u.val = 0 ∧ v.val = 2 ∧ w.val = 2 ∧ z.val = 3) ∨
      (u.val = 0 ∧ v.val = 3 ∧ w.val = 1 ∧ z.val = 3) ∨
      (u.val = 0 ∧ v.val = 3 ∧ w.val = 2 ∧ z.val = 2) ∨
      (u.val = 0 ∧ v.val = 4 ∧ w.val = 1 ∧ z.val = 2) ∨
      (u.val = 1 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 3) ∨
      (u.val = 1 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 4) ∨
      (u.val = 1 ∧ v.val = 2 ∧ w.val = 1 ∧ z.val = 3) ∨
      (u.val = 1 ∧ v.val = 2 ∧ w.val = 2 ∧ z.val = 2) ∨
      (u.val = 1 ∧ v.val = 3 ∧ w.val = 1 ∧ z.val = 2) ∨
      (u.val = 2 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 3) ∨
      (u.val = 2 ∧ v.val = 2 ∧ w.val = 1 ∧ z.val = 2) ∨
      (u.val = 3 ∧ v.val = 1 ∧ w.val = 1 ∧ z.val = 2) := by
    decide +kernel
  have cases := finite ⟨y,by omega⟩ ⟨c,by omega⟩ ⟨d,by omega⟩ ⟨f,by omega⟩ range
  dsimp only at cases
  rcases cases with
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,1,1,4⟩ rfl facts
      data0114 wits0114) _ checked0114
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,1,1,5⟩ rfl facts
      data0115 wits0115) _ checked0115
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,2,1,3⟩ rfl facts
      data0213 wits0213) _ checked0213
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,2,1,4⟩ rfl facts
      data0214 wits0214) _ checked0214
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,2,2,3⟩ rfl facts
      data0223 wits0223) _ checked0223
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,3,1,3⟩ rfl facts
      data0313 wits0313) _ checked0313
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,3,2,2⟩ rfl facts
      data0322 wits0322) _ checked0322
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,0,4,1,2⟩ rfl facts
      data0412 wits0412) _ checked0412
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,1,1,1,3⟩ rfl facts
      data1113 wits1113) _ checked1113
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,1,1,1,4⟩ rfl facts
      data1114 wits1114) _ checked1114
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,1,2,1,3⟩ rfl facts
      data1213 wits1213) _ checked1213
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,1,2,2,2⟩ rfl facts
      data1222 wits1222) _ checked1222
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,1,3,1,2⟩ rfl facts
      data1312 wits1312) _ checked1312
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,2,1,1,3⟩ rfl facts
      data2113 wits2113) _ checked2113
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,2,2,1,2⟩ rfl facts
      data2212 wits2212) _ checked2212
  · exact PairProof.refute _ (geometry_ok H R high core rules ⟨2,3,1,1,2⟩ rfl facts
      data3112 wits3112) _ checked3112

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

/- Classify nine-vertex links by their three exterior contact counts
and their exterior edge count. The first centre has graph degree eight. -/
namespace SlotProof.Geo
open Finset SimpleGraph Assignment61
open scoped Classical
variable {n : ℕ} {J : SimpleGraph (Fin n)} {x y z a b : Fin n}

def ClearC (J : SimpleGraph (Fin n)) (x : Fin n) : Prop :=
  ∀ e : Fin 9 → Fin n, Function.Injective e → univ.image e = univ.filter (J.Adj x) →
    ∀ u c d f : ℕ, 1 ≤ d ∧ d ≤ c ∧ 1+u+c+d ≤ 6 ∧
      10 ≤ 1+u+c+d+2*f ∧ 6+u+c+d+f ≤ 13 →
      LabelC (J.comap e) (fun i => 9 ≤ (univ.filter (J.Adj (e i))).card) u c d f → False

def Splits (J : SimpleGraph (Fin n)) (W : Finset (Fin n)) : Prop :=
  ∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, J.Adj u v → (l u ↔ ¬l v)

lemma splitsPull (e : Fin 9 → Fin n) (inj : Function.Injective e)
    (W : Finset (Fin n)) (im : (univ.filter (fun i : Fin 9 => 4 ≤ i.val)).image e = W)
    (h : ∃ l : Fin 9 → Prop,
      ∀ i j : Fin 9, 4 ≤ i.val → 4 ≤ j.val → (J.comap e).Adj i j → (l i ↔ ¬l j)) :
    Splits J W := by
  obtain ⟨l,colour⟩ := h
  let p := fun v => ∃ i, e i = v ∧ l i
  have val (i : Fin 9) : p (e i) ↔ l i := by simp [p,inj.eq_iff]
  refine ⟨p,?_⟩
  rw [← im]
  intro u hu v hv edge
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
  rw [val,val]
  exact colour i j (mem_filter.mp hi).2 (mem_filter.mp hj).2 edge

lemma highSorted (size : (hood J x).card = 9) (clear : ClearC J x)
    (two : ∀ i, J.Adj x i → 2 ≤ countAt J (hood J x) i)
    (sep : SepAt J x)
    (bound : sides J (hood J x) (hood J x) +
      ((hood J x).filter (fun v => 9 ≤ (hood J v).card)).card ≤ 27)
    (h : Book61 J x y z a b) (fourY : countAt J (hood J x) y = 4)
    (lowY : (hood J y).card = 8) (W : Finset (Fin n))
    (eq : outside J x y z a b = W) (ord : countAt J W b ≤ countAt J W a) :
    (∀ i ∈ four y z a b, countAt J W i ≤ 1) ∧ Splits J W := by
  have cy : countAt J W y = 1 := by rw [headCount h,eq] at fourY; omega
  let u := countAt J W z
  let c := countAt J W a
  let d := countAt J W b
  let tag := fun w => if J.Adj y w then 1 else 0
  obtain ⟨e,m⟩ := mark h size (by decide) W eq tag 4
  let f := outer (J.comap e) 4
  have mass : sides J W W = 2*f := outerPull J e m.inj W m.tail
  have dpos : 1 ≤ d := by
    have tip := tipContact (swapTips h) sep
    unfold outside at tip eq
    rw [swapped,eq] at tip
    exact tip
  have ws : W.card = 5 := by
    rw [← eq]
    unfold outside
    rw [card_sdiff_of_subset (bookIn h),size]
    change 9 - ({y,z,a,b} : Finset _).card = 5
    rw [h.four]
  have lower : 10 ≤ sides J W (hood J x) := by
    calc
      10 = ∑ _ ∈ W, 2 := by simp [ws]
      _ ≤ _ := by
        refine sum_le_sum fun i hi => two i (mem_hood.mp ?_)
        rw [← eq] at hi
        exact (mem_sdiff.mp hi).1
  have split := bookSplit h W eq
  change sides J (hood J x) (hood J x) =
      10 + 2*(countAt J W y + u + c + d) + sides J W W ∧
    sides J W (hood J x) = countAt J W y + u + c + d + sides J W W at split
  rw [mass,cy] at split
  have count : (W.filter (fun w => ¬J.Adj y w)).card = 4 := by
    have := card_filter_add_card_filter_not (s := W) (J.Adj y)
    unfold countAt at cy
    omega
  have pin (i) (hi : 4 ≤ i) (id : i < 9) : J.Adj y (e (Fin.ofNat 9 i)) ↔ i = 8 := by
    have p := m.prem (fun w => ¬ J.Adj y w)
      (fun w _ t _ hw ht => by simp [tag,hw,not_not.mp ht]) i hi id
    have q : ¬J.Adj y (e (Fin.ofNat 9 i)) ↔ i < 8 := by
      apply p.trans
      apply iff_of_eq
      apply congrArg (fun k => i < k)
      change 4 + _ = 4 + 4
      apply congrArg (fun k => 4 + k)
      refine Eq.trans ?_ count
      exact congrArg Finset.card (filter_congr_decidable W (fun w => ¬J.Adj y w) _)
    constructor
    · intro adj
      have no : ¬i < 8 := fun gt => (q.mpr gt) adj
      omega
    intro full
    exact by_contra fun no => (by omega : ¬i < 8) (q.mp no)
  by_contra no
  apply clear e m.inj m.all u c d f
  · exact ⟨dpos,ord,by omega,by omega,by omega⟩
  refine ⟨m.base h,?_,?_,?_,?_,rfl,?_,?_,?_,?_⟩
  · intro i hi id
    rw [hit,SimpleGraph.comap_adj,m.zero]
    exact pin i hi id
  · rw [m.extCount,m.one]
  · rw [m.extCount,m.two]
  · rw [m.extCount,m.three]
  · apply m.lex _ _ 0 (by decide) (by decide)
    intro i hi id
    exact if_neg (fun a => (by omega : i ≠ 8) ((pin _ hi (by omega)).mp a))
  · have ey : e 0 = y := m.zero
    change ¬9 ≤ (hood J (e 0)).card
    rw [ey]
    omega
  · intro full i j ih jh
    have unique :
        ((hood J x).filter (fun v => 9 ≤ (hood J v).card)).card ≤ 1 := by omega
    have inside (i) : e i ∈ hood J x := by rw [← m.all]; exact mem_image_of_mem _ (mem_univ _)
    exact m.inj (card_le_one.mp unique _ (mem_filter.mpr ⟨inside _,ih⟩)
      _ (mem_filter.mpr ⟨inside _,jh⟩))
  intro u1 c1 d1 cols
  apply no
  refine ⟨?_,splitsPull e m.inj W m.tail cols⟩
  intro i hi
  simp only [four,mem_insert,mem_singleton] at hi
  rcases hi with rfl|rfl|rfl|rfl
  · exact cy.le
  · exact u1
  · exact c1
  exact d1

theorem geometryHigh (J : SimpleGraph (Fin n)) (x : Fin n)
    (size : (univ.filter (J.Adj x)).card = 9)
    (two : ∀ i, J.Adj x i → 2 ≤ ((univ.filter (J.Adj x)).filter (J.Adj i)).card)
    (sep : ∀ i, J.Adj x i → ∃ a b, J.Adj x a ∧ J.Adj i a ∧ J.Adj x b ∧ J.Adj i b ∧
      a ≠ b ∧ ¬J.Adj a b)
    (bound : (∑ i ∈ univ.filter (J.Adj x),
      ((univ.filter (J.Adj x)).filter (J.Adj i)).card) +
      ((univ.filter (J.Adj x)).filter fun v => 9 ≤ (univ.filter (J.Adj v)).card).card ≤ 27)
    (clear : ClearC J x) (y z a b : Fin n) (h : Book61 J x y z a b)
    (fourY : ((univ.filter (J.Adj x)).filter (J.Adj y)).card = 4)
    (lowY : (univ.filter (J.Adj y)).card = 8) :
    let V : Finset (Fin n) := {y,z,a,b}
    let W := (univ.filter (J.Adj x)) \ V
    (∀ r ∈ V, (W.filter (J.Adj r)).card ≤ 1) ∧
      (∃ l : Fin n → Prop, ∀ u ∈ W, ∀ v ∈ W, J.Adj u v → (l u ↔ ¬ l v)) := by
  intro V W
  rcases le_total (countAt J W b) (countAt J W a) with ord|ord
  · exact highSorted size clear two sep bound h fourY lowY W rfl ord
  have eq : outside J x y z b a = W := by
    unfold outside
    rw [swapped]
    rfl
  have res := highSorted size clear two sep bound (swapTips h) fourY lowY W eq ord
  rw [swapped] at res
  exact res
end SlotProof.Geo

open SimpleGraph Finset Assignment61 SlotProof.Geo
open scoped Classical

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H3 := by
  intro n V J A P q M sep two range bk each
  have cc (x) : ClearC J x := by
    intro e inj eq y c d f limits lab
    obtain ⟨R,sub,tf,no,lb,up,split,hard,rules⟩ := each x e inj eq
    have core : Core (J.comap e) R := ⟨Or.inr rfl,sub,tf,no,lb,up,split,hard⟩
    exact labelC_false _ R _ core rules y c d f limits lab
  intro i j k a b h four size lowj
  obtain ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩ := h
  have obj : Book61 J i j k a b := ⟨xy,xz,xa,xb,yz,ya,yb,za,zb,ne,tips⟩
  have cap := range i size
  exact geometryHigh J i size (two i) (sep i) cap (cc i) j k a b obj four lowj
