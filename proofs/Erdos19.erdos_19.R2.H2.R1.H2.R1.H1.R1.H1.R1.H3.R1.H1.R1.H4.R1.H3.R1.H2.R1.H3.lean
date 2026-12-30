import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @minimumnz
-- Source: https://lefttosolve.com/r/171336
-- Source: https://lefttosolve.com/r/171443
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/283609

/-!
# Eleven triples in the thirteen-point branch of Erdős 19

The charge bound forces eleven triples. Join two blocks in the auxiliary
graph when they are disjoint. A coloring of the original intersection
graph partitions these vertices into cliques of the auxiliary graph.
In a coloring after one vertex is deleted, every color must appear on
a vertex intersecting it. Thus the auxiliary degree is at most five.

Remove three vertices, leaving an eight-vertex graph F. There are two
ways of choosing these vertices, covered by the same eight-row search.

* If a disjoint triple x,y,z exists, use it. Then F cannot be partitioned
  into four cliques. Enumerate the partitions of F into five cliques,
  keeping empty classes. The class masks form an unordered list.
  Record for each of x,y,z the set of partitions where some class can
  accommodate it. A pair of these sets always intersects, by coloring
  after deletion of the third vertex. The three have empty intersection,
  since all three additions are mutually compatible. This gives a test
  on three integer masks. The proof of completeness handles repeated
  empty classes, and soundness reconstructs a proper coloring.

* Otherwise there are no triangles in the auxiliary graph. Choose x of
  minimum positive degree and two of its neighbors y,z. Such neighbors
  exist by recoloring after a deletion. The neighbors of each added
  vertex inside F must be independent. A vertex of F gains at most
  two neighbors. Check the bounds on all eleven degrees, including
  the minimum condition for nonzero degrees.

The eight-row graph enumeration uses degree order and binary weighted
swaps from the smaller cases. It packs each upper-triangle row in ten
bits, with bit 10*i+(7-j) for i<j. The profile and screening checks cover
all the graphs, including explicit exclusions by a six-clique of the
intersection graph, a four-coloring, or a disjoint triple. After sorting
the point columns on F, the eight rows are triples on twelve positions.
Choose the unused thirteenth position outside the whole original family.
Enumerate all possible further rows, attaching an eight-bit neighborhood
to each. The last three rows can be ordered without further restrictions
on the point columns. All checks, including the two finite searches,
are proved by kernel reduction.

Each positive certificate has eleven low twelve-bit rows followed by
thirteen four-bit images of the point labels, then the pattern index.
The point permutation sends a target into the given list. Pull back its
inverse to the original family. Each negative certificate specifies six
pairwise intersecting rows. The conclusion of assemble is stronger than
requested, since it explicitly avoids code 212565400593975792942215.
-/

/- Packed residual degrees and graph enumeration -/

namespace GSearch

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => pc n (x >>> 1) + (x &&& 1)

def sel : Nat → Nat → List Nat
  | 0, d => if d == 0 then [0] else []
  | t+1,d => sel t d ++ if d == 0 then [] else (sel t (d-1)).map (· + 2^t)

def follow (x e : Nat) := e ^^^ (e &&& (x ^^^ (x >>> 1)))

def ordered (x e : Nat) := (x &&& e &&& (x >>> 1)) == (x &&& e)


def spread : Nat → Nat → Nat
  | 0,_ => 0
  | k+1,m => (spread k (m>>>1) <<< 4)+(m &&& 1)

def lit {α : Type} (n : Nat) (f : Nat → α) : α := Nat.casesOn n (f 0) (fun k => f (Nat.succ k))

def enumS : Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,_ => [0]
  | k+1,r,e,b =>
    let E := e % 2^(k-1)
    let d := r >>> (4*k)
    let t := r % 2^(4*k)
    (sel k d).flatMap fun m =>
      if decide (m ≤ b) && ordered m E then
        let b' := if e.testBit (k-1) then m % 2^(k-1) else 2^k
        let R := t-spread k m
        (if spread k m ≤ t then
          (lit R fun a => lit (follow m E) fun c => lit b' fun t => enumS k a c t).map fun y => m + (y <<< 10)
         else [])
      else []
end GSearch

namespace GSearch

def before (X : Nat → Nat) (k : Nat) : List Nat := (List.range k).reverse.map X
def rest (X : Nat → Nat) (i l : Nat) : List Nat := (List.range' i l).map X

@[simp] theorem before_zero (X : Nat → Nat) : before X 0 = [] := rfl

@[simp] theorem before_succ (X : Nat → Nat) (k : Nat) :
    before X (k+1) = X k :: before X k := by
  simp [before, List.range_succ]

@[simp] theorem before_len (X : Nat → Nat) (k : Nat) : (before X k).length = k := by
  simp [before]

@[simp] theorem rest_zero (X : Nat → Nat) (i : Nat) : rest X i 0 = [] := rfl

@[simp] theorem rest_succ (X : Nat → Nat) (i l : Nat) :
    rest X i (l+1) = X i :: rest X (i+1) l := by
  simp [rest,List.range']

@[simp] theorem rest_len (X : Nat → Nat) (i l : Nat) : (rest X i l).length = l := by
  simp [rest]

set_option maxHeartbeats 1800000 in
theorem before_rev (X : Nat → Nat) (n : Nat) : (before X n).reverse = rest X 0 n := by
  simp [before,rest,List.range_eq_range']

set_option maxHeartbeats 1800000 in
theorem rest_get (X : Nat → Nat) {i n : Nat} (hi : i < n) :
    (rest X 0 n)[i]? = some (X i) := by
  simp [rest,hi]

set_option maxHeartbeats 1800000 in
theorem bit0 (x : Nat) :
    (x &&& 1) = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero, Nat.div_one, decide_eq_true_eq]
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem bitdbl (x y : Nat) (h : y < 2) (j : Nat) :
    (2 * x + y).testBit (j+1) = x.testBit j := by
  rw [show j+1=1+j by omega, ← Nat.testBit_shiftRight]
  simp [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide : 0 < 2) x y,
    Nat.div_eq_of_lt h]

set_option maxHeartbeats 1800000 in
theorem pc_add (s t x : Nat) : pc (s+t) x = pc s x + pc t (x >>> s) := by
  induction s generalizing x with
  | zero => simp [pc]
  | succ s ih =>
    rw [Nat.succ_add,pc,pc,ih, ← Nat.shiftRight_add]
    rw [show 1+s=s+1 by omega]
    omega

set_option maxHeartbeats 1800000 in
theorem pc_mod (s x : Nat) : pc s (x % 2^s) = pc s x := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    rw [pc,pc, bit0, bit0, Nat.testBit_mod_two_pow]
    have he : (x % 2^(s+1)) >>> 1 = (x >>> 1) % 2^s := by
      simp only [Nat.shiftRight_eq_div_pow, pow_one, pow_succ 2 s]
      rw [Nat.mod_mul_left_div_self]
    rw [he,ih]
    simp

set_option maxHeartbeats 1800000 in
theorem sel_mem {x k : Nat} (hx : x < 2^k) : x ∈ sel k (pc k x) := by
  induction k generalizing x with
  | zero =>
    have : x = 0 := by omega
    simp [this,sel,pc]
  | succ k ih =>
    rw [pc_add, pc, pc, Nat.and_one_is_mod, zero_add,
      Nat.shiftRight_eq_div_pow,sel,List.mem_append]
    by_cases he : x < 2^k
    · left; simpa [Nat.div_eq_of_lt he] using ih he
    · right
      rw [pow_succ] at hx
      have hx' : x / 2^k = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
      have hmod : x % 2^k = x-2^k := by
        have h := Nat.mod_add_div x (2^k)
        rw [hx'] at h
        omega
      have hm := ih (Nat.mod_lt x (Nat.pow_pos (by decide) : 0 < 2^k))
      rw [pc_mod,hmod] at hm
      simp only [hx', show (1:Nat)%2=1 by decide, Nat.add_eq_zero_iff, Nat.one_ne_zero,
        and_false, beq_iff_eq, if_false, Nat.add_sub_cancel, List.mem_map]
      exact ⟨_,hm,by omega⟩

def Keeps (X : Nat → Nat) (i e : Nat) : Prop :=
  ∀ j, e.testBit j → ∀ l < i, (X l).testBit j = (X l).testBit (j+1)

set_option maxHeartbeats 1800000 in
theorem keeps_next {X : Nat → Nat} {i e : Nat} (h : Keeps X i e) :
    Keeps X (i+1) (follow (X i) e) := by
  intro j hj l hl
  simp only [follow, Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
    show 1+j=j+1 by omega] at hj
  have he : e.testBit j := by
    cases ha : e.testBit j <;> simp_all only [Bool.false_and, Bool.false_xor, Bool.false_eq_true]
  by_cases hil : l = i
  · subst l
    cases ha : (X i).testBit j <;> cases hb : (X i).testBit (j+1) <;>
      simp_all
  · exact h j he l (by omega)

set_option maxHeartbeats 1800000 in
theorem ordered_of {x e : Nat} (h : ∀ j, e.testBit j → x.testBit j → x.testBit (j+1)) :
    ordered x e = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,show 1+j=j+1 by omega]
  cases hx : x.testBit j <;> cases he : e.testBit j <;> simp [*]

set_option maxHeartbeats 1800000 in
theorem mono_bit {x y i : Nat} (h : x ≤ y)
    (hh : ∀ j > i, x.testBit j = y.testBit j) (hx : x.testBit i) : y.testBit i := by
  have e : x >>> (i+1) = y >>> (i+1) := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    exact hh _ (by omega)
  rw [Nat.shiftRight_add,Nat.shiftRight_add,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at e
  have hm : x / 2^i ≤ y / 2^i := Nat.div_le_div_right h
  simp only [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq] at hx ⊢
  omega

end GSearch

/- Ordering the graph by degree -/

namespace GSearch

def opts (n : Nat) := if n == 8 then [0,1,2,3,4,5] else []

def degrees (n : Nat) : Nat → Nat → List (List Nat)
  | 0, _ => [[]]
  | l+1, d => (opts n).flatMap fun x =>
    if d ≤ x then (degrees n l x).map (x :: ·) else []

def same (d : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
    let v := d.length-1-k
    let u := if d[v-1]? == d[v]? then 2^k else 0
    u ||| same d k

structure OrderedGraph (n : Nat) (X D : Nat → Nat) : Prop where
  optsD : ∀ i < n, D i ∈ opts n
  sorted : ∀ i, i+1 < n → D i ≤ D (i+1)
  bound : ∀ i < n, X i < 2^n
  diag : ∀ i < n, (X i).testBit (n-1-i) = false
  symm : ∀ i < n, ∀ j < n, (X i).testBit (n-1-j) = (X j).testBit (n-1-i)
  pop : ∀ i < n, pc n (X i) = D i
  pair : ∀ i, i+1 < n → D i = D (i+1) →
    X (i+1) ≤ X i + 2^(n-2-i) * (if (X i).testBit (n-2-i) then 1 else 0)

variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem degree_mem (g : OrderedGraph n X D) (l i d : Nat)
    (h : i+l=n) (hd : i < n → d ≤ D i) : rest D i l ∈ degrees n l d := by
  induction l generalizing i d with
  | zero => simp [rest,degrees]
  | succ l ih =>
    rw [rest_succ,degrees,List.mem_flatMap]
    refine ⟨D i,g.optsD i (by omega),?_⟩
    rw [if_pos (hd (by omega)), List.mem_map]
    exact ⟨_,ih (i+1) (D i) (by omega) (g.sorted i),rfl⟩

set_option maxHeartbeats 1800000 in
theorem same_test (d : List Nat) (j k : Nat) (h : (same d k).testBit j) :
    d[d.length-1-j-1]? = d[d.length-1-j]? := by
  induction k with
  | zero => simp [same] at h
  | succ k ih =>
    rw [same,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      · rename_i he
        rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
        subst k
        exact beq_iff_eq.mp he
      · simp at h
    · exact ih h

set_option maxHeartbeats 1800000 in
theorem split_word (x k i : Nat) (h : x.testBit k = false) :
    ((x >>> (k+1)) <<< (k+1)) + x % 2^k = x ∧
    pc (i+(k+1)) x = pc i (x >>> (k+1)) + pc k (x % 2^k) := by
  have h0 : (x >>> k) % 2 = 0 := by
    rw [← Nat.and_one_is_mod,bit0,Nat.testBit_shiftRight,Nat.add_zero,h]
    rfl
  constructor
  · rw [Nat.shiftLeft_eq, Nat.shiftRight_add,Nat.shiftRight_eq_div_pow, pow_one]
    have e : (x >>> k)/2*2=x>>>k := by omega
    rw [pow_succ,Nat.mul_comm (2^k), ← Nat.mul_assoc, e,Nat.shiftRight_eq_div_pow,
      Nat.mul_comm,Nat.div_add_mod]
  · rw [Nat.add_comm i,pc_add,pc_add,pc,pc,Nat.and_one_is_mod,h0,pc_mod]
    omega

set_option maxHeartbeats 1800000 in
theorem mark_bit (x i j : Nat) (hx : x.testBit i = false) (hne : j ≠ i) :
    (x+2^i).testBit j = x.testBit j := by
  let a := x >>> (i+1)
  let b := x % 2^i
  have hb : b < 2^i := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp : 2^(i+1) * a + b = x := by
    rw [Nat.mul_comm, ← Nat.shiftLeft_eq]
    exact (split_word x i 0 hx).1
  rw [← hp, Nat.add_assoc, Nat.testBit_two_pow_mul_add _ (by rw [pow_succ];omega),
    Nat.testBit_two_pow_mul_add _ (by rw [pow_succ];omega), ← Nat.or_two_pow_eq_add_of_lt hb,
    Nat.testBit_or,Nat.testBit_two_pow]
  simp [Ne.symm hne]

def EqualD (D : Nat → Nat) (n e : Nat) :=
  ∀ j < n-1, e.testBit j → D (n-2-j) = D (n-1-j)

set_option maxHeartbeats 1800000 in
theorem desc (g : OrderedGraph n X D) (i k e : Nat) (hi : n=i+(k+1))
    (hd : EqualD D n e) (he : Keeps X i e) :
    ordered (X i) (e % 2^(k-1)) = true := by
  apply ordered_of
  intro j hj hx
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hj
  let a := n-2-j
  let b := n-1-j
  have hab : a+1=b := by unfold a b; omega
  have hi' : i < a := by unfold a; omega
  have hb : b < n := by unfold b; omega
  have ht : n-1-b = j := by unfold b; omega
  have hu : n-1-a = j+1 := by unfold a; omega
  have hs : (X b + 2^j) ≤ (X a + 2^(j+1)) := by
    have heq : D a = D (a+1) := by rw [hab];exact hd j (by omega) hj.2
    have hp := g.pair a (by omega) heq
    rw [hab,show n-2-a=j by omega] at hp
    rw [pow_succ]
    split at hp <;> omega
  have hma : (X a).testBit (j+1)=false := hu ▸ g.diag a (by omega)
  have hmb : (X b).testBit j=false := ht ▸ g.diag b (by omega)
  rw [← hu,g.symm _ (by omega) _ (by omega)]
  rw [← ht,g.symm _ (by omega) _ (by omega)] at hx
  rw [← mark_bit _ _ _ hma (by omega)]
  refine mono_bit hs ?_ ?_
  · intro r hr
    rw [mark_bit _ _ _ hmb (by omega), mark_bit _ _ _ hma (by omega)]
    by_cases hn : r < n
    · let l := n-1-r
      have hl : l < i := by unfold l; omega
      have hh := he j hj.2 l hl
      rw [← hu,← ht,g.symm _ (by omega) _ (by omega)] at hh
      rw [g.symm l (by omega) _ (by omega),show n-1-l=r by unfold l; omega] at hh
      exact hh
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound b hb)
            (Nat.pow_le_pow_right (by decide) (show n ≤ r by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound a (by omega))
            (Nat.pow_le_pow_right (by decide) (show n ≤ r by omega)))]
  · rw [mark_bit _ _ _ hmb (by omega)]; exact hx

end GSearch

namespace GSearch
variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem same_start (D : Nat → Nat) (n : Nat) :
    EqualD D n (same (rest D 0 n) (n-1)) := by
  intro j hj he
  have hs := same_test _ _ _ he
  rw [rest_len, rest_get D (by omega), rest_get D (by omega)] at hs
  rw [show n-2-j=n-1-j-1 by omega]
  exact Option.some.inj hs

set_option maxHeartbeats 1800000 in
theorem follow_eqD {e x : Nat} (h : EqualD D n e) : EqualD D n (follow x e) := by
  intro j hj he
  apply h j hj
  cases hn : e.testBit j
  · simp [follow,hn] at he
  · rfl

end GSearch

/- Updating the residual degrees -/

namespace GSearch

set_option maxHeartbeats 1800000 in
theorem lit_apply {α : Type} (n : Nat) (f : Nat → α) : lit n f = f n := by cases n <;> rfl

def pile : Nat → (Nat → Nat) → Nat
  | 0,_ => 0
  | k+1,f => (pile k (fun j => f (j+1)) <<< 4) + f 0

set_option maxHeartbeats 1800000 in
theorem pile_top (k : Nat) (f : Nat → Nat) :
    pile (k+1) f = 2^(4*k)*f k + pile k f := by
  induction k generalizing f with
  | zero => simp [pile]
  | succ k ih =>
    rw [pile,ih, pile, Nat.shiftLeft_eq,Nat.shiftLeft_eq, Nat.mul_succ 4 k, pow_add]
    simp only [Nat.add_mul, Nat.add_assoc]
    rw [Nat.mul_assoc,Nat.mul_assoc,Nat.mul_comm _ (2^4)]

set_option maxHeartbeats 1800000 in
theorem pile_lt (k : Nat) (f : Nat → Nat) (h : ∀ j < k, f j < 16) : pile k f < 2^(4*k) := by
  induction k generalizing f with
  | zero => simp [pile]
  | succ k ih =>
    have ht := ih (fun j => f (j+1)) (fun j hj => h _ (by omega))
    have h0 := h 0 (by omega)
    rw [pile,Nat.shiftLeft_eq, Nat.mul_succ 4 k,pow_add]
    omega

set_option maxHeartbeats 1800000 in
theorem pile_eq {f g : Nat → Nat} {k : Nat} (h : ∀ j < k, f j = g j) : pile k f = pile k g := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pile_top,pile_top,h k (by omega),ih (fun j hj => h _ (by omega))]

set_option maxHeartbeats 1800000 in
theorem plus_mask {f g : Nat → Nat} {k m : Nat}
    (h : ∀ j < k, f j = g j + if m.testBit j then 1 else 0) :
    pile k f = pile k g + spread k m := by
  induction k generalizing f g m with
  | zero => rfl
  | succ k ih =>
    have hh : pile k (fun j => f (j+1)) = pile k (fun j => g (j+1)) + spread k (m>>>1) := by
      apply ih
      intro j hj
      rw [Nat.testBit_shiftRight, Nat.add_comm 1, h _ (by omega)]
    rw [pile,pile,spread, bit0,hh, h 0 (by omega)]
    simp only [Nat.shiftLeft_eq]
    omega

def residual (X : Nat → Nat) (n k : Nat) :=
  pile k fun j => pc k (X (n-1-j))

def packD (d : List Nat) :=
  pile d.length fun j => d[d.length-1-j]?.getD 0

def upper (X : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => (X (n-1-k) % 2^k) + (upper X n k <<< 10)

variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem self_packed (g : OrderedGraph n X D) :
    residual X n n = packD (rest D 0 n) := by
  unfold packD residual
  rw [rest_len]
  apply pile_eq
  intro j hj
  rw [g.pop _ (by omega),rest_get _ (by omega), Option.getD_some]

set_option maxHeartbeats 1800000 in
theorem pc_le (k x) : pc k x ≤ k := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [pc,Nat.and_one_is_mod]
    have := ih (x >>> 1)
    omega

set_option maxHeartbeats 1800000 in
theorem update (g : OrderedGraph n X D) (hn : n ≤ 10) (i k : Nat) (hi : n=i+(k+1)) :
    let r := residual X n (k+1)
    let m := X i % 2^k
    r >>> (4*k) = pc k m ∧ r % 2^(4*k) = residual X n k + spread k m := by
  let f j := pc (k+1) (X (n-1-j))
  have htop : residual X n (k+1) = 2^(4*k) * pc k (X i) + pile k f := by
    have hz := g.diag i (by omega)
    rw [show n-1-i=k by omega] at hz
    rw [residual,pile_top, show n-1-k=i by omega]
    have hpc : pc (k+1) (X i) = pc k (X i) := by
      rw [pc_add,pc,pc,bit0,Nat.testBit_shiftRight, Nat.add_zero,hz];simp
    rw [hpc]
  have hlt : pile k f < 2^(4*k) := pile_lt _ _ (fun j hj => Nat.lt_of_le_of_lt (pc_le (k+1) _) (by omega))
  dsimp only
  rw [htop, Nat.shiftRight_eq_div_pow, Nat.mul_add_div (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt hlt, Nat.add_zero, pc_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  refine ⟨rfl,plus_mask ?_⟩
  intro j hj
  unfold f
  rw [pc_add,pc,pc,bit0,Nat.testBit_shiftRight,Nat.add_zero,
    Nat.testBit_mod_two_pow,decide_eq_true hj,Bool.true_and,
    ← show n-1-i=k by omega,g.symm (n-1-j) (by omega) i (by omega),
    show n-1-(n-1-j)=j by omega,zero_add]

end GSearch

/- Coverage of the packed graph search -/

namespace GSearch
variable {n : Nat} {X D : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem top_mod (x k : Nat) :
    x % 2^(k+1) = x % 2^k + 2^k * (if x.testBit k then 1 else 0) := by
  have h := Nat.mod_add_div (x % 2^(k+1)) (2^k)
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k ≤ k+1)),pow_succ,
    Nat.mul_comm (2^k) 2,Nat.mod_mul_left_div_self, ← Nat.and_one_is_mod,bit0] at h
  simpa only [pow_succ, Nat.mul_comm 2 (2^k),← Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_zero] using h.symm

set_option maxHeartbeats 1800000 in
theorem suffix_bound (g : OrderedGraph n X D) (i k e : Nat) (hi : n=i+(k+2))
    (hd : EqualD D n e) (he : Keeps X i e) (h : e.testBit k) :
    X (i+1) % 2^k ≤ X i % 2^k := by
  have hs : n-1-i=k+1 := by omega
  have ht : n-1-(i+1)=k := by omega
  have hpre : X i >>> (k+2) = X (i+1) >>> (k+2) := by
    apply Nat.eq_of_testBit_eq;intro j
    rw [Nat.testBit_shiftRight,Nat.testBit_shiftRight]
    by_cases hj : k+2+j<n
    · let l := n-1-(k+2+j)
      have hl : l < i := by unfold l;omega
      have hz := he k h l hl
      rw [← hs,← ht,g.symm _ (by omega) _ (by omega),g.symm l (by omega) i (by omega),
        show n-1-l=k+2+j by unfold l;omega] at hz
      exact hz.symm
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound _ (by omega))
            (Nat.pow_le_pow_right (by decide) (show n≤k+2+j by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (g.bound (i+1) (by omega))
            (Nat.pow_le_pow_right (by decide) (show n≤k+2+j by omega)))]
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow] at hpre
  have hd' := hd k (by omega) h
  rw [show n-2-k=i by omega,show n-1-k=i+1 by omega] at hd'
  have hp := g.pair i (by omega) hd'
  rw [show n-2-i=k by omega] at hp
  have hm : (X (i+1)).testBit (k+1) = (X i).testBit k := by
    rw [← hs,g.symm _ (by omega) _ (by omega),ht]
  have hx := Nat.mod_add_div (X i) (2^(k+2))
  have hy := Nat.mod_add_div (X (i+1)) (2^(k+2))
  have dx := g.diag i (by omega)
  have dy := g.diag (i+1) (by omega)
  rw [hs] at dx
  rw [ht] at dy
  rw [top_mod,top_mod,dx,hpre] at hx
  rw [top_mod,top_mod,hm,dy] at hy
  cases hh : (X i).testBit k <;>
    simp only [hh, Bool.false_eq_true, if_false,if_true,Nat.mul_zero,Nat.mul_one,
      pow_succ 2 k] at hx hy hp <;> omega

set_option maxHeartbeats 1800000 in
theorem lower_e (x k e : Nat) :
    follow (x % 2^k) (e % 2^(k-1)) = follow x (e % 2^(k-1)) ∧
    ordered (x % 2^k) (e % 2^(k-1)) = ordered x (e % 2^(k-1)) := by
  have he : ∀ j, (e % 2^(k-1)).testBit j → j+1 < k := by
    intro j hj
    rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq] at hj;omega
  constructor
  · apply Nat.eq_of_testBit_eq;intro j
    simp only [follow,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,
      Nat.testBit_mod_two_pow x]
    by_cases hj : (e % 2^(k-1)).testBit j
    · have := he j hj
      rw [decide_eq_true (show j<k by omega),decide_eq_true (show 1+j<k by omega)]
      simp
    · simp [hj]
  · unfold ordered
    have hm : (x % 2^k) &&& (e % 2^(k-1)) = x &&& (e % 2^(k-1)) := by
      apply Nat.eq_of_testBit_eq;intro j
      rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_mod_two_pow]
      by_cases hj : (e % 2^(k-1)).testBit j
      · have := he j hj
        simp [show j<k by omega]
      · simp [hj]
    rw [hm]
    have h : (x &&& (e % 2^(k-1))) &&& ((x % 2^k)>>>1) =
        (x &&& (e % 2^(k-1))) &&& (x>>>1) := by
      apply Nat.eq_of_testBit_eq;intro j
      simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_mod_two_pow x]
      by_cases hj : (e % 2^(k-1)).testBit j
      · have := he j hj
        simp [show 1+j<k by omega]
      · simp [hj]
    rw [h]

set_option maxHeartbeats 1800000 in
theorem packed_mem (g : OrderedGraph n X D) (hn : n ≤ 10) (i l e b : Nat)
    (hi : n=i+l) (hd : EqualD D n e) (he : Keeps X i e)
    (hb : 0 < l → X i % 2^(l-1) ≤ b) :
    upper X n l ∈ enumS l (residual X n l) e b := by
  induction l generalizing i e b with
  | zero => simp [upper,enumS]
  | succ k ih =>
    obtain ⟨hdg,hs⟩ := update g hn i k hi
    rw [upper,enumS,hdg,List.mem_flatMap]
    let m := X i % 2^k
    let E := e % 2^(k-1)
    refine ⟨m,sel_mem (Nat.mod_lt _ (Nat.pow_pos (by decide))),?_⟩
    have hor : ordered m E = true := (lower_e (X i) k e).2.trans (desc g _ _ _ hi hd he)
    have hle : m ≤ b := hb (by omega)
    have hd' : EqualD D n E := by
      intro j hj hv
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hv
      exact hd j hj hv.2
    have he' : Keeps X i E := by
      intro j hv
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hv
      exact he j hv.2
    let b' := if e.testBit (k-1) then m % 2^(k-1) else 2^k
    have hb' (hk : 0<k) : X (i+1) % 2^(k-1) ≤ b' := by
      unfold b' m
      split
      · rename_i hv
        rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow _ (by omega : k-1 ≤ k))]
        exact suffix_bound g _ _ _ (by omega) hd he hv
      · exact Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide) : 0<2^(k-1))))
          (Nat.pow_le_pow_right (by decide) (by omega))
    have hpass : upper X n k ∈ enumS k (residual X n k) (follow m E) b' := by
      rw [(lower_e _ _ _).1]
      exact ih (i+1) _ _ (by omega) (follow_eqD hd') (keeps_next he') hb'
    rw [show n-1-k=i by omega]
    unfold E at hor
    change _ = residual X n k + spread k m at hs
    simp only [hor,decide_eq_true hle,Bool.and_true,ite_true,hs,
      Nat.le_add_left,Nat.add_sub_cancel,lit_apply,List.mem_map]
    exact ⟨_,hpass,rfl⟩

end GSearch

/- Incidence rows of the eight-block family -/

namespace GSearch

def matchCell (x h b : Nat) : Bool :=
    let q := x &&& h
    if b == 1 then q == 0 else q != 0 && (q &&& (q-1)) == 0

def candidates (d : Nat) : Nat → List Nat → List Nat
  | _, [] => sel 12 d
  | p, h::xs => (lit (p >>> 1) fun p' => candidates d p' xs).filter (fun x => matchCell x h (p &&& 1))

def checkI (f : List Nat → Bool) : List Nat → List Nat → Nat → Nat → Bool
  | [], xs, _, _ => f xs
  | g::gs, xs, budget, e =>
    let p := g >>> (gs.length+1)
    (List.range (budget+1)).all fun q =>
      (lit p fun u => candidates (q+3) u xs).all fun x =>
        if ordered x e then
          checkI f gs (x::xs) (budget-q) (follow x e)
        else true

end GSearch

namespace GSearch

def charge3 (R : Nat → Nat) (i : Nat) := pc 12 (R i) - 3

structure OrderedRows (n : Nat) (X R : Nat → Nat) : Prop where
  bound : ∀ i < n, R i < 2^12
  sz : ∀ i < n, 3 ≤ pc 12 (R i)
  budget : (rest (charge3 R) 0 n).sum ≤ 0
  fits : ∀ i < n, ∀ j < i,
    matchCell (R i) (R j) (if (X i).testBit (n-1-j) then 1 else 0) = true
  cols : ∀ i < n, ∀ j < 11, (∀ l < i, (R l).testBit j = (R l).testBit (j+1)) →
    (R i).testBit j → (R i).testBit (j+1)

variable {n : Nat} {X R : Nat → Nat}

set_option maxHeartbeats 1800000 in
theorem good_row (h : OrderedRows n X R) (i : Nat) (hi : i < n) (l : Nat) (hl : l ≤ i) :
    R i ∈ candidates (pc 12 (R i)) (X i >>> (n-l)) (before R l) := by
  induction l with
  | zero => rw [before_zero, candidates]; exact sel_mem (h.bound _ hi)
  | succ l ih =>
    rw [before_succ, candidates,lit_apply, List.mem_filter, ← Nat.shiftRight_add,
      show n-(l+1)+1=n-l by omega,bit0,Nat.testBit_shiftRight,Nat.add_zero,
      show n-(l+1)=n-1-l by omega]
    exact ⟨ih (by omega),h.fits i hi l hl⟩

set_option maxHeartbeats 1800000 in
theorem rows_transfer (h : OrderedRows n X R) (f : List Nat → Bool)
    (i l b e : Nat) (hi : n=i+l) (he : Keeps R i e)
    (he' : ∀ j, e.testBit j → j<11) (hb : (rest (charge3 R) i l).sum ≤ b)
    (hc : checkI f (rest X i l) (before R i) b e = true) : f (before R n) = true := by
  induction l generalizing i b e with
  | zero =>
    rw [hi,Nat.add_zero];simpa [checkI] using hc
  | succ k ih =>
    rw [rest_succ,List.sum_cons] at hb
    rw [rest_succ,checkI] at hc
    simp only [rest_len] at hc
    have hq := List.all_eq_true.mp hc (charge3 R i) (List.mem_range.mpr (by omega))
    have hri := good_row h i (by omega) i (Nat.le_refl _)
    rw [show n-i=k+1 by omega] at hri
    have hd : charge3 R i + 3 = pc 12 (R i) := Nat.sub_add_cancel (h.sz i (by omega))
    rw [hd,lit_apply] at hq
    have hq' := List.all_eq_true.mp hq _ hri
    have ord : ordered (R i) e = true :=
      ordered_of (fun j hj => h.cols i (by omega) j (he' j hj) (he j hj))
    refine ih (i+1) (b-charge3 R i) (follow (R i) e) (by omega) (keeps_next he) ?_ (by omega) ?_
    · intro j hj
      apply he' j
      cases hn : e.testBit j
      · simp [follow,hn] at hj
      · rfl
    · rw [before_succ]
      simpa only [ord,if_true] using hq'

set_option maxHeartbeats 1800000 in
theorem reduce_rows (h : OrderedRows n X R) (f : List Nat → Bool)
    (hc : checkI (fun xs => f xs.reverse) (rest X 0 n) [] (0) 2047 = true) :
    f (rest R 0 n) = true := by
  have he : ∀ j, (2047:Nat).testBit j → j < 11 := by
    intro j hj
    rw [show (2047:Nat)=2^11-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hj
    exact hj
  have h := rows_transfer h (fun xs => f xs.reverse) 0 n _ _ (by omega)
    (by intro j hj l hl; omega) he h.budget hc
  simpa only [before_rev] using h

end GSearch

/- Finite set masks and binary words -/

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0e761725bb7931d359f92eb5ad2a2397f61c2f67/proofs/Erdos19.erdos_19.R1.H1.R1.H1.R1.H2.R1.H4.R1.H2.R1.H1.R1.H3.R1.H3.lean (via LTS Wiki)

namespace SmallCritical

open Finset
open scoped Classical

abbrev V := Fin 13
abbrev Block := Finset V
abbrev Space := Finset Block
abbrev Mask := BitVec 12
abbrev Rows (n : ℕ) := Fin n → Mask

def code (A : Finset (Fin 13)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode12 (mask : Nat) : Finset (Fin 13) :=
  univ.filter (fun i => mask.testBit i.val)

set_option maxHeartbeats 1800000 in
theorem testBit_code_nat (A : Finset (Fin 13)) (j : Nat) :
    (code A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [code]
  | @insert a A ha ih =>
    rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

set_option maxHeartbeats 1800000 in
theorem testBit_code (A : Finset (Fin 13)) (i : Fin 13) :
    (code A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_code_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

set_option maxHeartbeats 1800000 in
theorem code_lt_of_dom {A : Finset (Fin 13)} (hdom : ∀ x ∈ A, x.val < 12) :
    code A < 4096 := by
  change code A < 2 ^ 12
  induction A using Finset.induction_on with
  | empty => simp [code]
  | @insert a A ha ih =>
    rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

set_option maxHeartbeats 1800000 in
theorem decode12_code (A : Finset (Fin 13)) : decode12 (code A) = A := by
  ext i; simp [decode12, testBit_code]

set_option maxHeartbeats 1800000 in
theorem code_injective : Function.Injective code := by
  intro A B eq; simpa only [decode12_code] using congrArg decode12 eq

set_option maxHeartbeats 1800000 in
theorem code_inter (A B : Finset (Fin 13)) : code (A ∩ B) = code A &&& code B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_code_nat, testBit_code_nat, testBit_code_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

set_option maxHeartbeats 1800000 in
theorem code_eq_zero (A : Finset (Fin 13)) : code A = 0 ↔ A = ∅ := by
  have zero : code (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, code_injective.eq_iff]

set_option maxHeartbeats 1800000 in
theorem inter12_nonzero_iff (A B : Finset (Fin 13)) :
    (code A &&& code B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← code_inter, ne_eq, code_eq_zero, nonempty_iff_ne_empty]


def mask (A : Block) : Mask := BitVec.ofNat 12 (code A)
def Small (A : Block) : Prop := ∀ x ∈ A, x.val < 12

set_option maxHeartbeats 1800000 in
theorem nat_mask {A : Block} (h : Small A) : (mask A).toNat = code A :=
  Nat.mod_eq_of_lt (code_lt_of_dom h)

set_option maxHeartbeats 1800000 in
theorem bit_number (n j : ℕ) :
    (if n.testBit j then 1 else 0 : ℕ) = n / 2^j % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

set_option maxHeartbeats 1800000 in
theorem expand_bits (n x : ℕ) (h : x < 2 ^ n) :
    ∑ i ∈ range n, (if x.testBit i then 2^i else 0 : ℕ) = x := by
  induction n generalizing x with
  | zero => simp at h; simp [h]
  | succ n ih =>
    have h' : x / 2 < 2 ^ n := by rw [pow_succ] at h; omega
    rw [sum_range_succ']
    have hsum :
        (∑ i ∈ range n, (if x.testBit (i + 1) then 2^(i + 1) else 0 : ℕ)) =
          (x / 2) * 2 := by
      conv => rhs; lhs; rw [← ih _ h']
      rw [sum_mul]
      simp [Nat.testBit_succ, pow_succ, ite_mul]
    rw [hsum]
    have hlow := bit_number x 0
    simp only [pow_zero, Nat.div_one] at hlow ⊢
    omega

set_option maxHeartbeats 1800000 in
theorem weight_eq (A : Block) :
    code A = ∑ i : V, (if i ∈ A then 2^i.val else 0 : ℕ) := by
  have h : code A < 2 ^ 13 := by
    induction A using Finset.induction_on with
    | empty => simp [code]
    | @insert a A ha ih =>
      rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha]
      exact Nat.or_lt_two_pow (Nat.pow_lt_pow_right (by decide : 1 < 2) a.isLt) ih
  conv => lhs; rw [← expand_bits 13 _ h, ← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl fun i _ => by simp only [testBit_code]

set_option maxHeartbeats 1800000 in
theorem sum_cpop (x : Mask) (k : ℕ) :
    x.cpopNatRec k 0 =
      ∑ i ∈ range k, (if x.getLsbD i then 1 else 0 : ℕ) := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [sum_range_succ, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq,
      ih, zero_add]
    cases x.getLsbD k <;> simp

set_option maxHeartbeats 1800000 in
theorem pop_mask {A : Block} (h : Small A) :
    (mask A).cpop.toNat = A.card := by
  rw [BitVec.toNat_cpop, sum_cpop]
  have h12 : (mask A).getLsbD 12 = false := by simp
  have hr :
      (∑ i ∈ range 13, (if (mask A).getLsbD i then 1 else 0 : ℕ)) = A.card := by
    rw [← Fin.sum_univ_eq_sum_range]
    have he (i : V) : (mask A).getLsbD i.val = true ↔ i ∈ A := by
      change (mask A).toNat.testBit i.val = true ↔ i ∈ A
      rw [nat_mask h, testBit_code]
    simp only [he, sum_boole, filter_mem_eq_inter, univ_inter, Nat.cast_id]
  rw [show 13 = 12 + 1 by rfl, sum_range_succ, h12] at hr
  simpa using hr

set_option maxHeartbeats 1800000 in
theorem inter_mask {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B).toNat = code (A ∩ B) := by
  rw [BitVec.toNat_and, nat_mask hA, nat_mask hB, code_inter]

set_option maxHeartbeats 1800000 in
theorem inter_nonempty {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [ne_eq, ← BitVec.toNat_inj, inter_mask hA hB, show (0:Mask).toNat = 0 by rfl, code_eq_zero, nonempty_iff_ne_empty]

def weight {n : ℕ} (i : Fin n) : ℕ := 2 ^ (n-1-i.val)

def word {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, weight i * (if b i then 1 else 0 : ℕ)

open GSearch

set_option maxHeartbeats 1800000 in
theorem word_succ {n : ℕ} (b : Fin (n+1) → Bool) :
    word b = 2 * word (fun i : Fin n => b i.castSucc) + (if b (Fin.last n) then 1 else 0) := by
  unfold word
  rw [Fin.sum_univ_castSucc, Finset.mul_sum]
  congr 1
  · apply sum_congr rfl
    intro i _
    have he : weight i.castSucc = weight i * 2 := by
      unfold weight
      rw [Fin.val_castSucc, show n + 1 - 1 - i.val = n - 1 - i.val + 1 by omega, pow_succ]
    rw [he];ring
  · simp [weight]

set_option maxHeartbeats 1800000 in
theorem word_bound {n : ℕ} (b : Fin n → Bool) : word b < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have := ih (fun i => b i.castSucc)
    rw [word_succ,pow_succ];split <;> omega

set_option maxHeartbeats 1800000 in
theorem word_bit {n : ℕ} (b : Fin n → Bool) (i : Fin n) :
    (word b).testBit (n-1-i.val) = b i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [word_succ]
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [Fin.val_last,show n+1-1-n=0 by omega,Nat.testBit_zero]
      cases b (Fin.last n) <;> simp
    · rw [Fin.val_castSucc,show n+1-1-j.val=n-1-j.val+1 by omega,bitdbl _ _ (by split <;> omega)]
      exact ih _ j

set_option maxHeartbeats 1800000 in
theorem word_pc {n : ℕ} (b : Fin n → Bool) :
    pc n (word b) = ∑ i, (if b i then 1 else 0 : ℕ) := by
  induction n with
  | zero => simp [pc]
  | succ n ih =>
    rw [word_succ,pc,Fin.sum_univ_castSucc,Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow,pow_one]
    have h : (if b (Fin.last n) then 1 else 0 : Nat) < 2 := by split <;> omega
    have e := ih (fun i => b i.castSucc)
    rw [Nat.mul_add_div (by decide : 0 < 2),Nat.div_eq_of_lt h, Nat.add_zero,e]
    congr 1;omega

set_option maxHeartbeats 1800000 in
theorem pc_mask (A : Block) (h : Small A) : pc 12 (code A) = A.card := by
  have eq (x k : Nat) : pc k x = ∑ i ∈ range k, (if x.testBit i then 1 else 0 : ℕ) := by
    induction k generalizing x with
    | zero => simp [pc]
    | succ k ih =>
      rw [pc,ih,bit0,sum_range_succ']
      simp only [Nat.testBit_shiftRight,Nat.add_comm 1]
  rw [eq,← pop_mask h, BitVec.toNat_cpop,sum_cpop]
  apply sum_congr rfl
  intro i _
  change _ = if (mask A).toNat.testBit i then 1 else 0
  rw [nat_mask h]

def natExt {n : Nat} (a : Fin n → Nat) (i : Nat) := if h : i<n then a ⟨i,h⟩ else 0

@[simp] theorem ext_val {n : Nat} (a : Fin n → Nat) (i : Fin n) : natExt a i.val = a i := by
  simp [natExt]

set_option maxHeartbeats 1800000 in
theorem ext_bound {n : Nat} (a : Fin n → Nat) {i : Nat} (hi : i<n) :
    natExt a i = a ⟨i,hi⟩ := by simp [natExt,hi]

end SmallCritical

/- Relabeling equal-degree vertices -/

namespace SmallCritical

open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem swap_terms {n : ℕ} (w f : Fin n → ℕ) {i j : Fin n} (h : i ≠ j) :
    (∑ a, w a * f (Equiv.swap i j a)) + w i * f i + w j * f j =
      (∑ a, w a * f a) + w i * f j + w j * f i := by
  have hji : j ∈ (univ : Finset (Fin n)).erase i := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  have hep : (∑ a ∈ ((univ : Finset (Fin n)).erase i).erase j, w a * f (Equiv.swap i j a)) =
      ∑ a ∈ ((univ : Finset (Fin n)).erase i).erase j, w a * f a := by
    refine sum_congr rfl fun a ha => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji,
      ← add_sum_erase _ (fun a => w a * f a) (mem_univ i),
      ← add_sum_erase _ (fun a => w a * f a) hji,
      hep, Equiv.swap_apply_left, Equiv.swap_apply_right]
  omega

set_option maxHeartbeats 1800000 in
theorem sym_swap {n : ℕ} (w : Fin n → ℕ) (R : Fin n → Fin n → ℕ)
    (hs : ∀ i j, R i j = R j i) (hd : ∀ i, R i i = 0)
    (i j : Fin n) (hw : w i = 2 * w j) (hp : 0 < w j)
    (hb : (∑ u, w u * ∑ v, w v * R (Equiv.swap i j u) (Equiv.swap i j v)) ≤
      ∑ u, w u * ∑ v, w v * R u v) :
    (∑ v, w v * R j v) ≤ (∑ v, w v * R i v) + w j * R i j := by
  let a := fun u => ∑ v, w v * R u v
  let b := fun u => ∑ v, w v * R u (Equiv.swap i j v)
  have hne : i ≠ j := fun he => by have := congrArg w he; omega
  have h1 := swap_terms w a hne
  have h2 := swap_terms w b hne
  have cb : (∑ u, w u * b u) = ∑ u, w u * a (Equiv.swap i j u) := by
    simp only [b,a,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    rw [hs v, Nat.mul_left_comm]
  change (∑ u, w u * b (Equiv.swap i j u)) ≤ ∑ u, w u * a u at hb
  rw [cb] at h2
  have h3 : w i * a j + w j * a i + w i * b j + w j * b i ≤
      w i * a i + w j * a j + w i * b i + w j * b j := by omega
  have h4 : a j + b j ≤ a i + b i := by
    rw [hw] at h3
    apply Nat.le_of_mul_le_mul_left _ hp
    linarith
  have hi := swap_terms w (R i) hne
  have hj := swap_terms w (R j) hne
  change b i + w i * R i i + w j * R i j = a i + w i * R i j + w j * R i i at hi
  change b j + w i * R j i + w j * R j j = a j + w i * R j j + w j * R j i at hj
  rw [hd,hw,Nat.mul_assoc] at hi
  rw [hd,hs j i,hw,Nat.mul_assoc] at hj
  simp only [Nat.mul_zero, Nat.add_zero,Nat.mul_assoc] at hi hj
  change a j ≤ a i + w j * R i j
  omega

def miss (A B : Block) := decide (A ≠ B ∧ ¬ (A ∩ B).Nonempty)

set_option maxHeartbeats 1800000 in
theorem miss_comm (A B : Block) : miss A B = miss B A := by
  simp [miss,inter_comm,ne_comm]

set_option maxHeartbeats 1800000 in
theorem miss_self (A : Block) : miss A A = false := by simp [miss]

def noNbr (C : Space) (x : C) : ℕ := ∑ y : C, (if miss x.val y.val then 1 else 0 : ℕ)

def graph {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :=
  word (fun j => miss (a i).val (a j).val)

set_option maxHeartbeats 1800000 in
theorem ordered_labels {n : ℕ} {C : Space} (hc : C.card = n) :
    ∃ a : Fin n ≃ C, Monotone (fun i => noNbr C (a i)) ∧
      ∀ i j : Fin n, j.val = i.val+1 → noNbr C (a i) = noNbr C (a j) →
        graph a j ≤ graph a i + weight j * (if miss (a i).val (a j).val then 1 else 0) := by
  let a₀ := (Fintype.equivFinOfCardEq (show Fintype.card C = n by simpa using hc)).symm
  let cmp := fun i => noNbr C (a₀ i)
  let ok := fun a : Fin n ≃ C => Monotone (fun i => noNbr C (a i))
  let pool := (univ : Finset (Fin n ≃ C)).filter ok
  have hne : pool.Nonempty := by
    exact ⟨(Tuple.sort cmp).trans a₀,mem_filter.mpr ⟨mem_univ _,Tuple.monotone_sort cmp⟩⟩
  obtain ⟨a,ha,hmax⟩ := exists_max_image pool (fun a => ∑ i, weight i * graph a i) hne
  have hok := (mem_filter.mp ha).2
  refine ⟨a,hok,?_⟩
  intro i j hij he
  have hperm : ok ((Equiv.swap i j).trans a) := by
    have heq : (fun t => noNbr C (a (Equiv.swap i j t))) = (fun t => noNbr C (a t)) := by
      ext t
      by_cases hi : t = i
      · simpa [hi] using he.symm
      by_cases hj : t = j
      · simpa [hj] using he
      rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    change Monotone (fun t => noNbr C (a (Equiv.swap i j t)))
    rw [heq]
    exact hok
  let R := fun u v => if miss (a u).val (a v).val then 1 else 0
  refine sym_swap weight R ?_ ?_ i j ?_ ?_
    (hmax ((Equiv.swap i j).trans a) (mem_filter.mpr ⟨mem_univ _,hperm⟩))
  · intro u v;unfold R;rw [miss_comm]
  · intro u;simp [R,miss_self]
  · unfold weight
    rw [show n-1-i.val=n-1-j.val+1 by omega,pow_succ,Nat.mul_comm]
  · exact Nat.pow_pos (by decide)

end SmallCritical

/- Ordering points by their incidence columns -/

namespace SmallCritical
open Finset
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem exchange {α : Type} [DecidableEq α] [Fintype α] (w f : α → ℕ)
    (i j : α) (h : w j < w i)
    (hm : (∑ a, w a * f (Equiv.swap i j a)) ≤ ∑ a, w a * f a) : f j ≤ f i := by
  have hij : i ≠ j := fun he => h.ne (congrArg w he.symm)
  have hji : j ∈ (univ : Finset α).erase i := mem_erase.mpr ⟨hij.symm, mem_univ _⟩
  have hep : (∑ a ∈ ((univ : Finset α).erase i).erase j, w a * f (Equiv.swap i j a)) =
      ∑ a ∈ ((univ : Finset α).erase i).erase j, w a * f a := by
    refine sum_congr rfl fun a ha => ?_
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1]
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ hji,
      ← add_sum_erase _ (fun a => w a * f a) (mem_univ i),
      ← add_sum_erase _ (fun a => w a * f a) hji,
      hep, Equiv.swap_apply_left, Equiv.swap_apply_right] at hm
  by_contra! hf
  have p : (0:ℤ) < ((w i:ℤ) - w j) * ((f j:ℤ) - f i) :=
    mul_pos (by omega) (by omega)
  have hm' : w i * f j + w j * f i ≤ w i * f i + w j * f j := by omega
  zify at hm'
  linarith

def labelled {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (i : Fin n) : Block :=
  (a i).val.map e.toEmbedding

def total {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) : ℕ :=
  ∑ i, weight i * code (labelled a e i)

def contribution {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (j : V) : ℕ :=
  ∑ i, weight i * (if j ∈ labelled a e i then 1 else 0 : ℕ)

set_option maxHeartbeats 1800000 in
theorem col_total {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) :
    total a e = ∑ j : V, 2^j.val * contribution a e j := by
  simp only [total, contribution, weight_eq, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp [Nat.mul_comm]

open GSearch

set_option maxHeartbeats 1800000 in
theorem canonical {n : ℕ} {C F : Space} (a : Fin n ≃ F) (hs : (C.biUnion id).card ≤ 12) :
    ∃ e : Equiv.Perm V, (∀ b ∈ C, Small (b.map e.toEmbedding)) ∧
      ∀ j k : Fin 12, j < k →
        contribution a e j.castSucc ≤ contribution a e k.castSucc := by
  classical
  have hx : ∃ x : V, x ∉ C.biUnion id := by
    by_contra! h
    have := card_le_card (s := univ) (t := C.biUnion id) (fun x _ => h x)
    rw [card_univ, Fintype.card_fin] at this
    omega
  obtain ⟨x,hx⟩ := hx
  let pool := (univ : Finset (Equiv.Perm V)).filter (fun e => e x = 12)
  have hne : pool.Nonempty := by
    exact ⟨Equiv.swap x 12,mem_filter.mpr ⟨mem_univ _,Equiv.swap_apply_left _ _⟩⟩
  obtain ⟨e,hgood,hbest⟩ := exists_max_image pool (total a) hne
  have he : e x = 12 := (mem_filter.mp hgood).2
  have hsmall : ∀ b ∈ C, Small (b.map e.toEmbedding) := by
    intro b hb v hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    change (e y).val < 12
    have hne : e y ≠ 12 := by
      intro h
      have heq := e.injective (h.trans he.symm)
      exact hx (mem_biUnion.mpr ⟨b,hb, heq ▸ hy⟩)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (e y).isLt) (fun hz => hne (Fin.ext hz))
  refine ⟨e,hsmall,?_⟩
  · intro j k hjk
    let p := Equiv.swap k.castSucc j.castSucc
    have hpx : (e.trans p) x = 12 := by
      simp only [Equiv.trans_apply, he, p]
      rw [Equiv.swap_apply_of_ne_of_ne (fun hz => k.isLt.ne (congrArg Fin.val hz.symm)) (fun hz => j.isLt.ne (congrArg Fin.val hz.symm))]
    have h := hbest (e.trans p) (mem_filter.mpr ⟨mem_univ _,hpx⟩)
    change total a (e.trans p) ≤ total a e at h
    rw [col_total, col_total] at h
    have hperm : ∀ z, contribution a (e.trans p) z = contribution a e (p z) := by
      intro z
      simp only [contribution, labelled, mem_map_equiv, Equiv.symm_trans_apply, p, Equiv.symm_swap]
    simp only [hperm] at h
    exact exchange (fun y : V => 2 ^ y.val) (contribution a e) k.castSucc j.castSucc
      (Nat.pow_lt_pow_right (by decide) hjk) h

def paint (C : Space) : Prop :=
  ∃ c : Block → Fin 5, ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b

structure Critical (C : Space) : Prop where
  sz : ∀ b ∈ C, 3 ≤ b.card ∧ b.card ≤ 5
  linear : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → (a ∩ b).card ≤ 1
  support : (C.biUnion id).card ≤ 12
  cost : (∑ b ∈ C, (b.card * (b.card - 1) / 2 - 1)) ≤ 23
  noSix : ¬ ∃ K ⊆ C, K.card = 6 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty
  bad : ¬ paint C
  minimal : ∀ D ⊂ C, paint D

set_option maxHeartbeats 1800000 in
theorem label_inter (A B : Block) (e : Equiv.Perm V) :
    A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding := by
  ext x
  simp only [mem_inter, mem_map_equiv]


set_option maxHeartbeats 1800000 in
theorem graph_bit {n : ℕ} {C : Space} (a : Fin n ≃ C) (i j : Fin n) :
    (graph a i).testBit (n-1-j.val) = miss (a i).val (a j).val :=
  word_bit _ j

set_option maxHeartbeats 1800000 in
theorem graph_pc {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :
    pc n (graph a i) = noNbr C (a i) := by
  unfold graph noNbr
  rw [word_pc,← a.sum_comp]

set_option maxHeartbeats 1800000 in
theorem col_word {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (j : Fin 12) :
    word (fun i => (code (labelled a e i)).testBit j.val) = contribution a e j.castSucc := by
  unfold word contribution
  exact sum_congr rfl fun i _ => by
    rw [← show j.castSucc.val = j.val from rfl]
    simp only [testBit_code]

set_option maxHeartbeats 1800000 in
theorem col_order {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V)
    (h : ∀ j k : Fin 12, j < k → contribution a e j.castSucc ≤ contribution a e k.castSucc)
    (i j : Nat) (hi : i<n) (hj : j<11)
    (he : ∀ l < i, (natExt (fun u => code (labelled a e u)) l).testBit j =
      (natExt (fun u => code (labelled a e u)) l).testBit (j+1)) :
      (natExt (fun u => code (labelled a e u)) i).testBit j →
      (natExt (fun u => code (labelled a e u)) i).testBit (j+1) := by
  let J : Fin 12 := ⟨j,by omega⟩
  let K : Fin 12 := ⟨j+1,by omega⟩
  let b := fun (d : Fin 12) (u : Fin n) => (code (labelled a e u)).testBit d.val
  have hl : word (b J) ≤ word (b K) := by
    unfold b
    rw [col_word,col_word]
    exact h J K (by show j<j+1;omega)
  have ht : ∀ t > n-1-i, (word (b J)).testBit t = (word (b K)).testBit t := by
    intro t hti
    by_cases hn : t < n
    · let v : Fin n := ⟨n-1-t,by omega⟩
      rw [show t=n-1-v.val by unfold v;simp;omega,word_bit,word_bit]
      have hx := he v.val (by unfold v;simp;omega)
      rw [ext_val] at hx
      exact hx
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound _)
          (Nat.pow_le_pow_right (by decide) (show n ≤ t by omega))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_bound _)
          (Nat.pow_le_pow_right (by decide) (show n ≤ t by omega)))]
  have he' := mono_bit hl ht
  let I : Fin n := ⟨i,hi⟩
  change (word (b J)).testBit (n-1-I.val) → (word (b K)).testBit (n-1-I.val) at he'
  rw [word_bit,word_bit] at he'
  rw [ext_bound _ hi]
  exact he'

end SmallCritical

/- Critical families and the three removed vertices -/

namespace SmallCritical
open Finset GSearch
open scoped Classical

def N (F : Space) (x : Block) := F.filter fun y => miss x y
def deg (F : Space) (x : Block) := (N F x).card

set_option maxHeartbeats 1800000 in
theorem deg_eq (F : Space) (x : Block) :
    deg F x = ∑ y ∈ F, (if miss x y then 1 else 0 : ℕ) := by
  simp [deg,N]

set_option maxHeartbeats 1800000 in
theorem noNbr_eq {F : Space} (x : F) : noNbr F x = deg F x.val := by
  rw [deg_eq,← sum_attach]
  rfl

set_option maxHeartbeats 1800000 in
theorem deg_mono {C F : Space} (h : F ⊆ C) (x : Block) : deg F x ≤ deg C x :=
  card_le_card (filter_subset_filter _ h)

variable {C F : Space} {x y z : Block}

set_option maxHeartbeats 1800000 in
theorem miss_ne (h : miss x y) : x ≠ y := (of_decide_eq_true h).1

set_option maxHeartbeats 1800000 in
theorem forced (hc : Critical C) (hx : x ∈ C) :
    ∃ c : Block → Fin 5,
      (∀ a ∈ C.erase x, ∀ b ∈ C.erase x, a ≠ b → (a ∩ b).Nonempty → c a ≠ c b) ∧
      ∀ i, ∃ y ∈ C.erase x, (x ∩ y).Nonempty ∧ c y = i := by
  obtain ⟨c,hc'⟩ := hc.minimal _ (erase_ssubset hx)
  refine ⟨c,hc',?_⟩
  intro i
  by_contra! h
  apply hc.bad
  refine ⟨fun a => if a = x then i else c a,?_⟩
  intro a ha b hb hn hm
  by_cases hax : a = x
  · subst a
    simp only [if_neg hn.symm]
    exact (h b (mem_erase.mpr ⟨hn.symm,hb⟩) hm).symm
  by_cases hbx : b = x
  · subst b
    simp only [if_neg hn]
    exact h a (mem_erase.mpr ⟨hn,ha⟩) (by rw [inter_comm];exact hm)
  simp only [if_neg hax,if_neg hbx]
  exact hc' _ (mem_erase.mpr ⟨hax,ha⟩) _ (mem_erase.mpr ⟨hbx,hb⟩) hn hm

set_option maxHeartbeats 1800000 in
theorem cap (hc : Critical C) (hn : C.card = 11) (hx : x ∈ C) : deg C x ≤ 5 := by
  obtain ⟨c,_,hf⟩ := forced hc hx
  have h : (univ : Finset (Fin 5)) ⊆ ((C.erase x) \ (N C x)).image c := by
    intro i _
    obtain ⟨y,hy,hm,he⟩ := hf i
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy,fun h => (of_decide_eq_true (mem_filter.mp h).2).2 hm⟩,he⟩
  have hi : N C x ⊆ C.erase x := by
    intro y hy
    exact mem_erase.mpr ⟨(miss_ne (mem_filter.mp hy).2).symm,(mem_filter.mp hy).1⟩
  have ht := (card_le_card h).trans card_image_le
  rw [card_univ,Fintype.card_fin,card_sdiff_of_subset hi,card_erase_of_mem hx,hn] at ht
  unfold deg
  omega

set_option maxHeartbeats 1800000 in
theorem outside (hc : Critical C) (hx : x ∈ C) (hy : y ∈ C) (h : miss x y) :
    ∃ z ∈ C, z ≠ x ∧ miss y z ∧ ¬ miss x z := by
  obtain ⟨c,hc',hf⟩ := forced hc hx
  obtain ⟨z,hz,hm,he⟩ := hf (c y)
  have hne : y ≠ z := by
    intro hey
    subst z
    exact (of_decide_eq_true h).2 hm
  exact ⟨z,(mem_erase.mp hz).2,(mem_erase.mp hz).1,
    decide_eq_true ⟨hne,fun h' => hc' _ (mem_erase.mpr ⟨(miss_ne h).symm,hy⟩) _ hz hne h' he.symm⟩,
    fun h' => (of_decide_eq_true h').2 hm⟩

set_option maxHeartbeats 1800000 in
theorem triple (hc : Critical C) (hn : C.card = 11) (hx : x ∈ C) : x.card = 3 := by
  let w (a : Block) := a.card * (a.card - 1) / 2 - 1
  have h : (∑ a ∈ C, w a) ≤ 23 := hc.cost
  rw [← add_sum_erase C w hx] at h
  have hl : 20 ≤ ∑ a ∈ C.erase x, w a := by
    calc
      20 = ∑ _a ∈ C.erase x, (2:ℕ) := by simp [card_erase_of_mem hx,hn]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have hs := hc.sz a (mem_erase.mp ha).2
        have he : a.card = 3 ∨ a.card = 4 ∨ a.card = 5 := by omega
        unfold w
        rcases he with he|he|he <;> rw [he] <;> decide
  have huv : w x ≤ 3 := by omega
  have hs := hc.sz x hx
  have he : x.card = 3 ∨ x.card = 4 ∨ x.card = 5 := by omega
  unfold w at huv
  rcases he with he|he|he
  · exact he
  · rw [he] at huv;omega
  · rw [he] at huv;omega

def Tri (C : Space) : Prop :=
  ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, miss x y ∧ miss x z ∧ miss y z

structure Cut (C F : Space) (t : Bool) (x y z : Block) : Prop where
  part : C = insert x (insert y (insert z F))
  xn : x ∉ F
  yn : y ∉ F
  zn : z ∉ F
  xy : miss x y
  xz : miss x z
  yz : y ≠ z
  edge : miss y z = t
  tf : t = false → ¬ Tri C
  minimal : t = false → ∀ b ∈ C, deg C b ≠ 0 → deg C x ≤ deg C b

variable {t : Bool}

set_option maxHeartbeats 1800000 in
theorem Cut.points (h : Cut C F t x y z) : x ∈ C ∧ y ∈ C ∧ z ∈ C ∧ F ⊆ C := by
  rw [h.part]
  simp; intro a ha; simp [ha]

set_option maxHeartbeats 1800000 in
theorem Cut.card (h : Cut C F t x y z) (hn : C.card = 11) : F.card = 8 := by
  rw [h.part] at hn
  simp [card_insert_of_notMem,h.xn,h.yn,h.zn,miss_ne h.xy,miss_ne h.xz,h.yz] at hn
  omega

set_option maxHeartbeats 1800000 in
theorem cut_exists (hc : Critical C) (hn : C.card = 11) :
    ∃ F t x y z, Cut C F t x y z := by
  have build (x y z : Block) (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
      (hxy : miss x y) (hxz : miss x z) (hyz : y ≠ z)
      (ht : miss y z = false → ¬ Tri C)
      (hm : miss y z = false → ∀ b ∈ C, deg C b ≠ 0 → deg C x ≤ deg C b) :
      ∃ F t x y z, Cut C F t x y z := by
    let F := ((C.erase x).erase y).erase z
    have hy' : y ∈ C.erase x := mem_erase.mpr ⟨(miss_ne hxy).symm,hy⟩
    have hz' : z ∈ (C.erase x).erase y :=
      mem_erase.mpr ⟨hyz.symm,mem_erase.mpr ⟨(miss_ne hxz).symm,hz⟩⟩
    refine ⟨F,_,x,y,z,?_,by simp [F],by simp [F],by simp [F],hxy,hxz,hyz,rfl,ht,hm⟩
    rw [show F = ((C.erase x).erase y).erase z from rfl,insert_erase hz',insert_erase hy',insert_erase hx]
  by_cases h : Tri C
  · obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz⟩ := h
    exact build _ _ _ hx hy hz hxy hxz (miss_ne hyz) (by simp [hyz]) (by simp [hyz])
  have hex : ∃ a ∈ C, ∃ b ∈ C, miss a b := by
    by_contra! he
    obtain ⟨K,hk,hk'⟩ := exists_subset_card_eq (show 6 ≤ C.card by omega)
    apply hc.noSix
    refine ⟨K,hk,hk',?_⟩
    intro a ha b hb hab
    by_contra hn'
    exact he a (hk ha) b (hk hb) (decide_eq_true ⟨hab,hn'⟩)
  obtain ⟨a,ha,b,hb,hab⟩ := hex
  let A := C.filter fun x => deg C x ≠ 0
  have ha' : a ∈ A := mem_filter.mpr ⟨ha,(card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,hab⟩⟩ : (N C a).card > 0).ne'⟩
  obtain ⟨x,hx,hm⟩ := exists_min_image A (deg C) ⟨a,ha'⟩
  obtain ⟨hx,hp⟩ := mem_filter.mp hx
  obtain ⟨y,hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hp)
  obtain ⟨hy,hxy⟩ := mem_filter.mp hy
  obtain ⟨z,hz,hzy,hxz,_⟩ := outside hc hy hx (by rw [miss_comm]; exact hxy)
  exact build _ _ _ hx hy hz hxy hxz hzy.symm (fun _ => h)
    (fun _ u hu hg => hm u (mem_filter.mpr ⟨hu,hg⟩))

end SmallCritical

/- Normalizing the eight remaining rows -/

namespace SmallCritical
open Finset GSearch
open scoped Classical
variable {C F : Space} {n : Nat} {t : Bool} {x y z : Block}

abbrev E := Fin 8

set_option maxHeartbeats 1800000 in
theorem rest_sum (X : Nat → Nat) (n : Nat) :
    (rest X 0 n).sum = ∑ i : Fin n, X i.val := by
  rw [← before_rev,List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [before_succ,List.sum_cons,Fin.sum_univ_castSucc,ih]
    simp [Nat.add_comm]

set_option maxHeartbeats 1800000 in
theorem cell_ok (hc : Critical C) (a : Fin n ≃ F) (hs : F ⊆ C) (e : Equiv.Perm V)
    (i j : Fin n) (hne : i ≠ j) :
    matchCell (code (labelled a e i)) (code (labelled a e j))
      (if miss (a i).val (a j).val then 1 else 0) = true := by
  have hd : (a i).val ≠ (a j).val := fun he => hne (a.injective (Subtype.ext he))
  unfold matchCell
  rw [← code_inter,labelled,labelled,label_inter]
  by_cases h : ((a i).val ∩ (a j).val).Nonempty
  · have ht : ((a i).val ∩ (a j).val).card ≤ 1 :=
      hc.linear _ (hs (a i).property) _ (hs (a j).property) hd
    have he : (((a i).val ∩ (a j).val).map e.toEmbedding).card = 1 := by
      rw [card_map]
      have := card_pos.mpr h
      omega
    obtain ⟨x,hx⟩ := card_eq_one.mp he
    have hm : miss (a i).val (a j).val = false := by unfold miss; simp [h,hd]
    have pow : 2^x.val &&& (2^x.val - 1) = (0:Nat) := by
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
    simp [hm,hx,code,pow]
  · have hm : miss (a i).val (a j).val = true := by
      exact decide_eq_true ⟨hd,h⟩
    rw [not_nonempty_iff_eq_empty] at h
    simp [hm,h,code]

set_option maxHeartbeats 1800000 in
theorem graph_normal (hc : Critical C) (hn : C.card = 11) (h : F ⊆ C) (he : F.card = n) (he' : n = 8) :
    ∃ a : Fin n ≃ F, ∃ D, OrderedGraph n (natExt (graph a)) D := by
  obtain ⟨a,ha,hp⟩ := ordered_labels he
  have ho (i : Fin n) : noNbr F (a i) ∈ opts n := by
    have hu := (deg_mono h _).trans (cap hc hn (h (a i).property))
    rw [noNbr_eq]
    simp [opts,he']
    omega
  let d : Fin n → Nat := fun i => noNbr F (a i)
  refine ⟨a,natExt d,?_⟩
  constructor
  · intro i hi;rw [ext_bound _ hi];exact ho _
  · intro i hi;rw [ext_bound _ (by omega : i<n),ext_bound _ hi];exact ha (by show i ≤ i+1;omega)
  · intro i hi;rw [ext_bound _ hi];exact word_bound _
  · intro i hi
    rw [ext_bound _ hi,graph_bit a _ ⟨i,hi⟩,miss_self]
  · intro i hi j hj
    rw [ext_bound _ hi,ext_bound _ hj,graph_bit a _ ⟨j,hj⟩,graph_bit a _ ⟨i,hi⟩,miss_comm]
  · intro i hi;rw [ext_bound _ hi,ext_bound _ hi]; exact graph_pc a _
  · intro i hi hh
    let j : Fin n := ⟨i+1,hi⟩
    let I : Fin n := ⟨i,by omega⟩
    rw [ext_bound _ (by omega : i<n),ext_bound _ hi] at hh
    have h := hp I j rfl hh
    rw [ext_bound _ hi,ext_bound _ (by omega : i<n),show n-2-i=n-1-j.val by unfold j;simp;omega,
      graph_bit _ _ j]
    exact h

def profiles := (degrees 8 8 0).filter (fun d => d.sum % 2 == 0)

set_option maxHeartbeats 1800000 in
theorem profile_ok (a : E ≃ F) {D : Nat → Nat}
    (g : OrderedGraph 8 (natExt (graph a)) D) : rest D 0 8 ∈ profiles := by
  let G : SimpleGraph E := {
    Adj := fun i j => miss (a i).val (a j).val = true
    symm := by constructor; intro i j h; rw [miss_comm]; exact h
    loopless := ⟨fun i => by rw [miss_self];simp⟩
  }
  have hs : (rest D 0 8).sum = ∑ i, G.degree i := by
    rw [rest_sum]
    apply sum_congr rfl
    intro i _
    rw [← g.pop _ i.isLt,ext_val,graph_pc]
    unfold noNbr
    rw [← a.sum_comp]
    simp [G,SimpleGraph.degree,SimpleGraph.neighborFinset_eq_filter]
  refine List.mem_filter.mpr ⟨degree_mem g 8 0 0 (by decide) (by intro;omega),?_⟩
  rw [hs,G.sum_degrees_eq_twice_card_edges,beq_iff_eq]
  omega

def idx (i j : E) := 10*i.val + (7-j.val)
def packed (a : E ≃ F) := upper (natExt (graph a)) 8 8
def lower (g i : Nat) := word (fun j : E => g.testBit (10*j.val+(7-i)))
def readPair (g : Nat) (i j : E) :=
  if i < j then g.testBit (idx i j) else g.testBit (idx j i)

variable {X : Nat → Nat}
set_option maxHeartbeats 1800000 in
theorem upper_lookup (n l i j : Nat) (hn : n ≤ 10) (hl : l≤n) (hi : i<l)
    (hj : n-l+i < j) (hj' : j<n) :
    (upper X n l).testBit (10*i+(n-1-j)) = (X (n-l+i)).testBit (n-1-j) := by
  induction l generalizing i with
  | zero => omega
  | succ k ih =>
    have ht : X (n-1-k) % 2^k < 2^10 := Nat.lt_of_lt_of_le
      (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.pow_le_pow_right (by decide) (by omega))
    rw [upper, Nat.add_comm, Nat.shiftLeft_eq,Nat.mul_comm,Nat.testBit_two_pow_mul_add _ ht]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.add_zero,show n-1-j<10 by omega,
        decide_true,Bool.true_and, ite_true,Nat.testBit_mod_two_pow,
        show n-1-j<k by omega,show n-(k+1)=n-1-k by omega]
    | succ i =>
      have hv' : n-(k+1)+(i+1)=n-k+i := by omega
      simp only [show ¬ 10*(i+1)+(n-1-j)<10 by omega,ite_false, hv',
        show 10*(i+1)+(n-1-j)-10=10*i+(n-1-j) by omega]
      exact ih i (by omega) (by omega) (by omega)

set_option maxHeartbeats 1800000 in
theorem upper_idx (i j : E) (hij : i<j) :
    (upper X 8 8).testBit (idx i j) = (X i.val).testBit (7-j.val) :=
  by simpa [idx] using upper_lookup (X:=X) 8 8 i.val j.val (by decide) (by decide) i.isLt (by simp; exact (show i.val < j.val from hij)) j.isLt

set_option maxHeartbeats 1800000 in
theorem readPair_eq (a : E ≃ F) (i j : E) (hne : i ≠ j) :
    readPair (packed a) i j = miss (a i).val (a j).val := by
  unfold readPair packed
  split
  · rename_i h
    rw [upper_idx i j h,ext_val,graph_bit _ _ j]
  · rename_i h
    rw [upper_idx j i (lt_of_le_of_ne (le_of_not_gt h) hne.symm),ext_val,graph_bit _ _ i,miss_comm]

set_option maxHeartbeats 1800000 in
theorem matrix_normal (hc : Critical C) (hn : C.card = 11) (h : F ⊆ C)
    (a : E ≃ F) : ∃ e : Equiv.Perm V, (∀ b ∈ C, Small (b.map e.toEmbedding)) ∧
    OrderedRows 8 (lower (packed a)) (natExt (fun i => code (labelled a e i))) := by
  obtain ⟨e,hs,hc'⟩ := canonical a hc.support
  have hsmall (i : E) : Small (labelled a e i) := hs _ (h (a i).property)
  have he (i : E) : pc 12 (code (labelled a e i)) = 3 := by
    rw [pc_mask _ (hsmall i),labelled,card_map]
    exact triple hc hn (h (a i).property)
  refine ⟨e,hs,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ext_bound _ hi]
    exact code_lt_of_dom (hsmall _)
  · intro i hi
    rw [ext_bound _ hi,he]
  · rw [rest_sum]
    simp only [charge3,ext_val,he,Nat.sub_self,sum_const_zero,le_refl]
  · intro i hi j hj
    let I : E := ⟨i,hi⟩
    let J : E := ⟨j,by omega⟩
    have hv : (packed a).testBit (idx J I) = miss (a I).val (a J).val := by
      rw [packed,upper_idx _ _ (show J < I from hj),ext_val,graph_bit _ _ I,miss_comm]
    simp only [idx,I,J] at hv
    rw [ext_bound _ hi,ext_bound _ (by omega : j < 8),lower,word_bit _ (⟨j,by omega⟩ : E),hv]
    exact cell_ok hc a h e I J (fun he => (show i ≠ j by omega) (congrArg Fin.val he))
  · intro i hi j hj
    exact col_order a e hc' i j hi hj

end SmallCritical

/- Exclusion certificates on eight vertices -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

abbrev Pair := Nat × Nat
def tint (z : Nat) (i : E) : Fin 4 := Fin.ofNat 4 ((z >>> (2*i.val)) &&& 3)
def six (z : Nat) := univ.filter (fun i : E => z.testBit i.val)
def takeE (z i : Nat) : E := Fin.ofNat 8 ((z >>> (3*i)) &&& 7)

def cgood (q : Pair) : Bool := decide
  (∀ i j : E, i < j → tint q.2 i = tint q.2 j → q.1.testBit (idx i j))
def kgood (q : Pair) : Bool := decide
  ((six q.2).card = 6 ∧ ∀ i j : E, i < j → i ∈ six q.2 → j ∈ six q.2 → q.1.testBit (idx i j))
def tgood (q : Pair) : Bool :=
  let i := takeE q.2 0
  let j := takeE q.2 1
  let k := takeE q.2 2
  decide (i < j ∧ j < k ∧ q.1.testBit (idx i j) ∧
    q.1.testBit (idx i k) ∧ q.1.testBit (idx j k))

structure Screen where
  ds : List (List Nat)
  kc : List Pair
  cc : List Pair
  tc : List Pair
  tr : List Nat
  pa : List Nat

def scan (s : Screen) (x : Nat) : Bool :=
  s.kc.any (fun p => (x &&& p.1) == 0) ||
  ((s.cc.any (fun p => (x &&& p.1) == p.1) || s.tr.contains x) &&
   (s.tc.any (fun p => (x &&& p.1) == p.1) || s.pa.contains x))

def Screen.good (s : Screen) : Bool :=
  s.kc.all kgood && s.cc.all cgood && s.tc.all tgood &&
  s.ds.all (fun d => (enumS 8 (packD d) (same d 7) 256).all (scan s))

variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem edgeBits (a : E ≃ F) (i j : E) (hij : i < j) :
    (packed a).testBit (idx i j) = miss (a i).val (a j).val := by
  simpa [readPair,hij] using readPair_eq a i j hij.ne

set_option maxHeartbeats 1800000 in
theorem no_four (hc : Critical C) (h : Cut C F true x y z) (a : E ≃ F)
    (c : E → Fin 4)
    (hp : ∀ i j : E, i < j → c i = c j → miss (a i).val (a j).val) : False := by
  have tri : ∀ u ∈ C, u ∉ F → ∀ v ∈ C, v ∉ F → u ≠ v → miss u v := by
    intro u hu huf v hv hvf hn
    rw [h.part] at hu hv
    simp only [mem_insert,huf,hvf,or_false] at hu hv
    have hyz := h.edge
    rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;>
      first | exact (hn rfl).elim | exact h.xy | exact h.xz | exact hyz |
        rw [miss_comm]; first | exact h.xy | exact h.xz | exact hyz
  apply hc.bad
  refine ⟨fun u => if hu : u ∈ F then (c (a.symm ⟨u,hu⟩)).castSucc else Fin.last 4, ?_⟩
  intro u hu v hv hn hm he
  by_cases huf : u ∈ F
  · by_cases hvf : v ∈ F
    · simp only [dif_pos huf,dif_pos hvf,Fin.castSucc_inj] at he
      let i := a.symm ⟨u,huf⟩
      let j := a.symm ⟨v,hvf⟩
      have hi : (a i).val = u := by simp [i]
      have hj : (a j).val = v := by simp [j]
      have hem : i ≠ j := fun heq => hn (hi.symm.trans ((congrArg (fun l => (a l).val) heq).trans hj))
      have hr : miss (a i).val (a j).val := by
        rcases lt_or_gt_of_ne hem with ht|ht
        · exact hp i j ht he
        · rw [miss_comm]; exact hp j i ht he.symm
      rw [hi,hj] at hr
      exact (of_decide_eq_true hr).2 hm
    · simp only [dif_pos huf,dif_neg hvf] at he;exact Fin.castSucc_ne_last _ he
  · by_cases hvf : v ∈ F
    · simp only [dif_neg huf,dif_pos hvf] at he;exact Fin.castSucc_ne_last _ he.symm
    · exact (of_decide_eq_true (tri u hu huf v hv hvf hn)).2 hm

set_option maxHeartbeats 1800000 in
theorem selected (hc : Critical C) (h : Cut C F t x y z)
    (a : E ≃ F) {D : Nat → Nat} (g : OrderedGraph 8 (natExt (graph a)) D)
    {s : Screen} (hg : s.good) (hD : rest D 0 8 ∈ s.ds) :
    packed a ∈ (if t then s.tr else s.pa) := by
  obtain ⟨habc,hg'⟩ := Bool.and_eq_true_iff.mp hg
  obtain ⟨hab,ht⟩ := Bool.and_eq_true_iff.mp habc
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hab
  have hm := packed_mem g (by decide) 0 8 _ 256 rfl (same_start D 8)
    (by intro j hj l hl;omega) (by intro;omega)
  rw [self_packed g] at hm
  have hv : scan s (packed a) :=
    List.all_eq_true.mp (List.all_eq_true.mp hg' _ hD) _ hm
  have hu (q : Pair) (he : packed a &&& q.1 = q.1) (i j : E) (hij : i < j)
      (hh : q.1.testBit (idx i j)) : miss (a i).val (a j).val := by
    have hv := congrArg (fun u => u.testBit (idx i j)) he
    simpa [hh,edgeBits a i j hij] using hv
  simp only [scan,Bool.or_eq_true,Bool.and_eq_true,List.any_eq_true,List.contains_iff_mem,beq_iff_eq] at hv
  rcases hv with ⟨q,hq,he⟩|⟨hcc,htt⟩
  · have hq' := List.all_eq_true.mp ha _ hq
    unfold kgood at hq'
    obtain ⟨hc',hmask⟩ := of_decide_eq_true hq'
    have hn (i j : E) (hi : i ∈ six q.2) (hj : j ∈ six q.2) (hij : i < j) :
        ((a i).val ∩ (a j).val).Nonempty := by
      have hne : (a i).val ≠ (a j).val := fun e => hij.ne (a.injective (Subtype.ext e))
      by_contra hn'
      have hv := congrArg (fun u => u.testBit (idx i j)) he
      have hh : miss (a i).val (a j).val := decide_eq_true ⟨hne,hn'⟩
      simp [hmask i j hij hi hj,edgeBits a i j hij,hh] at hv
    exfalso
    apply hc.noSix
    let A := fun i => (a i).val
    refine ⟨(six q.2).image A,image_subset_iff.mpr (fun i _ => h.points.2.2.2 (a i).property),?_,?_⟩
    · rw [card_image_of_injective _ (show Function.Injective A from fun _ _ e => a.injective (Subtype.ext e)),hc']
    · intro u hu v hv hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hv
      rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg A e)) with hij|hij
      · exact hn _ _ hi hj hij
      · rw [inter_comm];exact hn _ _ hj hi hij
  · cases t
    · rcases htt with ⟨q,hq,he⟩|hmem
      · have hh := List.all_eq_true.mp ht _ hq
        unfold tgood at hh
        obtain ⟨hij,hjk,huv,huw,hvw⟩ := of_decide_eq_true hh
        have he' := hu q he
        have hs (i : E) : (a i).val ∈ C := h.points.2.2.2 (a i).property
        exact (h.tf rfl ⟨_,hs _,_,hs _,_,hs _,he' _ _ hij huv,
          he' _ _ (lt_trans hij hjk) huw,he' _ _ hjk hvw⟩).elim
      · exact hmem
    · rcases hcc with ⟨q,hq,he⟩|hmem
      · have hh := List.all_eq_true.mp hb _ hq
        unfold cgood at hh
        exact (no_four hc h a (tint q.2) (fun i j hij hm => hu q he i j hij
          (of_decide_eq_true hh i j hij hm))).elim
      · exact hmem

end SmallCritical

/- The set of color partitions on the remaining rows -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

def fits (s b : Nat) := (s &&& b) == s
def addTo (i b : Nat) (L : List Nat) : List (List Nat) :=
  L.dedup.filterMap fun s =>
    if fits s b then some ((s ||| (1 <<< (7-i))) :: L.erase s) else none

def colors (g : Nat) : Nat → List (List Nat)
  | 0 => [[0,0,0,0,0]]
  | i+1 => (colors g i).flatMap (addTo i (lower g i))

def cls (k : Nat) (c : E → Fin 5) (d : Fin 5) :=
  word fun u : E => decide (u.val < k ∧ c u = d)
def partition (k : Nat) (c : E → Fin 5) :=
  (List.finRange 5).map (cls k c)

variable {C F : Space} {x y z : Block} {t : Bool}

def Proper (a : E ≃ F) (k : Nat) (c : E → Fin 5) : Prop :=
  ∀ i j : E, i < j → j.val < k → c i = c j → miss (a i).val (a j).val

set_option maxHeartbeats 1800000 in
theorem bit_ext {x y : Nat} (hx : x < 2^8) (hy : y < 2^8)
    (h : ∀ i : E, x.testBit (7-i.val) = y.testBit (7-i.val)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · simpa only [show 7-(7-j)=j by omega] using h ⟨7-j,by omega⟩
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ j)
  rw [Nat.testBit_lt_two_pow (hx.trans_le he),Nat.testBit_lt_two_pow (hy.trans_le he)]

set_option maxHeartbeats 1800000 in
theorem fits_cls (k : Nat) (c : E → Fin 5) (d : Fin 5) (m : Nat) :
    fits (cls k c d) m ↔ ∀ i : E, i.val < k → c i = d → m.testBit (7-i.val) := by
  rw [fits,beq_iff_eq]
  constructor
  · intro h i hi he
    have ht := congrArg (fun s => s.testBit (7-i.val)) h
    rw [Nat.testBit_and,cls,word_bit _ i] at ht
    simpa [hi,he] using ht
  · intro h
    apply bit_ext (Nat.and_le_left.trans_lt (word_bound _)) (word_bound _)
    intro i
    rw [Nat.testBit_and,word_bit _ i]
    by_cases hi : i.val < k ∧ c i = d
    · simp [hi,h i hi.1 hi.2]
    · simp [hi]

set_option maxHeartbeats 1800000 in
theorem cls_update (i : E) (c c' : E → Fin 5)
    (he : ∀ j, j < i → c' j = c j) (d : Fin 5) :
    cls (i.val+1) c' d =
    if c' i = d then cls i.val c d ||| (1 <<< (7-i.val)) else cls i.val c d := by
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 8
  · let u : E := ⟨7-j,by omega⟩
    rw [← show 7-u.val = j by unfold u; simp; omega]
    split <;> apply Bool.eq_iff_iff.mpr <;> simp only [cls,Nat.testBit_or,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow,
      show ∀ b : E → Bool, (word b).testBit (7-u.val) = b u from fun b => word_bit b u,Bool.or_eq_true,decide_eq_true_eq]
    all_goals
      rcases lt_trichotomy u i with h|h|h
      · have hu : u.val < i.val := h
        simp [he u h,hu, Nat.lt_succ_of_lt hu,show 7-i.val ≠ 7-u.val by omega]
      · rw [h];simp_all
      · have hu : i.val < u.val := h
        simp [show ¬u.val < i.val+1 by omega, show ¬u.val < i.val by omega,
          show 7-i.val ≠ 7-u.val by omega]
  · have hf (k c₀) : (cls k c₀ d).testBit j = false :=
      Nat.testBit_lt_two_pow ((word_bound _).trans_le (Nat.pow_le_pow_right (by decide) (by omega : 8 ≤ j)))
    split <;> simp [hf,Nat.shiftLeft_eq,show 7-i.val ≠ j by omega]

set_option maxHeartbeats 1800000 in
theorem update_perm (i : E) (c c' : E → Fin 5) {L : List Nat}
    (he : ∀ j, j < i → c' j = c j) (hl : L.Perm (partition i.val c)) :
    let s := cls i.val c (c' i)
    ((s ||| (1 <<< (7-i.val))) :: L.erase s).Perm (partition (i.val+1) c') := by
  intro s
  let T := (List.finRange 5).erase (c' i)
  have hp : (List.finRange 5).Perm (c' i :: T) := List.perm_cons_erase (List.mem_finRange _)
  have h₀ : (L.erase s).Perm (T.map (cls i.val c)) := by
    have hh := (hl.trans (hp.map (cls i.val c))).erase s
    simpa only [List.map_cons,s,List.erase_cons_head] using hh
  have h₁ : T.map (cls (i.val+1) c') = T.map (cls i.val c) := by
    apply List.map_congr_left
    intro j hj
    have hn : c' i ≠ j := by
      intro h
      subst j
      exact (List.nodup_finRange 5).not_mem_erase hj
    rw [cls_update i c c' he j,if_neg hn]
  refine List.Perm.trans ?_ (hp.map (cls (i.val+1) c')).symm
  rw [List.map_cons,h₁,cls_update i c c' he,if_pos rfl]
  exact h₀.cons _

set_option maxHeartbeats 1800000 in
theorem cls_mem {k : Nat} {c : E → Fin 5} {L : List Nat} (hl : L.Perm (partition k c)) (s : Nat) :
    s ∈ L ↔ ∃ d, cls k c d = s := by
  rw [hl.mem_iff]
  simp [partition]

set_option maxHeartbeats 1800000 in
theorem fits_lower (a : E ≃ F) (i : E) (c : E → Fin 5) (d : Fin 5) :
    fits (cls i.val c d) (lower (packed a) i.val) ↔
      ∀ j : E, j < i → c j = d → miss (a j).val (a i).val := by
  rw [fits_cls]
  apply forall_congr'
  intro j
  apply forall_congr'
  intro hj
  apply forall_congr'
  intro _
  rw [lower,word_bit _ j]
  exact iff_of_eq (congrArg (· = true) (edgeBits a j i hj))

set_option maxHeartbeats 1800000 in
theorem partition_zero (c : E → Fin 5) : partition 0 c = [0,0,0,0,0] := by
  have h (d : Fin 5) : cls 0 c d = 0 := by simp [cls,word]
  rw [partition]
  simp only [show cls 0 c = fun _ => 0 by funext d;exact h d]
  rfl

set_option maxHeartbeats 1800000 in
theorem complete (a : E ≃ F) (k : Nat) (hk : k ≤ 8) (c : E → Fin 5) (hc : Proper a k c) :
    ∃ L ∈ colors (packed a) k, L.Perm (partition k c) := by
  induction k with
  | zero => exact ⟨_,List.mem_cons_self,by rw [partition_zero]⟩
  | succ k ih =>
    let i : E := ⟨k,hk⟩
    obtain ⟨L,hl,hp⟩ := ih (by omega) (fun u v hu hv => hc u v hu (by omega))
    refine ⟨_,?_,update_perm i c c (fun _ _ => rfl) hp⟩
    rw [colors,List.mem_flatMap]
    refine ⟨L,hl,List.mem_filterMap.mpr ⟨cls k c (c i), List.mem_dedup.mpr
      ((cls_mem hp _).mpr ⟨c i,rfl⟩),?_⟩⟩
    have hf := (fits_lower a i c (c i)).mpr (fun j hj => hc j i hj (by simp [i]))
    change fits (cls k c (c i)) (lower (packed a) k) = true at hf
    rw [if_pos hf]

set_option maxHeartbeats 1800000 in
theorem sound (a : E ≃ F) (k : Nat) (hk : k ≤ 8) (L : List Nat)
    (hm : L ∈ colors (packed a) k) :
    ∃ c, Proper a k c ∧ L.Perm (partition k c) := by
  induction k generalizing L with
  | zero =>
    simp [colors] at hm
    refine ⟨fun _ => 0,fun i j _ h => (Nat.not_lt_zero _ h).elim,?_⟩
    rw [partition_zero,hm]
  | succ k ih =>
    rw [colors,List.mem_flatMap] at hm
    obtain ⟨T,ht,hm⟩ := hm
    obtain ⟨c,hc,hp⟩ := ih (by omega) T ht
    obtain ⟨s,hs,he⟩ := List.mem_filterMap.mp hm
    obtain ⟨d,rfl⟩ := (cls_mem hp s).mp (List.mem_dedup.mp hs)
    split at he
    · rename_i hf
      obtain rfl := Option.some.inj he
      let i : E := ⟨k,hk⟩
      let c' := fun j => if j = i then d else c j
      have he (j : E) (hj : j < i) : c' j = c j := if_neg hj.ne
      have hi : c' i = d := if_pos rfl
      refine ⟨c',?_,?_⟩
      · intro u v huv hv heq
        have hvi : v ≤ i := Nat.le_of_lt_succ hv
        rw [he u (huv.trans_le hvi)] at heq
        rcases lt_or_eq_of_le hvi with ht|ht
        · rw [he v ht] at heq
          exact hc u v huv ht heq
        · subst v
          rw [hi] at heq
          exact (fits_lower a i c d).mp hf u huv heq
      · have hp' := update_perm i c c' he hp
        simpa only [hi] using hp'
    · contradiction

end SmallCritical

/- Pairwise extension and the obstruction to a common extension -/

namespace SmallCritical
open GSearch Finset
open scoped Classical
variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem Cut.flip (h : Cut C F t x y z) : Cut C F t x z y := by
  refine ⟨?_,h.xn,h.zn,h.yn,h.xz,h.xy,h.yz.symm,?_,h.tf,h.minimal⟩
  · rw [h.part,insert_comm y z]
  · rw [miss_comm,h.edge]

set_option maxHeartbeats 1800000 in
theorem Cut.swap (h : Cut C F true x y z) : Cut C F true y x z := by
  refine ⟨?_,h.yn,h.xn,h.zn,?_,h.edge,miss_ne h.xz,h.xz,by simp,by simp⟩
  · rw [h.part,insert_comm x y]
  · rw [miss_comm,h.xy]

set_option maxHeartbeats 1800000 in
theorem Cut.arrange (h : Cut C F t x y z) (r : Block → Nat) :
    ∃ u v w, Cut C F t u v w ∧ r v ≤ r w ∧ (t = true → r u ≤ r v) := by
  have step (v w : Block) (hs : Cut C F t x v w) (hv : r v ≤ r w) :
      ∃ u v w, Cut C F t u v w ∧ r v ≤ r w ∧ (t = true → r u ≤ r v) := by
    cases t
    · exact ⟨_,_,_,hs,hv,by simp⟩
    · rcases le_total (r x) (r v) with hx|hx
      · exact ⟨_,_,_,hs,hv,fun _ => hx⟩
      · rcases le_total (r x) (r w) with hw|hw
        · exact ⟨_,_,_,hs.swap,hw,fun _ => hx⟩
        · exact ⟨_,_,_,hs.swap.flip,hw,fun _ => hv⟩
  exact (le_total (r y) (r z)).elim (step _ _ h) (step _ _ h.flip)

def touch (a : E ≃ F) (x : Block) := word (fun i => miss x (a i).val)

set_option maxHeartbeats 1800000 in
theorem touch_pc (a : E ≃ F) (x : Block) : pc 8 (touch a x) = deg F x := by
  rw [touch,word_pc,deg_eq,← sum_attach F]
  exact a.sum_comp (fun y => if miss x y.val then (1 : Nat) else 0)

set_option maxHeartbeats 1800000 in
theorem touch_bit (a : E ≃ F) (x : Block) (i : E) :
    (touch a x).testBit (7-i.val) = miss x (a i).val := word_bit _ i

def Serves (a : E ≃ F) (c : E → Fin 5) (x : Block) : Prop :=
  ∃ d, ∀ i, c i = d → miss x (a i).val

def suit (L : List Nat) (m : Nat) : Bool := L.any (fun s => fits s m)

set_option maxHeartbeats 1800000 in
theorem served {c : E → Fin 5} {L : List Nat} (hl : L.Perm (partition 8 c))
    (a : E ≃ F) (x : Block) : suit L (touch a x) ↔ Serves a c x := by
  rw [suit,List.any_eq_true]
  constructor
  · rintro ⟨s,hs,he⟩
    obtain ⟨d,rfl⟩ := (cls_mem hl s).mp hs
    refine ⟨d,fun i hi => ?_⟩
    rw [← touch_bit a x i]
    exact (fits_cls _ _ _ _).mp he i i.isLt hi
  · rintro ⟨d,hd⟩
    refine ⟨_,(cls_mem hl _).mpr ⟨d,rfl⟩,(fits_cls _ _ _ _).mpr ?_⟩
    intro i _ he
    rw [touch_bit,hd i he]

def bits {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | u::us => 2 * bits p us + (if p u then 1 else 0)

set_option maxHeartbeats 1800000 in
theorem bits_and {α : Type} (p q : α → Bool) (L : List α) :
    bits p L &&& bits q L = bits (fun u => p u && q u) L := by
  induction L with
  | nil => simp [bits]
  | cons u us ih =>
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,bits,bits,bits]
    cases j with
    | zero =>
      have hf (n : Nat) (b : Bool) : (2*n + if b then 1 else 0).testBit 0 = b := by
        rw [Nat.testBit_eq_decide_div_mod_eq,pow_zero,Nat.div_one]
        cases b <;> simp
      rw [hf,hf,hf]
    | succ j =>
      rw [bitdbl _ _ (by split <;> omega),bitdbl _ _ (by split <;> omega),
          bitdbl _ _ (by split <;> omega),← Nat.testBit_and,ih]

set_option maxHeartbeats 1800000 in
theorem bits_ne {α : Type} (p : α → Bool) (L : List α) :
    bits p L ≠ 0 ↔ ∃ u ∈ L, p u := by
  induction L with
  | nil => simp [bits]
  | cons u us ih =>
    rw [bits]
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,← ih]
    cases p u <;> simp

def ready (L : List (List Nat)) (m : Nat) := bits (fun s => suit s m) L

set_option maxHeartbeats 1800000 in
theorem pair_ready (hc : Critical C) (h : Cut C F true x y z) (a : E ≃ F) :
    ready (colors (packed a) 8) (touch a y) &&&
    ready (colors (packed a) 8) (touch a z) ≠ 0 := by
  obtain ⟨hx,hy,hz,hs⟩ := h.points
  obtain ⟨p,hp⟩ := hc.minimal _ (erase_ssubset hx)
  let c := fun i => p (a i).val
  have ha (i : E) : (a i).val ∈ C.erase x :=
    mem_erase.mpr ⟨fun he => h.xn (he ▸ (a i).property),hs (a i).property⟩
  have hv (u : Block) (hu : u ∈ C.erase x) (hn : u ∉ F) : Serves a c u := by
    refine ⟨p u,fun i hi => ?_⟩
    have hne : u ≠ (a i).val := fun he => hn (he.symm ▸ (a i).property)
    exact decide_eq_true ⟨hne,fun hm => hp _ hu _ (ha i) hne hm hi.symm⟩
  have hc' : Proper a 8 c := by
    intro i j hij _ he
    have hne : (a i).val ≠ (a j).val := fun e => hij.ne (a.injective (Subtype.ext e))
    exact decide_eq_true ⟨hne,fun hm => hp _ (ha i) _ (ha j) hne hm he⟩
  obtain ⟨L,hl,he⟩ := complete a 8 le_rfl c hc'
  rw [ready,ready,bits_and,bits_ne]
  exact ⟨L,hl,Bool.and_eq_true_iff.mpr
    ⟨(served he _ _).mpr (hv y (mem_erase.mpr ⟨(miss_ne h.xy).symm,hy⟩) h.yn),
     (served he _ _).mpr (hv z (mem_erase.mpr ⟨(miss_ne h.xz).symm,hz⟩) h.zn)⟩⟩

set_option maxHeartbeats 1800000 in
theorem impossible (hc : Critical C) (h : Cut C F true x y z) (a : E ≃ F)
    (c : E → Fin 5) (hp : Proper a 8 c) (hx : Serves a c x)
    (hy : Serves a c y) (hz : Serves a c z) : False := by
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  obtain ⟨w,hw⟩ := hz
  let p (b : Block) := if hb : b ∈ F then c (a.symm ⟨b,hb⟩)
    else if b = x then u else if b = y then v else w
  have he (i : E) : p (a i).val = c i := by simp [p,(a i).property]
  have ext (b : Block) (hb : b ∈ C) (hn : b ∉ F) (i : E)
      (hpi : c i = p b) : miss b (a i).val := by
    rw [h.part] at hb
    simp only [mem_insert,hn,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact hu i (by simpa [p,h.xn] using hpi)
    · exact hv i (by simpa [p,h.yn,(miss_ne h.xy).symm] using hpi)
    · exact hw i (by simpa [p,h.zn,(miss_ne h.xz).symm,h.yz.symm] using hpi)
  have aux (b : Block) (hb : b ∈ C) (i : E) (hne : b ≠ (a i).val)
      (ht : c i = p b) : miss b (a i).val := by
    by_cases hbf : b ∈ F
    · obtain ⟨j,hj⟩ := a.surjective ⟨b,hbf⟩
      have heq : (a j).val = b := congrArg Subtype.val hj
      rw [← heq,he j] at ht
      rw [← heq]
      rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne
        (heq.symm.trans (congrArg (fun l => (a l).val) e.symm))) with hij|hij
      · rw [miss_comm];exact hp i j hij j.isLt ht
      · exact hp j i hij i.isLt ht.symm
    · exact ext b hb hbf i ht
  apply hc.bad
  refine ⟨p,?_⟩
  intro b hb d hd hne hm ht
  suffices miss b d from (of_decide_eq_true this).2 hm
  by_cases hdf : d ∈ F
  · obtain ⟨i,hi⟩ := a.surjective ⟨d,hdf⟩
    have hd' : (a i).val = d := congrArg Subtype.val hi
    rw [← hd',he] at ht
    rw [← hd'] at hne ⊢
    exact aux b hb i hne ht.symm
  by_cases hbf : b ∈ F
  · obtain ⟨i,hi⟩ := a.surjective ⟨b,hbf⟩
    have hb' : (a i).val = b := congrArg Subtype.val hi
    rw [← hb',he] at ht
    rw [← hb'] at hne ⊢
    rw [miss_comm]
    exact aux d hd i hne.symm ht
  rw [h.part] at hb hd
  simp only [mem_insert,hdf,hbf,or_false] at hb hd
  have hyz := h.edge
  rcases hb with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
    first | exact (hne rfl).elim | exact h.xy | exact h.xz | exact hyz |
      rw [miss_comm]; first | exact h.xy | exact h.xz | exact hyz

set_option maxHeartbeats 1800000 in
theorem triple_zero (hc : Critical C) (h : Cut C F true x y z) (a : E ≃ F) :
    ready (colors (packed a) 8) (touch a x) &&& ready (colors (packed a) 8) (touch a y) &&&
      ready (colors (packed a) 8) (touch a z) = 0 := by
  by_contra hn
  rw [ready,ready,ready,bits_and,bits_and] at hn; replace hn := (bits_ne _ _).mp hn
  obtain ⟨L,hl,hh⟩ := hn
  obtain ⟨c,hp,he⟩ := sound a 8 le_rfl L hl
  obtain ⟨hxy,hz⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp hxy
  exact impossible hc h a c hp ((served he _ _).mp hx) ((served he _ _).mp hy) ((served he _ _).mp hz)

end SmallCritical

/- Adding mutually disjoint rows -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

def room (q : Nat) := (q &&& (q-1)) == 0

def trail : List Nat → List Pair
  | [] => (sel 12 3).map (fun w => (w,0))
  | v::xs => (trail xs).filterMap fun a =>
    let q := a.1 &&& v
    if room q then some (a.1,2*a.2+if q == 0 then 1 else 0) else none

def piece (e : Equiv.Perm V) (x : Block) := code (x.map e.toEmbedding)

set_option maxHeartbeats 1800000 in
theorem trail_ok (X : Nat → Nat) (w : Nat) (hw : w < 2^12) (hp : pc 12 w = 3)
    (n : Nat) (h : ∀ i < n, room (w &&& X i)) :
    (w,word fun i : Fin n => (w &&& X i.val) == 0) ∈ trail (before X n) := by
  induction n with
  | zero =>
    rw [before_zero,trail,List.mem_map]
    refine ⟨w,?_,?_⟩
    · rw [← hp]
      exact sel_mem hw
    · simp [word]
  | succ n ih =>
    rw [before_succ,trail,List.mem_filterMap,word_succ]
    refine ⟨_,ih (fun i hi => h _ (by omega)),?_⟩
    simp only [h n (by omega),if_true,Fin.val_castSucc,Fin.val_last]

variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem piece_eq (e : Equiv.Perm V) (x y : Block) :
    (piece e x &&& piece e y) = code ((x ∩ y).map e.toEmbedding) := by
  rw [piece,piece,← code_inter,label_inter]

set_option maxHeartbeats 1800000 in
theorem piece_bit (e : Equiv.Perm V) (h : x ≠ y) :
    ((piece e x &&& piece e y) == 0) = miss x y := by
  rw [Bool.eq_iff_iff,beq_iff_eq,piece_eq,code_eq_zero]
  simp [miss,h]

set_option maxHeartbeats 1800000 in
theorem linear_room (hc : Critical C) (e : Equiv.Perm V)
    (hx : x ∈ C) (hy : y ∈ C) (hne : x ≠ y) :
    room (piece e x &&& piece e y) := by
  rw [piece_eq,room,beq_iff_eq]
  have hle : ((x ∩ y).map e.toEmbedding).card ≤ 1 := by
    rw [card_map];exact hc.linear x hx y hy hne
  rcases Nat.eq_zero_or_pos ((x ∩ y).map e.toEmbedding).card with h|h
  · rw [card_eq_zero.mp h];simp [code]
  · obtain ⟨a,he⟩ := card_eq_one.mp (le_antisymm hle h)
    rw [he]
    have pow : 2^a.val &&& (2^a.val - 1) = (0:Nat) := by
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self]
    simp [code,pow]

def R (a : E ≃ F) (e : Equiv.Perm V) := natExt (fun i => piece e (a i).val)

set_option maxHeartbeats 1800000 in
theorem newrow (hc : Critical C) (hn : C.card = 11) (hs : F ⊆ C) (a : E ≃ F)
    (e : Equiv.Perm V) (he : ∀ b ∈ C, Small (b.map e.toEmbedding))
    (hx : x ∈ C) (hx' : x ∉ F) :
    (piece e x,touch a x) ∈ trail (before (R a e) 8) := by
  have hp : pc 12 (piece e x) = 3 := by rw [piece,pc_mask _ (he _ hx),card_map,triple hc hn hx]
  have hne (i : E) : x ≠ (a i).val := fun h => hx' (h.symm ▸ (a i).property)
  have ht : touch a x = word (fun i : E => (piece e x &&& R a e i.val) == 0) := by
    unfold touch R
    apply congrArg word
    funext i
    rw [ext_val,piece_bit e (hne i)]
  rw [ht]
  apply trail_ok _ _ (code_lt_of_dom (he _ hx)) hp
  intro i hi
  rw [R,ext_bound _ hi]
  exact linear_room hc e hx (hs (a ⟨i,hi⟩).property) (hne _)

set_option maxHeartbeats 1800000 in
theorem Cut.degrees (h : Cut C F t x y z) :
    deg C x = deg F x + 2 ∧ deg C y = deg F y + 1 + (if t then 1 else 0) ∧
      deg C z = deg F z + 1 + (if t then 1 else 0) := by
  have h1 : x ∉ insert y (insert z F) := by simp [h.xn,miss_ne h.xy,miss_ne h.xz]
  have h2 : y ∉ insert z F := by simp [h.yn,h.yz]
  have he : miss z y = t := by rw [miss_comm,h.edge]
  have hy : miss y x := by rw [miss_comm,h.xy]
  have hz : miss z x := by rw [miss_comm,h.xz]
  rw [h.part]
  simp only [deg_eq,sum_insert h1,sum_insert h2,sum_insert h.zn,miss_self,h.xy,h.xz,
    h.edge,he,hy,hz,Bool.false_eq_true,if_false,if_true]
  omega

def flagged (p : List (List Nat)) (r : Pair) : Option Pair :=
  lit r.2 fun m =>
    if pc 8 m ≤ 3 then
      lit (ready p m) fun f => if f == 0 || f == bits (fun _ => true) p then none else lit r.1 fun w => some (w,f)
    else none

def checkTri (accept : List Nat → Bool) (g : Nat) (xs : List Nat) : Bool :=
  let ds := (trail xs).filterMap (flagged (colors g 8))
  ds.all fun u =>
    let ys := ds.filter fun v =>
      decide (u.1 ≤ v.1) && (u.1 &&& v.1) == 0 && (u.2 &&& v.2) != 0
    ys.all fun v => ys.all fun w =>
      if decide (v.1 ≤ w.1) && (v.1 &&& w.1) == 0 && (v.2 &&& w.2) != 0 &&
        (u.2 &&& v.2 &&& w.2) == 0 then accept (w.1 :: v.1 :: u.1 :: xs)
      else true

set_option maxHeartbeats 1800000 in
theorem checkTri_ok (hc : Critical C) (hn : C.card = 11) (h : Cut C F true x y z)
    (a : E ≃ F) (e : Equiv.Perm V) (he : ∀ b ∈ C, Small (b.map e.toEmbedding))
    (hxy : piece e x ≤ piece e y) (hyz : piece e y ≤ piece e z)
    {f : List Nat → Bool} (hf : checkTri f (packed a) (before (R a e) 8)) :
    f (piece e z :: piece e y :: piece e x :: before (R a e) 8) := by
  let p := colors (packed a) 8
  let A := fun b => ready p (touch a b)
  let L := before (R a e) 8
  have hmem (b d w : Block) (hb : Cut C F true b d w) :
      (piece e b,A b) ∈ (trail L).filterMap (flagged p) := by
    have h1 : pc 8 (touch a b) ≤ 3 := by
      rw [touch_pc]
      have := cap hc hn hb.points.1
      have := hb.degrees.1
      omega
    have h2 : A b ≠ 0 := by
      intro hz
      have hh : A b &&& A w ≠ 0 := pair_ready hc hb.swap a
      simp [hz] at hh
    have h3 : ready p (touch a b) ≠ bits (fun _ => true) p := by
      intro hz
      have ht : ready p (touch a b) &&& ready p (touch a d) &&& ready p (touch a w) = 0 :=
        triple_zero hc hb a
      rw [hz,ready,ready,bits_and] at ht
      simp only [Bool.true_and] at ht
      exact pair_ready hc hb a ht
    refine List.mem_filterMap.mpr ⟨_,newrow hc hn hb.points.2.2.2 a e he hb.points.1 hb.xn,?_⟩
    simp [flagged,lit_apply,h1,show ready p (touch a b) ≠ 0 from h2,A,h3]
  have hx := hmem _ _ _ h
  have hy := hmem _ _ _ h.swap
  have hz := hmem _ _ _ h.flip.swap
  have h1 : A x &&& A y ≠ 0 := pair_ready hc h.flip.swap a
  have h2 : A x &&& A z ≠ 0 := pair_ready hc h.swap a
  have h3 : A y &&& A z ≠ 0 := pair_ready hc h a
  have h4 : A x &&& A y &&& A z = 0 := triple_zero hc h a
  have h5 := piece_bit e (miss_ne h.xy)
  have h6 := piece_bit e (miss_ne h.xz)
  have h7 := piece_bit e h.yz
  rw [h.xy] at h5
  rw [h.xz] at h6
  rw [h.edge] at h7
  unfold checkTri at hf
  have hh := List.all_eq_true.mp hf _ hx
  have ht := List.all_eq_true.mp hh _ (List.mem_filter.mpr ⟨hy,by
    simp only [h5,decide_eq_true hxy,bne_iff_ne.mpr h1,Bool.and_self]⟩)
  have hw := List.all_eq_true.mp ht _ (List.mem_filter.mpr ⟨hz,by
    simp only [h6,decide_eq_true (hxy.trans hyz),bne_iff_ne.mpr h2,Bool.and_self]⟩)
  simpa only [decide_eq_true hyz,h7,bne_iff_ne.mpr h3,h4,beq_self_eq_true,Bool.and_self,if_true] using hw

end SmallCritical

/- Adding a path when no triangle exists -/

namespace SmallCritical
open Finset GSearch
open scoped Classical

def freeOn (g m : Nat) : Bool :=
  (List.range 8).all fun i => !m.testBit (7-i) ||
    ((g >>> (10*i)) &&& m &&& (2^(7-i)-1)) == 0

def degree (g : Nat) (i : E) :=
  pc 8 (word fun j => (i != j) && readPair g i j)
def sizeAt (g i : Nat) := degree g (Fin.ofNat 8 i)
def allowedRoot (g d : Nat) : Bool :=
  (List.range 8).all fun i => sizeAt g i == 0 || decide (d ≤ sizeAt g i + 2)

def own (m i : Nat) := if m.testBit (7-i) then 1 else 0
def allDegrees (g d p q r : Nat) : Bool :=
  (List.range 8).all fun i =>
    let z := sizeAt g i + own p i + own q i + own r i
    z == 0 || decide (d ≤ z ∧ z ≤ 5)

variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem free_ok (hs : F ⊆ C) (ht : ¬ Tri C) (a : E ≃ F) (hx : x ∈ C) :
    freeOn (packed a) (touch a x) := by
  apply List.all_eq_true.mpr
  intro i hi
  let I : E := ⟨i,List.mem_range.mp hi⟩
  by_cases h : (touch a x).testBit (7-i)
  · apply Bool.or_eq_true_iff.mpr
    right
    rw [beq_iff_eq]
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and,Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_two_pow_sub_one]
    by_cases hj : j < 7-i
    · let J : E := ⟨7-j,by omega⟩
      have e : 7-J.val=j := by unfold J;simp;omega
      have hne : I < J := by show i < 7-j;omega
      have hp : (packed a).testBit (10*i+j) = miss (a I).val (a J).val := by
        simpa only [idx,e,show I.val = i from rfl] using edgeBits a I J hne
      have hh : miss x (a I).val := by rw [← touch_bit _ x I];exact h
      have hg : (touch a x).testBit j = miss x (a J).val := by rw [← e,touch_bit]
      rw [hp,hg]
      have no : ¬(miss (a I).val (a J).val ∧ miss x (a J).val) := fun w =>
        ht ⟨x,hx,_,hs (a I).property,_,hs (a J).property,hh,w.2,w.1⟩
      simp [hj];exact fun hu => Bool.eq_false_iff.mpr (fun hv => no ⟨hu,hv⟩)
    · simp [hj]
  · simp [h]

set_option maxHeartbeats 1800000 in
theorem degree_eq (a : E ≃ F) (i : E) : degree (packed a) i = deg F (a i).val := by
  rw [← noNbr_eq,← graph_pc]
  unfold degree graph
  congr 2
  funext j
  by_cases hij : i = j
  · subst j;simp [miss_self]
  · simp [hij,readPair_eq a i j hij]

set_option maxHeartbeats 1800000 in
theorem sizeAt_eq (a : E ≃ F) (i : Nat) (hi : i < 8) :
    sizeAt (packed a) i = deg F (a ⟨i,hi⟩).val := by
  rw [sizeAt,degree_eq,show Fin.ofNat 8 i = ⟨i,hi⟩ by apply Fin.ext;exact Nat.mod_eq_of_lt hi]

set_option maxHeartbeats 1800000 in
theorem own_touch (a : E ≃ F) (x : Block) (i : E) :
    own (touch a x) i.val = if miss (a i).val x then 1 else 0 := by
  rw [own,touch_bit,miss_comm]

set_option maxHeartbeats 1800000 in
theorem Cut.deg_all (h : Cut C F t x y z) (a : E ≃ F) (i : E) :
    deg C (a i).val = deg F (a i).val + own (touch a x) i.val +
      own (touch a y) i.val + own (touch a z) i.val := by
  have h1 : x ∉ insert y (insert z F) := by simp [h.xn,miss_ne h.xy,miss_ne h.xz]
  have h2 : y ∉ insert z F := by simp [h.yn,h.yz]
  rw [h.part,deg_eq,deg_eq,sum_insert h1,sum_insert h2,sum_insert h.zn,
    own_touch,own_touch,own_touch]
  omega

set_option maxHeartbeats 1800000 in
theorem Cut.bounds (h : Cut C F false x y z) (a : E ≃ F) (i : E) :
    deg C (a i).val ≤ deg F (a i).val + 2 := by
  rw [h.deg_all a i,own_touch,own_touch,own_touch]
  have hx : ¬(miss (a i).val x ∧ miss (a i).val y) := fun b =>
    h.tf rfl ⟨_,h.points.2.2.2 (a i).property,_,h.points.1,_,h.points.2.1,b.1,b.2,h.xy⟩
  split_ifs <;> first | omega | exact (hx ⟨by assumption,by assumption⟩).elim

set_option maxHeartbeats 1800000 in
theorem root_ok (h : Cut C F false x y z) (a : E ≃ F) : allowedRoot (packed a) (deg C x) := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi := List.mem_range.mp hi
  let I : E := ⟨i,hi⟩
  rw [sizeAt_eq a i hi,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  by_cases hz : deg F (a I).val = 0
  · exact Or.inl hz
  · have hs := h.points.2.2.2
    have hu := deg_mono hs (a I).val
    exact Or.inr ((h.minimal rfl _ (hs (a I).property) (by omega)).trans (h.bounds a I))

set_option maxHeartbeats 1800000 in
theorem all_ok (hc : Critical C) (hn : C.card = 11) (h : Cut C F false x y z) (a : E ≃ F) :
    allDegrees (packed a) (deg C x) (touch a x) (touch a y) (touch a z) := by
  apply List.all_eq_true.mpr
  intro i hi
  have hi := List.mem_range.mp hi
  let I : E := ⟨i,hi⟩
  simp only [sizeAt_eq a i hi,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq]
  rw [← h.deg_all a I]
  by_cases hz : deg C (a I).val = 0
  · exact Or.inl hz
  · have hs := h.points.2.2.2 (a I).property
    exact Or.inr ⟨h.minimal rfl _ hs hz,cap hc hn hs⟩

set_option maxHeartbeats 1800000 in
theorem no_both (hs : F ⊆ C) (ht : ¬ Tri C) (a : E ≃ F)
    (hx : x ∈ C) (hy : y ∈ C) (h : miss x y) : touch a x &&& touch a y = 0 := by
  apply bit_ext (Nat.and_le_left.trans_lt (word_bound _)) (by decide)
  intro i
  have hn : ¬(miss x (a i).val ∧ miss y (a i).val) := fun q =>
    ht ⟨_,hx,_,hy,_,hs (a i).property,h,q.1,q.2⟩
  rw [Nat.testBit_and,word_bit _ i,touch_bit]
  simp;exact fun hu => Bool.eq_false_iff.mpr (fun hv => hn ⟨hu,hv⟩)

def viable (g : Nat) (r : Pair) : Bool :=
  lit r.2 fun m => decide (pc 8 m ≤ 4) && freeOn g m

def mate (d : Nat) (u v : Pair) :=
  (u.1 &&& v.1) == 0 && (u.2 &&& v.2) == 0 && decide (d ≤ pc 8 v.2 + 1)

def checkPath (accept : List Nat → Bool) (g : Nat) (xs : List Nat) : Bool :=
  let L := (trail xs).filter (viable g)
  L.all fun u =>
    lit (pc 8 u.2 + 2) fun d =>
    if decide (d ≤ 5) && allowedRoot g d then
      let Y := L.filter (mate d u)
      Y.all fun v => Y.all fun w =>
        let q := v.1 &&& w.1
        if decide (v.1 ≤ w.1) && q != 0 && room q && allDegrees g d u.2 v.2 w.2
        then accept (w.1 :: v.1 :: u.1 :: xs)
        else true
    else true

set_option maxHeartbeats 1800000 in
theorem checkPath_ok (hc : Critical C) (hn : C.card = 11) (h : Cut C F false x y z)
    (a : E ≃ F) (e : Equiv.Perm V) (he : ∀ b ∈ C, Small (b.map e.toEmbedding))
    (hyz : piece e y ≤ piece e z)
    {f : List Nat → Bool} (hf : checkPath f (packed a) (before (R a e) 8)) :
    f (piece e z :: piece e y :: piece e x :: before (R a e) 8) := by
  obtain ⟨hx,hy,hz,hs⟩ := h.points
  obtain ⟨h1,h2,h3⟩ := h.degrees
  simp at h2 h3
  have hu := cap hc hn hx
  have hv := cap hc hn hy
  have hw := cap hc hn hz
  let L := (trail (before (R a e) 8)).filter (viable (packed a))
  let r (u : Block) : Pair := (piece e u,touch a u)
  have hl (u : Block) (hp : u ∈ C) (ho : u ∉ F) (hd : deg F u ≤ 4) : r u ∈ L := by
    refine List.mem_filter.mpr ⟨newrow hc hn hs a e he hp ho,?_⟩
    simp only [viable,r,lit_apply,touch_pc,decide_eq_true hd,free_ok hs (h.tf rfl) a hp,Bool.and_self]
  have hm (u : Block) (hp : u ∈ C) (ho : u ∉ F) (hd : deg C u = deg F u + 1)
      (hc' : deg C u ≤ 5) (he' : miss x u) :
      r u ∈ L.filter (mate (deg C x) (r x)) := by
    refine List.mem_filter.mpr ⟨hl u hp ho (by omega),?_⟩
    have hh := piece_bit e (miss_ne he')
    rw [he'] at hh
    have hy' : deg C x ≤ deg F u + 1 := by rw [← hd];exact h.minimal rfl _ hp (by omega)
    simp only [mate,r,hh,no_both hs (h.tf rfl) a hx hp he',beq_self_eq_true,touch_pc,
      decide_eq_true hy',Bool.and_self]
  unfold checkPath at hf
  have ht := List.all_eq_true.mp hf _ (hl x hx h.xn (by omega))
  simp only [r,lit_apply,touch_pc,← h1,decide_eq_true hu,root_ok h a,Bool.and_self,if_true] at ht
  have hw' := List.all_eq_true.mp (List.all_eq_true.mp ht _ (hm y hy h.yn h2 hv h.xy)) _
    (hm z hz h.zn h3 hw h.xz)
  have hne := piece_bit e h.yz
  rw [h.edge] at hne
  have hv' : (piece e y &&& piece e z) != 0 := by simp only [bne, hne,Bool.not_false]
  simpa only [r,decide_eq_true hyz,hv',linear_room hc e hy hz h.yz,all_ok hc hn h a,
    Bool.and_self,if_true] using hw'

end SmallCritical

/- Validating and transporting the pattern witnesses -/

namespace SmallCritical
open GSearch Finset

def patterns : List Nat := [212604599916331985300485,203157538813809546327558,203252066555244729887759,203272798867800296879622,1015667462216242461694279,241148630501004373294343,392315086499035721252103,392406388304075012472071,241290710391842099330183,1620221490856611729652741,694637822925101185907847,250512643449426591896855,354627273412893404854919,241042561720378311338071,203122973414891736021319,203457320650811340781059,212565400572272268442887,392406348863416942492807,392264357952827663871239,240927269572115844589827,392167512572829974423683,212604599876473681098245,212565400593975792942215,212745223932880853956099,392266663809302907746631,1842916496301846440261959,203224417268271132801079,363939382418849751193731,363717986846478509828295,656636151965783504770115,354487731964770908126223,1842356066662581279929862,354627273412893400529223,212565365906502442579462,203122973467397425518871,1842326074941277005691207,203122973431380048444679,212565400550009305463943,1842328361643438047394119,1843280959447827695303431,241290710391842098207879,1469105832723218375539715,694415108333297561790551]
def omitted : Nat := 212565400593975792942215
def tgt (z : Nat) := [7,25,97] ++ (List.range 7).map (fun j => ((z >>> (12*j)) &&& 4095) ^^^ 7)
def target (z : Nat) := (tgt z).toFinset

def Covered (C : Space) : Prop :=
  ∃ (e : Equiv.Perm V) (S : Space), S ⊆ C ∧
    20 ≤ ∑ b ∈ S, (b.card * (b.card - 1) / 2 - 1) ∧
    ∃ z ∈ patterns, z ≠ omitted ∧ S.image (fun b => code (b.map e.toEmbedding)) = target z

def points (q i : Nat) := Fin.ofNat 13 ((q >>> (4*i)) &&& 15)
def perm (q : Nat) (i : V) := points q i.val
def push (q m : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if m.testBit k then push q m k ||| (1 <<< (points q k).val) else push q m k

def digits : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,q => (q &&& 4095) :: digits k (q >>> 12)

def valid (q : Nat) : Bool :=
  let k := q >>> 184
  let p := q >>> 132
  decide (∀ i j : V, perm p i = perm p j → i = j) &&
    match patterns[k]? with
    | none => false
    | some t => t != omitted && (tgt t).all (fun m => (digits 11 q).contains (push p m 13))

def forbidden (q : Nat) : Bool :=
  let s := (digits 6 q).toFinset
  decide (s.card = 6 ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x &&& y ≠ 0)

def accept (W B : List Nat) (xs : List Nat) : Bool :=
  W.any (fun q => xs == digits 11 q) ||
    B.any (fun q => (digits 6 q).all (fun x => xs.contains x))

set_option maxHeartbeats 1800000 in
theorem push_bit (q m k j : Nat) :
    (push q m k).testBit j ↔ ∃ i < k, m.testBit i ∧ (points q i).val = j := by
  induction k with
  | zero => simp [push]
  | succ k ih =>
    have h : (∃ i < k+1, m.testBit i ∧ (points q i).val = j) ↔
        (∃ i < k, m.testBit i ∧ (points q i).val = j) ∨ m.testBit k ∧ (points q k).val = j := by
      constructor
      · rintro ⟨i,hi,hh⟩
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
        · exact Or.inl ⟨i,hi,hh⟩
        · exact Or.inr hh
      · rintro (⟨i,hi,hh⟩|hh)
        · exact ⟨i,by omega,hh⟩
        · exact ⟨k,by omega,hh⟩
    rw [h,push]
    cases he : m.testBit k <;> simp [Nat.shiftLeft_eq,Nat.testBit_two_pow,ih]

set_option maxHeartbeats 1800000 in
theorem push_eq (q m : Nat) :
    push q m 13 = code ((decode12 m).image (perm q)) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Bool.eq_iff_iff,push_bit,testBit_code_nat]
  constructor
  · rintro ⟨i,hi,hm,hh⟩
    let I : V := ⟨i,hi⟩
    exact ⟨_,mem_image.mpr ⟨I,mem_filter.mpr ⟨mem_univ _,hm⟩,rfl⟩,hh⟩
  · rintro ⟨i,hi,hh⟩
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact ⟨u.val,u.isLt,(mem_filter.mp hu).2,hh⟩

set_option maxHeartbeats 1800000 in
theorem piece_inj (e : Equiv.Perm V) : Function.Injective (piece e) := by
  intro a b he
  exact map_injective _ (code_injective he)

variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem chosen (e : Equiv.Perm V) (L : Finset Nat)
    (h : ∀ m ∈ L, ∃ b ∈ C, piece e b = m) :
    ∃ S ⊆ C, S.card = L.card ∧ S.image (piece e) = L := by
  let S := C.filter fun b => piece e b ∈ L
  have he : S.image (piece e) = L := by
    ext m
    constructor
    · intro hm
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hm
      exact (mem_filter.mp hb).2
    · intro hm
      obtain ⟨b,hb,he⟩ := h m hm
      exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,he.symm ▸ hm⟩,he⟩
  exact ⟨S,filter_subset _ _,by rw [← he,card_image_of_injective _ (piece_inj e)],he⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem well_formed : patterns.all (fun t =>
    decide ((target t).card = 10 ∧ ∀ m ∈ target t, code (decode12 m) = m)) = true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem covered_of (hc : Critical C) (hn : C.card = 11) (e : Equiv.Perm V)
    (q : Nat) (hv : valid q) (hr : ∀ m ∈ digits 11 q, ∃ b ∈ C, piece e b = m) : Covered C := by
  unfold valid at hv
  obtain ⟨hp,hh⟩ := Bool.and_eq_true_iff.mp hv
  let u := q >>> 132
  have hi : Function.Injective (perm u) := fun _ _ h => of_decide_eq_true hp _ _ h
  let p := Equiv.ofBijective (perm u) (Finite.injective_iff_bijective.mp hi)
  cases hz : patterns[q >>> 184]? with
  | none => simp [hz] at hh
  | some z =>
    have hm : z ∈ patterns := List.mem_of_getElem? hz
    simp only [hz,Bool.and_eq_true,bne_iff_ne,List.all_eq_true,List.contains_iff_mem] at hh
    obtain ⟨ht,he⟩ := of_decide_eq_true (List.all_eq_true.mp well_formed z hm)
    have hs (m : Nat) (hm : m ∈ target z) :
        ∃ b ∈ C, piece (e.trans p.symm) b = m := by
      have hu := hh.2 m (List.mem_toFinset.mp hm)
      obtain ⟨b,hb,hb'⟩ := hr _ hu
      refine ⟨b,hb,?_⟩
      rw [push_eq] at hb'
      have eq : b.map e.toEmbedding = (decode12 m).image p := code_injective hb'
      have hy : b.map (e.trans p.symm).toEmbedding = decode12 m := by
        rw [show b.map (e.trans p.symm).toEmbedding = (b.map e.toEmbedding).map p.symm.toEmbedding
          from (map_map e.toEmbedding p.symm.toEmbedding b).symm,eq]
        ext i
        simp
      rw [piece,hy,he m hm]
    obtain ⟨S,hs',hsize,himg⟩ := chosen (e.trans p.symm) (target z) hs
    refine ⟨_,S,hs',?_,z,hm,hh.1,himg⟩
    have h2 : (∑ b ∈ S, (b.card * (b.card - 1) / 2 - 1)) = ∑ _ ∈ S, (2:Nat) := by
      apply sum_congr rfl
      intro i hi
      rw [triple hc hn (hs' hi)]
    rw [h2,sum_const,smul_eq_mul,hsize,ht]

set_option maxHeartbeats 1800000 in
theorem accepted (hc : Critical C) (hn : C.card = 11) (e : Equiv.Perm V)
    (W B : List Nat) (hw : W.all valid) (hb : B.all forbidden)
    (xs : List Nat) (hr : ∀ m ∈ xs, ∃ b ∈ C, piece e b = m)
    (ha : accept W B xs) : Covered C := by
  simp only [accept,Bool.or_eq_true,List.any_eq_true,beq_iff_eq,List.all_eq_true,List.contains_iff_mem] at ha
  rcases ha with ⟨q,hq,rfl⟩|⟨q,hq,hq'⟩
  · exact covered_of hc hn e q (List.all_eq_true.mp hw _ hq) hr
  have hv := List.all_eq_true.mp hb _ hq
  unfold forbidden at hv
  obtain ⟨hk,hp⟩ := of_decide_eq_true hv
  obtain ⟨K,hs,he,hm⟩ := chosen e (digits 6 q).toFinset
    (fun m hm => hr m (hq' m (List.mem_toFinset.mp hm)))
  exfalso
  apply hc.noSix
  refine ⟨K,hs,he.trans hk,?_⟩
  intro a ha b hb hne
  have hn' := hp (piece e a) (hm ▸ mem_image_of_mem _ ha) (piece e b)
    (hm ▸ mem_image_of_mem _ hb) ((piece_inj e).ne hne)
  rw [piece_eq,ne_eq,code_eq_zero] at hn'
  simpa [nonempty_iff_ne_empty] using hn'

end SmallCritical

/- Joining the graph and incidence checks -/

namespace SmallCritical
open GSearch Finset

structure Packet where
  tr : List Nat
  pa : List Nat
  ws : List Nat
  bad : List Nat

def batch (g : Nat) (f : List Nat → Bool) :=
  checkI f (rest (lower g) 0 8) [] 0 2047

def Packet.good (p : Packet) : Bool :=
  p.ws.all valid && p.bad.all forbidden &&
  p.tr.all (fun g => batch g (checkTri (accept p.ws p.bad) g)) &&
  p.pa.all (fun g => batch g (checkPath (accept p.ws p.bad) g))

variable {C F : Space} {x y z : Block} {t : Bool}

set_option maxHeartbeats 1800000 in
theorem pulled (a : E ≃ F) (e : Equiv.Perm V)
    (h : OrderedRows 8 (lower (packed a)) (R a e)) {f : List Nat → Bool}
    (hf : batch (packed a) f) : f (before (R a e) 8) :=
  rows_transfer h f 0 8 0 2047 rfl (by intro j hj l hl;omega)
    (fun j hj => by
      rw [show (2047:Nat)=2^11-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hj
      exact hj)
    h.budget (by simpa only [before_zero,batch] using hf)

set_option maxHeartbeats 1800000 in
theorem deliver (hc : Critical C) (hn : C.card = 11) (h : Cut C F t x y z) (a : E ≃ F)
    {p : Packet} (hp : p.good) (hg : packed a ∈ (if t then p.tr else p.pa)) : Covered C := by
  obtain ⟨hh,ha⟩ := Bool.and_eq_true_iff.mp hp
  obtain ⟨hw,ht⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hw,hb⟩ := Bool.and_eq_true_iff.mp hw
  obtain ⟨e,he,hm⟩ := matrix_normal hc hn h.points.2.2.2 a
  obtain ⟨u,v,w,hs,hvw,huv⟩ := h.arrange (piece e)
  refine accepted hc hn e p.ws p.bad hw hb
    (piece e w :: piece e v :: piece e u :: before (R a e) 8) ?_ ?_
  · intro m hmem
    simp only [List.mem_cons] at hmem
    obtain ⟨hu,hv,hw,hF⟩ := hs.points
    rcases hmem with rfl|rfl|rfl|hmem
    · exact ⟨_,hw,rfl⟩
    · exact ⟨_,hv,rfl⟩
    · exact ⟨_,hu,rfl⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
      have hi := List.mem_range.mp (List.mem_reverse.mp hi)
      exact ⟨_,hF (a ⟨i,hi⟩).property,(ext_bound (fun j => piece e (a j).val) hi).symm⟩
  · cases t
    · exact checkPath_ok hc hn hs a e he hvw (pulled a e hm
        (List.all_eq_true.mp ha _ hg))
    · exact checkTri_ok hc hn hs a e he (huv rfl) hvw (pulled a e hm
        (List.all_eq_true.mp ht _ hg))

end SmallCritical

namespace SmallCritical.Cert
open GSearch

theorem assemble {screens : List Screen} {packets : List Packet}
    (valid_screens : screens.all Screen.good = true)
    (valid_packets : packets.all Packet.good = true)
    (covers : screens.flatMap Screen.ds = profiles)
    (triangles : screens.flatMap Screen.tr = packets.flatMap Packet.tr)
    (paths : screens.flatMap Screen.pa = packets.flatMap Packet.pa)
    {C : Space} (hc : Critical C) (hn : C.card = 11) : Covered C := by
  obtain ⟨F,t,x,y,z,h⟩ := cut_exists hc hn
  obtain ⟨a,D,g⟩ := graph_normal hc hn h.points.2.2.2 (h.card hn) rfl
  have hD := profile_ok a g
  rw [← covers] at hD
  obtain ⟨s,hs,hds⟩ := List.mem_flatMap.mp hD
  have hu := selected hc h a g (List.all_eq_true.mp valid_screens _ hs) hds
  cases t
  · have hv : packed a ∈ screens.flatMap Screen.pa := List.mem_flatMap.mpr ⟨s,hs,hu⟩
    rw [paths] at hv
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hv
    exact deliver hc hn h a (List.all_eq_true.mp valid_packets _ hp) he
  · have hv : packed a ∈ screens.flatMap Screen.tr := List.mem_flatMap.mpr ⟨s,hs,hu⟩
    rw [triangles] at hv
    obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp hv
    exact deliver hc hn h a (List.all_eq_true.mp valid_packets _ hp) he

end SmallCritical.Cert

/- Graph certificates grouped by degree profile -/

namespace SmallCritical.Cert
open GSearch

def s0 : Screen :=
  ⟨[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,4],[0,0,0,0,0,0,1,1],[0,0,0,0,0,0,1,3],[0,0,0,0,0,0,1,5],[0,0,0,0,0,0,2,2],[0,0,0,0,0,0,2,4],[0,0,0,0,0,0,3,3],[0,0,0,0,0,0,3,5],[0,0,0,0,0,0,4,4],[0,0,0,0,0,0,5,5],[0,0,0,0,0,1,1,2],[0,0,0,0,0,1,1,4],[0,0,0,0,0,1,2,3],[0,0,0,0,0,1,2,5],[0,0,0,0,0,1,3,4],[0,0,0,0,0,1,4,5],[0,0,0,0,0,2,2,2],[0,0,0,0,0,2,2,4],[0,0,0,0,0,2,3,3],[0,0,0,0,0,2,3,5],[0,0,0,0,0,2,4,4],[0,0,0,0,0,2,5,5],[0,0,0,0,0,3,3,4],[0,0,0,0,0,3,4,5],[0,0,0,0,0,4,4,4],[0,0,0,0,0,4,5,5],[0,0,0,0,1,1,1,1],[0,0,0,0,1,1,1,3],[0,0,0,0,1,1,1,5],[0,0,0,0,1,1,2,2],[0,0,0,0,1,1,2,4],[0,0,0,0,1,1,3,3],[0,0,0,0,1,1,3,5],[0,0,0,0,1,1,4,4],[0,0,0,0,1,1,5,5],[0,0,0,0,1,2,2,3],[0,0,0,0,1,2,2,5],[0,0,0,0,1,2,3,4],[0,0,0,0,1,2,4,5],[0,0,0,0,1,3,3,3],[0,0,0,0,1,3,3,5],[0,0,0,0,1,3,4,4],[0,0,0,0,1,3,5,5],[0,0,0,0,1,4,4,5],[0,0,0,0,1,5,5,5],[0,0,0,0,2,2,2,2],[0,0,0,0,2,2,2,4],[0,0,0,0,2,2,3,3],[0,0,0,0,2,2,3,5],[0,0,0,0,2,2,4,4],[0,0,0,0,2,2,5,5],[0,0,0,0,2,3,3,4],[0,0,0,0,2,3,4,5],[0,0,0,0,2,4,4,4],[0,0,0,0,2,4,5,5],[0,0,0,0,3,3,3,3],[0,0,0,0,3,3,3,5],[0,0,0,0,3,3,4,4],[0,0,0,0,3,3,5,5],[0,0,0,0,3,4,4,5],[0,0,0,0,3,5,5,5],[0,0,0,0,4,4,4,4],[0,0,0,0,4,4,5,5],[0,0,0,0,5,5,5,5],[0,0,0,1,1,1,1,2],[0,0,0,1,1,1,1,4],[0,0,0,1,1,1,2,3],[0,0,0,1,1,1,2,5],[0,0,0,1,1,1,3,4],[0,0,0,1,1,1,4,5],[0,0,0,1,1,2,2,2],[0,0,0,1,1,2,2,4],[0,0,0,1,1,2,3,3],[0,0,0,1,1,2,3,5],[0,0,0,1,1,2,4,4],[0,0,0,1,1,2,5,5],[0,0,0,1,1,3,3,4],[0,0,0,1,1,3,4,5],[0,0,0,1,1,4,4,4],[0,0,0,1,1,4,5,5],[0,0,0,1,2,2,2,3],[0,0,0,1,2,2,2,5],[0,0,0,1,2,2,3,4],[0,0,0,1,2,2,4,5],[0,0,0,1,2,3,3,3],[0,0,0,1,2,3,3,5],[0,0,0,1,2,3,4,4],[0,0,0,1,2,3,5,5],[0,0,0,1,2,4,4,5],[0,0,0,1,2,5,5,5],[0,0,0,1,3,3,3,4],[0,0,0,1,3,3,4,5],[0,0,0,1,3,4,4,4],[0,0,0,1,3,4,5,5],[0,0,0,1,4,4,4,5],[0,0,0,1,4,5,5,5],[0,0,0,2,2,2,2,2],[0,0,0,2,2,2,2,4],[0,0,0,2,2,2,3,3],[0,0,0,2,2,2,3,5],[0,0,0,2,2,2,4,4],[0,0,0,2,2,2,5,5],[0,0,0,2,2,3,3,4],[0,0,0,2,2,3,4,5],[0,0,0,2,2,4,4,4],[0,0,0,2,2,4,5,5],[0,0,0,2,3,3,3,3],[0,0,0,2,3,3,3,5],[0,0,0,2,3,3,4,4],[0,0,0,2,3,3,5,5],[0,0,0,2,3,4,4,5],[0,0,0,2,3,5,5,5],[0,0,0,2,4,4,4,4],[0,0,0,2,4,4,5,5],[0,0,0,2,5,5,5,5],[0,0,0,3,3,3,3,4],[0,0,0,3,3,3,4,5],[0,0,0,3,3,4,4,4],[0,0,0,3,3,4,5,5],[0,0,0,3,4,4,4,5],[0,0,0,3,4,5,5,5],[0,0,0,4,4,4,4,4],[0,0,0,4,4,4,5,5],[0,0,0,4,5,5,5,5],[0,0,1,1,1,1,1,1],[0,0,1,1,1,1,1,3],[0,0,1,1,1,1,1,5],[0,0,1,1,1,1,2,2],[0,0,1,1,1,1,2,4],[0,0,1,1,1,1,3,3],[0,0,1,1,1,1,3,5],[0,0,1,1,1,1,4,4],[0,0,1,1,1,1,5,5],[0,0,1,1,1,2,2,3],[0,0,1,1,1,2,2,5],[0,0,1,1,1,2,3,4],[0,0,1,1,1,2,4,5],[0,0,1,1,1,3,3,3],[0,0,1,1,1,3,3,5],[0,0,1,1,1,3,4,4],[0,0,1,1,1,3,5,5],[0,0,1,1,1,4,4,5],[0,0,1,1,1,5,5,5],[0,0,1,1,2,2,2,2],[0,0,1,1,2,2,2,4],[0,0,1,1,2,2,3,3],[0,0,1,1,2,2,3,5],[0,0,1,1,2,2,4,4],[0,0,1,1,2,2,5,5],[0,0,1,1,2,3,3,4],[0,0,1,1,2,3,4,5],[0,0,1,1,2,4,4,4],[0,0,1,1,2,4,5,5],[0,0,1,1,3,3,3,3],[0,0,1,1,3,3,3,5],[0,0,1,1,3,3,4,4],[0,0,1,1,3,3,5,5],[0,0,1,1,3,4,4,5],[0,0,1,1,3,5,5,5],[0,0,1,1,4,4,4,4],[0,0,1,1,4,4,5,5],[0,0,1,1,5,5,5,5],[0,0,1,2,2,2,2,3],[0,0,1,2,2,2,2,5],[0,0,1,2,2,2,3,4],[0,0,1,2,2,2,4,5],[0,0,1,2,2,3,3,3],[0,0,1,2,2,3,3,5],[0,0,1,2,2,3,4,4],[0,0,1,2,2,3,5,5],[0,0,1,2,2,4,4,5],[0,0,1,2,2,5,5,5],[0,0,1,2,3,3,3,4],[0,0,1,2,3,3,4,5],[0,0,1,2,3,4,4,4],[0,0,1,2,3,4,5,5],[0,0,1,2,4,4,4,5],[0,0,1,2,4,5,5,5],[0,0,1,3,3,3,3,3],[0,0,1,3,3,3,3,5],[0,0,1,3,3,3,4,4],[0,0,1,3,3,3,5,5],[0,0,1,3,3,4,4,5],[0,0,1,3,3,5,5,5],[0,0,1,3,4,4,4,4],[0,0,1,3,4,4,5,5],[0,0,1,3,5,5,5,5],[0,0,1,4,4,4,4,5],[0,0,1,4,4,5,5,5],[0,0,1,5,5,5,5,5],[0,0,2,2,2,2,2,2],[0,0,2,2,2,2,2,4],[0,0,2,2,2,2,3,3],[0,0,2,2,2,2,3,5],[0,0,2,2,2,2,4,4],[0,0,2,2,2,2,5,5],[0,0,2,2,2,3,3,4],[0,0,2,2,2,3,4,5],[0,0,2,2,2,4,4,4],[0,0,2,2,2,4,5,5],[0,0,2,2,3,3,3,3],[0,0,2,2,3,3,3,5],[0,0,2,2,3,3,4,4],[0,0,2,2,3,3,5,5],[0,0,2,2,3,4,4,5],[0,0,2,2,3,5,5,5],[0,0,2,2,4,4,4,4],[0,0,2,2,4,4,5,5],[0,0,2,2,5,5,5,5],[0,0,2,3,3,3,3,4],[0,0,2,3,3,3,4,5],[0,0,2,3,3,4,4,4],[0,0,2,3,3,4,5,5],[0,0,2,3,4,4,4,5],[0,0,2,3,4,5,5,5],[0,0,2,4,4,4,4,4],[0,0,2,4,4,4,5,5],[0,0,2,4,5,5,5,5],[0,0,3,3,3,3,3,3],[0,0,3,3,3,3,3,5],[0,0,3,3,3,3,4,4],[0,0,3,3,3,3,5,5],[0,0,3,3,3,4,4,5],[0,0,3,3,3,5,5,5],[0,0,3,3,4,4,4,4],[0,0,3,3,4,4,5,5],[0,0,3,3,5,5,5,5],[0,0,3,4,4,4,4,5],[0,0,3,4,4,5,5,5],[0,0,3,5,5,5,5,5],[0,0,4,4,4,4,4,4],[0,0,4,4,4,4,5,5],[0,0,4,4,5,5,5,5],[0,0,5,5,5,5,5,5],[0,1,1,1,1,1,1,2],[0,1,1,1,1,1,1,4],[0,1,1,1,1,1,2,3],[0,1,1,1,1,1,2,5],[0,1,1,1,1,1,3,4],[0,1,1,1,1,1,4,5],[0,1,1,1,1,2,2,2],[0,1,1,1,1,2,2,4],[0,1,1,1,1,2,3,3],[0,1,1,1,1,2,3,5],[0,1,1,1,1,2,4,4],[0,1,1,1,1,2,5,5],[0,1,1,1,1,3,3,4],[0,1,1,1,1,3,4,5],[0,1,1,1,1,4,4,4],[0,1,1,1,1,4,5,5],[0,1,1,1,2,2,2,3],[0,1,1,1,2,2,2,5],[0,1,1,1,2,2,3,4],[0,1,1,1,2,2,4,5],[0,1,1,1,2,3,3,3],[0,1,1,1,2,3,3,5],[0,1,1,1,2,3,4,4],[0,1,1,1,2,3,5,5],[0,1,1,1,2,4,4,5],[0,1,1,1,2,5,5,5],[0,1,1,1,3,3,3,4],[0,1,1,1,3,3,4,5],[0,1,1,1,3,4,4,4],[0,1,1,1,3,4,5,5],[0,1,1,1,4,4,4,5],[0,1,1,1,4,5,5,5],[0,1,1,2,2,2,2,2],[0,1,1,2,2,2,2,4],[0,1,1,2,2,2,3,3],[0,1,1,2,2,2,3,5],[0,1,1,2,2,2,4,4],[0,1,1,2,2,2,5,5],[0,1,1,2,2,3,3,4],[0,1,1,2,2,3,4,5],[0,1,1,2,2,4,4,4],[0,1,1,2,2,4,5,5],[0,1,1,2,3,3,3,3],[0,1,1,2,3,3,3,5],[0,1,1,2,3,3,4,4],[0,1,1,2,3,3,5,5],[0,1,1,2,3,4,4,5],[0,1,1,2,3,5,5,5],[0,1,1,2,4,4,4,4],[0,1,1,2,4,4,5,5],[0,1,1,2,5,5,5,5],[0,1,1,3,3,3,3,4],[0,1,1,3,3,3,4,5],[0,1,1,3,3,4,4,4],[0,1,1,3,3,4,5,5],[0,1,1,3,4,4,4,5],[0,1,1,3,4,5,5,5],[0,1,1,4,4,4,4,4],[0,1,1,4,4,4,5,5],[0,1,1,4,5,5,5,5],[0,1,2,2,2,2,2,3],[0,1,2,2,2,2,2,5],[0,1,2,2,2,2,3,4],[0,1,2,2,2,2,4,5]],
   [(4410960834684,63),(2251806279260278,111),(2209787996282,95),(2258411915868254,123),(1109201577081,159)],
   [(1156306900925546496,65444),(1156299212917342208,65172),(1156306917014896640,65508),(1156299204335779840,65124),(2258397975019520,49060),(1128104309293056,61156),(2258396884516864,48996),(1156299212942475264,65188),(1152924807436730368,64404),(1152921507832274944,63972),(1156299211851956224,65252),(1131399631339520,61348),(1152925905887166464,64228),(2258397957226496,49044),(1131397467095040,61284),(1109177405440,59364),(1152924803145940992,64356),(2258411916886016,49124),(2252908995280896,60388),(1152924814957084672,64484),(1125905277657088,60900),(2251806257192960,48612),(4399138080768,40868),(1131397481760768,57252)],
   [(1156299204327374848,501),(1131397464981504,492),(1152924803141730304,500),(1091567616,474),(2258396883451904,428),(1152921507828072448,499),(1109175304192,483),(2251806256136192,427),(4410931412992,355),(1125899912085504,490)],
   [1156306900908769280,1156306901982511104,1156305802471931904,1156306901983559680,2258397958243328,1155179902565090304,1156305802471932928,1156306904129994752,1156306904131043328,1154054002659295232,1156306901984608256,1154052904221409280,3385399526293504,1156306904133140480,1154054002658248704,1156305802471933952,1156306901983561728,3385399524198400,1156306904131045376,1154052903147669504,1156304702961354752,1156302507157225472,1156302508230967296,1156302508232015872,1156302509305758720,1156302508233064448,1156302508232017920,1155178808422171648,1154054008026956800,1156306908424962048,1156306908426010624,1156306907352269824,1156306908428107776,1156306908426012672,1156302503940194304,1154048506176995328,1156300305990680576,3381001480830976,1156302506087677952,3381001481879552,1156302506088726528,1156306904134189056,1156306904135237632,1155176608329367552,1154050709495218176,1154050708423573504,1156302508237258752,1154055108617568256,1154055108618616832,1156306908432302080,1156302503937052672,3381001477689344,1156302506084536320,1154048505101160448,2252900401156096,1155174405008003072,1156300304914845696,3380999331254272,1156302503938101248,1127001568055296,1154048506174902272,1156306904131047424,1155178803054514176,1154054002659299328,1156306901984612352,1154052904221413376,1155176608325177344,1154050709492076544,1154050708419383296,1156302508233068544,1154055108613378048,1152922606270156800,1154050705200254976,1154050706273996800,1156302506087682048,1156299212917309440,1156300312428937216,1156300313502679040,1156300313503727616,1156300314576420864,1156300314577469440,1156300314577470464,1156300313504776192,1156300313503729664,3378809970624512,1156300314577471488,3378808897931264,1156300313504778240,1156305811061866496,1156305811061867520,1156305811061868544,1156304712623982592,1156304711551289344,1154049616421847040,1154049616422895616,1154049616422896640,1156302515747160064,1156302516820901888,1156302515748208640,1156302516821950464,1156301416236581888,1156302515748209664,1156302517895693312,1156302516822999040,1156302516824047616,1154049616422897664,1156302515748210688,1156302516821952512,1154048516912318464,1154054016616891392,1156300314580615168,1156300314577473536,1156300304921133056,1156300305994874880,1156304705117224960,1154049607840301056,1156302507165614080,1156302508239355904,1156302508240404480,3381001489219584,1156302506096066560,1156299212925698048,1156300314589003776,1156300304913801216,1156301404425428992,1156300304914849792,1155177703541841920,1156305802471940096,1156304705108844544,1156302508232024064,1155174405010104320,1154049604614889472,1156302503940202496,1154048506177003520,1156300305990688768,3381001480839168,1154050709495226368,1156300314580623360,1156299205409513472,1156300310289850368,1156300303855779840,1154049603553722368,1156302502879035392,1156302503952777216,1156302503953825792,3380999348027392,1156302503954874368,3380999348028416,1156302503954875392,3380999346980864,1156302503953827840,1152925902670135296,1154054001600233472,1154054002673975296,1154054002675023872,1154054002675024896,1154054002676072448,1154054002676073472,1156302507174002688,1156302503956971520,1156300312445714432,1156302515763937280,1156302515764985856,1156300304937910272,1156300304937911296,1156300306011652096,1156300306011653120,1156300304937912320,1155174408252294144,1154049607857078272,1154049607857079296,1156302507182391296,1156302508256133120,1156302508257181696,3381001505996800,1156302506112843776,1156302503937064960,3380999331266560,1156302503938113536,1154054002658263040,1154054002659311616,1156302507158290432,1156300312430002176,1156300312431050752,1156302515748225024,1154049607840317440,1156302502879051776,1154054001600249856,1156300304912777216,1156302503936032768,1154048506172833792,1156300305986519040,3381001476669440,1156302506083516416,3381001477718016,1156302506084564992,1154054002657230848,1154049607831945216,1154047413103656960,1154049616421879808,1154049616422928384,1156302503952809984,1154054002674008064],
   [1154054002659295232,1154054002658248704,1154054008026956800,1154048506176995328,3381001480830976,3381001477689344,1154048505101160448,2252900401156096,1155174405008003072,3380999331254272,1127001568055296,1154048506174902272,1155178803054514176,1154054002659299328,1152922606270156800,3378809970624512,1154049616421847040,1154049616422895616,1154049616422896640,1154049616422897664,1154048516912318464,1154049607840301056,3381001489219584,1155177703541841920,1155174405010104320,1154049604614889472,1154048506177003520,3381001480839168,1154049603553722368,3380999348027392,3380999348028416,1152925902670135296,1154054001600233472,1154054002673975296,1154054002676072448,1154054002676073472,1155174408252294144,1154049607857078272,1154049607857079296,3381001505996800,3380999331266560,1154054002658263040,1154054002659311616,1154049607840317440,1154054001600249856,1154048506172833792,3381001476669440,3381001477718016,1154054002657230848,1154049607831945216,1154047413103656960,1154049616421879808,1154049616422928384,1154054002674008064]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s0 : s0.good = true := by decide +kernel

def s1 : Screen :=
  ⟨[[0,1,2,2,2,3,3,3],[0,1,2,2,2,3,3,5],[0,1,2,2,2,3,4,4],[0,1,2,2,2,3,5,5],[0,1,2,2,2,4,4,5],[0,1,2,2,2,5,5,5],[0,1,2,2,3,3,3,4],[0,1,2,2,3,3,4,5],[0,1,2,2,3,4,4,4],[0,1,2,2,3,4,5,5],[0,1,2,2,4,4,4,5],[0,1,2,2,4,5,5,5],[0,1,2,3,3,3,3,3],[0,1,2,3,3,3,3,5],[0,1,2,3,3,3,4,4],[0,1,2,3,3,3,5,5],[0,1,2,3,3,4,4,5],[0,1,2,3,3,5,5,5],[0,1,2,3,4,4,4,4],[0,1,2,3,4,4,5,5],[0,1,2,3,5,5,5,5],[0,1,2,4,4,4,4,5],[0,1,2,4,4,5,5,5],[0,1,2,5,5,5,5,5],[0,1,3,3,3,3,3,4],[0,1,3,3,3,3,4,5],[0,1,3,3,3,4,4,4],[0,1,3,3,3,4,5,5],[0,1,3,3,4,4,4,5],[0,1,3,3,4,5,5,5],[0,1,3,4,4,4,4,4],[0,1,3,4,4,4,5,5],[0,1,3,4,5,5,5,5],[0,1,4,4,4,4,4,5],[0,1,4,4,4,5,5,5],[0,1,4,5,5,5,5,5],[0,2,2,2,2,2,2,2],[0,2,2,2,2,2,2,4],[0,2,2,2,2,2,3,3],[0,2,2,2,2,2,3,5],[0,2,2,2,2,2,4,4],[0,2,2,2,2,2,5,5],[0,2,2,2,2,3,3,4],[0,2,2,2,2,3,4,5],[0,2,2,2,2,4,4,4],[0,2,2,2,2,4,5,5],[0,2,2,2,3,3,3,3],[0,2,2,2,3,3,3,5],[0,2,2,2,3,3,4,4],[0,2,2,2,3,3,5,5],[0,2,2,2,3,4,4,5],[0,2,2,2,3,5,5,5],[0,2,2,2,4,4,4,4],[0,2,2,2,4,4,5,5],[0,2,2,2,5,5,5,5],[0,2,2,3,3,3,3,4]],
   [(4410960834684,63)],
   [(1152924807436730368,64404),(1152921507832274944,63972),(1156306900925546496,65444),(1156299212917342208,65172),(1156299204335779840,65124),(2252905777201152,48868),(1125905277657088,60900),(2258397975019520,49060),(2258397957226496,49044),(4399122362368,58852),(1152924803158511616,63396),(1125902059577344,47588),(1152925905887166464,64228),(1128104309293056,61156),(2258396884516864,48996),(1125905283942400,57060),(1152921507836465152,63204),(1131397481760768,57252),(1156299204344160256,64932),(1152925915541405696,45028),(2203319305216,31636),(1131399612497920,61332),(1152924803145940992,64356),(1128109672759296,48100),(2252908995280896,60388),(2252905767796736,60308),(1128098946924544,61012),(1125908498909184,56980),(1152921507832303616,42900),(1101677989888,59300),(2258396900230144,32676),(1131397467095040,61284),(1152921513199931392,42980),(2251808428786688,32420),(2200101201920,55780),(2251800895833088,32356)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1152921507828072448,499),(1125899912085504,490),(1082368,465),(1099521064960,482),(1125905275551744,491),(2258396883451904,428),(2131968,401),(16826368,209),(1125899906847744,489),(4398046523392,353),(1073759232,473)],
   [3385399526294528,3385399526296576,3381001481880576,3381001481881600,1156302506088728576,1156306904135239680,1155176608329368576,1154050708423574528,1156302508237259776,1155176608329369600,1154050708423575552,1155181008523363328,1154055108617569280,1154055108618618880,3381001479786496,1156302506086633472,3381001479787520,3385399526297600,1156306904133144576,3385399526298624,1154055108614426624,1156306908428111872,1154050706275045376,1156302506088730624,2255101575042048,1155176606181889024,1129201669246976,1154050706276093952,1129201668200448,1154050706275047424,3381001481885696,1156302506088732672,1155181004228400128,1154055104322605056,1154055104321558528,1156306904135243776,1152924808516734976,1152924808515688448,1155176608329373696,1154050708423579648,1152929208711778304,3381012217202688,1156302516824049664,1156305804627805184,1156304705117225984,1156304705116178432,1155179906868446208,1154054008035345408,3381001489220608,1156302506096067584,1156301413026890752,1156300314589004800,1156304705109893120,3383200503048192,1156304705109895168,1155176608329375744,1155176608329376768,3381001479794688,1156302506086641664,1156303605604558848,1156301408728784896,1156301408728785920,3378802463879168,1155174409311367168,1154048510478266368,1156299214001549312,1156302503956972544,1156302503956973568,3380999348031488,1155178803071291392,1154054002676076544,1156302515764986880,1156302515764987904,1156302507182392320,1156302508256134144,1154054008052122624,3381001505997824,1156302506112844800,1156300306011656192,1156302515750322176,1154054008035361792,3381001489235968,3381001477719040,3381001477720064,1156302506084567040,3381001480863744,1156302506087710720,3381001477722112,1156302506084569088,3378809970657280,1154049616422930432,3381001480871936,1156302503937097728,3380999331299328,1156302503938146304,1154054002658295808,1154054002659344384,1154049607840350208],
   [3381001479786496,2255101575042048,1129201669246976,1154054008035345408,3381001489220608,3381001479794688,3378802463879168,1155174409311367168,1154048510478266368,3380999348031488,1155178803071291392,1154054002676076544,1154054008052122624,3381001505997824,1154054008035361792,3381001489235968,3381001477720064,3381001480863744,3381001477722112,3378809970657280,1154049616422930432,3381001480871936,3380999331299328,1154054002658295808,1154054002659344384,1154049607840350208]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s1 : s1.good = true := by decide +kernel

def s2 : Screen :=
  ⟨[[0,2,2,3,3,3,4,5],[0,2,2,3,3,4,4,4],[0,2,2,3,3,4,5,5],[0,2,2,3,4,4,4,5],[0,2,2,3,4,5,5,5],[0,2,2,4,4,4,4,4],[0,2,2,4,4,4,5,5],[0,2,2,4,5,5,5,5],[0,2,3,3,3,3,3,3],[0,2,3,3,3,3,3,5],[0,2,3,3,3,3,4,4],[0,2,3,3,3,3,5,5],[0,2,3,3,3,4,4,5],[0,2,3,3,3,5,5,5],[0,2,3,3,4,4,4,4],[0,2,3,3,4,4,5,5],[0,2,3,3,5,5,5,5],[0,2,3,4,4,4,4,5],[0,2,3,4,4,5,5,5],[0,2,3,5,5,5,5,5],[0,2,4,4,4,4,4,4],[0,2,4,4,4,4,5,5],[0,2,4,4,5,5,5,5],[0,2,5,5,5,5,5,5],[0,3,3,3,3,3,3,4],[0,3,3,3,3,3,4,5],[0,3,3,3,3,4,4,4],[0,3,3,3,3,4,5,5],[0,3,3,3,4,4,4,5],[0,3,3,3,4,5,5,5],[0,3,3,4,4,4,4,4],[0,3,3,4,4,4,5,5],[0,3,3,4,5,5,5,5],[0,3,4,4,4,4,4,5],[0,3,4,4,4,5,5,5],[0,3,4,5,5,5,5,5],[0,4,4,4,4,4,4,4],[0,4,4,4,4,4,5,5],[0,4,4,4,5,5,5,5],[0,4,5,5,5,5,5,5],[1,1,1,1,1,1,1,1],[1,1,1,1,1,1,1,3],[1,1,1,1,1,1,1,5],[1,1,1,1,1,1,2,2],[1,1,1,1,1,1,2,4],[1,1,1,1,1,1,3,3],[1,1,1,1,1,1,3,5],[1,1,1,1,1,1,4,4],[1,1,1,1,1,1,5,5],[1,1,1,1,1,2,2,3],[1,1,1,1,1,2,2,5],[1,1,1,1,1,2,3,4],[1,1,1,1,1,2,4,5],[1,1,1,1,1,3,3,3],[1,1,1,1,1,3,3,5],[1,1,1,1,1,3,4,4],[1,1,1,1,1,3,5,5],[1,1,1,1,1,4,4,5],[1,1,1,1,1,5,5,5]],
   [(4410960834684,63),(2258411947294782,125),(2209787996282,95)],
   [(1152924807436730368,64404),(2258396884516864,48996),(1156299204335779840,65124),(1125905277657088,60900),(1152924803158511616,63396),(1152921507832274944,63972),(1131399612497920,61332),(1109179500544,56292),(1131397467095040,61284),(2251806264525824,32484),(2258396900230144,32676),(2252908989022208,48788),(1152921513199931392,42980),(4410932463616,40932),(1152921508910205952,24292),(2200101209088,31588),(1152924803145940992,64356),(2258397975019520,49060),(1125902059577344,47588),(1152921507836465152,63204),(1101663305792,59280),(2203328709632,28388),(2203319305216,31636),(1152925905874616320,44948),(2209761726464,47076),(1152921513221950464,24228),(1152925902670135360,64080),(1128098946875456,61008),(2252899342090304,48720)],
   [(1156299204327374848,501),(1131397464981504,492),(1152924803141730304,500),(1125905275551744,491),(1073759232,473),(1125899912085504,490),(1152921507828072448,499),(1082368,465),(1152921504606850048,497)],
   [3385403821263872,1154055108614428672,1152929208711779328,1152929208709683200,1154055108618622976,7704104934400,1152929208711781376,1154048505100109828,2252900400105476,1155174405006952452,1156300304913795076,1127000494311428,1154048505101158404,3378800307996676,1156300304914843652,1152922605194317828,1155174405008003076,1154048506174902276,3381012217203712,3381001505999872,1156302506112846848,1156302515750323200,3381001489268736,1156300304913793088,1154048505101156416,1156300304914841664,1127001568051264,1154048506174898240,1155174405010096192,1154048504042094656],
   [7704104934400,1154048505100109828,2252900400105476,1155174405006952452,1127000494311428,1154048505101158404,3378800307996676,1152922605194317828,1155174405008003076,1154048506174902276,3381001505999872,3381001489268736,1154048505101156416,1127001568051264,1154048506174898240,1155174405010096192,1154048506176995392,1154048504042094656,1154049603553722432,1152925902670135360]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s2 : s2.good = true := by decide +kernel

def s3 : Screen :=
  ⟨[[1,1,1,1,2,2,2,2],[1,1,1,1,2,2,2,4],[1,1,1,1,2,2,3,3],[1,1,1,1,2,2,3,5],[1,1,1,1,2,2,4,4],[1,1,1,1,2,2,5,5],[1,1,1,1,2,3,3,4],[1,1,1,1,2,3,4,5],[1,1,1,1,2,4,4,4],[1,1,1,1,2,4,5,5],[1,1,1,1,3,3,3,3],[1,1,1,1,3,3,3,5],[1,1,1,1,3,3,4,4],[1,1,1,1,3,3,5,5],[1,1,1,1,3,4,4,5],[1,1,1,1,3,5,5,5],[1,1,1,1,4,4,4,4],[1,1,1,1,4,4,5,5],[1,1,1,1,5,5,5,5],[1,1,1,2,2,2,2,3],[1,1,1,2,2,2,2,5],[1,1,1,2,2,2,3,4],[1,1,1,2,2,2,4,5],[1,1,1,2,2,3,3,3],[1,1,1,2,2,3,3,5],[1,1,1,2,2,3,4,4],[1,1,1,2,2,3,5,5],[1,1,1,2,2,4,4,5],[1,1,1,2,2,5,5,5],[1,1,1,2,3,3,3,4],[1,1,1,2,3,3,4,5],[1,1,1,2,3,4,4,4],[1,1,1,2,3,4,5,5],[1,1,1,2,4,4,4,5],[1,1,1,2,4,5,5,5],[1,1,1,3,3,3,3,3],[1,1,1,3,3,3,3,5],[1,1,1,3,3,3,4,4],[1,1,1,3,3,3,5,5],[1,1,1,3,3,4,4,5],[1,1,1,3,3,5,5,5],[1,1,1,3,4,4,4,4],[1,1,1,3,4,4,5,5],[1,1,1,3,5,5,5,5],[1,1,1,4,4,4,4,5],[1,1,1,4,4,5,5,5],[1,1,1,5,5,5,5,5],[1,1,2,2,2,2,2,2],[1,1,2,2,2,2,2,4]],
   [(4410960834684,63)],
   [(1075843080,58596),(2258396884500496,48932),(1156299204327383056,64804),(1156299212917309504,65168),(1128098946875456,61008),(8590985220,37860),(2258397957193792,49040),(1099513729040,59172),(2148536328,46308),(1131397464983568,57124),(1156299204335763520,64912),(1152921504611049488,63780),(1109177401348,58340),(2251806257184776,48356),(1152921507832266760,63716),(1156299204335779840,65124),(4410932461570,36836),(2200101191744,46992),(1152924807436697664,64400),(1128098930114592,60996),(1156299212917309472,65156),(2251799814742032,48420),(1152924803141734416,63268),(1156306900908769296,65316),(2209761722372,46052),(1152921508910202944,63888),(4399122350144,40848),(1131397467078720,57232),(2203319271488,31632),(4398047561744,40740),(1152924803145924624,64292),(4296017928,40164),(1131411423625218,53220),(2258411915837441,16356),(1156299212942475264,65188),(2258396900229121,16292),(2203318223904,31620)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(2258396883451904,428),(2251806256136192,427),(1109175304192,483),(2209760673792,419),(1152921507828072448,499),(1125905275551744,491),(1091567616,474)],
   [2258397958243329,1155179902565090305,1154054002658247682,2258397958243330,1155179902565090306,1156305802471932930,3385399524197378,1154052903146620930,1156304702960306178,1132498051401730,1154054002658248706,3385397376714754,1156306901983561730,1131398540822530,1154052903147669506,3381004698911746,1156302509305758722,3381003625170946,1156302508232017922,1155178808422171649,1154054008026956801,1156305807840642049,1155178808422171650,1154054008026956802,1156306907352269826,1155178807348430850,1156306906278529026,1154052908515330050,1154052907442636802,3381001477686276,3380999330203652,1156302503937050628,3381001477687300,1156302506084534276,1155179902565090308,1155178803053463556,1154054002658248708,1156305802471933956,1156306901983561732,3385399524198404,1156306904131045380,1154052903147669508,1156304702961354756,1155176608325174276,1154050709492073476,1156302509305758724,1154050708418332676,2255103718328324,1155176608325175300,1156302508232017924,1129204885227524,1154050709492074500,1129203812534276,1154050708419381252,1155181008519169028,1155181006371686404,1152927008608487428,1154055107538585604,1154055108612327428,1156306908426012676,1152927007535794180,1154055106465892356,1155176604030210052,1154050706270851076,1156302506084536324,1154050704124416004,1156302503938101252,1129201665052676,1154050706271899652,1154055104318410756,1152924808512540676,1152924806367154180,3379909482251265,1156301414089098241,3378809970623490,1156300314577470466,3378808896882690,1156300313503729666,1156305812135609345,1156305811061867522,1156304712623981570,1156304711550240770,1154049616422896641,2254011722892289,1155175516329739265,1156301416236581889,1154049616422896642,1156301416236581890,1156302515748209666,3381013288846338,1156302517895693314,1154048516911269890,1156300316724955138,3381012215105538,1156302516821952514,1155179914376250369,1154054016616891393,1156300314577470468,1154048516912318468,1154048514764836868,1156301404425421832,1156300304913795080,3379899818575880,1156301404425422856,3378800307996680,1156300304914843656,1155177703541834760,1156305802471932936,1156305804619416584,1155177703541835784,1156305802471933960,1156304705107789832,1154051803636041736,1156304702961354760,1155179906860057608,1154054008026956808,1155174405006954504,1154049604611739656,1156301404425424904,1156302503937052680,1127001568055304,1154048506174902280,1154052904221413384,1155176608325177352,1152922606270156808,1154050705200254984,1156301416236581896,1156301413015359496,1156299205402173448,1156299205403222024,1156301408720396296,1154047406665375752,1156300305990688776,1155174408252294145,1154049607857079297,3381000403944464,1156302505010791440,3380999330203664,1156302503937050640,1154054002658247696,1154054003731989520,1156302507158275088,1156302507158276112,1154054002659299344,1156300312429986832,1156301411941614608,1156300312429987856,1155177711058027536,1156302515748209680,1156302515748210704,1154049607832969232,3381001480839184,1156302502863323152,1154054001584521232,1154054002673976352,1154049616421879840,1156302503937048640,3381001477685312,1156302506084532288,3380999331250240,1156302503938097216,1154054002658246720],
   [1154054002658247682,1132498051401730,1154054002658248706,1154054008026956801,1154054008026956802,1155178807348430850,3381001477686276,3380999330203652,3381001477687300,1155178803053463556,1154054002658248708,2255103718328324,1129204885227524,1152927008608487428,1152927007535794180,1129201665052676,3378809970623490,1154049616422896641,2254011722892289,1155175516329739265,1154049616422896642,1154048516911269890,3378809970624516,1155174416818112516,1154049616422897668,1154048516912318468,1154048514764836868,3379899818575880,3378800307996680,1155177703541834760,1155177703541835784,1154051803636041736,1154054008026956808,1155174405006954504,1154049604611739656,3381001477689352,1154048505101160456,2252900401156104,1155174405008003080,1128100005941256,1154049604612788232,3380999331254280,1127001568055304,1154048506174902280,1152925903729201160,1155178803054514184,1154054002659299336,1152922606270156808,1154047406665375752,1155174408252294145,1154049607857079297,3381000403944464,3380999330203664,1154054002658247696,1154054003731989520,1154054002658248720,3380999331254288,1155178803054514192,1154054002659299344,1155177711058027536,1155177703541841936,1155174408228184080,1154049607832969232,1155174405010104336,1154049604614889488,1154048506177003536,3381001480839184,1154054001584521232,1154049616422896672,1154054002673976352,1154054002658263072,1154049607840317472,1154054001600249888,1154049616421879840,3381001477685312,3380999331250240,1154054002658246720,1154054002659295296,3381001480831040,1154049616422895680,1154049607840301120,1154054001600233536,1154054002673975360,1154049607857078336]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s3 : s3.good = true := by decide +kernel

def s4 : Screen :=
  ⟨[[1,1,2,2,2,2,3,3],[1,1,2,2,2,2,3,5],[1,1,2,2,2,2,4,4],[1,1,2,2,2,2,5,5],[1,1,2,2,2,3,3,4],[1,1,2,2,2,3,4,5],[1,1,2,2,2,4,4,4],[1,1,2,2,2,4,5,5],[1,1,2,2,3,3,3,3],[1,1,2,2,3,3,3,5],[1,1,2,2,3,3,4,4],[1,1,2,2,3,3,5,5]],
   [(4410960834684,63)],
   [(1152924807436697632,64388),(1075843080,58596),(1156299212917309472,65156),(4398063289346,20388),(4303356930,20196),(1152921507832266760,63716),(1131397481760768,57252),(1128098930114592,60996),(1128098946875456,61008),(1152924803158507524,62372),(2258396900230144,32676),(2200101191744,46992),(4399138080768,40868),(1131399612465184,61316),(1125905283942400,57060),(1131399631339520,61348),(1156299204335763520,64912),(2200097001504,46980),(1156299204344152072,64676),(1125908496779296,56964),(1125902054334496,60804),(1125905277648904,60644),(1152925905887166464,64228),(2252905777201152,48868),(4399122350144,40848),(2199040033796,29604),(1099528407044,54180),(4400193995808,28548),(1125902059569160,47332),(1103816032258,36580),(8594129922,19428),(8615101442,20132),(4399120255008,40836),(2252899325329440,48708),(2203339194369,15268),(2155873284,29412),(1152924803158511616,63396),(2148536328,46308),(2251800893718536,59620),(1109179498498,52196),(1077938184,55524)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1091567616,474),(1152921507828072448,499),(1125899912085504,490),(1125905275551744,491),(2258396883451904,428),(2251806256136192,427),(2251799819976704,426),(1109175304192,483),(1099521064960,482)],
   [3385399526294530,3381001482929153,3381001481880578,2255103723570177,1155176608330417153,1154050709497316353,1155176608329368578,1154050708423574530,1156302508237259778,1154050708422526978,1156302508236212226,1152927008613729281,3381001479783428,2255101575037956,1155176606181884932,1129201669243908,1154050706276090884,1129201668196356,1154050706275043332,3381001481881604,1156302506088728580,1152924808516731908,1152924808515684356,1155176608329369604,1154050708423575556,1129201666101252,1154050706272948228,3381001479786500,1156302506086633476,1152924806368202756,1154050706276093956,3384300020958210,1156305804627805186,3383200510379010,1156304705117225986,3383200509331458,1156304705116178434,1155179906868446209,1154054008035345409,3381001489220609,3381001489220610,1156302506096067586,1156303612048049154,1156303612047001602,1156301413026890753,1156300314589004801,3383200503040008,1156304705109886984,1155176608329368584,1156303605604550664,1156301408728777736,1154048510478258184,1156303605598265352,1154048510474067976,3380999348028417,3380999346979842,3380999348028418,1156302503954875394,3380999346980866,1156302503953827842,1154054002676073473,3381000423867393,1156302505030714369,1156302503956972546,1155178804147127297,1154054003751912449,1155178803071288324,1156300306011653121,1156300304937911298,3378801404806146,1156300306011653122,3378800331065346,1156300304937912322,1156301407670764545,1156302507182392321,1154048508345452546,3381001477686304,3381001477687328,1156302506084534304,3381001480832032,1156302506087679008,1156302503952778272,3380999345932320,1156302503952779296,3381001476669472,1156302506083516448,3381001479782464,1156302506086629440],
   [1152927008613729281,3381001479783428,2255101575037956,1129201669243908,1129201666101252,3381001479786500,1154054008035345409,1154054008035345410,1155178807357867010,3381001489220609,3381001489220610,3381001479786504,1132500200984584,1129201669246984,3378802463870984,1155174409311358984,1154048510478258184,1154048510474067976,3380999348028417,3380999348028418,1154054002676073473,1132498069226498,1154054002676073474,3381000423867393,1155178804147127297,1154054003751912449,3380999348028420,1155178803071288324,1154054002676073476,3378801404806146,3378800331065346,1155174408252294146,1154049607857079298,1154048508345452546,3380999348031496,1155178803071291400,1154054002676076552,3381001477686304,3381001477687328,1154054008026956832,3381001480832032,3381001477689376,3378809970624544,1154049616422897696,1154048516912318496,3381001480839200,3380999345932320,1154054002673977376,3380999331266592,1154054002659311648,3381001476669472,3381001479782464,3381001489219648,3380999348027456,1154054002676072512]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s4 : s4.good = true := by decide +kernel

def s5 : Screen :=
  ⟨[[1,1,2,2,3,4,4,5],[1,1,2,2,3,5,5,5],[1,1,2,2,4,4,4,4],[1,1,2,2,4,4,5,5],[1,1,2,2,5,5,5,5],[1,1,2,3,3,3,3,4],[1,1,2,3,3,3,4,5],[1,1,2,3,3,4,4,4],[1,1,2,3,3,4,5,5],[1,1,2,3,4,4,4,5],[1,1,2,3,4,5,5,5],[1,1,2,4,4,4,4,4],[1,1,2,4,4,4,5,5],[1,1,2,4,5,5,5,5],[1,1,3,3,3,3,3,3],[1,1,3,3,3,3,3,5],[1,1,3,3,3,3,4,4],[1,1,3,3,3,3,5,5]],
   [],
   [(1156306900925546496,65444),(1152924807436697632,64388),(1156299204335763472,65060),(2251806264525824,32484),(1131397467078672,61220),(1152921504611049488,63780),(8590985220,37860),(1152921507828076552,62692),(1131399612465184,61316),(2258396900230144,32676),(1152924807436697664,64400),(1152924803158507524,62372),(1125905283940354,52964),(1152925905887166464,64228),(1152921507836461060,62180),(1152921507832266760,63716),(1109177401348,58340),(2258397975019520,49060),(1125905277648904,60644),(1156299212942475264,65188),(1152925915541405696,45028),(4398063289346,20388),(1156299212917309472,65156),(1103816034304,40676),(1101663305792,59280),(2258396884500496,48932),(2251799814742032,48420),(2252908995280896,60388),(1128098930114592,60996),(1128109672759296,48100),(1152921513199931392,42980),(2199033742340,25316),(4399138080768,40868),(1075843080,58596),(2203318223904,31620),(2251799822074896,32292),(1128104298807328,48004),(4410933511168,28644),(4400212869121,12196),(1125908502022144,39908)],
   [(1156299204327374848,501),(1131397464981504,492),(1152924803141730304,500),(2251806256136192,427),(1109175304192,483),(1152921507828072448,499),(4410931412992,355),(1099521064960,482),(2258396883451904,428),(2199033741312,418),(1125899912085504,490)],
   [3385403821261826,1155181006376928257,1154055107543827457,1155181008523363330,1154055108617569282,1154055108616521730,3385399526294532,1133604007577604,1154055108614424580,1155181004228396036,1154055104322601988,1154055104321554436,1156306904135239684,1152929208709679108,1154055104319459332,1156306904133144580,1152929208707584004,3381013290943489,3381012217201666,1156302515766035457,1156302515764986882,1154054008051074049,1154054008052122625,3381001505997825,3381001505997826,1156302506112844802,1156302515750306832,1154054008035345424],
   [1154054008051074049,1154054008052122625,1154054008052122626,1155178807374644226,3381001505997825,3381001505997826,1154054008035345424,3381001489220624,3381001489236000,3381001505996864]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s5 : s5.good = true := by decide +kernel

def s6 : Screen :=
  ⟨[[1,1,3,3,3,4,4,5],[1,1,3,3,3,5,5,5],[1,1,3,3,4,4,4,4],[1,1,3,3,4,4,5,5],[1,1,3,3,5,5,5,5],[1,1,3,4,4,4,4,5],[1,1,3,4,4,5,5,5],[1,1,3,5,5,5,5,5],[1,1,4,4,4,4,4,4],[1,1,4,4,4,4,5,5],[1,1,4,4,5,5,5,5],[1,1,5,5,5,5,5,5],[1,2,2,2,2,2,2,3],[1,2,2,2,2,2,2,5],[1,2,2,2,2,2,3,4],[1,2,2,2,2,2,4,5],[1,2,2,2,2,3,3,3],[1,2,2,2,2,3,3,5],[1,2,2,2,2,3,4,4],[1,2,2,2,2,3,5,5],[1,2,2,2,2,4,4,5],[1,2,2,2,2,5,5,5]],
   [],
   [(1156306900925546496,65444),(1152924807436730368,64404),(2200101191744,46992),(1156299212917342208,65172),(1152924807436697632,64388),(1128098946875456,61008),(1128104309293056,61156),(1101659144196,58260),(1152921507832266760,63716),(1152924803158507524,62372),(1128098935341072,47908),(2203319305216,31636),(2252899342090304,48720),(1152924807457669120,64420),(1103806627842,52116),(2200097030148,45972),(2258396900230144,32676),(2258396884516864,48996),(1156299204335779840,65124),(1131399631339520,61348),(2252908989022208,48788),(1128109672759296,48100),(1109179498498,52196),(1131397467095040,61284),(1103808727040,56212),(1152921507832303616,42900),(1152924803145940992,64356),(8590985220,37860),(2251808403652609,16020),(2203318255617,15252),(2251799822090241,15972),(2199040081921,11860),(2252905777201152,48868),(1131397481760768,57252),(1152921507836465152,63204),(2252905767796736,60308),(2203319271488,31632),(1156299204344152128,65104),(2251808404702208,32404),(4398048624641,12132),(4399120285698,36756),(1099513741316,58212)],
   [(1152924803141730304,500),(1156299204327374848,501),(1082368,465),(1131397464981504,492),(1125899912085504,490),(2131968,401),(2258396883451904,428),(1091567616,474),(1125905275551744,491),(1125899906847744,489),(1109175304192,483),(16826368,209)],
   [2259503918613505,3381001479787522,2255101575042049,1129201668200449,3381001481885697,2255101575042050,1155176606181889026,1129201668200450,1154050706275047426,1152924808515688449,1155176608329373697,1154050708423579649,1152924808515688450,3381001479785476,1152929208711775236,1154055108618618884,1129201666102276,3381001479787524,1129201666103300,1154050706272950276,1152924806368203780,1155176606181889028,3301761357828,1152924806368204804,1154050706275047428,1156302506088732676,3381001477720065,3381001477719042,3381001477722113,3381001477722114,1156302506084569090,3380999331299329,1156302503938146305,3380999330250754,1156302503937097730,1154054002658295809,3381001479783488,3381001479786560,1156302506086633536,3381001477718080,1156302506084565056],
   [2255101575042049,2255101575042050,3381001479785476,1129201666103300,3301761357828,3381001477720065,1155178807348463618,3381001477722113,3381001477722114,3381001477720068,2255103718361092,1129204885260292,1152927008608520196,1129201665085444,3378809970657281,1154049616422930433,1154048516911302658,3378809970657284,1155174416818145284,1154049616422930436,1154048514764869636,3380999331299329,3380999330250754,1154054002658295809,1154054002659344385,1154054002658295810,3380999331299332,1155178803054559236,1154054002659344388,1155177703549222913,1155174408235565057,1154049607840350209,3381001479783488,3381001479786560,1129201669247040,3380999348028480,1154054002676073536,3380999348031552,1155178803071291456,1154054002676076608,1155174408252294208,1154049607857079360,3381001477718080,3381001480863808,1154049616422928448,1154054002674008128]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s6 : s6.good = true := by decide +kernel

def s7 : Screen :=
  ⟨[[1,2,2,2,3,3,3,4],[1,2,2,2,3,3,4,5],[1,2,2,2,3,4,4,4],[1,2,2,2,3,4,5,5],[1,2,2,2,4,4,4,5],[1,2,2,2,4,5,5,5],[1,2,2,3,3,3,3,3]],
   [],
   [(1152921507832274944,63972),(2148536328,46308),(1152924807436730368,64404),(2258397957226496,49044),(1156299204335763520,64912),(1156299212917342208,65172),(4297072641,11748),(1125899908947984,60708),(2251806257192960,48612),(2200101191744,46992),(1075847172,57828),(2155876353,14052),(2258397957193792,49040),(1152925905874616320,44948),(2200101201920,55780),(2251800893726720,59876),(4399122362368,58852),(2203318255617,15252),(2252905767796736,60308),(1077938184,55524),(2251800887459848,48276),(4400195043392,28560),(1125905283942400,57060),(1099515831298,18916),(2151686145,14820),(2258396900278272,59988),(2151678984,30948),(1125902054359048,60564),(1156299204327383056,64804),(1152921507836465152,63204),(1125905277657088,60900),(8592035841,10212),(4296024066,36324),(2148540420,45540),(1099513729040,59172),(1128098930130960,60948)],
   [(1156299204327374848,501),(1152921507828072448,499),(1152924803141730304,500),(2258396883451904,428),(1099511636992,481),(1125899912085504,490),(2251806256136192,427),(1131397464981504,492),(4398046523392,353),(1125905275551744,491),(1125899906847744,489),(2251799819976704,426),(1082368,465),(1152921504609992704,498)],
   [3385399526298626,1155181004228400130,1154055104321558530,3385399526296580,1133599712614404,1154055104319461380,1152929204414715908,3384300014674945,3383200503048193,3383200503047170,3381001479794689,1156303605604558849,1156303605604557826,1155175508821946369,3383200503041032,1156303605598266376,1155175508817749000],
   [1152928107051623425,3381001479794689,3381001479794692,3379901974458369,3378802463879169,1155175508821946369,1154049609988845569,1155174409311367169,1154048510478266369,2257300596200456,2255101575042056,1155175508817749000,3378802456539144,3378809972731920,3378802463879184,1155174409311367184,1154048510478266384,1154054002663514128,1154054008026996737,3381001480871937,3381001477722120,3381001480871952,1154054008035345472,3381001489220672,3381001489236032]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s7 : s7.good = true := by decide +kernel

def s8 : Screen :=
  ⟨[[1,2,2,3,3,3,3,5],[1,2,2,3,3,3,4,4],[1,2,2,3,3,3,5,5],[1,2,2,3,3,4,4,5]],
   [],
   [(2258396884516864,48996),(1156299204335779840,65124),(2251799814742032,48420),(1131397467095040,61284),(1152924803145940992,64356),(1156299212917342208,65172),(1125899908947984,60708),(1152924807436697664,64400),(1125899915247618,52836),(2209761726464,47076),(2258396884500496,48932),(1125902059577344,47588),(1152925902670135360,64080),(1152921513199931392,42980),(4410932463616,40932),(4398047576066,36708),(2203319305216,31636),(4296024066,36324),(2199027466241,15204),(2258397957226496,49044),(1128104298840064,48020),(1152924803145924624,64292),(1131397467078672,61220),(1152921513201000448,63844),(1109179500544,56292),(8592032772,25572),(2251799822090241,15972),(2251800895833088,32356),(1125905277657088,60900),(2251799830470657,15780),(2258397975019520,49060),(1152925915538292736,64148),(2251808404668480,32400)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1073759232,473),(1125905275551744,491),(1152921504609992704,498),(1125899912085504,490),(2251806256136192,427),(2209760673792,419),(1152921507828072448,499),(1099521064960,482)],
   [2259503914423297,1152929208709683201,1133604007578628,1152929208707585028,3381012217203714,3381011143476226,1156302515750323202,1154054008035361793,3381011143461904,1156302515750308880],
   [3381011143476226,1154054008035361793,1154054008035361794,3381011143461904,3381001479794704]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s8 : s8.good = true := by decide +kernel

def s9 : Screen :=
  ⟨[[1,2,2,3,3,5,5,5],[1,2,2,3,4,4,4,4],[1,2,2,3,4,4,5,5],[1,2,2,3,5,5,5,5],[1,2,2,4,4,4,4,5],[1,2,2,4,4,5,5,5],[1,2,2,5,5,5,5,5],[1,2,3,3,3,3,3,4],[1,2,3,3,3,3,4,5]],
   [],
   [(1156299204335779840,65124),(1156299212917342208,65172),(1125905277657088,60900),(2258396884516864,48996),(1152921507832274944,63972),(1131399612497920,61332),(1152921513199931392,42980),(2252899325329440,48708),(2252899342090304,48720),(1109179500544,56292),(1152925902670138368,24484),(2251806257192960,48612),(4410932463616,40932),(2203318255617,15252),(1131397467095040,61284),(2203318223904,31620),(2148536328,46308),(2199024308240,46884),(2203319271488,31632),(2251806264524801,16100),(1152924803145940992,64356),(1128104298840064,48020),(1152925902665957376,64100),(1125905283942400,57060),(4296017928,40164),(4399122362368,58852),(2251799822090241,15972),(2258396900230144,32676),(2251808428785665,16036)],
   [(1156299204327374848,501),(1131397464981504,492),(2251806256136192,427),(1125905275551744,491),(1152921507828072448,499),(1152924803141730304,500),(2258396883451904,428),(1152921504606850048,497),(2209760673792,419),(1125899912085504,490),(1073759232,473)],
   [3385403821263876,1154055108614428676,3381001505999873],
   [3381001505999873,1154054008051106817,1154054008035393537,3381001489268737,1154054008035361824,1154054008052122688,3381001505997888]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s9 : s9.good = true := by decide +kernel

def s10 : Screen :=
  ⟨[[1,2,3,3,3,4,4,4],[1,2,3,3,3,4,5,5],[1,2,3,3,4,4,4,5],[1,2,3,3,4,5,5,5],[1,2,3,4,4,4,4,4]],
   [],
   [(1152924807436730368,64404),(1152924803158511616,63396),(1152921507836465152,63204),(1152921507832274944,63972),(1099528407044,54180),(1152924807436697632,64388),(1131399612497920,61332),(1128109667549184,61076),(1152924803145940992,64356),(2258397975019520,49060),(2251806264525824,32484),(1131399612465184,61316),(1128104309293056,61156),(2203339195392,31652),(1152921507832266816,42896),(2251806257192960,48612),(1109175306244,54244),(1152921504609996808,42212),(2252908988995584,55268),(1131397481760768,57252),(1131399631339520,61348),(1152924803158507524,62372),(1125905277683712,39828)],
   [(1152924803141730304,500),(1156299204327374848,501),(1131397464981504,492),(1125905275551744,491),(2251806256136192,427),(1109175304192,483),(1152921504606850048,497),(1091567616,474)],
   [1133604011772930,1152929208711779330,7704104930308,1152929208711777284],
   [7704104930308,3381001505999876]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s10 : s10.good = true := by decide +kernel

def s11 : Screen :=
  ⟨[[1,2,3,4,4,4,5,5],[1,2,3,4,5,5,5,5],[1,2,4,4,4,4,4,5],[1,2,4,4,4,5,5,5],[1,2,4,5,5,5,5,5],[1,3,3,3,3,3,3,3],[1,3,3,3,3,3,3,5],[1,3,3,3,3,3,4,4],[1,3,3,3,3,3,5,5],[1,3,3,3,3,4,4,5],[1,3,3,3,3,5,5,5],[1,3,3,3,4,4,4,4]],
   [],
   [(1152924807436730368,64404),(1156299204335779840,65124),(2258397975019520,49060),(1131397467095040,61284),(1125905283942400,57060),(4400195077120,28564),(1125905277657088,60900),(1101663305792,59280),(2252908989022208,48788),(1152925905874616320,44948),(4410932463616,40932),(1125899915247618,52836),(1125902059577344,47588),(2252899342090304,48720),(2251800895833088,32356),(2148536328,46308),(1131397481760768,57252),(1109179500544,56292),(1152924803145940992,64356),(1103816032258,36580),(2209761756160,28308),(1152921507836465152,63204)],
   [(1156299204327374848,501),(1131397464981504,492),(1152924803141730304,500),(1082368,465),(1125905275551744,491),(1152921507828072448,499),(1125899912085504,490),(1073759232,473),(1099521064960,482),(1152921504606850048,497)],
   [7704104934401,1152929208711781380],
   [7704104934401,7704104934408,3381001505999936,3381001489268800]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s11 : s11.good = true := by decide +kernel

def s12 : Screen :=
  ⟨[[1,3,3,3,4,4,5,5],[1,3,3,3,5,5,5,5],[1,3,3,4,4,4,4,5],[1,3,3,4,4,5,5,5],[1,3,3,5,5,5,5,5],[1,3,4,4,4,4,4,4],[1,3,4,4,4,4,5,5],[1,3,4,4,5,5,5,5],[1,3,5,5,5,5,5,5],[1,4,4,4,4,4,4,5],[1,4,4,4,4,5,5,5],[1,4,4,5,5,5,5,5],[1,5,5,5,5,5,5,5],[2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,4],[2,2,2,2,2,2,3,3]],
   [],
   [(1131399612497920,61332),(1156299204335779840,65124),(1152921508904968192,44516),(1125902059577344,47588),(1131397467095040,61284),(1152924807436730368,64404),(1128098946875456,61008),(2251806257192960,48612),(1156299212917309504,65168),(1152921513199931392,42980),(2258396900230144,32676),(1125905283942400,57060),(1152921508910202944,63888),(1125908496779296,56964),(1128098930114592,60996),(2252908989022208,48788),(2251808409912320,27620),(1131397467078720,57232),(2252899342090304,48720),(1128098930131040,60992),(1152921504609996808,42212),(2203319271488,31632)],
   [(1156299204327374848,501),(1131397464981504,492),(1099511636992,481),(1152921504609992704,498),(2258396883451904,428),(2114,392),(32864,136),(1089,456),(1109175304192,483)],
   [],
   [1132498069226562,3378801404806210,1155174408252294210,1154049607857079362,3378809970624608,1154049616422896736,1154049616422897760,1154048516912318560,3380999331266656,1154054002658263136,1154054002659311712,1154049607840317536,1154054001600249952]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s12 : s12.good = true := by decide +kernel

def s13 : Screen :=
  ⟨[[2,2,2,2,2,2,3,5],[2,2,2,2,2,2,4,4],[2,2,2,2,2,2,5,5],[2,2,2,2,2,3,3,4],[2,2,2,2,2,3,4,5],[2,2,2,2,2,4,4,4],[2,2,2,2,2,4,5,5],[2,2,2,2,3,3,3,3],[2,2,2,2,3,3,3,5],[2,2,2,2,3,3,4,4],[2,2,2,2,3,3,5,5]],
   [],
   [(2200101191744,46992),(2252899342090304,48720),(2251800895815744,48528),(2148536328,46308),(1152925902670135360,64080),(1152921507832266760,63716),(1156299212917309504,65168),(1152921508910202944,63888),(1152924807436697664,64400),(2148540420,45540),(1077938184,55524),(1131399612465216,61328),(4297065480,27876),(1128098930114592,60996),(1075843140,37776),(1101663305792,59280),(4400195043392,28560),(4398047561740,37092),(2151678984,30948),(2251806264525824,32484),(1082132484,53988),(1101659115552,59268),(1075843080,58596),(4296024066,36324),(1152921507828105312,24128),(2251800893718592,38800)],
   [(1156299204327374848,501),(1152921507828072448,499),(1152924803141730304,500),(1131397464981504,492),(1089,456),(1125899912085504,490),(1125905275551744,491),(1091567616,474),(1099511636992,481),(1125899906847744,489),(2251806256136192,427),(2258396883451904,428),(4164,328),(4398046511116,352),(8264,264),(1099511627785,480),(2199023255562,416),(2114,392),(2251799813685254,424),(2199023265792,417)],
   [2255101572944901,1129201666102278,3381001479787526,3301761356806,1152924806368203782,2255101575042054,1155176606181889030,1129201668200454,1154050706275047430,1152924808515688454,3383200503041034,3381001479785484,3382100991419402,1156303605598266378,1155175508817749001,3381001479783490,3381001479783492,3381001477686368,3381001477687392,1156302506084534368],
   [2255101572944901,3301761356806,2257300596200458,3381001479785484,3382100991419402,1155175508817749001,1155174409306122250,3378802456537100,2252902551791628,1127002645997580,1152922609493485580,1128102154481676,3377702951200780,1155173309798688780,1154047410965587980,3381001479783490,3381001479783492,2255101575038020,1129201669243972,1154054008035345474,1155178807357867074,3381001489220674,3381001479786568,1132500200984648,1129201669247048,3378802463871048,1155174409311359048,1154048510478258248,3380999348028482,1154054002676073538,3380999348028484,1155178803071288388,1154054002676073540,3380999348031560,1155178803071291464,1154054002676076616,3381001477686368,3381001477687392,1154054008026956896,3381001477689440,3381001480839264]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s13 : s13.good = true := by decide +kernel

def s14 : Screen :=
  ⟨[[2,2,2,2,3,4,4,5],[2,2,2,2,3,5,5,5],[2,2,2,2,4,4,4,4],[2,2,2,2,4,4,5,5],[2,2,2,2,5,5,5,5],[2,2,2,3,3,3,3,4]],
   [],
   [(2148536328,46308),(1156299204335763520,64912),(2251799814742032,48420),(2199027450896,31524),(1077938184,55524),(1152924803145924672,63376),(2258396884500544,32656),(2199024308240,46884),(1125899908947984,60708),(2151678984,30948),(4400195043340,45284),(1099513729040,59172),(4400195043392,28560),(1152925902670135360,64080),(2251799819977736,26852),(1152921504611049488,63780),(4296017928,40164),(1075847172,57828),(1152924807436697664,64400),(2258396883452944,32548),(2251799822074896,32292)],
   [(1156299204327374848,501),(1152924803141730304,500),(1152921507828072448,499),(2258396883451904,428),(1073741841,472),(1125899912085504,490),(1152921504609992704,498),(2251806256136192,427),(1125899906847744,489),(8589934616,280),(1131397464981504,492),(2251799819976704,426),(1099511636992,481),(1089,456),(4398059094016,354),(2209760673792,419),(1073759232,473)],
   [2259499619456005,1133599712613382,3385399526298630,1152929204414714886,1155181004228400134,1154055104321558534],
   [3381001479794700,1152928108124316689,1155177713209713681,1155175516333941777,1154049616428147729,3378809972731921,1154049609988845585,1154048510478266385,2255103720428568,2255101575042072,3381000415495185,1155178804131415064,3380999332319256,1154054008035345488,3381001489220688]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s14 : s14.good = true := by decide +kernel

def s15 : Screen :=
  ⟨[[2,2,2,3,3,3,4,5],[2,2,2,3,3,4,4,4]],
   [],
   [(2251799814742032,48420),(1131397467078672,61220),(1152924803145924624,64292),(1152924807436697664,64400),(4398047561744,40740),(1125899908947984,60708),(1125908498874432,56976),(1099513729040,59172),(1128098946875456,61008),(1156299204335763472,65060),(8590987266,34788),(2251808404668480,32400),(2258396884516864,48996),(4297065480,27876),(1152921504611049488,63780),(1125899912087568,39716),(1131399612465216,61328),(4410931414018,20452),(1128109667516480,61072),(8592032772,25572)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1152921504609992704,498),(1073741841,472),(1109175304192,483),(1125899912085504,490),(1099511636992,481),(2209760673792,419),(1125905275551744,491),(1152921507828072448,499),(1125899906847744,489),(4294967316,344)],
   [7704100738054,3381011143461905],
   [7704100738054,3381011143461905,3381001479794708]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s15 : s15.good = true := by decide +kernel

def s16 : Screen :=
  ⟨[[2,2,2,3,3,4,5,5],[2,2,2,3,4,4,4,5],[2,2,2,3,4,5,5,5],[2,2,2,4,4,4,4,4],[2,2,2,4,4,4,5,5],[2,2,2,4,5,5,5,5],[2,2,3,3,3,3,3,3]],
   [],
   [(1156299204327383056,64804),(1131397467078672,61220),(1152924807436697664,64400),(1152924803145924624,64292),(8590985220,37860),(2148536328,46308),(4297065480,27876),(1152921513199931392,42980),(1152921507828080644,61924),(2258397957193792,49040),(1099513729040,59172),(1125902054334496,60804),(2251808403620870,17380),(1156299212917309504,65168),(1128098930114592,60996),(1109179500544,56292),(2258396884500496,48932),(1125899908947984,60708),(2251806257192960,48612),(4410931414018,20452)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1152921507828072448,499),(1109175304192,483),(4410931412992,355),(2251806256136192,427),(4398046523392,353),(1125905275551744,491),(1125899906847744,489),(16777264,208)],
   [1133604007578630,1152929208707585030],
   [3378802463879216,1155174409311367216,1154048510478266416,3381001480871984,3381001489236064]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s16 : s16.good = true := by decide +kernel

def s17 : Screen :=
  ⟨[[2,2,3,3,3,3,3,5],[2,2,3,3,3,3,4,4],[2,2,3,3,3,3,5,5]],
   [],
   [(2252899325329440,48708),(1156299212917309472,65156),(2251800887435296,48516),(1131397464983584,57220),(2203318223904,31620),(2252899342090304,48720),(1128098930114592,60996),(4398063289346,20388),(1125902054334496,60804),(1103806597152,56196),(4400193995808,28548),(1152925902670135360,64080),(8615101442,20132),(2199027450896,31524),(2258396883452960,32644),(4303356930,20196)],
   [(1156299204327374848,501),(1131397464981504,492),(1125905275551744,491),(1073759232,473),(1099521064960,482),(1125899912085504,490),(1152921504606850048,497),(1152924803141730304,500),(1152921507828072448,499),(1082368,465),(2097186,400),(1089,456),(1048609,464),(2258396883451904,428),(8615100416,282)],
   [3381001505999875],
   [2257302767799299,3381001505999875,3381011158141986,1154054008035361826,3381001489222704,3381001479794736,1154054008052122690,1155178807374644290,3381001505997890]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s17 : s17.good = true := by decide +kernel

def s18 : Screen :=
  ⟨[[2,2,3,3,3,4,4,5],[2,2,3,3,3,5,5,5]],
   [],
   [(1152924807436697632,64388),(2199040033796,29604),(2200097001504,46980),(4400193995808,28548),(1156299204327391264,65092),(1099528407044,54180),(2251808403620896,32388),(4399122350144,40848),(1128098946875456,61008),(8615101444,29348),(1152925905874583584,44932)],
   [(1152924803141730304,500),(1156299204327374848,501),(1131397464981504,492),(2251806256136192,427),(1109175304192,483),(1125899906842629,488),(1091567616,474),(1152921504606850048,497),(1125899906847744,489)],
   [7704104930309,1152929208711779334],
   [7704104930309]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s18 : s18.good = true := by decide +kernel

def s19 : Screen :=
  ⟨[[2,2,3,3,4,4,4,4],[2,2,3,3,4,4,5,5],[2,2,3,3,5,5,5,5]],
   [],
   [(1152921507832266760,63716),(1152924807436697632,64388),(1125905277648904,60644),(1131399612465184,61316),(1156299204344152072,64676),(4303356930,20196),(2148536328,46308),(1099528407044,54180),(4400206578688,31460),(1156299212917309472,65156),(2155873284,29412),(4399138080768,40868),(1109179500544,56292),(2200097001504,46980),(1103806597152,56196)],
   [(1156299204327374848,501),(1125905275551744,491),(1152921507828072448,499),(1131397464981504,492),(1091567616,474),(1109175304192,483),(4398046511116,352),(1152921504606850048,497),(1125899912085504,490)],
   [],
   [3381001505999884]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s19 : s19.good = true := by decide +kernel

def s20 : Screen :=
  ⟨[[2,2,3,4,4,4,4,5],[2,2,3,4,4,5,5,5],[2,2,3,5,5,5,5,5],[2,2,4,4,4,4,4,4],[2,2,4,4,4,4,5,5],[2,2,4,4,5,5,5,5],[2,2,5,5,5,5,5,5],[2,3,3,3,3,3,3,4]],
   [],
   [(1152924807436697632,64388),(1152924803145924624,64292),(1156299204335763472,65060),(2258397975019520,49060),(1156299204327391264,65092),(1128104309293056,61156),(1152921508910202944,63888),(2251799814742032,48420),(1152924803158507524,62372),(4398048609296,28452),(2200101191744,46992),(4410933511168,28644),(2252905777201152,48868),(2251808409912320,27620),(2258396900229121,16292),(1099513729040,59172),(2251799822090241,15972),(4410931414048,31364)],
   [(1156299204327374848,501),(1152924803141730304,500),(2258396883451904,428),(2251806256136192,427),(1152921507828072448,499),(4410931412992,355),(2251799819976704,426),(1125899912085504,490),(1073759232,473),(1089,456)],
   [],
   [1154054008035393601,3381001489268801,1154054008035361888]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s20 : s20.good = true := by decide +kernel

def s21 : Screen :=
  ⟨[[2,3,3,3,3,3,4,5],[2,3,3,3,3,4,4,4],[2,3,3,3,3,4,5,5]],
   [],
   [(2200097030148,45972),(2252899342090304,48720),(1103806627842,52116),(1131399612465216,61328),(1152924807436697664,64400),(4399120285698,36756),(2200101191744,46992),(1125899915247618,52836),(2251808404668480,32400),(4400195043392,28560),(2251808403652609,16020),(1099515838466,52068),(4303356930,20196)],
   [(1152924803141730304,500),(1131397464981504,492),(1156299204327374848,501),(1082368,465),(1125905275551744,491),(1099521064960,482),(1109175304192,483),(1073759232,473),(1089,456),(1125899912085504,490),(1152921507828072448,499),(1152921504606850048,497)],
   [7704104934403],
   [7704104934403,7704104930372,3381001505999940]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s21 : s21.good = true := by decide +kernel

def s22 : Screen :=
  ⟨[[2,3,3,3,4,4,4,5],[2,3,3,3,4,5,5,5],[2,3,3,4,4,4,4,4]],
   [],
   [(2148536328,46308),(2251800887459848,48276),(1152925905874583616,44944),(1152924807436697664,64400),(2148540420,45540),(1125902062714944,60816),(1152921504611057672,63588),(1152921508901847048,63636),(1152924803141763076,62356),(4399122350144,40848),(4297072641,11748),(1156299204344160256,64932),(4400195077120,28564)],
   [(1152921507828072448,499),(1152924803141730304,500),(2251806256136192,427),(1152921504609992704,498),(2258396883451904,428),(1125899912085504,490),(2251799819976704,426),(1082368,465),(1099511627785,480)],
   [],
   [7704104934424]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s22 : s22.good = true := by decide +kernel

def s23 : Screen :=
  ⟨[[2,3,3,4,4,4,5,5],[2,3,3,4,5,5,5,5],[2,3,4,4,4,4,4,5]],
   [],
   [(2251799814742032,48420),(1156299204335779840,65124),(1131397467095040,61284),(1125905277657088,60900),(1131399612497920,61332),(2199027466241,15204),(2252899342090304,48720),(1125908502022144,39908),(2251799822074896,32292),(4410932463616,40932),(8592056321,11620),(1156299212917342208,65172),(1077938184,55524)],
   [(1156299204327374848,501),(1131397464981504,492),(1099511636992,481),(1152921504609992704,498),(2251799819976704,426),(1152921504606846979,496),(2251806256136192,427)],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s23 : s23.good = true := by decide +kernel

def s24 : Screen :=
  ⟨[[2,3,4,4,4,5,5,5],[2,3,4,5,5,5,5,5],[2,4,4,4,4,4,4,4],[2,4,4,4,4,4,5,5],[2,4,4,4,5,5,5,5],[2,4,5,5,5,5,5,5],[3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,5]],
   [],
   [(1131399612497920,61332),(1128098930114592,60996),(1125905283942400,57060),(1152924803158511616,63396),(1125902054334496,60804),(1156299204335779840,65124),(2203319271488,31632),(2209760674820,29668),(1152924807436730368,64404),(2251800887435296,48516),(1125905277657088,60900),(2251808404702208,32404),(2251806264525824,32484)],
   [(1152924803141730304,500),(1131397464981504,492),(1156299204327374848,501),(1152921507828072448,499),(1089,456),(1125899912085504,490),(2199033741312,418),(4398046523392,353),(32864,136)],
   [],
   [3378802463879280,1155174409311367280,1154048510478266480]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s24 : s24.good = true := by decide +kernel

def s25 : Screen :=
  ⟨[[3,3,3,3,3,3,4,4],[3,3,3,3,3,3,5,5],[3,3,3,3,3,4,4,5],[3,3,3,3,3,5,5,5],[3,3,3,3,4,4,4,4]],
   [],
   [(4400195043392,28560),(1103808692288,56208),(1101663305792,59280),(1156299204327391264,65092),(2203319271488,31632),(1125902062714944,60816),(4399122350144,40848),(1082134530,50916),(1152921508910202944,63888),(1101659115552,59268),(2252899342090304,48720),(1125908496779296,56964)],
   [(1156299204327374848,501),(1152924803141730304,500),(1131397464981504,492),(1125905275551744,491),(1089,456),(1152921507828072448,499),(2097186,400),(1099521064960,482),(1109175304192,483),(1073759232,473),(1125899912085504,490),(1152921504606850048,497),(32864,136),(2166358016,410),(1125899906847744,489),(4398046511116,352)],
   [7704104934407],
   [7704104934407,3381001505999948,1154054008035361890,3381001479794800]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s25 : s25.good = true := by decide +kernel

def s26 : Screen :=
  ⟨[[3,3,3,3,4,4,5,5],[3,3,3,3,5,5,5,5],[3,3,3,4,4,4,4,5]],
   [],
   [(4400195043392,28560),(1152924807436697664,64400),(2251799814750216,48228),(2251800895815744,48528),(1075843080,58596),(1152921504611057672,63588),(4297065480,27876),(1156299212917309504,65168),(1152921507832274944,63972),(4410933510208,55952),(4400206577728,58768)],
   [(1156299204327374848,501),(1152921504609992704,498),(1131397464981504,492),(1073741841,472),(1125905275551744,491),(1152924803141730304,500),(1125899912085504,490),(1099511627785,480),(2251806256136192,427)],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s26 : s26.good = true := by decide +kernel

def s27 : Screen :=
  ⟨[[3,3,3,4,4,5,5,5],[3,3,3,5,5,5,5,5],[3,3,4,4,4,4,4,4],[3,3,4,4,4,4,5,5]],
   [],
   [(1152924803145924624,64292),(1131399612465184,61316),(1156299204335763472,65060),(1103806597152,56196),(1152925902656503824,44836),(1099528409090,51108),(1128104298807328,48004),(8594129922,19428),(2258396884500496,48932),(1152925902653374496,64068),(2199024308240,46884),(1099515824144,56100)],
   [(1156299204327374848,501),(1131397464981504,492),(1152924803141730304,500),(2147483666,408),(1109175304192,483),(2199033741312,418),(1125899906847744,489)],
   [],
   [7704104934456]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s27 : s27.good = true := by decide +kernel

def s28 : Screen :=
  ⟨[[3,3,4,4,5,5,5,5],[3,3,5,5,5,5,5,5],[3,4,4,4,4,4,4,5],[3,4,4,4,4,5,5,5],[3,4,4,5,5,5,5,5],[3,5,5,5,5,5,5,5],[4,4,4,4,4,4,4,4],[4,4,4,4,4,4,5,5]],
   [],
   [(4400195043392,28560),(1152924807436697632,64388),(1109179500544,56292),(2148540420,45540),(2200101191744,46992),(1131397464983584,57220),(1152924803158507524,62372),(2251800887435296,48516),(1152921507836465152,63204),(1125899908956168,60516)],
   [(1156299204327374848,501),(1131397464981504,492),(1152921507828072448,499),(1109175304192,483),(1099511636992,481),(1125899912085504,490),(1152921504606846979,496)],
   [],
   [7704104934520]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s28 : s28.good = true := by decide +kernel

def s29 : Screen :=
  ⟨[[4,4,4,4,5,5,5,5],[4,4,5,5,5,5,5,5],[5,5,5,5,5,5,5,5]],
   [],
   [(1125905277648904,60644),(1152921507832266760,63716),(1152925902656503820,41188),(2148536328,46308)],
   [(1152921507828072448,499),(1125905275551744,491),(4398046511116,352)],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_s29 : s29.good = true := by decide +kernel

def screens := [s0,s1,s2,s3,s4,s5,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,s16,s17,s18,s19,s20,s21,s22,s23,s24,s25,s26,s27,s28,s29]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem valid_screens : screens.all Screen.good = true := by
  simp only [screens,List.all_nil,List.all_cons,ok_s0,ok_s1,ok_s2,ok_s3,ok_s4,ok_s5,ok_s6,ok_s7,ok_s8,ok_s9,ok_s10,ok_s11,ok_s12,ok_s13,ok_s14,ok_s15,ok_s16,ok_s17,ok_s18,ok_s19,ok_s20,ok_s21,ok_s22,ok_s23,ok_s24,ok_s25,ok_s26,ok_s27,ok_s28,ok_s29,Bool.and_true]

end SmallCritical.Cert

/- Incidence and permutation certificates -/

namespace SmallCritical.Cert
open GSearch

noncomputable def p0 : Packet :=
  ⟨[1156306900908769280,1156306901982511104,1156305802471931904,1156306901983559680,2258397958243328,1155179902565090304,1156305802471932928,1156306904129994752,1156306904131043328,1154054002659295232],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p0 : p0.good = true := by decide +kernel

noncomputable def p1 : Packet :=
  ⟨[1156306901984608256,1154052904221409280,3385399526293504,1156306904133140480,1154054002658248704,1156305802471933952,1156306901983561728,3385399524198400,1156306904131045376,1154052903147669504],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p1 : p1.good = true := by decide +kernel

noncomputable def p2 : Packet :=
  ⟨[1156304702961354752,1156302507157225472,1156302508230967296,1156302508232015872,1156302509305758720,1156302508233064448,1156302508232017920,1155178808422171648,1154054008026956800,1156306908424962048],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p2 : p2.good = true := by decide +kernel

noncomputable def p3 : Packet :=
  ⟨[1156306908426010624,1156306907352269824,1156306908428107776,1156306908426012672,1156302503940194304,1154048506176995328,1156300305990680576,3381001480830976,1156302506087677952,3381001481879552],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p3 : p3.good = true := by decide +kernel

noncomputable def p4 : Packet :=
  ⟨[1156302506088726528,1156306904134189056,1156306904135237632,1155176608329367552,1154050709495218176,1154050708423573504,1156302508237258752,1154055108617568256,1154055108618616832,1156306908432302080],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p4 : p4.good = true := by decide +kernel

noncomputable def p5 : Packet :=
  ⟨[1156302503937052672,3381001477689344,1156302506084536320,1154048505101160448,2252900401156096,1155174405008003072,1156300304914845696,3380999331254272,1156302503938101248,1127001568055296],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p5 : p5.good = true := by decide +kernel

noncomputable def p6 : Packet :=
  ⟨[1154048506174902272,1156306904131047424,1155178803054514176,1154054002659299328,1156306901984612352,1154052904221413376,1155176608325177344,1154050709492076544,1154050708419383296,1156302508233068544],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p6 : p6.good = true := by decide +kernel

noncomputable def p7 : Packet :=
  ⟨[1154055108613378048,1152922606270156800,1154050705200254976,1154050706273996800,1156302506087682048,1156299212917309440,1156300312428937216,1156300313502679040,1156300313503727616,1156300314576420864],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p7 : p7.good = true := by decide +kernel

noncomputable def p8 : Packet :=
  ⟨[1156300314577469440,1156300314577470464,1156300313504776192,1156300313503729664,3378809970624512,1156300314577471488,3378808897931264,1156300313504778240,1156305811061866496,1156305811061867520],[],
   [337188100430293499225572422362607439937303104583559686164,337194064812765067517500734673240608078376957889128581138,337283881401597530166933887291557687637379773246050801684,337289845784069098458862199602190855778453626551619700753,337577188697956364281456042718749124456051454837172348933,337667005286808427195223841418556621828709279648020707348],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p8 : p8.good = true := by decide +kernel

noncomputable def p9 : Packet :=
  ⟨[1156305811061868544,1156304712623982592,1156304711551289344,1154049616421847040,1154049616422895616,1154049616422896640,1156302515747160064,1156302516820901888,1156302515748208640,1156302516821950464],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p9 : p9.good = true := by decide +kernel

noncomputable def p10 : Packet :=
  ⟨[1156301416236581888,1156302515748209664,1156302517895693312,1156302516822999040,1156302516824047616,1154049616422897664,1156302515748210688,1156302516821952512,1154048516912318464,1154054016616891392],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p10 : p10.good = true := by decide +kernel

noncomputable def p11 : Packet :=
  ⟨[1156300314580615168,1156300314577473536,1156300304921133056,1156300305994874880,1156304705117224960,1154049607840301056,1156302507165614080,1156302508239355904,1156302508240404480,3381001489219584],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p11 : p11.good = true := by decide +kernel

noncomputable def p12 : Packet :=
  ⟨[1156302506096066560,1156299212925698048,1156300314589003776,1156300304913801216,1156301404425428992,1156300304914849792,1155177703541841920,1156305802471940096,1156304705108844544,1156302508232024064],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p12 : p12.good = true := by decide +kernel

noncomputable def p13 : Packet :=
  ⟨[1155174405010104320,1154049604614889472,1156302503940202496,1154048506177003520],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p13 : p13.good = true := by decide +kernel

noncomputable def p14 : Packet :=
  ⟨[1156300305990688768,3381001480839168,1154050709495226368,1156300314580623360,1156299205409513472,1156300310289850368,1156300303855779840,1154049603553722368,1156302502879035392,1156302503952777216],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p14 : p14.good = true := by decide +kernel

noncomputable def p15 : Packet :=
  ⟨[1156302503953825792,3380999348027392,1156302503954874368,3380999348028416,1156302503954875392,3380999346980864,1156302503953827840,1152925902670135296,1154054001600233472,1154054002673975296],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p15 : p15.good = true := by decide +kernel

noncomputable def p16 : Packet :=
  ⟨[1154054002675023872,1154054002675024896,1154054002676072448,1154054002676073472,1156302507174002688,1156302503956971520,1156300312445714432,1156302515763937280,1156302515764985856,1156300304937910272],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p16 : p16.good = true := by decide +kernel

noncomputable def p17 : Packet :=
  ⟨[1156300304937911296,1156300306011652096,1156300306011653120,1156300304937912320,1155174408252294144],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p17 : p17.good = true := by decide +kernel

noncomputable def p18 : Packet :=
  ⟨[1154049607857078272,1154049607857079296,1156302507182391296,1156302508256133120,1156302508257181696,3381001505996800,1156302506112843776,1156302503937064960,3380999331266560,1156302503938113536],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p18 : p18.good = true := by decide +kernel

noncomputable def p19 : Packet :=
  ⟨[1154054002658263040,1154054002659311616,1156302507158290432,1156300312430002176,1156300312431050752,1156302515748225024],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p19 : p19.good = true := by decide +kernel

noncomputable def p20 : Packet :=
  ⟨[1154049607840317440,1156302502879051776,1154054001600249856,1156300304912777216,1156302503936032768,1154048506172833792,1156300305986519040,3381001476669440,1156302506083516416,3381001477718016],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p20 : p20.good = true := by decide +kernel

noncomputable def p21 : Packet :=
  ⟨[1156302506084564992,1154054002657230848,1154049607831945216,1154047413103656960],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p21 : p21.good = true := by decide +kernel

noncomputable def p22 : Packet :=
  ⟨[1154049616421879808],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p22 : p22.good = true := by decide +kernel

noncomputable def p23 : Packet :=
  ⟨[1154049616422928384,1156302503952809984,1154054002674008064,3385399526294528,3385399526296576,3381001481880576,3381001481881600,1156302506088728576,1156306904135239680,1155176608329368576],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p23 : p23.good = true := by decide +kernel

noncomputable def p24 : Packet :=
  ⟨[1154050708423574528,1156302508237259776,1155176608329369600,1154050708423575552,1155181008523363328,1154055108617569280,1154055108618618880,3381001479786496,1156302506086633472,3381001479787520],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p24 : p24.good = true := by decide +kernel

noncomputable def p25 : Packet :=
  ⟨[3385399526297600,1156306904133144576,3385399526298624,1154055108614426624,1156306908428111872,1154050706275045376,1156302506088730624,2255101575042048,1155176606181889024,1129201669246976],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p25 : p25.good = true := by decide +kernel

noncomputable def p26 : Packet :=
  ⟨[1154050706276093952,1129201668200448,1154050706275047424,3381001481885696,1156302506088732672,1155181004228400128,1154055104322605056,1154055104321558528,1156306904135243776,1152924808516734976],[],
   [852188416643422370306913610374227163257568276413065734192,852188416643422370306913610376083619969313991339473905712],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p26 : p26.good = true := by decide +kernel

noncomputable def p27 : Packet :=
  ⟨[1152924808515688448,1155176608329373696,1154050708423579648,1152929208711778304,3381012217202688,1156302516824049664,1156305804627805184,1156304705117225984,1156304705116178432,1155179906868446208],[],
   [852188065877298211930994673847038790738924148378096932912,852188065974349574126139105834809697402380630080660478032],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p27 : p27.good = true := by decide +kernel

noncomputable def p28 : Packet :=
  ⟨[1154054008035345408,3381001489220608,1156302506096067584,1156301413026890752,1156300314589004800,1156304705109893120,3383200503048192,1156304705109895168,1155176608329375744,1155176608329376768],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p28 : p28.good = true := by decide +kernel

noncomputable def p29 : Packet :=
  ⟨[3381001479794688,1156302506086641664,1156303605604558848,1156301408728784896,1156301408728785920,3378802463879168,1155174409311367168,1154048510478266368],[],
   [337168623079790048470583587811446242413358540745729906694,337168672770087492384532765549918339750948909470303131654,337181371671421173700881403317120438945866947389723248646,337194042890616832629182229264620089714409619614021584902,337264404051094079411945052740396490113435209408204253189,337264453741391523325894230478868587451025578132777478149,337277152642725204642242868246070686645943616052214368261,337289823861920863570543694193570337414486288276512704517,852565226464394561276044709415823290472233792284143953937,852571189397139274812858531045476726848454596587318974482,852667321128857253787312048343213247401835427425562527762,852763078801435524930892387289826940123608443007241635936],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p29 : p29.good = true := by decide +kernel

noncomputable def p30 : Packet :=
  ⟨[1156299214001549312,1156302503956972544,1156302503956973568,3380999348031488],[],
   [778565501383249926533517900903237240822322879177331083282,778565501383605344660119546076611227252333582578403018772,778565550880533114069895558948017997179175731750716508172,778565550880555327702808221177968647193698996159485478932,778565898905964070690857343164799190643584755356259100752,778565923654439062212201680715477900897423500190203029552,852181357584782863086600118933655830228272701251499628562,852181357681834225281744550921426283544139907426850740242,852187320505398769717598839390806459310772927510664488977,852277137282623664746725910817741944549058470668132239369,852283100015201250440343381243374281838506449189472356369,852283100209303974830632245218915187903928785452832704529],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p30 : p30.good = true := by decide +kernel

noncomputable def p31 : Packet :=
  ⟨[1155178803071291392,1154054002676076544,1156302515764986880,1156302515764987904,1156302507182392320,1156302508256134144,1154054008052122624,3381001505997824,1156302506112844800],[],
   [337167828022570404467717694933492656701736716907598846018,337167852868095451499917551435298032967945889631118563346,337263608993874435409079159862442904401813385570073192513,337263633839399482441279016364248280668022558293592909841],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p31 : p31.good = true := by decide +kernel

noncomputable def p32 : Packet :=
  ⟨[1156300306011656192,1156302515750322176,1154054008035361792,3381001489235968,3381001477719040,3381001477720064,1156302506084567040,3381001480863744,1156302506087710720,3381001477722112],[],
   [337258391347728813701281539171415027833615342001487120449,337258391347728813701281539171415027833633914814464559169,337264726957326643165431952145164852920505550468859578433,337264726957326643165431952145164852920524123281837017153,778577032271524605433179156484875620840344555908336068620,778577057019999596954523494035554331094980258101878466580],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p32 : p32.good = true := by decide +kernel

noncomputable def p33 : Packet :=
  ⟨[1156302506084569088,3378809970657280,1154049616422930432,3381001480871936,1156302503937097728],[],
   [337157818116369745162825859480289933594864668926781433876,337163009364457220276208499420938439713407952197701937188,337277050344776094226123512956631635157425932718796445716,337360184941967853981709920638425967482897575060000835617,337360184942345485741224101307639082087241054152493729826,337360234626598126466600374489979628942030505652532025368,337360234626975758226114555159192743546373984743414310936,337385550758404506362059271273384072729960368532606756897,337385550758404506362059271273384073140400424172644280353,337474199608143846375274599022147584984795300553883654162,852456685561552685284476142635674106601793274906484967427,852456713415737989616948161425012511901594664007502936100],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p33 : p33.good = true := by decide +kernel

noncomputable def p34 : Packet :=
  ⟨[3380999331299328,1156302503938146304,1154054002658295808,1154054002659344384],[],
   [337155951859128289770051155754623103105926025965239080966,337155951859128289770051155754623216415051498726159882246,337157074292318857667896744315143901869870169146064443426,337161563940115290052877424388006611239841521983698831366,337161563940115290052877424388006724548966994744619632646,337162686373305857950723012948533642577170996706398447636,337174980525943065157942140471587555398410128645914920966,337174980525943065157942140471587668707535601406835722246,337180592778199788565483594831965379866265041032551864326,337180592778199788565483594831965493175390513793472665606,337265101187379267642361679231633804635990226223310669857,337270761497247096099303605400537803098486797308406040581,337270761497247096099303605400537916407612270069326841861,337276373749503819506845059760915627566341709695026210821,337276373749503819506845059760915740875467182455947012101,337360903995571690300620347948665918128235275091737847825,337462671277579528139470890611865286927682141201958971397,337665410784710070992284105771855705004283782894115629061,337868201449012775441702518152159369844613622487052204044,337868251139310219355651695890627483073081217226545051684],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p34 : p34.good = true := by decide +kernel

noncomputable def p35 : Packet :=
  ⟨[1154049607840350208,3385403821263872,1154055108614428672,1152929208711779328,1152929208709683200,1154055108618622976,7704104934400,1152929208711781376,1154048505100109828,2252900400105476],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p35 : p35.good = true := by decide +kernel

noncomputable def p36 : Packet :=
  ⟨[1155174405006952452,1156300304913795076,1127000494311428,1154048505101158404,3378800307996676,1156300304914843652],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p36 : p36.good = true := by decide +kernel

noncomputable def p37 : Packet :=
  ⟨[1152922605194317828,1155174405008003076,1154048506174902276,3381012217203712,3381001505999872,1156302506112846848,1156302515750323200,3381001489268736,1156300304913793088,1154048505101156416],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p37 : p37.good = true := by decide +kernel

noncomputable def p38 : Packet :=
  ⟨[1156300304914841664,1127001568051264,1154048506174898240,1155174405010096192,1154048504042094656,2258397958243329],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p38 : p38.good = true := by decide +kernel

noncomputable def p39 : Packet :=
  ⟨[1155179902565090305,1154054002658247682,2258397958243330,1155179902565090306,1156305802471932930,3385399524197378,1154052903146620930,1156304702960306178,1132498051401730,1154054002658248706],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p39 : p39.good = true := by decide +kernel

noncomputable def p40 : Packet :=
  ⟨[3385397376714754,1156306901983561730,1131398540822530,1154052903147669506,3381004698911746,1156302509305758722,3381003625170946,1156302508232017922,1155178808422171649,1154054008026956801],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p40 : p40.good = true := by decide +kernel

noncomputable def p41 : Packet :=
  ⟨[1156305807840642049,1155178808422171650,1154054008026956802,1156306907352269826,1155178807348430850,1156306906278529026,1154052908515330050,1154052907442636802,3381001477686276,3380999330203652],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p41 : p41.good = true := by decide +kernel

noncomputable def p42 : Packet :=
  ⟨[1156302503937050628,3381001477687300,1156302506084534276,1155179902565090308,1155178803053463556,1154054002658248708,1156305802471933956,1156306901983561732,3385399524198404,1156306904131045380],[],
   [42916807345645430485227586522545890425497339477141537840,42916807538992891356488089159660567849351878333745480776,42916857122332999480562718462941375733506629853012829204,42916857315680460351823221100056053157361168710421783620,91956543736928041219484591729668753181567491849525003408,91956593427225485133433769468140851113920115859625379008,91962155903215391886690493879426383708362970630523585680,91962205593512835800639671617898481640715594640623961280],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p42 : p42.good = true := by decide +kernel

noncomputable def p43 : Packet :=
  ⟨[1154052903147669508,1156304702961354756,1155176608325174276,1154050709492073476,1156302509305758724,1154050708418332676],[],
   [91956593040531870075201740597611195624682185964680152208,91956642730829313989150918336083293557034809973573452848,91962205206819220742407642747368826151477664745678734480,91962254897116664656356820485840924083830288754572035120],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p43 : p43.good = true := by decide +kernel

noncomputable def p44 : Packet :=
  ⟨[2255103718328324,1155176608325175300,1156302508232017924,1129204885227524,1154050709492074500,1129203812534276,1154050708419381252,1155181008519169028,1155181006371686404],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p44 : p44.good = true := by decide +kernel

noncomputable def p45 : Packet :=
  ⟨[1152927008608487428,1154055107538585604,1154055108612327428,1156306908426012676,1152927007535794180,1154055106465892356,1155176604030210052,1154050706270851076,1156302506084536324,1154050704124416004],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p45 : p45.good = true := by decide +kernel

noncomputable def p46 : Packet :=
  ⟨[1156302503938101252,1129201665052676,1154050706271899652,1154055104318410756,1152924808512540676,1152924806367154180,3379909482251265,1156301414089098241,3378809970623490,1156300314577470466],[],
   [91956642817974702589565233876432909850913147052970247298,91956692508272146503514411614905007783265771061729305648,91962254984262053256771136026190540377708625833935275140,91962304674559497170720313764662638310061249842694341680],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p46 : p46.good = true := by decide +kernel

noncomputable def p47 : Packet :=
  ⟨[3378808896882690,1156300313503729666,1156305812135609345,1156305811061867522,1156304712623981570,1156304711550240770,1154049616422896641,2254011722892289,1155175516329739265,1156301416236581889],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p47 : p47.good = true := by decide +kernel

noncomputable def p48 : Packet :=
  ⟨[1154049616422896642,1156301416236581890,1156302515748209666,3381013288846338,1156302517895693314,1154048516911269890,1156300316724955138,3381012215105538,1156302516821952514,1155179914376250369],[],
   [42935190308091842856006618073485480285605967535465890856,42935190501439303727267120710600157709440240196161701000],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p48 : p48.good = true := by decide +kernel

noncomputable def p49 : Packet :=
  ⟨[1154054016616891393,1156300314577470468,1154048516912318468,1154048514764836868,1156301404425421832,1156300304913795080,3379899818575880,1156301404425422856,3378800307996680,1156300304914843656],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p49 : p49.good = true := by decide +kernel

noncomputable def p50 : Packet :=
  ⟨[1155177703541834760,1156305802471932936,1156305804619416584,1155177703541835784,1156305802471933960,1156304705107789832,1154051803636041736,1156304702961354760,1155179906860057608],[],
   [42916835394666427426336170721627909785583494515778667778,42916835588013888297596673358742587209444782175559894082,42916857122332999480562718462933264688608213513191826452,42916857315680460351823221100047942112462752370600780868,42922320324684047511506659428766192108043275387137999552,42922320518031508382767162065880869531904563047354147616,42922419511932781152433488672295409907394401918319109168,42922419705280242023693991309410087331248940774923052104],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p50 : p50.good = true := by decide +kernel

noncomputable def p51 : Packet :=
  ⟨[1154054008026956808,1155174405006954504,1154049604611739656,1156301404425424904,1156302503937052680,1127001568055304],[],
   [42922419511932781152433488672295408802948605898950485040,42922419705280242023693991309410086199139784044431156296,42922469288620350147768620612690894110957896274788238354,42922469481967811019029123249805571507149074421073921090,42935161193309331090400838797138206490067904484847421488,42935161193309331090400838797138207596602332929778288688,42935161289983061526031090115695545201998551613272785968,42935161289983061526031090115695546308532980058203653168,43030942164613362031762303726088454190144573147304986672,43030942164613362031762303726088455296679001592235853872,43030942261287092467392555044645792902075220275730351152,43030942261287092467392555044645794008609648720661218352],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p51 : p51.good = true := by decide +kernel

noncomputable def p52 : Packet :=
  ⟨[1154048506174902280,1154052904221413384,1155176608325177352,1152922606270156808],[],
   [42922320324685354195795635832465890302160615192136828096,42922320518032815067056138469580567725994887851658519840,42922469483478338057085845926658029892249069950799463490,42922469676825798928346348563772707316083342609884660994,92141745224410613237279362671662448379589598107841725584,92141794914708057151228540410134546311942222117942101184,92147357390697963904485264821420078906385076888823530640,92147407080995407818434442559892176838737700898923906240],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p52 : p52.good = true := by decide +kernel

noncomputable def p53 : Packet :=
  ⟨[1154050705200254984,1156301416236581896,1156301413015359496,1156299205402173448,1156299205403222024,1156301408720396296,1154047406665375752],[],
   [42922320519543342105112861146431836397551340224548963340,42922320712890802976373363783546513821304548092387861696,42922370296230911100447993086827321705560630601659778084,42922370489578371971708495723941999129313838466949776450,91956642732338534342918664609226751534737265753730516098,91956692422635978256867842347698849467089889761684366408,91962254898625885010124566758984382061532744534695543940,91962304588923328924073744497456479993885368542649402440,92141794528013135408707535135905191441133056018459722824,92141844218310579322656712874377289373485680027351844104,92147406694300486075913437285662821967928534799441527880,92147456384597929989862615024134919900281158808333649160],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p53 : p53.good = true := by decide +kernel

noncomputable def p54 : Packet :=
  ⟨[1156300305990688776,1155174408252294145,1154049607857079297,3381000403944464,1156302505010791440,3380999330203664,1156302503937050640],[],
   [92141844219821106360713435551228558044907024412508882049,92141893910118550274662613289700655977259648420462728264,92147456386108457027919337700986188571702503193473909890,92147506076405900941868515439458286504055127201427760200],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p54 : p54.good = true := by decide +kernel

noncomputable def p55 : Packet :=
  ⟨[1154054002658247696,1154054003731989520,1156302507158275088,1156302507158276112,1154054002659299344,1156300312429986832,1156301411941614608,1156300312429987856],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p55 : p55.good = true := by decide +kernel

noncomputable def p56 : Packet :=
  ⟨[1155177711058027536,1156302515748209680,1156302515748210704,1154049607832969232,3381001480839184,1156302502863323152,1154054001584521232,1154054002673976352],[],
   [42934714053426165916140529768448027051284176201641461794,42934714053426165916140529768448027493897947579613808674,42934714246773626787401032405562704475145470459899037730,42934714246773626787401032405562704917759241837871384610,43030495024730196857501994697398274751360844864115804193,43030495024730196857501994697398275193974616242088151073,43030495218077657728762497334512952175222139122373380129,43030495218077657728762497334512952617835910500345727009,704955181259374754777432686832491701276420295057100314660,705044975919972365452727121228613789705147955552523986980],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p56 : p56.good = true := by decide +kernel

noncomputable def p57 : Packet :=
  ⟨[1154049616421879840],[],
   [91974227434401250611322921163052167808991994320055863314,91974227440110154269860828912025620833091363884673304594,91974227440110154269860828912032306071227483647142823954,91974277124698694525272098901524265298622760558914717714,91974277130407598183810006650497718765443961505355810834,91974277130407598183810006650504404003472021265047504914,91980235661923327182395816987166320571071665142509963298,91980285352220771096344994725638418060702457771524900898,91986221972629747448462847504988122459852168788640368706,91986271662927191362412025243460220392096732796164393026,92069634261286211953823257708931886764515133596461336593,92069634266995115612361165457905339788614503161078777873,92069634266995115612361165457912025026750622923548297233,92069683951583655867772435447403984254145899835320190993,92069683957292559526310343196377437720967100781761284113,92069683957292559526310343196384122958995160541452978193,92075642488808288524896153533046039526594804418915436577,92075692179105732438845331271518137016225597047930374177,92081628799514708790963184050867841415375308065045841985,92081678489812152704912361789339939347619872072569866305,288116765188457338268021056476720272320439928961642931224,288116765381804799139281559113834950187023080984803378244,288116766564657231417969432985071592874373674653840393250,288116766564657231417969432985078278112509794416309912610,288116766758004692289229935622186270298234942521538126408,288116766758004692289229935622192955536263002281229820488,288116788572483448450181815960417905369991463856400245784,288116788572483448450181815960424590608019523616091939864,288116788765830909321442318597532582793852784499884131364,288116788765830909321442318597539268031988904262353650724,288116789948683341600130192498795313940801595063276749890,288116790142030802471390695135909990921941031550761312808,288117115949184808862699384708203160002838244027770504210,288117116142532269733959887345317837869421369662752498756,288117164178737272761348913745363000852708678465637991490,288117164372084733632609416382477677833848141339790943256,288117490093603878461560513076267331807437040270908359698,288117490286951339332821015713382009231406394528991618084,288117514939130232178049282614716495378064891369081816098,288117515132477693049309785251831172801818125621743723544,288206559849054948943315490872842360749167589457083372568,288206560042402409814575993509957038615750741480227046468,288206561225254842093263867381193681303101335149280838689,288206561225254842093263867381200366541237454911750358049,288206561418602302964524370018308358726962603016978567752,288206561418602302964524370018315043964990662776670261832,288206583233081059125476250356539993798719124351840687128,288206583233081059125476250356546679036747184111532381208,288206583426428519996736752993654671222580444995307799588,288206583426428519996736752993661356460716564757777318948,288206584609280952275424626894917402369529255558717195329,288206584802628413146685129532032079350668692046201754152,288206910609782419537993819104325248431565904523210949649,288206910803129880409254321741439926298149030158192940100,288206958839334883436643348141485089281436338961078436929,288206959032682344307903850778599766262575801835231384600,288207284754201489136854947472389420236164700766348805137,288207284947548950008115450109504097660134055024432059428,288207309599727842853343717010838583806792551864522261537,288207309793075303724604219647953261230545786117184164888],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p57 : p57.good = true := by decide +kernel

noncomputable def p58 : Packet :=
  ⟨[1156302503937048640,3381001477685312,1156302506084532288,3380999331250240,1156302503938097216,1154054002658246720,3385399526294530,3381001482929153,3381001481880578,2255103723570177],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p58 : p58.good = true := by decide +kernel

noncomputable def p59 : Packet :=
  ⟨[1155176608330417153,1154050709497316353,1155176608329368578,1154050708423574530,1156302508237259778,1154050708422526978,1156302508236212226,1152927008613729281,3381001479783428,2255101575037956],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p59 : p59.good = true := by decide +kernel

noncomputable def p60 : Packet :=
  ⟨[1155176606181884932,1129201669243908,1154050706276090884,1129201668196356,1154050706275043332,3381001481881604,1156302506088728580],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p60 : p60.good = true := by decide +kernel

noncomputable def p61 : Packet :=
  ⟨[1152924808516731908,1152924808515684356,1155176608329369604,1154050708423575556],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p61 : p61.good = true := by decide +kernel

noncomputable def p62 : Packet :=
  ⟨[1129201666101252,1154050706272948228,3381001479786500,1156302506086633476,1152924806368202756,1154050706276093956],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p62 : p62.good = true := by decide +kernel

noncomputable def p63 : Packet :=
  ⟨[3384300020958210,1156305804627805186,3383200510379010,1156304705117225986,3383200509331458,1156304705116178434,1155179906868446209,1154054008035345409],[],
   [42929478954557065232162799716842568919761470964524812294,42929478954557065232162799716842569362375242342497159174,42929479147904526103423302353957246343622765222849480710,42929479147904526103423302353957246786236536600821827590],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p63 : p63.good = true := by decide +kernel

noncomputable def p64 : Packet :=
  ⟨[3381001489220609,3381001489220610,1156302506096067586,1156303612048049154,1156303612047001602,1156301413026890753,1156300314589004801,3383200503040008,1156304705109886984,1155176608329368584],[],
   [42923118499434188735812656975392958590028263340539791378,42923118499434188735812656975394771536035827515272611858,42923118692781649607073159612507636013889557598931552274,42923118692781649607073159612509448959897121773664372754,91956543736593530041506632382542082144451305073155540998,91956543822229698288153201649738939227299779865930401798,91956593426890973955455810121014179634190157706088876038,91956593512527142202102379388211037602266175254808430598,92147357390363452726507305474301520055497583625966487555,92147407080660896640456483212773617545236436258899822595],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p64 : p64.good = true := by decide +kernel

noncomputable def p65 : Packet :=
  ⟨[1156303605604550664,1156301408728777736,1154048510478258184,1156303605598265352,1154048510474067976,3380999348028417,3380999346979842,3380999348028418,1156302503954875394,3380999346980866],[],
   [459889588104688547977754900606355904891101003192853481537,459889588105066179737269081275569019495444482283400169537,459895178348451338681417029700841044673651160748696684609,459895178348828970440931210370054159277994639839243372609],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p65 : p65.good = true := by decide +kernel

noncomputable def p66 : Packet :=
  ⟨[1156302503953827842,1154054002676073473,3381000423867393,1156302505030714369,1156302503956972546,1155178804147127297],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p66 : p66.good = true := by decide +kernel

noncomputable def p67 : Packet :=
  ⟨[1154054003751912449,1155178803071288324,1156300306011653121,1156300304937911298,3378801404806146],[],
   [484275473813684690078088441877854257005665193279569397766,901257179501907396687506188265085185259638014382381996038],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p67 : p67.good = true := by decide +kernel

noncomputable def p68 : Packet :=
  ⟨[1156300306011653122,3378800331065346,1156300304937912322,1156301407670764545,1156302507182392321],[],
   [42923118499099677557834697627340862935619132671861606418,42923118585069050298170249837961057319400424048594929682,42923118692447138429095200264455540802202284697137219602,42923118778416511169430752475075734300539860535812065298,43018899470403708499196162556291110635695801334335948817,43018899556373081239531714766911305019477092711069272081,43018899663751169370456665193405788502278953359611562001,43018899749720542110792217404025982000616529198286407697,91986076299799962928399690266488553515214743618768226370,91986076385436131175046259533685410598063218411543087170,91986125990097406842348868004960651004953596251500283970,91986126075733575088995437272157508973029613800219838530,92081483126684924270900026812368272470737882895173699649,92081483212321092517546596079565129553586357687948560449,92081532816982368184849204550840369960476735527905757249,92081532902618536431495773818037227928552753076625311809],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p68 : p68.good = true := by decide +kernel

noncomputable def p69 : Packet :=
  ⟨[1154048508345452546,3381001477686304,3381001477687328,1156302506084534304,3381001480832032,1156302506087679008,1156302503952778272,3380999345932320,1156302503952779296,3381001476669472],[],
   [91956642743755034975705440323899598390323655322261325830,91956692434052478889654618062371696322676252943010924550,92147456397524957660706113415659036301369933875072272387,92147506087822401574655291154131134233722531495821871107,288117984331660146102677191427685975215254739931292304514,288117984331660146102677191427685975215254739931292304516,288117984331660146102677191427685975215254739931292305411,288117984331660146102677191427685975215254739931292305413,288117984331660146102677191427685975215254739931292305414,288118685853115087292033847890651750579283652010895746088,288118685853115087292033847890651750579283652010895754280,288118685853115087292033847890651750579283652010896951299,288118685853115087292033847890651750579283652010896951301,288118685853115087292033847890651750579283652010896951302],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p69 : p69.good = true := by decide +kernel

noncomputable def p70 : Packet :=
  ⟨[1156302506083516448,3381001479782464,1156302506086629440,3385403821261826,1155181006376928257,1154055107543827457,1155181008523363330,1154055108617569282,1154055108616521730,3385399526294532],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p70 : p70.good = true := by decide +kernel

noncomputable def p71 : Packet :=
  ⟨[1133604007577604,1154055108614424580,1155181004228396036,1154055104322601988,1154055104321554436,1156306904135239684,1152929208709679108,1154055104319459332,1156306904133144580,1152929208707584004],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p71 : p71.good = true := by decide +kernel

noncomputable def p72 : Packet :=
  ⟨[3381013290943489,3381012217201666,1156302515766035457,1156302515764986882,1154054008051074049,1154054008052122625],[],
   [362172245000142234290039931381389938801537213858513569857,362172245000142234290039931381389939320225227192074913857,362172245000475438783728914324813275217026314902259779649,362172245000475438783728914324813275293100556857848776769,362172245000897497809068292719816168010116085650494163009,362172245000897497809068292719816168086190327606083160129,362172245001230702302757275663239504425821359472063383617,362172245001230702302757275663239504944509372805624727617,362174115694027575169633993823933132104995015453302736899,362174115694027575169633993823933132547608786831275083779,362174115694782838688662355162359361313681973634194835459,362174115694782838688662355162359361756295745012167182339,901623770411395154646183951680357225792382148353389070339,901623770411395154646183951680357226234995919731361417219,901623770412150418165212313018783455001069106533878614019,901623770412150418165212313018783455443682877911850960899],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p72 : p72.good = true := by decide +kernel

noncomputable def p73 : Packet :=
  ⟨[3381001505997825,3381001505997826,1156302506112844802,1156302515750306832,1154054008035345424,2259503918613505,3381001479787522,2255101575042049,1129201668200449,3381001481885697],[],
   [362274735714045356977337185506236677069107072270042671121,362274735714045356977337185506239056560742000249379498001,362274735714378561471026168449660013041982401935816534033,362274735714378561471026168449660579587609765740420540433,362274735714800620496365546844662905835072172684352833553,362274735714800620496365546844663472380699536488956839953,362274735715133824990054529788086242693391217883894401041,362274735715133824990054529788088622185026145863231227921,362275109853090034095638365472444311017829793425405519881,362275109853090034095638365472446123963837357600138340361,362275109853845297614666726810870540226516751606599534601,362275109853845297614666726810872353172524315781332355081],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p73 : p73.good = true := by decide +kernel

noncomputable def p74 : Packet :=
  ⟨[2255101575042050,1155176606181889026,1129201668200450,1154050706275047426,1152924808515688449,1155176608329373697,1154050708423579649,1152924808515688450,3381001479785476,1152929208711775236],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p74 : p74.good = true := by decide +kernel

noncomputable def p75 : Packet :=
  ⟨[1154055108618618884,1129201666102276,3381001479787524,1129201666103300,1154050706272950276,1152924806368203780,1155176606181889028,3301761357828,1152924806368204804,1154050706275047428],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p75 : p75.good = true := by decide +kernel

noncomputable def p76 : Packet :=
  ⟨[1156302506088732676,3381001477720065,3381001477719042,3381001477722113,3381001477722114,1156302506084569090,3380999331299329,1156302503938146305,3380999330250754,1156302503937097730],[],
   [361765910175352970139580047289958423431270418954853091333,361766284314064442764192244312742154308088124429086263301],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p76 : p76.good = true := by decide +kernel

noncomputable def p77 : Packet :=
  ⟨[1154054002658295809,3381001479783488,3381001479786560,1156302506086633536,3381001477718080,1156302506084565056,3385399526298626,1155181004228400130,1154055104321558530,3385399526296580],[],
   [704956745172492814437846580153777881972636858460041390085,704956745172828632300113515904600617105219121872965740549,705046539833090425113141014549899970401364518955481831430,705046539833426242975407950300722705533946782368406181894],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p77 : p77.good = true := by decide +kernel

noncomputable def p78 : Packet :=
  ⟨[1133599712614404,1154055104319461380,1152929204414715908,3384300014674945,3383200503048193,3383200503047170,3381001479794689,1156303605604558849,1156303605604557826,1155175508821946369],[],
   [410942307031732963780626285365594124616254191190389303301,410942307032404599505160156867239594881418718015835351045],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p78 : p78.good = true := by decide +kernel

noncomputable def p79 : Packet :=
  ⟨[3383200503041032,1156303605598266376,1155175508817749000,2259503914423297,1152929208709683201,1133604007578628,1152929208707585028,3381012217203714,3381011143476226,1156302515750323202],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p79 : p79.good = true := by decide +kernel

noncomputable def p80 : Packet :=
  ⟨[1154054008035361793,3381011143461904,1156302515750308880,3385403821263876,1154055108614428676,3381001505999873,1133604011772930,1152929208711779330,7704104930308,1152929208711777284],[],
   [901257884950101508312766138155765668895802500606863747092,901257884950101508312766138155770201260821411043695798292,901257884950479140072280318824978783500145979697209100322,901257884950479140072280318824983315865164890134041151522],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p80 : p80.good = true := by decide +kernel

noncomputable def p81 : Packet :=
  ⟨[7704104934401,1152929208711781380,2255101572944901,1129201666102278,3381001479787526,3301761356806,1152924806368203782],[],
   [410901585206643307712158442482183913452419180307629000722,410901585206643307712158442500748480569876329571710715922,410901585206643307712158505867804241490279150970631931922,410901585206979125574425378233006648585001443721761310738,410901585206979125574425378251571215702458592985843025938,410901585206979125574425441618626976622861414384764241938,410901585212373199987088033730596831652104049783780485132,410901585212373199987088033749161398769561199047862200332,410901585212373199987088097116217159689964020446783416332,410901585213044835711621905232242301917268576610434492428,410901585213044835711621905250806869034725725874516207628,410901585213044835711621968617862629955128547273437423628],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p81 : p81.good = true := by decide +kernel

noncomputable def p82 : Packet :=
  ⟨[2255101575042054,1155176606181889030,1129201668200454,1154050706275047430,1152924808515688454,3383200503041034],[],
   [901521253407255021137127792454879692263885547243002972225,901521253407588225630816775398301215290753312734044014657,901521253408010284656156153793304108083843083481976481857,901521253408343489149845136736729257888169692856250869825,901527590472980008339335243457061152022278590383186298913,901527590472980008339335243464486978869261450088818984993,901527590473735271858363604795487381230965548563776481313,901527590473735271858363604802913208077948408269409167393,901545549405792056813998012099512157174673934885217970188,901545549405792056813998012118076724292131084149299685388,901545549406169688573512192768725271779017413975563356178,901545549406169688573512192787289838896474563239645071378],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p82 : p82.good = true := by decide +kernel

noncomputable def p83 : Packet :=
  ⟨[3381001479785484,3382100991419402,1156303605598266378,1155175508817749001],[],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p83 : p83.good = true := by decide +kernel

noncomputable def p84 : Packet :=
  ⟨[3381001479783490,3381001479783492,3381001477686368,3381001477687392,1156302506084534368,2259499619456005,1133599712613382,3385399526298630,1152929204414714886,1155181004228400134],[],
   [362071949450280401077278203482815450521870989966119610433,362071949450613605570967186426236973548738755457160652865,362071949451035664596306564821239866341828526205294397505,362071949451368869089995547764665016146155135579568785473],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p84 : p84.good = true := by decide +kernel

noncomputable def p85 : Packet :=
  ⟨[1154055104321558534,7704100738054,3381011143461905,1133604007578630,1152929208707585030,3381001505999875,7704104930309,1152929208711779334,7704104934403,7704104934407],[],
   [361676182285669102346258485769512825596232972969005291540,361676182285669102346258485769515205087867900948342118420,361676182286002306839947468712936161569108302634779154452,361676182286002306839947468712936728114735666439383160852,361676182286424365865286847107939054362198073383332227092,361676182286424365865286847107939620907825437187936233492,361676182286757570358975830051362391220517118582873794580,361676182286757570358975830051364770712152046562210621460,361676556424713779464559665735720459544955694124368140300,361676556424713779464559665735722272490963258299100960780,361676556425469042983588027074146688753642652305578928140,361676556425469042983588027074148501699650216480311748620,411008501358922249915139633046121273136582497914656434193,411008501358922249915139633064685840254039647178738149393,411008501358922249915139696431741601174442468577659365393,411008501359258067777406568796944008269164761328788744209,411008501359258067777406568815508575386621910592870459409,411008501359258067777406632182564336307024731991791675409,411008501364652142190069224294534191336267367390807922698,411008501364652142190069224313098758453724516654889637898,411008501364652142190069287680154519374127338053810853898,411008501365323777914603095796179661601431894217461929994,411008501365323777914603095814744228718889043481543645194,411008501365323777914603159181799989639291864880464861194],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p85 : p85.good = true := by decide +kernel

noncomputable def p86 : Packet :=
  ⟨[],[1154054002659295232,1154054002658248704,1154054008026956800,1154048506176995328,3381001480830976,3381001477689344,1154048505101160448,2252900401156096,1155174405008003072,3380999331254272],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p86 : p86.good = true := by decide +kernel

noncomputable def p87 : Packet :=
  ⟨[],[1127001568055296,1154048506174902272,1155178803054514176,1154054002659299328,1152922606270156800,3378809970624512,1154049616421847040,1154049616422895616,1154049616422896640,1154049616422897664],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p87 : p87.good = true := by decide +kernel

noncomputable def p88 : Packet :=
  ⟨[],[1154048516912318464,1154049607840301056,3381001489219584,1155177703541841920,1155174405010104320,1154049604614889472],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p88 : p88.good = true := by decide +kernel

noncomputable def p89 : Packet :=
  ⟨[],[1154048506177003520,3381001480839168,1154049603553722368,3380999348027392,3380999348028416,1152925902670135296,1154054001600233472,1154054002673975296,1154054002676072448],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p89 : p89.good = true := by decide +kernel

noncomputable def p90 : Packet :=
  ⟨[],[1154054002676073472,1155174408252294144,1154049607857078272,1154049607857079296,3381001505996800,3380999331266560,1154054002658263040],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p90 : p90.good = true := by decide +kernel

noncomputable def p91 : Packet :=
  ⟨[],[1154054002659311616,1154049607840317440,1154054001600249856,1154048506172833792,3381001476669440,3381001477718016,1154054002657230848],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p91 : p91.good = true := by decide +kernel

noncomputable def p92 : Packet :=
  ⟨[],[1154049607831945216,1154047413103656960],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p92 : p92.good = true := by decide +kernel

noncomputable def p93 : Packet :=
  ⟨[],[1154049616421879808],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p93 : p93.good = true := by decide +kernel

noncomputable def p94 : Packet :=
  ⟨[],[1154049616422928384,1154054002674008064,3381001479786496,2255101575042048,1129201669246976,1154054008035345408,3381001489220608,3381001479794688],
   [],
   [4132674247237972394576,4132755307772066677378,4132755360823502717570,4132755360825616646786]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p94 : p94.good = true := by decide +kernel

noncomputable def p95 : Packet :=
  ⟨[],[3378802463879168,1155174409311367168,1154048510478266368,3380999348031488,1155178803071291392],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p95 : p95.good = true := by decide +kernel

noncomputable def p96 : Packet :=
  ⟨[],[1154054002676076544,1154054008052122624,3381001505997824,1154054008035361792,3381001489235968,3381001477720064,3381001480863744,3381001477722112,3378809970657280,1154049616422930432],
   [],
   [4132755362062803698320,4132755362062803698440,4132755364949825430208]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p96 : p96.good = true := by decide +kernel

noncomputable def p97 : Packet :=
  ⟨[],[3381001480871936,3380999331299328,1154054002658295808,1154054002659344384],
   [],
   [4132660733141360706128]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p97 : p97.good = true := by decide +kernel

noncomputable def p98 : Packet :=
  ⟨[],[1154049607840350208,7704104934400,1154048505100109828,2252900400105476,1155174405006952452,1127000494311428,1154048505101158404],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p98 : p98.good = true := by decide +kernel

noncomputable def p99 : Packet :=
  ⟨[],[3378800307996676,1152922605194317828,1155174405008003076],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p99 : p99.good = true := by decide +kernel

noncomputable def p100 : Packet :=
  ⟨[],[1154048506174902276,3381001505999872,3381001489268736,1154048505101156416,1127001568051264,1154048506174898240,1155174405010096192],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p100 : p100.good = true := by decide +kernel

noncomputable def p101 : Packet :=
  ⟨[],[1154048506176995392,1154048504042094656],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p101 : p101.good = true := by decide +kernel

noncomputable def p102 : Packet :=
  ⟨[],[1154049603553722432],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p102 : p102.good = true := by decide +kernel

noncomputable def p103 : Packet :=
  ⟨[],[1152925902670135360],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p103 : p103.good = true := by decide +kernel

noncomputable def p104 : Packet :=
  ⟨[],[1154054002658247682,1132498051401730,1154054002658248706,1154054008026956801,1154054008026956802,1155178807348430850,3381001477686276,3380999330203652,3381001477687300,1155178803053463556],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p104 : p104.good = true := by decide +kernel

noncomputable def p105 : Packet :=
  ⟨[],[1154054002658248708,2255103718328324,1129204885227524,1152927008608487428,1152927007535794180,1129201665052676,3378809970623490,1154049616422896641,2254011722892289,1155175516329739265],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p105 : p105.good = true := by decide +kernel

noncomputable def p106 : Packet :=
  ⟨[],[1154049616422896642,1154048516911269890],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p106 : p106.good = true := by decide +kernel

noncomputable def p107 : Packet :=
  ⟨[],[3378809970624516,1155174416818112516],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p107 : p107.good = true := by decide +kernel

noncomputable def p108 : Packet :=
  ⟨[],[1154049616422897668,1154048516912318468,1154048514764836868,3379899818575880,3378800307996680,1155177703541834760,1155177703541835784,1154051803636041736],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p108 : p108.good = true := by decide +kernel

noncomputable def p109 : Packet :=
  ⟨[],[1154054008026956808,1155174405006954504,1154049604611739656,3381001477689352],
   [],
   [4132755365087265964736]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p109 : p109.good = true := by decide +kernel

noncomputable def p110 : Packet :=
  ⟨[],[1154048505101160456],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p110 : p110.good = true := by decide +kernel

noncomputable def p111 : Packet :=
  ⟨[],[2252900401156104,1155174405008003080],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p111 : p111.good = true := by decide +kernel

noncomputable def p112 : Packet :=
  ⟨[],[1128100005941256,1154049604612788232],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p112 : p112.good = true := by decide +kernel

noncomputable def p113 : Packet :=
  ⟨[],[3380999331254280,1127001568055304],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p113 : p113.good = true := by decide +kernel

noncomputable def p114 : Packet :=
  ⟨[],[1154048506174902280],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p114 : p114.good = true := by decide +kernel

noncomputable def p115 : Packet :=
  ⟨[],[1152925903729201160],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p115 : p115.good = true := by decide +kernel

noncomputable def p116 : Packet :=
  ⟨[],[1155178803054514184],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p116 : p116.good = true := by decide +kernel

noncomputable def p117 : Packet :=
  ⟨[],[1154054002659299336,1152922606270156808,1154047406665375752,1155174408252294145,1154049607857079297],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p117 : p117.good = true := by decide +kernel

noncomputable def p118 : Packet :=
  ⟨[],[3381000403944464,3380999330203664,1154054002658247696,1154054003731989520],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p118 : p118.good = true := by decide +kernel

noncomputable def p119 : Packet :=
  ⟨[],[1154054002658248720,3380999331254288],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p119 : p119.good = true := by decide +kernel

noncomputable def p120 : Packet :=
  ⟨[],[1155178803054514192,1154054002659299344,1155177711058027536],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p120 : p120.good = true := by decide +kernel

noncomputable def p121 : Packet :=
  ⟨[],[1155177703541841936,1155174408228184080],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p121 : p121.good = true := by decide +kernel

noncomputable def p122 : Packet :=
  ⟨[],[1154049607832969232,1155174405010104336,1154049604614889488],
   [],
   [4132755365362143888136]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p122 : p122.good = true := by decide +kernel

noncomputable def p123 : Packet :=
  ⟨[],[1154048506177003536,3381001480839184,1154054001584521232,1154049616422896672,1154054002673976352],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p123 : p123.good = true := by decide +kernel

noncomputable def p124 : Packet :=
  ⟨[],[1154054002658263072,1154049607840317472,1154054001600249888],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p124 : p124.good = true := by decide +kernel

noncomputable def p125 : Packet :=
  ⟨[],[1154049616421879840,3381001477685312,3380999331250240,1154054002658246720],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p125 : p125.good = true := by decide +kernel

noncomputable def p126 : Packet :=
  ⟨[],[1154054002659295296,3381001480831040,1154049616422895680],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p126 : p126.good = true := by decide +kernel

noncomputable def p127 : Packet :=
  ⟨[],[1154049607840301120,1154054001600233536,1154054002673975360],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p127 : p127.good = true := by decide +kernel

noncomputable def p128 : Packet :=
  ⟨[],[1154049607857078336,1152927008613729281,3381001479783428,2255101575037956,1129201669243908],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p128 : p128.good = true := by decide +kernel

noncomputable def p129 : Packet :=
  ⟨[],[1129201666101252,3381001479786500,1154054008035345409],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p129 : p129.good = true := by decide +kernel

noncomputable def p130 : Packet :=
  ⟨[],[1154054008035345410,1155178807357867010,3381001489220609,3381001489220610],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p130 : p130.good = true := by decide +kernel

noncomputable def p131 : Packet :=
  ⟨[],[3381001479786504,1132500200984584,1129201669246984],
   [975776255987638794290919749005876682998832347893706547273,975776255987995519101810307215894607867295219145140097098,975782265676662502748377692298660253616219795846324183081,975782265677019227559268250508678178484682667097757732906,975783430310779750811640635867439341894326417251004211241,975783430311136475622531194077457266762789288502437761066,975783780979828863339677443099083853824294809368132870217,975783780980185588150568001309101778692757680619566420042],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p131 : p131.good = true := by decide +kernel

noncomputable def p132 : Packet :=
  ⟨[],[3378802463870984,1155174409311358984,1154048510478258184,1154048510474067976],
   [313551532258932335591363314714702693316038285351033348134,313641348842054506230201522166097272489011267073741004838],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p132 : p132.good = true := by decide +kernel

noncomputable def p133 : Packet :=
  ⟨[],[3380999348028417,3380999348028418,1154054002676073473,1132498069226498],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p133 : p133.good = true := by decide +kernel

noncomputable def p134 : Packet :=
  ⟨[],[1154054002676073474,3381000423867393,1155178804147127297,1154054003751912449],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p134 : p134.good = true := by decide +kernel

noncomputable def p135 : Packet :=
  ⟨[],[3380999348028420,1155178803071288324,1154054002676073476],
   [],
   [4132755363709922116256]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p135 : p135.good = true := by decide +kernel

noncomputable def p136 : Packet :=
  ⟨[],[3378801404806146,3378800331065346,1155174408252294146],
   [],
   [4132755308735146230416]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p136 : p136.good = true := by decide +kernel

noncomputable def p137 : Packet :=
  ⟨[],[1154049607857079298,1154048508345452546,3380999348031496],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p137 : p137.good = true := by decide +kernel

noncomputable def p138 : Packet :=
  ⟨[],[1155178803071291400,1154054002676076552,3381001477686304,3381001477687328,1154054008026956832,3381001480832032,3381001477689376],
   [313551058954719275947258496639603034955661197080164192323,313640875537841446586096704090997614128634187049209057347],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p138 : p138.good = true := by decide +kernel

noncomputable def p139 : Packet :=
  ⟨[],[3378809970624544,1154049616422897696,1154048516912318496],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p139 : p139.good = true := by decide +kernel

noncomputable def p140 : Packet :=
  ⟨[],[3381001480839200,3380999345932320,1154054002673977376,3380999331266592,1154054002659311648,3381001476669472,3381001479782464,3381001489219648],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p140 : p140.good = true := by decide +kernel

noncomputable def p141 : Packet :=
  ⟨[],[3380999348027456,1154054002676072512,1154054008051074049,1154054008052122625],
   [999327996566600141345458722924908715340653952202520502310,999327996566600141345458722924908715859341965536081846310,999340667785795800273759548872408365514326282746611212326,999340667785795800273759548872408365590400524702200209446,999812513132688820614994446581999307782198433997673300068,999825184351884479543295272529498957513365079554848555108],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p141 : p141.good = true := by decide +kernel

noncomputable def p142 : Packet :=
  ⟨[],[1154054008052122626,1155178807374644226,3381001505997825,3381001505997826,1154054008035345424],
   [999195500167919322618840498534363826152473356578395885605,999195549664869305661529173635721246218217246981890347045,999206724500116392193738185531717484429920118687672717379,999206773997066375236426860633073091549662635854093504579,999232023093836221882766408618333406065115980984181952549,999232066938507710050339837426716784777447175560762642499,999244743809981863853755909667190476304658834747522388005,999244787654653352021329338475572042071003852024920035395,999519558326143041026876534225677916538573845965599588426,999519558326143041026876534225680296030208773944936415306,999532229545338699955177360173177566269632405131717951562,999532229545338699955177360173178132815259768936321957962,999620951372390657414548400676904518974563315745229586514,999633622591586316342849226624402356202336168505644367954],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p142 : p142.good = true := by decide +kernel

noncomputable def p143 : Packet :=
  ⟨[],[3381001489220624,3381001489236000,3381001505996864,2255101575042049,2255101575042050,3381001479785476,1129201666103300,3301761357828,3381001477720065],
   [],
   [4132755367011411428032,4132755367011411428128]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p143 : p143.good = true := by decide +kernel

noncomputable def p144 : Packet :=
  ⟨[],[1155178807348463618,3381001477722113,3381001477722114],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p144 : p144.good = true := by decide +kernel

noncomputable def p145 : Packet :=
  ⟨[],[3381001477720068,2255103718361092],
   [680961355892804137459973346015312866945675635489253966085,680961379276809422361278544080059585117979042684283961477,681152869606215316906184450708931812735403890899780129044,681152892990220601807489648773678531018387762537067335948,681398356663947331576488024920881847948929576083644580105,681398380048330248237307403654841680753246578479986868361,681488477240123854225022320729713237402626470211114799384,681488500624506770885841699463673070428304401493582319768],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p145 : p145.good = true := by decide +kernel

noncomputable def p146 : Packet :=
  ⟨[],[1129204885260292,1152927008608520196,1129201665085444],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p146 : p146.good = true := by decide +kernel

noncomputable def p147 : Packet :=
  ⟨[],[3378809970657281],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p147 : p147.good = true := by decide +kernel

noncomputable def p148 : Packet :=
  ⟨[],[1154049616422930433,1154048516911302658],
   [165618543109828504164000615463644065777932982549689426186],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p148 : p148.good = true := by decide +kernel

noncomputable def p149 : Packet :=
  ⟨[],[3378809970657284,1155174416818145284],
   [18402469114040539907887945414501122102469001563255099540,18408477341562616478960841238612970206357793973198950680,18440482771627516692790423257000072623810252368698745153,67467340424247189596611176487736608221611907537007039620,67467465445458380613071448292493619180053489898376959240,165516450793405692975205083733845062664302849330768007427,165606245454003303650499518129967151093159425296822460675,460569667678679316254848423303106290548210024745250623682,508801042191127587951136946909999459577450596641872298305,509470994579152267542658150059751263253701731521132777794,729857210816242054541416874969484390990552048126443397448,729904932765818913704548569118144876564119266465072038210,827605330722597687534100827804282062136061882415238947096,827605332184078330804094191788527363150371824282806862098,1048239418795693357577448484247245916484030428568450503426],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p149 : p149.good = true := by decide +kernel

noncomputable def p150 : Packet :=
  ⟨[],[1154049616422930436,1154048514764869636,3380999331299329,3380999330250754],
   [18402372575010960891058178628281187992402916321960444165,18402419606029556026782074004330571552198160189093003525,18408777034702975312735294497647964931847590597515444489,18408801972261798538178190447522068901329179446274785545,18427013492616359914259092754560784524114315344635240769,18427762044420873883383725899329871899758994059388330305,67479359819418622450794772516543318572035522982392649764,67479461371325566533627250169106037149928631924010555464,67480415017889002443245930459882119170948395408416592908,67480538492321813173911157562448536137798006414999851560,165516398099423927201173886654470410684234815777517351173,165516398099423927201173886654470410684234840035492638981,165516401285397322462677165131073910831017083936469954821,165516401285397322462677165131073910831017172515875467525,460287958870995765613744066559053789945863750697211695380,460377779730174324344836608293183161150417090234654167332,484275470599194298561732108954611685102842827769117938242,508800945652096702250018203720079826108891973410645655873,508800992683119217438609028307228307744164831247574647105,509087867680302564405327811183074340423683824737567396162,509279429901936069303205057863676750373760894644931023170,729863194107293694231996158093217592182000918502076203336,729904935870774044664415950011430991566784141549735395650,730150559034360744286506771159051371077704139407025586472,730192274399492864212358820718225614335457098998343582018,827605311922866949107994176900131170643766590072079040706,827605750356609150830538156408059152806845434893623836760,827605753279234619508257948625729097290488847158990815314,827610965011576644340278856530095647103135377511766638760,1048239465370353771472452363890904754142235039732224758338],
   [4132660733141360706128]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p150 : p150.good = true := by decide +kernel

noncomputable def p151 : Packet :=
  ⟨[],[1154054002658295809,1154054002659344385],
   [165618914153552315252825500009973440718383712936277598482],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p151 : p151.good = true := by decide +kernel

noncomputable def p152 : Packet :=
  ⟨[],[1154054002658295810,3380999331299332,1155178803054559236],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p152 : p152.good = true := by decide +kernel

noncomputable def p153 : Packet :=
  ⟨[],[1154054002659344388,1155177703549222913,1155174408235565057,1154049607840350209],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p153 : p153.good = true := by decide +kernel

noncomputable def p154 : Packet :=
  ⟨[],[3381001479783488,3381001479786560,1129201669247040],
   [606910592167403431591999362765634275592259368240766566665,606910592167403431591999362785127071065589374968052367625,606922931648696650397072966300440773892567689345116971273,606922931650695877359206863941487996912820807213777461513,607005998994288392934499699311513994547782507517172039946,607005998994288392934499699331006790021112514244457840906,607018711158499131119817444785952835500260840884320899338,607018711160498358081951342427000058520513958752981389578],
   [4132728348711376781872]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p154 : p154.good = true := by decide +kernel

noncomputable def p155 : Packet :=
  ⟨[],[3380999348028480,1154054002676073536],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p155 : p155.good = true := by decide +kernel

noncomputable def p156 : Packet :=
  ⟨[],[3380999348031552,1155178803071291456,1154054002676076608,1155174408252294208],
   [754969774723176918843830722820742270545007731208249975057,754970148861887084784153943439826302035662782581449986322,755071542005208358667650901766942868384010650373304393889,755071916143918524607974122386026899874665701746504405154],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p156 : p156.good = true := by decide +kernel

noncomputable def p157 : Packet :=
  ⟨[],[1154049607857079360,3381001477718080,3381001480863808,1154049616422928448,1154054002674008128,1152928107051623425],
   [165899494592899544960687910516691331865902235834772562212,582355472330054239653887791094641917693939389812676075654,582445266990651850329182225490764006122667050308116516997],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p157 : p157.good = true := by decide +kernel

noncomputable def p158 : Packet :=
  ⟨[],[3381001479794689,3381001479794692,3379901974458369],
   [165624875506890741808103557709101555528878163991248150832,582355866758871721988967156975950700116980758591406432298,582445661419469332664261591372072788545708419086846873641],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p158 : p158.good = true := by decide +kernel

noncomputable def p159 : Packet :=
  ⟨[],[3378802463879169,1155175508821946369,1154049609988845569],
   [190723890763263660735674531568857560637670687226068275298,190807702116104898102347276921534044980942698577123233954,582355121553605152033085678674529972352112955908711080074,582355515982422634368165044555841287069996338800297566258,582444916214202762708380113070652060780840616404151521417,582445310643020245043459478951963375498723999295738007601],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p159 : p159.good = true := by decide +kernel

noncomputable def p160 : Packet :=
  ⟨[],[1155174409311367169,1154048510478266369,2257300596200456],
   [190813686879676213271728704532557458209153317334354661474,313014516369658092339858900821383967108234433847783178377,313014516369658092339858964188439728028637255246704394377,435379144712254582656163507661372891944285439404605214851,435379144713209768871405195398797362081927888645969449091,435647832635649771477828197850585377636237260040492400713,435647832635649771477828261217641138556640081439413616713,582355143390493543749982882462605605538622083729052459090,582444938051091154425277316858727693967349744224492900433,606905720892195091874763324264972616279904130895974809737,606905720892195091874763387632028377200306952294896025737],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p160 : p160.good = true := by decide +kernel

noncomputable def p161 : Packet :=
  ⟨[],[2255101575042056,1155175508817749000,3378802456539144,3378809972731920],
   [165624875505269146605483777313580689540678545049263448368,165905856507904989841613338866132199810090927473733878056,190508779250584382872447395392396360486455597659838370065,190514391416871733539653297542153991013251076440803402002,190604560130543341908624383290163252853769219924723781905,190610172296830692575830285439920883380564698705688813842,313015285027506453705656524877630055037186293333447786533,313015285027842271567923460609883689580758068600124850213,435379517211770958637299346508484303434609608164028592389,435379517213103776612055278263608548507987869748814819589,435659825627077674396260480632846432710531303199943540997,435659825627410878889949463594838869715138978778445889797,606917669951934173085527613646691825606986650082628227340,606917669952267377579216596571546061433573349369441308940],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p161 : p161.good = true := by decide +kernel

noncomputable def p162 : Packet :=
  ⟨[],[3378802463879184,1155174409311367184,1154048510478266384],
   [191095041662043544494675165720878812020273127731841028146,191095044756313754688046371527350101245674487550989914258,386207364532071945271941981824782675632314622219894497442,386207389377220667228916570694018724086988911076310098018,386302771358956906614442318370662394587837761496299966625,386302796204105628571416907239898443042512050352715567201,729581860802459588361679271121601420711194976343229563104,729581885647608310318653859990837470188873311497316827360],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p162 : p162.good = true := by decide +kernel

noncomputable def p163 : Packet :=
  ⟨[],[1154054002663514128,1154054008026996737,3381001480871937],
   [18701663418951245995600368697873472497923374761804120344,18707999028549075459750781671623297584813583229377978664,117147065199775092149063668214123068464209342402983477290,190341164216957752296382897946554289434515691432583479592,190347499826555581760533310920304114521405899900157337880,436061075466146557432371365864177671766846278158279360554,460090037934430559591020999018443896042956176259458089250,460093764489553305778848110997427472936453781587917635874,460093764489930937538362291666640587540797260678263030056,484563537110559882331862494724688708554772328647031423522,484569872720157711796012907698438533641662537114605158932,607401171768367586394801865387745452132238079839926042892,803365741443992757669563216724698084376737637269533966498,803518813287306926670393450891587378401515788550489575689,975005113825244813041247684424160725856133387747086999625,1023996482614757860250784658983983717205183108053490503976,1024001988093721355833237227768831416991098425992269701400,1024002843069882043431423841496182705862593107616661152072,1024008348548845539013876410281030405648508425555440419112],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p163 : p163.good = true := by decide +kernel

noncomputable def p164 : Packet :=
  ⟨[],[3381001477722120,3381001480871952,1154054008035345472,3381001489220672,3381001489236032,3381011143476226],
   [190604562083010606761501419698926854931060097810918822177,190610174249297957428707321848684485457855576591883854114,312653468751766230031864249183308757633142830780767293699,312653468751766230031864249183308757633403975787480371459,312653489389100150888377186995577503683155590020036047113,312653489389100150888377186995577503683416735026749124873,607305426882706538192767444363309347112955137948509298954,607305426884394774294124957943320918285575365947354800394,607306124208076783143803625781508960748595151501523169546,607306124209387387485646958692307417316349610396597104906,607306544931459096333499870182206375069465174736904675587,607306544933147332434857383762217946242085402735750177027,803411352006388467188975673787530994571521760895210639625,803411352006388467188975673787530994571782905901923717385,975242305099964703083289937499396037203732727166132330761,975242305100970849985801768348164544981168144096011002121,975247917266252053750495839649153667730528205947097354506,975247917267258200653007670497922175507963622876976025866,975338061231784406792621462572073344356584861181680312581,975338061232120224654888398322898458980802052573538836741,975343673398071757459827364721830974883380339962645336326,975343673398407575322094300472656089507597531354503860486,999762321102383865324280041549670820489989151992796450961,999762321102383865324280041549670822228170316675042021521,999767933268671215991485943699428451016784630773761482898,999767933268671215991485943699428452754965795456007053458,999858077319168101555724264387899514903139005356197679237,999858077319168101555724264387901894394773933335534506117,999863689485455452222930166537657145429934484137162711174,999863689485455452222930166537659524921569412116499538054],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p164 : p164.good = true := by decide +kernel

noncomputable def p165 : Packet :=
  ⟨[],[1154054008035361793,1154054008035361794,3381011143461904,3381001479794704,3381001505999873,1154054008051106817],
   [312946792327741362271064676656786190721643770324480794892,312946792327741362271064676656786190722040271740923388172,313126425493985703548741091559575349067589680993338024204,313126425493985703548741091559575349067986182409780617484,313642657108266443556005602404283211058574960340836196620,313642657108266443556005602404283211576110333644767404300,313642657108602261418272538155105946191157223753357893906,313642657108602261418272538155105946708692597057289101586,582356239624432507880713224500491611697043274820470595724,582356239624432507880713224500491611775422796835319865484,582356261460987695103921445345143908500229136037663891540,582356261460987695103921445345143908578608658052513161300,582356270207250726319730494552787294437318890139437654100,582356270293220099060066046754439146636626278720290840724,632162738719868757981078739098837519934915140323247235110,632162738719868757981078739098837519935311641739689828390,974787760563484103491229099623356077818508097785524543754,974787760565828295105652767860616726954517753139959062794,974794096173081932955379512597105902905398306253098295558,974794096175426124569803180834366552041407961607532814598,999702141207692387799434770074881901057793359782544056466,999702141208025592293123753018305237473390547215201771660,999729237448048502739538266391680460427442407467959623826,999729237448381707233227249335103796843039594900617339020,999812534992033888522240106605535456638499951846271270994,999812534992033888522240106605535457156035325150202478674],
   [4132755365362143888064,4132755365362143888136]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p165 : p165.good = true := by decide +kernel

noncomputable def p166 : Packet :=
  ⟨[],[1154054008035393537,3381001489268737,1154054008035361824,1154054008052122688,3381001505997888,7704104930308],
   [312725722651732584205030325443935484427406782699604828481,312725722651732584205030325443935485497056730196371333441,312726120082790502260872784561892271405641832547641237697,312726120082790502260872784561898390098417361637364506817,435336590254247416564065810609721551718676320881402470661,435336590254247416564065810609721552788326268378168975621,435342599852261707643070090571682040771886300355583320201,435342599852261707643070090571688159464661829445306589321,803034590043508287165612867200006042427889356258589057345,803034590043508287165612867200006043497539303755355562305,803034939348441722848155079323106311758835320135656693953,803034939348441722848155079323112430451610849225379963073,975012219452458035402976845045303210367519631183360213066,999716648182106594976322328348295163584145392750760738866],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p166 : p166.good = true := by decide +kernel

noncomputable def p167 : Packet :=
  ⟨[],[3381001505999876,7704104934401,7704104934408,3381001505999936],
   [974807915847092613019215478815521130826584976565861507338,974807915849100986771372211301959044829742218500829765898,974807965344042596061904153916878551335076306319514378530,974807965346050969814060886403316465338233548254482637090,999296070201381665094419320296809086659112653055968043156,999296070201381665094419320296809086659239004465466073236,999308741420577324022720146244308736832893069991115595924,999308741420577324022720146244308736833019421400613626004,999319039245715580303602793985661607858146085378719850534,999346245098694495061425155578822621466430629153509318694],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p167 : p167.good = true := by decide +kernel

noncomputable def p168 : Packet :=
  ⟨[],[3381001489268800],
   [313308545851190275994850347725143736483516275343227232417,313308545851190275994850347725146134860005448782717526177,313409589683491497109984944470735820378641552264256962850,313409589683491497109984944470735820379069571181509755170,631904142348913195808181899820207050427909710465942708514,631904142348913195808181899820207050428337729383195500834,631904273370251386215298980970859045891563230402082791588,631904273370251386215298980970859045891991249319335583908,631916464171851090761843537022153406051420278833080307971,631916464171851090761843537022155804427909452272570601731,631916595193189281168960618172805401515073798769220133123,631916595193189281168960618172807799891562972208710426883,975250645609332478184324459658395670452487059081252978978,975250645610673136264814249854287212266259055668728578338,975256981218930307648474872632145495539377267548826771620,975256981220270965728964662828037037353149264136302370980,975261713829554551340844473802591593120299999098357293322,975261713830895209421334263998483134934071995685832892682,975261738578029542862188811353270303374545663975183761548,975261738579370200942678601549161845188317660562659360908,975435822257687447780979848954142442782423737979372179746,975435822258023265643246784704967576291495174831384170786,975442157867285277245130261927892267869313946446945722657,975442157867621095107397197678717401378385383298957713697,975459237140979858530523736391608562808823081495041741089,975459237141315676392790672142433696317894518347053732129,975459261889454850051868073942287273063068746371867943202,975459261889790667914135009693112406572140183223879934242,999770574093257634873832616561697842869791446340483703050,999770574093257634873832616561697842870219465257736495370,999776909702855464337983029535447667956681654808057503884,999776909702855464337983029535447667957109673725310296204,999810451165432208559955804102358506651982758459919089930,999810451165432208559955804102358506652410777377171882250,999955750826242625814622744275872966685936119163866648835,999955750826242625814622744275875365062425292603356942595,999962086435840455278773157249622791772826327631440191747,999962086435840455278773157249625190149315501070930485507,999995627898417199500745931816533630468127431283301490833,999995627898417199500745931816536028844616604722791784593],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p168 : p168.good = true := by decide +kernel

noncomputable def p169 : Packet :=
  ⟨[],[1132498069226562,3378801404806210],
   [484392316649194065002100775102362075933991757243574813448,484397928901785299587620188809862936175936395052684772424,484403540638560297731126289253642632771524431228468036648,484486507416822397803881775478745509617072370654003627048,484493241827636011989364194411637882507803861766048416840,484517935186558782617251957016235783085769760176968466712,509112732203526723000734461298144310109543604443962549281,509112732203548936633647060161039199203916750272806392866,509232524075692077636392421782125026822511760477570863650,509232524075714291269305020645019915916884906306414715425,1048356226624008189019375052861440182986962159370438214728,1048361751100190766410960980771609353744313768845788677160,1048372997355288721024627581722697406183657483256774165016],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p169 : p169.good = true := by decide +kernel

noncomputable def p170 : Packet :=
  ⟨[],[1155174408252294210,1154049607857079362],
   [18545805999014260002159972800303291138140773811535413412,18551792315785083721134553928665290312575097554730418452,18623558177252327548054581659357693668326584717909623842,18629544494023151267029162787723920984139467106264746002,67553354973503834947468010673419277613885918522751664736,67553392139031139642085360623786523361754193949608690196,67559715422896819168888625533507762783807789942419112528,67559729210108224024172100152850528307438269409817838116,67648009035639275366324580042082576615613366394104914528,67648048941482150056384901624358883706512303675836540938,67654369485032259587745194902166833644156679168612246096,67654386012559234438471641153418660510817820490886161418,141119652553405924389697841207819272485322990321377265674,141214240664990070563979328534360302685856188874039018506,165633244137673988515066730734517182517524587328508920866,165639581208749766212864493859881488104716124798786537490,165727832250747754778781318278719709540929653048798233184,165734169321823532476579081404079786986742631873916256848,263745142230408489038393544115737104302403427688457249328,263751103701297540914277773899331714396347627074553782832,263822894407602515837396006418731719397051384639168905748,263828855878491567713280236202330557632374142670425489956,508939539925804695537520771916398751087661198349712835120,508939564679630477554455421592117217229633427696251454000,509017291808334881750899317918693757463908294331944339474,509017316562160663767833967594407995464501965033323299874,1023937751813979356809280615374665026638088023545754305548,1023956763009080365445993232628524217348850648170566828580,1024033135165871992840470811438332296730583316318046750732,1024052146360973001477183428692191487441284154741635465752],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p170 : p170.good = true := by decide +kernel

noncomputable def p171 : Packet :=
  ⟨[],[3378809970624608,1154049616422896736],
   [509202573779896886238060447872277669748017665515276739329,509202573779919099870973046735172558842390811344120582914,509406130083752204806092257786729102202733114606674387713,509406130083774418439004856649623991297106260435518231298],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p171 : p171.good = true := by decide +kernel

noncomputable def p172 : Packet :=
  ⟨[],[1154049616422897760],
   [67445183575051570153227712403186084978128248609425085536,67451544223900845964641578221712865663314682988250305168,67455659459935829963344838567808975963261249356995039880,67461292007654743649635801577013286002508662574632277060,67468380466480295000739274241551177385240077989876995108,67474037762674200208374574801434197679589833147419267608,67484529884695758592836047418321680300267982139630912009,67490940030495017446938588338205881494802423335189103621,165531433181441092863534652038252114066443323426732380681,165620878538193654201236157567892268634418263789438313478,263620834454800237693779132885079709495545721967979401737,263633505771047258817224390820349812986028603653436806149,1024776075003501900506419538669526586334897795760531716102,1024782485051872165405863466932427219608814631639189567498,1024786641916240854087657051859989492239769856426023860242,1024799387477535218015621141778082611888646253658527250498],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p172 : p172.good = true := by decide +kernel

noncomputable def p173 : Packet :=
  ⟨[],[1154048516912318560,3380999331266656,1154054002658263136],
   [141143550475832012645181529825534329619123475217683728390,141143550476209644404695710494747444223466954308029335558,141203460892948175230231966799996647545515591951844780038,141203460893703438749260328138422876754202550132535797766,459870805070984184407840609778395407051336282895406408328,459877140680582013871991022752145232138226491362980012616,459881985558509765815164867967365686616436650779359978024,459888321168107595279315280941115511703326859246933975576,459966213541932948054543321317971946945507231902019961480,459971803785695738758205450412457086728057415843996648008,459978884761128606982844147265471597119287648837167366696,459984475004891397686506276359956736901837832779144446488,508903278539120689174828933457276009626479419513339216480,508903278635794419610459184775833348338410066641764385424,508903278711059434655500037878516397508598286724448420496,508903278807733165091130289197073736220528933852873622152,509034594455885468658496259843388856407156541519494021656,509034594541854841398831812054009050348215975125048721960,509034594649232929529756762480503533831017835776344425032,509034594735202302270092314691123727772077269381898732168],
   [1365369840620221833314,1365369840620221841508,1365369840620221857896,1365369854918974505264]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p173 : p173.good = true := by decide +kernel

noncomputable def p174 : Packet :=
  ⟨[],[1154054002659311712,1154049607840317536],
   [18533695814472226306692122341104497074429208247276995204,18647459028748859733329990663479216831264166044657550402,67583324531719484734861493371201698339952934952978711052,67583346539874986207895930078872249175690324005135991308,67660025525002348009682599535847363413847158251627815448,67660114927788672320986714200982594220774735337352406050,141143176347159713745006981397977241101537456362900571170,165663105001748292049145272711613227512243632659616859202,165739874850812030307118390681942631215218841823400264324,263733151886194655522531125293713543923123891798045696584,263846817179178801681540337155988233564695681642151330384,508904377748850430652166188108585894336852154926676345476,509006070763652418517340227916333858746157357842594858050,1024010686659176353790081660105821781545718139413921890828,1024105274954933730442720319693885100620936243637683307544,1048236154965974570588509731560745733597633637937060647458,1048236155142264574751472260301984985259904011621699818114,1048237202869426814592984667949540180495029227997377209377,1048237203312996476697492620656883813088960366290923557954,1048241619784439280646914650333243741380531972425957557505,1048241620011904268303349053569508669044560183807096964353,1048242765539098693395479854345063426287423102447279229057,1048242765874621245013106937931666503850372929244354398337],
   [1477221287147500404897,4132683587040971985568]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p174 : p174.good = true := by decide +kernel

noncomputable def p175 : Packet :=
  ⟨[],[1154054001600249952],
   [459762005046242356343088018386932656347500493768163873888,459762005046242356343088018386936999863595362718652060768,459762005046619988102602199056145770951843972858509284496,459762005046619988102602199056150114467938841808997471376,459767595290005147046750147481417796130050677710138675808,459767595290005147046750147481422139646145546660626862688,459767595290382778806264328150630910734394156800484086416,459767595290382778806264328150635254250489025750972273296,459774651693292473444980510711677522313799110082192544392,459774651693292473444980510711681865829893979032680731272,459774651693670105204494691380890636918142589172537955460,459774651693670105204494691380894980434237458123026142340,459780241937055264148642639806162662096349294024169230920,459780241937055264148642639806167005612444162974657417800,459780241937432895908156820475375776700692773114514641988,459780241937432895908156820475380120216787642065002828868,459787322912488132373281336659177172487579527017339949608,459787322912488132373281336659181516003674395967828136488,459787322912865764132795517328390287091923006107685360676,459787322912865764132795517328394630608017875058173547556,459792913156250923076943465753662312270129710959317029400,459792913156250923076943465753666655786224579909805216280,459792913156628554836457646422875426874473190049662440468,459792913156628554836457646422879770390568059000150627348,459806354313427162592140909203181431955731953041176691209,459806354313427162592140909203185775471826821991664878089,459806354313804794351655089872394546560075432131522298377,459806354313804794351655089872398890076170301082010485257,459811944557189953295803038297666571738282136983153558533,459811944557189953295803038297670915254377005933641745413,459811944557567585055317218966879686342625616073499165701,459811944557567585055317218966884029858720485023987352581,459857786011837483625911575551896406793678684417752589408,459857786011837483625911575551900750309773553368240776288,459857786012215115385425756221109521398022163508098000016,459857786012215115385425756221113864914117032458586186896,459863376255600274329573704646381546576228868359727391328,459863376255600274329573704646385890092323737310215578208,459863376255977906089087885315594661180572347450072801936,459863376255977906089087885315599004696667216400560988816,459870432658887600727804067876641272759977300731781259912,459870432658887600727804067876645616276072169682269446792,459870432659265232487318248545854387364320779822126670980,459870432659265232487318248545858730880415648772614857860,459876022902650391431466196971126412542527484673757946440,459876022902650391431466196971130756058622353624246133320,459876022903028023190980377640339527146870963764103357508,459876022903028023190980377640343870662965832714591544388,459883103878083259656104893824140922933757717666928665128,459883103878083259656104893824145266449852586617416852008,459883103878460891415619074493354037538101196757274076196,459883103878460891415619074493358381054196065707762263076,459888694121846050359767022918626062716307901608905744920,459888694121846050359767022918630406232402770559393931800,459888694122223682119281203587839177320651380699251155988,459888694122223682119281203587843520836746249649739342868,459902135279022289874964466368145182401910143690765402634,459902135279022289874964466368149525918005012641253589514,459902135279399921634478647037358297006253622781111009802,459902135279399921634478647037362640522348491731599196682,459907725522785080578626595462630322184460327632742269958,459907725522785080578626595462634665700555196583230456838,459907725523162712338140776131843436788803806723087877126,459907725523162712338140776131847780304898675673576064006,631454447252618652716654181270532754774665403927359984645,631454447252618652716654181270537098290760272877848171525,631454447252951857210343164213956091190262591360017503237,631454447252951857210343164213960434706357460310505690117,631454600110846541524957442612960082815594510519523414537,631454600110846541524957442612964426331689379470011601417,631454600111179746018646425556383419231191697952180933129,631454600111179746018646425556387762747286566902669120009,631549854079503614059154517816412473730188543203748684806,631549854079503614059154517816416817246283412154236871686,631549854079836818552843500759835810145785730636406203398,631549854079836818552843500759840153661880599586894390278,631550006937731502867457779158839801771117649795912114698,631550006937731502867457779158844145287212518746400301578,631550006938064707361146762102263138186714837228569633290,631550006938064707361146762102267481702809706179057820170,729575740231653007171526342774047968529933868443596522640,729575740231653007171526342774047968529933868443613299856,729575740231653007171526342774052312046028737394084709520,729575740231653007171526342774052312046028737394101486736,729575763610327020173807813744021304191032857268790264928,729575763610327020173807813744021304191032857268807042144,729575763610327020173807813744025647707127726219278451808,729575763610327020173807813744025647707127726219295229024,729575787010409748566678682929868929393874273139725337696,729575787010409748566678682929868929393874273139742114912,729575787010409748566678682929873272909969142090213524576,729575787010409748566678682929873272909969142090230301792,729575810389083761568960153899842265054973261964919276688,729575810389083761568960153899842265054973261964936053904,729575810389083761568960153899846608571068130915407463568,729575810389083761568960153899846608571068130915424240784,729581725080856570534687410459738242350406821497428051076,729581725080856570534687410459738242350406821497444828292,729581725080856570534687410459742585866501690447916237956,729581725080856570534687410459742585866501690447933015172,729581748459530583536968881429711578011505810322621858884,729581748459530583536968881429711578011505810322638636100,729581748459530583536968881429715921527600679273110045764,729581748459530583536968881429715921527600679273126822980,729581771859613311929839750615559203214347226193557062692,729581771859613311929839750615559203214347226193573839908,729581771859613311929839750615563546730442095144045249572,729581771859613311929839750615563546730442095144062026788,729581795238287324932121221585532538875446215018751263764,729581795238287324932121221585532538875446215018768040980,729581795238287324932121221585536882391541083969239450644,729581795238287324932121221585536882391541083969256227860,729587661416199057400408849051988561327597971217683186820,729587661416199057400408849051988561327597971217699964036,729587661416199057400408849051992904843692840168171373700,729587661416199057400408849051992904843692840168188150916,729587684794873070402690320021961896988696960042875093640,729587684794873070402690320021961896988696960042891870856,729587684794873070402690320021966240504791828993363280520,729587684794873070402690320021966240504791828993380057736,729587825141847652283442039597361924351389387654131253896,729587825141847652283442039597361924351389387654148031112,729587825141847652283442039597366267867484256604619440776,729587825141847652283442039597366267867484256604636217992,729587848520521665285723510567335260012488376479325242500,729587848520521665285723510567335260012488376479342019716,729587848520521665285723510567339603528583245429813429380,729587848520521665285723510567339603528583245429830206596,729593646265402620763569916737678835148070924271514567824,729593646265402620763569916737678835148070924271531345040,729593646265402620763569916737683178664165793222002754704,729593646265402620763569916737683178664165793222019531920,729593669644076633765851387707652170809169913096706491024,729593669644076633765851387707652170809169913096723268240,729593669644076633765851387707656514325264782047194677904,729593669644076633765851387707656514325264782047211455120,729593809991051215646603107283052198171862340707962946120,729593809991051215646603107283052198171862340707979723336,729593809991051215646603107283056541687957209658451133000,729593809991051215646603107283056541687957209658467910216,729593833369725228648884578253025533832961329533156934724,729593833369725228648884578253025533832961329533173711940,729593833369725228648884578253029877349056198483645121604,729593833369725228648884578253029877349056198483661898820,729599631114611410863886890038167906402514029285073896592,729599631114611410863886890038167906402514029285090673808,729599631114611410863886890038172249918608898235562083472,729599631114611410863886890038172249918608898235578860688,729599654493285423866168361008141242063613018110265819792,729599654493285423866168361008141242063613018110282597008,729599654493285423866168361008145585579707887060754006672,729599654493285423866168361008145585579707887060770783888,729599794840260005746920080583541269426305445721522405928,729599794840260005746920080583541269426305445721539183144,729599794840260005746920080583545612942400314672010592808,729599794840260005746920080583545612942400314672027370024,729599818218934018749201551553514605087404434546716394532,729599818218934018749201551553514605087404434546733171748,729599818218934018749201551553518948603499303497204581412,729599818218934018749201551553518948603499303497221358628,729605615963814974227047957723858180222986982338905326688,729605615963814974227047957723858180222986982338922103904,729605615963814974227047957723862523739081851289393513568,729605615963814974227047957723862523739081851289410290784,729605639342488987229329428693831515884085971164097249888,729605639342488987229329428693831515884085971164114027104,729605639342488987229329428693835859400180840114585436768,729605639342488987229329428693835859400180840114602213984,729605779689463569110081148269231543246778398775353704984,729605779689463569110081148269231543246778398775370482200,729605779689463569110081148269235886762873267725841891864,729605779689463569110081148269235886762873267725858669080,729605803068137582112362619239204878907877387600547693588,729605803068137582112362619239204878907877387600564470804,729605803068137582112362619239209222423972256551035880468,729605803068137582112362619239209222423972256551052657684,729617634176096244293699486225675676292140071679462835332,729617634176096244293699486225675676292140071679479612548,729617634176096244293699486225680019808234940629951022212,729617634176096244293699486225680019808234940629967799428,729617657554770257295980957195649011953239060504656643140,729617657554770257295980957195649011953239060504673420356,729617657554770257295980957195653355469333929455144830020,729617657554770257295980957195653355469333929455161607236,729617680954852985688851826381496637156080476375591846948,729617680954852985688851826381496637156080476375608624164,729617680954852985688851826381500980672175345326080033828,729617680954852985688851826381500980672175345326096811044,729617704333526998691133297351469972817179465200786048020,729617704333526998691133297351469972817179465200802825236,729617704333526998691133297351474316333274334151274234900,729617704333526998691133297351474316333274334151291012116,729623619025299807656860553911365950112613024733294314120,729623619025299807656860553911365950112613024733311091336,729623619025299807656860553911370293628707893683782501000,729623619025299807656860553911370293628707893683799278216,729623642403973820659142024881339285773712013558488121928,729623642403973820659142024881339285773712013558504899144,729623642403973820659142024881343629289806882508976308808,729623642403973820659142024881343629289806882508993086024,729623665804056549052012894067186910976553429429423325736,729623665804056549052012894067186910976553429429440102952,729623665804056549052012894067191254492648298379911512616,729623665804056549052012894067191254492648298379928289832,729623689182730562054294365037160246637652418254617526808,729623689182730562054294365037160246637652418254634304024,729623689182730562054294365037164590153747287205105713688,729623689182730562054294365037164590153747287205122490904],
   [2546249691713784844385,2546249691713784848482,2546249691713784856676,2546249691713784873064,2546249706012537520432,2546249741205499543856,4132650599490916467209,4132650599490933244426,4132650599491168125464,4132650599491436560936,4132650599491973431880,4132650599493047173768]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p175 : p175.good = true := by decide +kernel

noncomputable def p176 : Packet :=
  ⟨[],[2255101572944901,3301761356806,2257300596200458],
   [312829708567889895960836875271462692718244002798606795297,312829708568225713823103811040849994968283415475210207777,312924343721889455971526390017601793982433312628591870721,312924343721889455971526390036166361099890461892673585921,606994161927637363495519306411813126933210312200067105544,606994161927637363495519306430377694050667461464148820744,606995279976389921636251732230710154889720348988462482177,606995279976389921636251732249274722007177498252544197377,607012864769821475130346385148699183937202818818320241416,607012864770154679624035368110687087470257155515059671816,877134532738080947579551635719368517377767034347087545349,877134532738080947579551699086424278298169855746008761349,877134553017110276240133891440776323341214085837036213260,877134553017110276240133954807832084261616907235957429260],
   [4132755367011411428032,4132755367011411428128]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p176 : p176.good = true := by decide +kernel

noncomputable def p177 : Packet :=
  ⟨[],[3381001479785484,3382100991419402,1155175508817749001],
   [435295732246239246239457807109932294141762066823774496773,435295732246905655226835772996778966973064528073704368133,435391489833517166998658512540171865005209923523990280198,435391489834183575986036478427018537836512384773920151558],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p177 : p177.good = true := by decide +kernel

noncomputable def p178 : Packet :=
  ⟨[],[1155174409306122250,3378802456537100],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p178 : p178.good = true := by decide +kernel

noncomputable def p179 : Packet :=
  ⟨[],[2252902551791628],
   [67449434878421084610786500466900236553932004367928693440,67454898360844229772354857618894264553898498230361592480,67454920476716250607159133311281432722005087326199550624,67454997354409684679754248474486069789882321148459423008,67462205478966894886014043229770311808013738671392101008,67467619077745135262372720006177564437948091933235876488,67467641580312077839698000972794087453777269542772576904,67467668574360607127083435760411949179258807430920017160,67474926303580399684934815390671130955864029614769246768,67480339902024128883315532819955347811708657454024951041,67480362404591071460640813786571870827537835063560442928,67480389398974111926004207921312768327109098374296798465,67487597523531322132264002676597010331422293563989066305,67493061005619956115854400481468002557299062003832489217,67493083121491976950658676173855170725405651099670840385,67493159999519922201231750684182843567372610344519402753,165624802243057376929688754489666902697820265806049634309,165637522958447755381649894200097744164495943146735298565,165650243782304689977253328618872634745166737907544254469,165662964885900517209792196280385289490757142450511308805,165720560024438022079178323895447380193816374943806449667,165733281128033849311717191556960034925588557159574169603,165746001951890783907320625975734925506259351920383125507,165758722667281162359281765686165766986753251588268124163,165821819542701411063624810692704184022354548945776284352,165911617120902739358566595838082432924870702040029074720,166025351171635160072330169365027420868168215882560504849,166115154595748281301861355116855135489132567697310160136,166228511670449501170364600584988517242611527822736557073,166318315094562622399895786336816231863575879637486605384,166432049145295043113659359863761219793055171146775560513,166521846723496371408601145009139468695571324241028776257,190448543541639382048750700801102708517343519322159715592,190460495525047972684126928956544510103356787581847373057,190664032829337567795559863029283670896409891547150222593,190849610014038954237150197346250833411038661637235835457,263627268991960040257892640547154685999205303021078647361,263639967894048985093269639652783014402810299125466436865,263652589810731896547148613821589186481646475333710976065,263652639307347368411859329575823571216048079664773797121,435649720200871712254232266800844780439025109647407453441,435828608011982595762601022074444537121614677251549893889,436020215260425264800669415258892951648731302895013794881,436224544869202819805671419241066396205142020824339091729,1024295069782118597886180005942999041907737393002303264032,1024487002951538091695249784223614807503178153156657058496,1024674072305243979951815086316609891406289476784512111152,1024679310247897139369543338596422783295400862532315058832,1048246454464599075973584304941421379062786073566054192400,1048252066437537659085240728050364632807227720100237021768,1048259175568194903206123172602934033808376478115867727168,1048264787154438564575258590437647932705095536136346600465],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p179 : p179.good = true := by decide +kernel

noncomputable def p180 : Packet :=
  ⟨[],[1127002645997580,1152922609493485580],
   [67663871357924482956896362261788736604020012044309828648,67675772645497805380691690066205777232881342296238395688,67675797393972796902036027635453474767282238535630917928,67759578083802232649935838109006526699273555904055809060,190622189140668629099665494198073026235953948860265043074,190622563285065485065614023718248665886134332417490068609,190628151883947795784463525506724885819630300316924187394,190628526028344651750412055026900525469810683874149212929,190819691732048124957146380162322724404673183935765746242,190820065876444980923094909682498364054853567492990771777,190850358491165236074752380293595804576677552880214943761,190850360043653826703374309135930733941311153585319385106,190850446528146340754915409840478440334866356878283184146,191005268836869287445031203509268703406039716102847107266,191005642981266143410979733029444343056220099660072132801,191029944889357356988107276198963609217091945183187118097,191030323685533294814296283374762763158519900577081661458,191030409811764337251442923325394435973403686798701434898,191120205933863498145354344183523697774670095779978351634,191120209038840679402598201905331531031973865473954620433,509614670758374683092875597907403805039918534193672427538,509794259896884987370251418252080069804896453214111602706,509890039315700427682990954301557413580029058446349374482,509902009014798790398181607222651281627815305966919951377],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p180 : p180.good = true := by decide +kernel

noncomputable def p181 : Packet :=
  ⟨[],[1128102154481676,3377702951200780],
   [67747982175853165238637836985525620916154546492953137922,67748006924328156759982174554773431759807482322217931522,190826805284741014220700292867071902330730720902548637713,190826806837229604849322221709406718386112282017781072913,190999328000054224127967903989831866708755185159828035618,190999702144451080093916433510007506358935568717053061153,191053700300452940920271169111931347604125054884804903185,191095086962842108732537444789994540629153979565156226082,191095461107238964698485974310170180279334363122381251617,191143496422552101814182589970060722714643503455953830161,509411159419907833661699078590418717726102531084169320468,509506938838723273974438614639895948191983096726534820884],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p181 : p181.good = true := by decide +kernel

noncomputable def p182 : Packet :=
  ⟨[],[1155173309798688780,1154047410965587980],
   [67747628669436793848941382025848575807645416054736361540,67747678166386776891630057134633636630120463075133954116,67747679536544643557119603994388499100953351095597470852,67747979435537431907658743295726456820886359642071962754,190807766240136306055613928201725721162864772999073126434,190807766245489791587550254177963093496193997781325730850,190808140384533162021562457721901360813045156556298151969,190808140389886647553498783698138733146374381338550756385,190856457775010737020874570522903003831354880349465290769,190862091772480189115017721504149169040024508279738680337,190999306093590120760233108833560932081236881405066236194,190999680237986976726181638353736571731417264962291261729,191018343666341725769431416927881508570990035426051696657,191018371702124704178920055219320697184695877359270695444,191036050019209058808697412209451193187560952853630101521,191095086973549079796410096712758724412551745866995749154,191095461117945935762358626232934364062732129424220774689,191114126098789275434230333667983217547083038501770961937,191114129203766456691474191382363410522676985370367824402,191131854283195434711324136028197562892810020751189287953,509423108827873051147519048327217715105116314667363407890,509524874642673048477792649563002338140848222892072183825,509710470468323268634985817141175755109844502366003479569,509716433480303929103271721691667359937440178814932035601],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p182 : p182.good = true := by decide +kernel

noncomputable def p183 : Packet :=
  ⟨[],[3381001479783490,3381001479783492,2255101575038020],
   [165606192770638347723757852658968246134108382440668280837,165606217519113339245102190209646956452917651575344216069,165701702255833814416925065889056389523466586044198578179,165701702256211446176439246558269504192373669393600899075],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p183 : p183.good = true := by decide +kernel

noncomputable def p184 : Packet :=
  ⟨[],[1129201669243972,1154054008035345474,1155178807357867074,3381001489220674],
   [877286056843715010065708401693934078550257257683024659461,877286056843715010065708401693934342938216694125173195781,877572281433776994706569123343148874731236523628256842252,877572281433776994706569123343151254222871451607593669132],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p184 : p184.good = true := by decide +kernel

noncomputable def p185 : Packet :=
  ⟨[],[3381001479786568,1132500200984648],
   [435486380870120601362444308940371783727260977686693708810,435486380870453805856133291883794591237812083719087948810,974781803541388814291495308074039250539240567494433597458,974781803543403721465096922578975662496879024613265531938,1023830699615098717090204241085429545088543818951176774666,1023837060070222900270843423597628532583808941870645798922,1024021068876785732203644417202916174232471003834071172106,1024027429331909915384283599715114633984834921996978537482,1024345107086358257523025116026659954996406478417697314825,1024345131931506979479999704895896532867628871825360230409,1024607826609335245900856550934963410333768679972112708129,1024607851454483967857831139804199460462089868638245892625],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p185 : p185.good = true := by decide +kernel

noncomputable def p186 : Packet :=
  ⟨[],[1129201669247048],
   [67569807405678787868804326160776760660576792409681840148,67569998542681954945217739064235593186010228847517778984,68046640905082569579928035362223714232348249753821161492,141124172190437839990932422136434027099345316569313003586,165649659405694961929499896559891446166159414680453669924,165810527313658477303987691312495315655252042094016545952,190910185168892962515551075363479639851508245489800720905,214713049342624704004622296495721423791506545663641954370,263729176484712537742022945971723439349349909968206857226,264597231714176996698022556078618632895587783569576640680,508952034769561170969380592504446435216764910728427160712,508952034769561170969380592504446435216764910728427226248,508952034769561170969380592504446435216764910728431306762,680825490770257654945856533303977660348655343600067053578,680943603145469460659194769178650274557046625087657125024,754102467693788923687443303590808474073830780091650181130,754128000936235025052114800091071265614175063768736286738,754128000936235025052114800091071265614175063768739915794,1024135301534103222426277775064715543658188015578699404360,1024596909703906486362335370507507753455066830783619543585],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p186 : p186.good = true := by decide +kernel

noncomputable def p187 : Packet :=
  ⟨[],[3378802463871048,1155174409311359048,1154048510478258248],
   [67588888753857740533066170758366186239481388273692132388,67589009755913208091477957668751578092201436833154499620,68351868214597827901922263602821019553631900918143295764,141143183386609023060316714037675187526960528002867348226,165764451572098694823285002356329625316567124472989622790,165810601575135823354791640356974684150307711738645136544,190622469862150937513546906122990101156106056229204563973,263748253464510017192113676489588691090530212233242780712,264328969891605912749865023887550508156472686383804269608,508934071178909638902204785845932149589929858939445355656,508934071178909638902204785845932149589929858939448542344,508934071178909638902204785845932149589929858939448607880,656441856799896884783677350345737155503660261636924023554,680826617862047135011414633547879678957517598191646310666,680961566463159871496355748619427993089079371188931175584,754102541956269803272181130676656949891155626004044620840,754147012149466278198375018695587250520366271754372948242,754147012149466278198375018695587250520366271754373506068,1024154312729204231062990392335903362798918459085251809928,1024308518876193209965082922047569139798007258533056616451,1024385165565606751072080233878307255538278819937542230281,1024666965004229352568946664677653433536580171592877762570],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p187 : p187.good = true := by decide +kernel

noncomputable def p188 : Packet :=
  ⟨[],[3380999348028482],
   [680847142467877703974182970821773924705552776609864898566,680847142467877703974182970821778154912903759684241479686,680847516606587869914506191440855575090496970749278241316,680847516606587869914506191440857954582131898728615068196,680847516606587869914506191440857956196207827983064918021,680847516606587869914506191440862186403558811057441499141,681026731789872616109625398678234108960441347444761450502,681026731789872616109625398678238339167792330519138031622,681027105928582782049948619297317346060523785779329450532,681027105928582782049948619297318139224402095105775059492,681027105928582782049948619297318140451096398817961469957,681027105928582782049948619297322370658447381892338051077],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p188 : p188.good = true := by decide +kernel

noncomputable def p189 : Packet :=
  ⟨[],[1154054002676073538,3380999348028484],
   [165643933653715842858724402725322748047751165379290146840,1023806408383770884996476232228970864534161179470301832198,1023841577425081051171807839655782070508647778868145759266],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p189 : p189.good = true := by decide +kernel

noncomputable def p190 : Packet :=
  ⟨[],[1155178803071288388,1154054002676073540],
   [18938073113390712472613190676276803130982822659011679490,18938096497415515970484973771287780609119096631338247425,19319700431635078873445358018195286143758160536242525442,19319723815659882371317141113206263621894434508569093377,165727787127553637430823705673950830338977308640052332616,435278523640546397456929882325319952647706939314932847626,435374281227824318216130587755559523511154796015148639241,754179937538814619909795283445134263368423694725588472073,754179989947352509441220068712794460270870178679908488201,754185549705101970577001185594891893895219173506553504010,754185602113639860108425970862552090797665657460873520138,1023900645827349959389613058879928830834769656113468358918,1023925338984175711147254319674225149522839879682927969028],
   [1346919718846322065520,1346919732320642269460,1477221285223354941573,1478374206727961788550]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p190 : p190.good = true := by decide +kernel

noncomputable def p191 : Packet :=
  ⟨[],[3380999348031560,1155178803071291464],
   [680811647006949698215678637314380273025587263995122836737,680811651407444489519038031793609047062867352694823086209,680817259173237048882884539464137903552382742776087860482,680817263573731840186243933943366677589662831475788109954,680907403133082875234920975536430286132245062106867067009,680907407533577666538280370015660115655075543488573498625,680913015299370225902126877686187916659040540887832090754,680913019699865017205486272165417746181871022269538522370,681003305487787648330377774878194875654408053451531527425,681003306954619245431497573037938503990535011442708490369,681008917654074998997583677027952506181203532232496551170,681008919120906596098703475187696134517330490223673514114,681290573866187179388104789544347025945482233120717056129,681290575333018776489224587704089598796058798490010035457,681296186032474530055310691694104656472277711901682079874,681296187499306127156430489853847229322854277270975059202,1024475784719687766435205107181685721281730951804877820934,1024481771030394186701272137714513880553079959971911721989,1024666592709872618428113771450382991209538155232850125833,1024672579020579038694180801983211150480887163399884018698,1024762722985777043893864587609473160931735482144043608073,1024764175547401042832457555658954119477222147264633923589,1024768709296483464159931618142301320203084490311077500938,1024770161858107463098524586191782278748571155431667816454],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p191 : p191.good = true := by decide +kernel

noncomputable def p192 : Packet :=
  ⟨[],[1154054002676076616,3381001477686368,3381001477687392,1154054008026956896],
   [313246156150490663335300799883994517231002214310162606086,313246156150490663335300799883994517231002284404028875786,313335972733612833974139007335389096403975169644591392774,313335972733612833974139007335389096403975239738457662474,435373224481594238036862944971026484066782808694450041353,435373224482260647024240910857873156897977183558960165385,435373575327622059015920906718883494141677304412271292933,435373575328288468003298872605730166972871679276781416965,607012725058573790172997812011861112632081590379012850185,607012725059240199160375777898707785463275965243523170825,607013075904601611152055773759718122706976086096834085381,607013075905268020139433739646564795538170460961344406021,607017954357081867232799391392147418006742969043810402828,607017954357415071726488374335570754422340156475663008268,607017979105556858754143728942826128260988563809590739468,607017979105890063247832711886249464676585751241443344908],
   [774929915073440333924,774929915073440350312,1346927615544135516464,2527807466637698531632]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p192 : p192.good = true := by decide +kernel

noncomputable def p193 : Packet :=
  ⟨[],[3381001477689440,3381001480839264],
   [607113853617622598233364317726028599678252243122217427986,607113853617622598233364317726028599678302333436005065746,607209587815123527919082988924718154559600026919063069762,607209587815123527919082988924718154559650117232850707522],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p193 : p193.good = true := by decide +kernel

noncomputable def p194 : Packet :=
  ⟨[],[3381001479794700],
   [116502013871276958278341727181719576240677828170501784705,116502035708166656679527907373494908817953414826523034369,116502063368226941321030402283076996749169157924151558913,116502085205116639722216582474852329326444744580174382209,116507626037565615629836605735176906125965844941398901889,116507647874455314031022785926952238703241431597420151553,116507675534515598672525280836534326634457174695048676097,116507697371405297073711461028309659211732761351071499393,116527355921797338532343610472760099097231882588300546880,116527377758687036933529790664535431674507469244323795744,116527405418747321575032285574117519605723212341953368848,116527427255637019976218465765892852182998798997976814344,116532968088085995883838489026217428982519899359197566144,116532989924975694285024669217992761559795486015220815008,116533017585035978926527164127574849491011229112850388112,116533039421925677327713344319350182068286815768873833608,312636001282369262944681777946589426322923430837184647496,312636001282705080806948713697412161455505694250108997936,312636050779319245987370453047946846831414734189676745800,312636050779655063849637388798769581963996997602601096240,312725817865491433583519985397984005495896386171612717256,312725817865827251445786921148806740628478649584537067696,312725867362441416626208660499341426004387689524103242312,312725867362777234488475596250164161136969952937027592752,312736920506741238345911933214200766710027624473295926416,312736920507077056208178868965023501842609887892260074256,312736970003691221388600608315558187190848838115579409600,312736970004027039250867544066380922323431101534543557440,312826737089863408984750140665595345883000579807724491912,312826737090199226847017076416418081015582843226688639752,312826786586813392027438815766952766363821793450007876768,312826786587149209889705751517775501496404056868972024608,312940405379706819959213432253459854794854319961254451206,312940405380042637821480368004282589927436583380218599430,312953201292204105957228157449257899194589850384814072837,312953201303574709304364700393579254376843897925420998917,313030221962828990598051639704854433967827275295683065862,313030221963164808460318575455677169100409538714647214086,313132834458448447234904572352047057540535761054073906181,313132834469819050582041115296368412722789808594680832261,313143939749622384615203606394076363360502229091496384518,313143939749958202477470542144899098493084492510460532742,313233756332744555254041813845470942533475184425925097478,313233756333080373116308749596293677666057447844889245702,313348198337748798591237024583996234619816865045039048707,313348198338084616453503960334818969752399128457963399171,313359621490945768771335736487444428195181412459785375811,313359621502316372118472279431765783405105549710599442451,313438014920870969230075232035390813792789820379468158979,313438014921206787092342167786213548925372083792392509443,313539254657190110049012151390233586541127323135085006915,313539254668560713396148694334554941751051460385899073555,313551732707664363247227198724612743213134863885488121859,313551732708000181109494134475435478345717127298412472323,313641549290786533886065406176007322386107819219918804995,313641549291122351748332341926830057518690082632843155459,803034596196343396020539006826463697658195510191200600706,803034596196679213882805942577286432790777773603319743106,803034645693293379063227681927821118166686866346015916674,803034645693629196925494617678643853299269129758135059074,803124390942575868258191034086082944253892878869607941249,803124390942911686120457969836905679386475142281727083649,803124440439525851300879709187440364762384235024421683969,803124440439861669163146644938263099894966498436540826369,803135515420715371421769162094075038017629614123144889120,803135515421051189284036097844897773150211877529224135840,803135564917665354464457837195432458553791059988167443208,803135564918001172326724772946255193686373323394246689928,803225310166947843659421189353694284613326982801550254912,803225310167283661521688125104517019745909246207629501632,803225359663897826702109864455051705149488428666572710672,803225359664233644564376800205874440282070692072651957392,827567195380127767721832244846554284824026359177050620736,827567195380127767721832244846554284824026359177051046720,827567195380127767721832244846554284824026359177052095296,827567195380463585584099180597377019956608622589572220096,827567195380463585584099180597377019956608622589572842688,827567195380463585584099180597377019956608622589573891264,827567195380463585584099180597377019956608622589575890112,827572785623890558425494373941039424606576543119027405600,827572785623890558425494373941039424606576543119028028192,827572785623890558425494373941039424606576543119029076768,827572785624226376287761309691862159739158806531549201568,827572785624226376287761309691862159739158806531549627552,827572785624226376287761309691862159739158806531550676128,827572785624226376287761309691862159739158806531552871584,827579866599323426650133070794053934997806776112198124304,827579866599323426650133070794053934997806776112198746896,827579866599323426650133070794053934997806776112199795472,827579866599659244512400006544876670130389039524719920272,827579866599659244512400006544876670130389039524720346256,827579866599659244512400006544876670130389039524721394832,827579866599659244512400006544876670130389039524723590288,827585456843086217353795199888539074780356960054175105800,827585456843086217353795199888539074780356960054175531784,827585456843086217353795199888539074780356960054176580360,827585456843422035216062135639361809912939223466696705160,827585456843422035216062135639361809912939223466697327752,827585456843422035216062135639361809912939223466698376328,827585456843422035216062135639361809912939223466700375176,827592736495584526709929737508797277151401897267777569840,827592736495584526709929737508797277151401897267777635376,827592736495920344572196673259620012283984160680299234376,827592736495920344572196673259620012283984160680299463752,950243940857541777134690982773742976970076822878860546817,950243940857877594996957918524565712102659086291382342401,950243962865701198660592348692512625881291825900813489281,950243962866037016522859284443335361013874089313335284865,999206674034918577756690274582939157777662118162520642689,999206674034918577756690274582939157777662144550799708929,999219345254114236684991100530438807951442535097668146305,999219345254114236684991100530438807951442561485947212545,999302455000179193861535872400779872449750609777798718082,999302455000512398355224855344203208865347770822177366658,999315126219374852789836698348279522623531026712946221698,999315126219708057283525681291702859039128187757324870274,999327996030335602465253731546648742391163377476440466562,999327996030335602465253731546648742418833493587004695682,999340667249531261393554557494148392564943794411588068098,999340667249531261393554557494148392592613910522152297218,999423776995596218570099329364489457090921958813986899076,999423776995929423063788312307912793478849030136080286852,999436448214791877498400155311989107264702375749134500612,999436448215125081992089138255412443652629447071227888388],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p194 : p194.good = true := by decide +kernel

noncomputable def p195 : Packet :=
  ⟨[],[1152928108124316689,1155177713209713681,1155175516333941777],
   [582355475150362816790728549531308256345530475066790593030,582355475236332189531064101741926317404594600136040595974,582356220602835025630987388935423372265026174532134134284,582356265651810863717142308827745872828514932456593629332,582356265823749609197813413247441026839467039454843445780,582356267112977902757781335924063042719678559948764430482],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p195 : p195.good = true := by decide +kernel

noncomputable def p196 : Packet :=
  ⟨[],[1154049616428147729],
   [386203871638523837756777275089569391388655173199072444490,386204618545426964792465658469134368903096215812171743282,582356308315279771856396695487312089100031824036708426384,582356660526468780447666497353935745390787872670594933384],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p196 : p196.good = true := by decide +kernel

noncomputable def p197 : Packet :=
  ⟨[],[3378809972731921,1154049609988845585],
   [386209109569761639890471542598346224407780104005270749446,386210603383924700440506928592725335515030848781271810194,582355511699193447874878988621826416062296915028459217420,582355916336529141808051467604876269338883676249834758352,582357101909977345210954967250295352868097391611272045104,582357455571962402976794202099182813541684766782243496484,1024810985680505860063657665655407022102067619707903746580],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p197 : p197.good = true := by decide +kernel

noncomputable def p198 : Packet :=
  ⟨[],[1154048510478266385,2255103720428568],
   [386214720263840305939651684338862470026381682325829305350,386215841309454905599952264741211178389970347570340413962,582357896955114242929192113785520303901751922470381453834,582358249160950991005046505072944156597166547458167948294],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p198 : p198.good = true := by decide +kernel

noncomputable def p199 : Packet :=
  ⟨[],[2255101575042072],
   [18740568534344245383148534210103556235238603104092693538,18740568534344245383148534210103556235238603104093094946,18740568534344245383148534210103556235238603104093111330,18740568534344245383148534210103556235238603104096232640,18740568620313618123484086420723750176298036709647205442,18740568620313618123484086420723750176298036709647221826,18740568620313618123484086420723750176298036709647590466,18740568620313618123484086420723750176298036709650867488,18740568727691706254409036847218233659099897360942908546,18740568727691706254409036847218233659099897360942924930,18740568727691706254409036847218233659099897360943293570,18740568727691706254409036847218233659099897360946832672,18740568813661078994744589057838427600159330966497404162,18740568813661078994744589057838427600159330966497805570,18740568813661078994744589057838427600159330966497821954,18740568813661078994744589057838427600159330966501590274,141334599168442639865473596247051656369580098861879017996,141334599169197903384501957585477885578267057042570232332,214849312419510020020676851910025527014953387767066558988,214849312420265283539705213248451756223640345947757773324,214945093385439658481478368422112426572016892710612566548,214945093386194922000506729760539109127886206377243902484,312874568109216106979677011659485462769802734630383194377,312874568120586710326813554603807271299239111258989072457,312918155089807534722693890638935910793310906912395248140,312918155090143352584960826389758645925893170323306725900,435253850478299096509762300825894518792195047796034842818,435253850478632301003451283769317855207792235227081945378,606893351055278648645897167866729147357493829480599011860,606893351055611853139586150810152483773091016911646507540,607768286364648735898825448985668260870040542981688738060,607781007274183652638322697590030841795117155094324527180,974956250666396081497043579423142082197647091418818314764,974956250666731899359310515173965270677411710317280133644,975062639993007998760402450156261984706002228668767746057,975062639993007998760402450156261984706002228670378358793,975721189673554259849883660706902394331722382758385889812,975721189673554259849883660706902394331722382759996502548],
   [2804508604648563425456,2804508671734275440816]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p199 : p199.good = true := by decide +kernel

noncomputable def p200 : Packet :=
  ⟨[],[3381000415495185],
   [18715126908705500569909029470483008393118485130464994050,18715126908705500569909029470483008393118485130464994112,18715126908705500569909029470483008393118485130464994436,18715126908705500569909029470483008393118485130464994440,18715126994674873310244581681103202334177918736020022020,18715126994674873310244581681103202334177918736020022024,18715126994674873310244581681103202334177918736020022402,18715126994674873310244581681103202334177918736020022464,18715127102052961441169532107597685816979779387316773636,18715127102052961441169532107597685816979779387316773640,18715127102052961441169532107597685816979779387316774018,18715127102052961441169532107597685816979779387316774080,18715127188022334181505084318217879758039212992872064066,18715127188022334181505084318217879758039212992872318018,18715127188022334181505084318217879758039212992873374852,18715127188022334181505084318217879758039212992873374856,141309157348701170661945227531890201894911728450709668612,141309157349456434180973588870316431103598686631400490116,214849213038159868673750135089863372887845851226192397064,214849213038915132192778496428289602096532809406883218568,312850617031848909656883787760327948056429051212990583817,312850617043219513004020330704649303681404930134347682057,312918055708457383375767173818773756666203370369910489860,312918055708793201238034109569596491798785633775989736580,435253850090848911248212934208447205682070170760856548098,435253850091182115741901917151870542097667358187071812738,606893350667828463384347801249281834247368952445420126980,606893350668161667878036784192705170662966139871635391620,607397789854295214124951938329465344956774175400970503180,607410510763830130864449186933827472977390289806357512460,975062639605557813498853083538814671595877351628757612553,975062639605557813498853083538814671595877351635200063497,975721183462933488348017979371648325867657349276769529908,975721183462933488348017979371648325867657349283211980852,999486929961830782015490748741644410171573125749540045960,999486929961830782015490748741644410614294983518569284360,999582710927091398120336346559485125286383448745450881680,999582710927424602614025329502908461259258778409079358096],
   [4132755308734139351696,4132755308735146230416]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p200 : p200.good = true := by decide +kernel

noncomputable def p201 : Packet :=
  ⟨[],[1155178804131415064,3380999332319256,1154054008035345488],
   [582355147865318580825156635234536540297322932541851853444,582355511311408751435351662657247359710784800785636089900,1024823238927273799278551097752270059622942946970961133842],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p201 : p201.good = true := by decide +kernel

noncomputable def p202 : Packet :=
  ⟨[],[3381001489220688,7704100738054,3381011143461905,3381001479794708],
   [239420839371229512960718510423338772158411553261601464849,239420839371229512960718510423343304523430463698433516049,239420839456864374523076103286835930325381261444566258194,239420839456864374523076103286840462690400171881398309394,312642222412120656852036502018596799315157336864501830402,312642222412120656852036502018601331680176247301333881602,312737979999398577611237207448836370178605193564717622017,312737979999398577611237207448840902543624104001549673217,386208380919423704331759998899111276354439736686948196874,386208380919423704331759998899111276354836519509648024074,582364571370096364886594229099721050479319937714242330770,582364571370096364886594229099721050479716720536942157970,582364615386080696760419001590137312527660218342135177738,582364615386080696760419001590137312528057001164835004938,803220560190596792585646603941119840884571535666040607490,803220560190596792585646603941124373249590446102872658690,803226545039801662633096648030509814063537026709804098305,803226545039801662633096648030514346428555937146636149505],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p202 : p202.good = true := by decide +kernel

noncomputable def p203 : Packet :=
  ⟨[],[3378802463879216],
   [141321947495653709244487692521474611252090090761281504290,141334599545103532952944655533343313326483222683645399564,165823249196625822026073989160900675832855065522749846562,165834522951640754877161976797516537433436090936339747843,165955921394862536059395542952939409356675634455001453092,166097920715742181063474570411061114721753658124269159458,190367402749588474326131688165689274609905273093232968738,190380167309733968740160683154232741911159603544620974341,190463160251232840207263777136131386083803521278430880292,190667416602270017505579887309867377499489533250930774184,214849312797392662918340848655536084162379532175244165644,509489304323246830078119818008027063068044241806712513793,509662559314438495597439294074175269529113246299759596802,1024153492821897741840215709923959271848356805367141433892,1024332288445704378249879716596154636630047223565194527304],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p203 : p203.good = true := by decide +kernel

noncomputable def p204 : Packet :=
  ⟨[],[1155174409311367216],
   [165908218529439934470822462248967560197159755907613884996,166093795622798862375806272342150766649809379196295381522,166193688581365235126161757331649791204827531026899354657,166283834008087004177375128264244349099913931431040197137,166379591852265589570781683073876296388793298710354403601,166480961611517469355045538529733874728399567732382843041,190462413380376232638350710317397837357900014551409918532,190472868786108544878282424940557523965699165267325387332,190653273796489635364671116693054594108513507681891975698,190664781500527536830317661261253328201782244707408740882,656033980277051332842305852866313017129142718411108799497,656117788626272194211288361631661175379454285732541117473,680553908251546019210028381386324790853123660834652836610,680637716520842229359480181455861987548856535975921201924,680674013372722769280510036239868018838447970418883368193,680679999488969740345397644587137346609040772132759737089,680727561215031993717182526382871035786502611394418054280,680913136670624030906541250911208629876043593190576526496,681045211209758015477670322228903064803478201489191802113,681051197605743879179493363818910156731427543083294856321,681134459268775844390211826779143554680770457867506619040,681212259380969807670107079210157090183980934374940285000,681212453758727720471302458271184096959011072343755924640,681224252640381671361843067571229128249788642995120445488,681224426556427951797821095270680268446597884965753767048,681230262247882572046584099416845526423200216803891680016,681302098085899122519816510008435785630131494564489663120,681391892746980206382032213773446637289341409260279765010,681391996511018717223132688776549512334861266806471181060,681397928553796411692976091828725528970491538956007838912,681397928554635303006498943003932517710294113019138218052,681397982628377676617939216672262994182745482133936218882,876890887267757619038346778503119865345274617206801765385,877076465828371428086310680529517533332160929700971353121,877279745529177623914817591573859587042687912709156311216,877291297420829081894008727427348685523750778437707829448,877464529119918406940832345813081260218606665198486098472,877470117810858014170126525674308216371973466531437941268,877659968887925183256012184748272049320138692176583659781,877671567371341470805140263665342648528523870717599879427,1024105744107602224529806495379112835650382874123019387937,1024110987896261911493074937533603396748651462861387739654,1024291321383648682876581306727263352944767464558788510729,1024314519445891439316209196191779173687610616967834128902],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p204 : p204.good = true := by decide +kernel

noncomputable def p205 : Packet :=
  ⟨[],[1154048510478266416],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p205 : p205.good = true := by decide +kernel

noncomputable def p206 : Packet :=
  ⟨[],[3381001480871984],
   [190628197208505718781015594384528665533139522144332162066,190628197401851872967987120617943643151174734623794078274,190634532818103548245166007358278490620029730611905958945,190634533011449702432137533591693468238064943091367940673,190862095736237725457622497527847826176363414380836144145,190862095736237725457622497527847826176760197203535971345,191053701608816319208009449939754611495051307070838128913,191053701608816319208009449939754611495448089893537956113,215174623078806331490528986971863647568269853511540552722,215174623079183963250043167641076762172613332601885963297,215187365717476533425062261075993209442120438826785845522,215187365717854165184576441745206324046463917917131256097,435457561688079413035285590469674293346283412211370307873,435457561689412231010041522243367639008672161942001168658,435552919018014391335097251914196592240648765521579488289,435552919019347209309853183687889937903037515252210349074,607091460123874554179324934755172531938794833236978307841,607091460123874554179324934755172531939191334653420901121,607187194321375483865043605953862086820142617022551037057,607187194321375483865043605953862086820539118438993630337,680942894391881381567175598049793705268819177317802809356,680942894391881381567175598049793705269215960140502636556,681032689053234255761498393784342022906233796000913397772,681032689053234255761498393784342022906630578823613224972,681152403683665648438864449898734931389586521896152908936,681152403683665648438864449898734931389983023312595502216,681331993004172247169162753941237546321474322192874521348,681331993004172247169162753941237546321870823609317114628,975159683654336625486308646333608293307402779202468004609,975159683657352452825266186072514412708576961381945918209,975165668320811987859184322199178113753059114915050128513,975165668323156179473607990436438762889068770269484647553,975777442178865034221186096979653016592613108901419954880,975781448605863229121168215694197858717743992696924811968],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p206 : p206.good = true := by decide +kernel

noncomputable def p207 : Packet :=
  ⟨[],[3381001489236064,2257302767799299],
   [950536521792944519267605970643060387789432476112357855301,950536543801103940793507336561830036700647479140753248325,950728083735551274466039860730212051549877316226876805157,950728105743710695991941226648981700461092319255272198181],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p207 : p207.good = true := by decide +kernel

noncomputable def p208 : Packet :=
  ⟨[],[3381001505999875,3381011158141986,1154054008035361826],
   [239357197694270636685345124120050308609910433216624500809,239357197694270636685345124120052688101545361195961327689,239357247191220619728033799221407728675679905201248182345,239357247191220619728033799221408295221307269005852188745,239453000587742502779359803894257501815755033998677712977,239453050084692485822048478995613109378238799577597812817,386202796519483645055686166436042851513860591641139233300,386202796519483645055686166436043172556382764463748170260,386202895988896477373888634188951842833358091319439966740,386202895988896477373888634188952163875880264142048903700,582369742163335321859303816459536498635489026113276240036,582369742163335321859303816459536819678011198935885176996,582408645557882198434802902698761388456654683811797475398,582409713937595677691175201545595771992437115121276461138,582409713937595677691175201545602117303463589732841332818,582410603964261286200642823465955344833072533042515591238,582410603964261286200642823465955665875594705865124528198,582417202306632138315325592862339087379961571793734672458],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p208 : p208.good = true := by decide +kernel

noncomputable def p209 : Packet :=
  ⟨[],[3381001489222704,3381001479794736,1154054008052122690,1155178807374644290],
   [313308763318459502069937647652554218262873390173896524805,313308763318459502069937647652554218263270172996596352005,313308763319131137794471519154199688528037916998537364485,313308763319131137794471519154199688528434699821237191685,313501026781832739172973814870441690162807121756295479557,313501026781832739172973814870441690163203904578995306757,313501026782168557035240750621264425295389385168414621957,313501026782168557035240750621264425295786167991114449157,803249416192676081243396032952918258298481771357258744841,803249416192676081243396032952918258298481805991875019281,803249719013602857279482263865083674300612696626264842776,803249719013602857279482263865083674300628459224960410136,803339187463517689461600116601918865761549071308594497541,803339187463517689461600116601918865761549174937565413921,803339490284444465497686347514080053622373354788990509604,803339490284444465497686347514080053622419516685170385444,803428982209750161699252143861538112357262202585695799301,803428982209750161699252143861538112357262306214666715681,803429285030676937735338374773699300218070758102012027940,803429285030676937735338374773699300218116919998191903780,803518800345738636393994521868278839918650331105691010057,803518800345738636393994521868278839918650365740307284497,803519103166665412430080752780444255920735198107486693400,803519103166665412430080752780444255920750960706182260760,950483973176258409352285542920594042051208325545393823817,950483973176258409352285542920598291143413554079923871817,975575099246884391409328662438967104294144690149965111377,975575099246884391409328662438971353386349918684495159377],
   [1273124854655132942388]⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p209 : p209.good = true := by decide +kernel

noncomputable def p210 : Packet :=
  ⟨[],[3381001505997890,7704104930309,3381001505999884,1154054008035393601],
   [312930291977386521374736359377786417640093731960378171938,312930291978037250150646608420236696415059525849442230818,386197540384732850254493889667853144297073712314847371810,386197540384732850254493889667853146051391837411914850850,582361603306968398852964397700029701472193218376351687202,582361603306968398852964397700029703226511343473419166242,582404554483567794489387284694745640750557549356921528458,582404903782460510371759643539367005924591287647661760658,582409350086573274384339920180696648508197447487539454218,582409350086573274384339920180696650262515572584606933258,876936678300535597601164207425289235999594888368725971492,876936678300535597601164207425289237753913013465793450532,877127447472967792526306529241600773839268930813069645836,877127447472967792526306529241600775593587055910137124876,975357519452637629735007426100768322694609909702958588993,975357519453643776637519256949536830488182287047659168833],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p210 : p210.good = true := by decide +kernel

noncomputable def p211 : Packet :=
  ⟨[],[3381001489268801,1154054008035361888,7704104934403],
   [313020088008120928431360596105436614178582779148716524068,313020088008456746293627531856256950934675869121747927588,386203876085650842954570166977258406903922047077801607716,386203876085650842954570166977260805280411220517291901476,582355969127169529479977841102762682620514320942824210980,582355969127169529479977841102765080997003494382314504740,582410869620766457453246218396616084287757171963367825698,582411218919659173335618577241237449461790910253906927878,582415685701902302807708900806556692915126470946811330708,582415685701902302807708900806559091291615644386301624468,877038444029677131384110579524317583556858801942439146018,877038444029677131384110579524319981933347975381929439778,877133784458074197483768740156340373176573154220059931666,877133784458074197483768740156342771553062327659550225426,950394550926040644204616917647468652447306713089052811537,950394550926040644204616917666033219564763862353134526737,950394550926040644204616981033088980485166683752055742737,950394925070103070660355548845752487533303154848595222673,950394925070103070660355548864317054650760304112676937873,950394925070103070660355612231372815571163125511598153873,950395299214543128875608360713249437223643075699020177489,950395299214543128875608360731814004341100224963101892689,950395299215592396359656476269728350131011052277411913809,950395673359319004953128108331569122046565259963040702513,950395673359654822815395044100956424296604672639644114993,950395673359654822815395107468012185217007494038565330993,975459261889454850051868073942287273063068606772923123777,975459261889790667914135009693112406572140043624935114817],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p211 : p211.good = true := by decide +kernel

noncomputable def p212 : Packet :=
  ⟨[],[7704104930372,3381001505999940],
   [950291663447531466417031426648347936849491194274283831558,950291663447531466417031426648347936849914710691420881158,950291663447531466417031426648347936914054798532267032838,950291663447531466417031426648347936914478314949404082438,950766821528002406533518028453387887069984233484886225030,950766821528002406533518028455553753233687567565695758470,950766821528338224395784964206381248511684563580592861318,950766821528338224395784964223708177821311236227069128838,950766865544321249585320760290927184892414239528792109193,950766865544321249585320760293093051056117573609601642633,950766865544657067447587696043920546334114569624498745481,950766865544657067447587696061247475643741242270975013001,950772433694291063885012907006849448195640901457894715654,950772433694291063885012907026342243668970908185180516614,950772477710609906936815638844388746018070907501800599817,950772477710609906936815638863881541491400914229086400777,975573450958419878897003313081903350051062441209664397577,975573450958419878897003313099230279360689113856140665097,975573475706894870418347650630411433996190039403574354185,975573475706894870418347650632577300159893373484383887625,975579460647443587354461256372520525046298151469653188745,975579460647443587354461256392013320519628158196938989705],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p212 : p212.good = true := by decide +kernel

noncomputable def p213 : Packet :=
  ⟨[],[7704104934424],
   [239076165350350815535835084040982541378340787532864820227,239076165350350815535835084040982541378340822579797955077,239076165350350815535835084040982541378482932739701084677,239076214847300798578523759142339961886832117286517347331,239076214847300798578523759142339961886832152333450482181,239076214847300798578523759142339961886974262493353611781,239166334155345282177078047957280269457248831585463182339,239166383652295265219766723058637689965740161339115709443,239262115126628406169815890427035327421444927455925256709,239262164623578389212504565528392747929936257209577783813,239278951625489151487144620472608519643480935968791478789,239279001122439134529833295573965940151972265722444005893,239485354633962886290314778285805133944197432271217725957,239485354633962886290314778285805133944339542431120855557,239485356004477477766694883337008820694081383018935718915,239485380752952469288039220887687530948327047895762166787,239485404130912869333003453387162554452688762024870633989,239485404130912869333003453387162554452830872184773763589,239485424769271312339841952725226828770757053939668049945,239485426139072290858904819305932203363903765046823575577,239485426139072290858904819305932203364045875206726705177,239490966800248930273231704031863065112500373063861375493,239490966800248930273231704031863065112642483223764505093,239490968170763521749611809083066751862384323811579368451,239490992919238513270956146633745462116629988688405816323,239491016297198913315920379133220485620991702817514283525,239491016297198913315920379133220485621133812977417413125,239491036935557356322758878471284759939059994732311699481,239491038305358334841821745051990134532206705839467225113,239491038305358334841821745051990134532348815999370354713,240156030556123301240256543693945835909591216849120485572,240156031925924279759319410274651210502737892900752953544,240156053934797314242538014663919171570690240729837560002,240156053934797314242538014663919171570832350889740689602,240156056674399271280663747825329920756983592833102483656,240156056674399271280663747825329920757125702993005613256,240167254888695389206090395186061698246197098429575946532,240167256258496367725153261766767072839343774481208414504,240167278267369402208371866156035033907296122310293020962,240167278267369402208371866156035033907438232470196150562,240167281006971359246497599317445783093589474413557944616,240167281006971359246497599317445783093731584573461074216,803047344185099137371481636138668584250858131612261697542,803047344185434955233748571889491319383440395023173175302,803047366021988835772667816330443916828133753323808106502,803047366021988835772667816330443916828275863483711236102,803047366022324653634934752081266651960716016734719584262,803047366022324653634934752081266651960858126894622713862,803137138931331609609133663398287830846555500290666956809,803137138931667427471400599149110565979137763701578434569,803226955514453780247971870849682410019528490680618616841,803226955514453780247971870849682410019670600840521746441,803226955514789598110238806600505145152110754091530094601,803226955514789598110238806600505145152252864251433224201,950531608029959630846763788711820699151185176511540990145,950531608030295448709030724462643434283767474970995822785,950531608030295448709030724462643434283909585130898952385,950531630038119052372665154630590348062400179533493932321,950531630038454870234932090381413083194982477992948764961,950531630038454870234932090381413083195124588152851894561,950537220195912470335991731514455293903890929869966631106,950537242204071891861893097433224942815105932891919573282,950542832362201127687486610067912623789178981687796785348,950542832362201127687486610067912623789321091847699914948,950542854370360549213387975986682272700393984709749727524,950542854370360549213387975986682272700536094869652857124,951258572006192509042733359107272086204563458334918795289,951258572006192509042733359107272086204705568494821924889,951258616022511352094536090944811384026993464380435292185,951258616022511352094536090944811384027135574540338421785,951264184172481166394228237660729416089851440067472613401,951264228188800009446030969498268713912281446112989110297],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p213 : p213.good = true := by decide +kernel

noncomputable def p214 : Packet :=
  ⟨[],[3378802463879280],
   [582356759354863134477431832056432831115310509608814593048,582357815853867240498074757484645243942840913835156128804,582361534501144432602653927073297695057543917848678900368,582361642505508131321717038205184870476901526684452856400,582362231379388057479052262863109559862491641456458212432,582364106425210658134889703948882383301547382109280740098,582379902797004270618695247335505587851983674769404085254,582380962181566478749519833030159706236269480171827914818,582385895654141402880061790576036063639767628612110411812,582386951567819548364447119733170089321095930939235656232,582397866106822888627990126771039133717972661273351971850,582398916894389103600023614262418619252486573119798010890,582404462768293854990081212696075396352372396694648005638,582404597471951999527198409438234655792842654833805967938,582404948232344958943898778322594506524643317972946470948,582405322302459426450116710320326743898174364360060249098,582405322302837058209630890989539857324519733157939913738,582405322302837058209630890989539857324519745404868837968,582405323758652000070390629557117666453448655906055734278,582408995153549050028852221189520277605782263441201185798,582409143932999824641691649625757081892809713492830003466,582410116045313498156318175634095008234152364184382810178,582410116045313498156318175634095008234584146783324357668,582410116045313498156318175634095008248419204845886055448,582410121868595560900037789792532365123753996333376676358,582410934542694654399075250645404742103653539944176190018,582411570305219468933843376365601839243273746495498961000,582415150995883341238118762733730904572577939324752240786,582415308845619161918272689878944919340948548665962701318,582415332223934980089838504186672440224254300786199528528,582415332223934980089838504186672440224254331565581034128,582417924921383174593943442878058254556696248626738249876],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p214 : p214.good = true := by decide +kernel

noncomputable def p215 : Packet :=
  ⟨[],[1155174409311367280],
   [582356011237339145670249958743075869308458539467898504264,582357769085101407176436000016725579286233530321703683204,582361581269910265924292684541217359704930181125895168608,582361645417138015043236515340340489921998844418484216400,582362979496912046286234136176466521646304318505923716176,582364106241812128104359417030816160179628156551862559490,582374277426334238620693437318829915516865551859089171080,582374624564933676850461320236003373982198519771487561860,582392233361762633541182283216589057003115895650571544594,582392576938489580362448929749845761646992933610898670598,582398218296603671835278896573175887707992256580849525770,582398564704608320392734844460281865225609518460289704970,582403011754472513484304667791847736613045387407185756678,582403805338109167668213804287338393821382624343935500818,582404880763760950418952495549779430210142118951973693458,582405278286140583398313978482787444879317518358954779658,582405278286518215157828159152000560661659107720027972618,582405278286518215157828159152000560661659119967762006608,582405279742333157018587897719578369804406200026433733638,582409144116398354672221936543823304977871479700652957962,582409700961119561638075811705528667784226657926774333958,582410142408851822540090645494508480131762293093316315268,582410142408851822540090645494508480132193512750424597128,582410867074467370685019526082607590659920984821750383748,582410867074467370685019526082607590659937873327632557128,582410869986119549707219663105889329249744727688696177158,582411567393589585212323899230446219775137135669211906200,582415129062654586914816412620983731472662473268896604306,582415311757249045639792167014100536430049645835190313478,582415335135564863811357981321828057327173564214377284688,582415335135564863811357981321828057327173598293098783328,582417550787669606039129867956162107514779098502731808916],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p215 : p215.good = true := by decide +kernel

noncomputable def p216 : Packet :=
  ⟨[],[1154048510478266480,7704104934407,3381001505999948,1154054008035361890],
   [950292037591593811205001996821395780644730724051260150852,950292037591593811205001996821395780645154240468397200452,950292037591593811205001996821396026147835915033255220292,950292037591593811205001996821396026148259431450392269892,950494868790184054058294245564810668634156361122460025601,950494868790184054058294245564810668634579877539597075201,950494868790184054058294245564810914137261552104455095041,950494868790184054058294245564810914137685068521592144641],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p216 : p216.good = true := by decide +kernel

noncomputable def p217 : Packet :=
  ⟨[],[3381001479794800],
   [239849404906608696972240837681563249228921444602938929793,239849429655083688493585175232241959483167109479765389890,239849535927946887379357918832215244692574929444535370817,239849559306620900381639389802188580353673918269727277697,239849559306620900381639389802188580353673922563117515330,239849560676421878900702256382893954946820598614752068673,239849560676421878900702256382893954946820629415906779777,239860629239180784938074689173679111565527326185206329985,239860653987655776459419026724357821819772991062032790082,239860760260518975345191770324331107029180811026601493569,239860783639192988347473241294304442690279799851793400449,239860783639192988347473241294304442690279804144982311490,239860785008993966866536107875009817283426480196616864833,239860785008993966866536107875009817283426510998174179969,240136752477918859102468429134435069251623291388667631619,240136777226393850623812766685113779505868956265491998723,240136949009926144713144050860413062447103566999685005953,240136972388600157715425521830386398108202555824878748737,240136972388600157715425521830386398108202590919626949186,240136973758401136234488388411091772701349236169702122561,240136973758401136234488388411091772701349266971259667073,240142364644204903085385354880493000419926232179901995011,240142389392679894606729692431171710674171897056726362115,240142561176212188696060976606470993615406507790718091905,240142584554886201698342447576444329276505496615911834689,240142584554886201698342447576444329276505531710458708546,240142585924687180217405314157149703869652176960936485953,240142585924687180217405314157149703869652207762091426433,312674130398225902241658565196623937575810429832739698754,312674130398897537966192436698269407840974956657984419906,312693281624502033799305655882540078002941197985560668163,312693281624837851661572591633362813135523461398283692035,312763946981348072880496772648018516748783385167168288897,312763946982019708605030644149663987013947911992413010049,312783098207624204438143863333934657175914153319991351299,312783098207960022300410799084757392308496416732714375171,313212766826664206512162533241721523682704623771453114497,313212766826664206512162533241721523682704623771461101697,313212766827335842236696404743366993947869150596697786497,313212766827335842236696404743366993947869150596705822849,313302583409786377151000740693116102855677579105881442370,313302583410458012875534612194761573120842105931126114370,313501236267159490205061607950186457163282488893631374593,313501236267159490205061607950186457163282488893632562433,313501236267495308067328543701009192295864752306354398465,313501236267495308067328543701009192295864752306355537153,313591052850281660843899815401581036336255444228059054850,313591052850617478706166751152403771468837707640782029570,386237547897500317254251264290354441222239317681827316384,386237549267301295773314130871059815815385993733461869664,386237922036209176510285508505738773354401831065095389840,386237923406010155029348375086444147947548507116729943120,386238296174923262503475658335921902920534496408091378312,386238297544724241022538524916627277513681172459725931592,386238670313632121759509902551306235052697009791359353476,386238671683433100278572769132011609645843685842993906756,386255511487020260727173505362259394675743289762451391584,386255512856821239246236371942964769268889965814084108960,386255885625731733351785702385043125524890879125583447120,386255886995532711870848568965748500118037555177216164496,386256259764437979239241993793028058940068316528987489352,386256261134238957758304860373733433533214992580620206728,386256633903149451863854190815811789789215905892119446596,386256635272950430382917057396517164382362581943752163972,533366217197903930057847267546131759456709811759535768196,533366217197903930057847267546131759456709811759537996836,533366217283873302798182819756751953397769245365090222728,533366217283873302798182819756751953397769245365092516888,533366217391251390929107770183246436880571106016385925776,533366217391251390929107770183246436880571106016388252696,533366217477220763669443322393866630821630539621940478624,533366217477220763669443322393866630821630539621942821924,533371851286715840688596942751161880727750585379489203268,533371851286715840688596942751161880727750585379490776132,533371851286715840688596942751161880727750585379491169348,533371851372685213428932494961782074668810018985043657800,533371851372685213428932494961782074668810018985045230664,533371851372685213428932494961782074668810018985045689416,533371851480063301559857445388276558151611879636339360848,533371851480063301559857445388276558151611879636340933712,533371851480063301559857445388276558151611879636341425232,533371851566032674300192997598896752092671313241893913696,533371851566032674300192997598896752092671313241895486560,533371851566032674300192997598896752092671313241895994464,926204836730831111639273566593317762879395405252012807233,950952072899128413316697220307473804645790817324712335363,950952072899464231178964156058296539778373115852886644739,950952116915447256368499952145013102468220823368819546115,950952116915783074230766887895835837600803121896993855491,950957685065417070668192098860931134531078834096684931075,950957685065417070668192098860931134531078869212335450115,950957729081735913719994830698470432353508840140792141827,950957729081735913719994830698470432353508875256442660867,951258495808255515688281859890660676676452841954837804097,951258495808591333550548795641483411809035109696686535745,951258517816414937214183225809430325587667844976992072769,951258517816750755076450161560253060720250112718840804417,951264107974544173039776738444118006561740858734324757121,951264107974544173039776738444118006561740863063651791426,951264129982703594565678104362887655472955861756479025793,951264129982703594565678104362887655472955866085806060098],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p217 : p217.good = true := by decide +kernel

noncomputable def p218 : Packet :=
  ⟨[],[7704104934456,7704104934520],
   [],
   []⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 32000000 in
theorem ok_p218 : p218.good = true := by decide +kernel

noncomputable def packets := [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14,p15,p16,p17,p18,p19,p20,p21,p22,p23,p24,p25,p26,p27,p28,p29,p30,p31,p32,p33,p34,p35,p36,p37,p38,p39,p40,p41,p42,p43,p44,p45,p46,p47,p48,p49,p50,p51,p52,p53,p54,p55,p56,p57,p58,p59,p60,p61,p62,p63,p64,p65,p66,p67,p68,p69,p70,p71,p72,p73,p74,p75,p76,p77,p78,p79,p80,p81,p82,p83,p84,p85,p86,p87,p88,p89,p90,p91,p92,p93,p94,p95,p96,p97,p98,p99,p100,p101,p102,p103,p104,p105,p106,p107,p108,p109,p110,p111,p112,p113,p114,p115,p116,p117,p118,p119,p120,p121,p122,p123,p124,p125,p126,p127,p128,p129,p130,p131,p132,p133,p134,p135,p136,p137,p138,p139,p140,p141,p142,p143,p144,p145,p146,p147,p148,p149,p150,p151,p152,p153,p154,p155,p156,p157,p158,p159,p160,p161,p162,p163,p164,p165,p166,p167,p168,p169,p170,p171,p172,p173,p174,p175,p176,p177,p178,p179,p180,p181,p182,p183,p184,p185,p186,p187,p188,p189,p190,p191,p192,p193,p194,p195,p196,p197,p198,p199,p200,p201,p202,p203,p204,p205,p206,p207,p208,p209,p210,p211,p212,p213,p214,p215,p216,p217,p218]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 32000000 in
theorem valid_packets : packets.all Packet.good = true := by
  simp only [packets,List.all_nil,List.all_cons,ok_p0,ok_p1,ok_p2,ok_p3,ok_p4,ok_p5,ok_p6,ok_p7,ok_p8,ok_p9,ok_p10,ok_p11,ok_p12,ok_p13,ok_p14,ok_p15,ok_p16,ok_p17,ok_p18,ok_p19,ok_p20,ok_p21,ok_p22,ok_p23,ok_p24,ok_p25,ok_p26,ok_p27,ok_p28,ok_p29,ok_p30,ok_p31,ok_p32,ok_p33,ok_p34,ok_p35,ok_p36,ok_p37,ok_p38,ok_p39,ok_p40,ok_p41,ok_p42,ok_p43,ok_p44,ok_p45,ok_p46,ok_p47,ok_p48,ok_p49,ok_p50,ok_p51,ok_p52,ok_p53,ok_p54,ok_p55,ok_p56,ok_p57,ok_p58,ok_p59,ok_p60,ok_p61,ok_p62,ok_p63,ok_p64,ok_p65,ok_p66,ok_p67,ok_p68,ok_p69,ok_p70,ok_p71,ok_p72,ok_p73,ok_p74,ok_p75,ok_p76,ok_p77,ok_p78,ok_p79,ok_p80,ok_p81,ok_p82,ok_p83,ok_p84,ok_p85,ok_p86,ok_p87,ok_p88,ok_p89,ok_p90,ok_p91,ok_p92,ok_p93,ok_p94,ok_p95,ok_p96,ok_p97,ok_p98,ok_p99,ok_p100,ok_p101,ok_p102,ok_p103,ok_p104,ok_p105,ok_p106,ok_p107,ok_p108,ok_p109,ok_p110,ok_p111,ok_p112,ok_p113,ok_p114,ok_p115,ok_p116,ok_p117,ok_p118,ok_p119,ok_p120,ok_p121,ok_p122,ok_p123,ok_p124,ok_p125,ok_p126,ok_p127,ok_p128,ok_p129,ok_p130,ok_p131,ok_p132,ok_p133,ok_p134,ok_p135,ok_p136,ok_p137,ok_p138,ok_p139,ok_p140,ok_p141,ok_p142,ok_p143,ok_p144,ok_p145,ok_p146,ok_p147,ok_p148,ok_p149,ok_p150,ok_p151,ok_p152,ok_p153,ok_p154,ok_p155,ok_p156,ok_p157,ok_p158,ok_p159,ok_p160,ok_p161,ok_p162,ok_p163,ok_p164,ok_p165,ok_p166,ok_p167,ok_p168,ok_p169,ok_p170,ok_p171,ok_p172,ok_p173,ok_p174,ok_p175,ok_p176,ok_p177,ok_p178,ok_p179,ok_p180,ok_p181,ok_p182,ok_p183,ok_p184,ok_p185,ok_p186,ok_p187,ok_p188,ok_p189,ok_p190,ok_p191,ok_p192,ok_p193,ok_p194,ok_p195,ok_p196,ok_p197,ok_p198,ok_p199,ok_p200,ok_p201,ok_p202,ok_p203,ok_p204,ok_p205,ok_p206,ok_p207,ok_p208,ok_p209,ok_p210,ok_p211,ok_p212,ok_p213,ok_p214,ok_p215,ok_p216,ok_p217,ok_p218,Bool.and_true]

end SmallCritical.Cert

/- Final coverage checks -/

namespace SmallCritical.Cert
open GSearch

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
theorem covers : screens.flatMap Screen.ds = profiles := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
theorem triangles : screens.flatMap Screen.tr = packets.flatMap Packet.tr := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 32000000 in
theorem paths : screens.flatMap Screen.pa = packets.flatMap Packet.pa := by decide +kernel

theorem finish {C : Space} (hc : Critical C) (hn : C.card = 11) : Covered C :=
  assemble valid_screens valid_packets covers triangles paths hc hn

end SmallCritical.Cert

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H3 := by
  intro C h hs hl hu hq hk _paint hb hm
  have hc : SmallCritical.Critical C := ⟨hs,hl,hu,hq,hk,hb,hm⟩
  obtain ⟨e,S,hs',hq',z,hz,_,he⟩ := SmallCritical.Cert.finish hc h
  exact ⟨e,S,hs',hq',z,hz,he⟩
