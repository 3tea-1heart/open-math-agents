import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @minimumnz
-- Credit: @para1lel
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/283609

/-!
# Critical families on at most twelve active points

Use the graph whose vertices are blocks and whose edges join disjoint
blocks. Minimality forces every vertex to have at most n-6 neighbors
in this graph. Degree one is also impossible, by coloring the deletion
of the unique neighbor. The graph has a labeling in order of increasing
degree maximizing the binary weighted sum of the adjacency matrix.
Exchanging adjacent labels of equal degree bounds the next row by
the current one, allowing for the two diagonal entries.

The first enumeration selects the rows of this matrix. Each new row
already has a known initial segment by symmetry. Equal-degree columns
indistinguishable on earlier rows are ordered on this row, up to the
diagonal. A verified list of colorings and tests for six pairwise
intersecting blocks reduces the possible matrices to two short lists.

For each remaining graph, order the points by their incidence columns,
leaving point 12 unused. Enumerate the rows of the incidence matrix in
the fixed graph order. Every new block must meet a previous one in
exactly one point or none according to their graph entry. The charge
bound controls the sum of the sizes in excess of three. Finally check
a subfamily and a permutation of all 13 points for each surviving case
and transport the resulting witness to the original labels.

All enumeration and witness checks use kernel reduction. The target
patterns are from the parent reduction by @para1lel.
-/

/- Binary words and the recursive graph test -/

namespace GSearch

def pc : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, x => pc n (x >>> 1) + (x &&& 1)

def sel : Nat → Nat → List Nat
  | 0, d => if d == 0 then [0] else []
  | t+1,d => sel t d ++ if d == 0 then [] else (sel t (d-1)).map (· + 2^t)

def pr (k : Nat) : List Nat → Nat
  | [] => 0
  | x::l => 2 * pr k l + ((x >>> k) &&& 1)

def follow (x e : Nat) := e ^^^ (e &&& (x ^^^ (x >>> 1)))

def ordered (x e : Nat) := (x &&& e &&& (x >>> 1)) == (x &&& e)

def checkG (f : List Nat → Bool) : List Nat → List Nat → Nat → Nat → Bool
  | [], xs, _, _ => f xs
  | d::ds, xs, prior, e =>
    let k := ds.length
    let p := pr k xs
    let u := pc xs.length p
    let E := e % (2 ^ (k-1))
    if u > d then true else
    (sel k (d-u)).all (fun m =>
      let x := (p <<< (k+1)) + m
      if (prior == d && decide (x > xs.headD 0 + 2^k * (p &&& 1))) || !ordered x E then true
      else checkG f ds (x::xs) d (follow x E))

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

theorem before_rev (X : Nat → Nat) (n : Nat) : (before X n).reverse = rest X 0 n := by
  simp [before,rest,List.range_eq_range']

theorem rest_get (X : Nat → Nat) {i n : Nat} (hi : i < n) :
    (rest X 0 n)[i]? = some (X i) := by
  simp [rest,hi]

theorem bit0 (x : Nat) :
    (x &&& 1) = if x.testBit 0 then 1 else 0 := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq]
  simp only [pow_zero, Nat.div_one, decide_eq_true_eq]
  split <;> omega

theorem bitdbl (x y : Nat) (h : y < 2) (j : Nat) :
    (2 * x + y).testBit (j+1) = x.testBit j := by
  rw [show j+1=1+j by omega, ← Nat.testBit_shiftRight]
  simp [Nat.shiftRight_eq_div_pow, Nat.mul_add_div (by decide : 0 < 2) x y,
    Nat.div_eq_of_lt h]

theorem pr_bit (X : Nat → Nat) (k i j : Nat) :
    (pr k (before X i)).testBit j =
      if j < i then (X (i-1-j)).testBit k else false := by
  induction i generalizing j with
  | zero => simp [pr]
  | succ i ih =>
    rw [before_succ,pr]
    have h : (X i >>> k &&& 1) < 2 := by rw [Nat.and_one_is_mod]; omega
    cases j with
    | zero =>
      rw [Nat.testBit_zero, show (2 * pr k (before X i) + (X i >>> k &&& 1)) % 2 =
          X i >>> k &&& 1 by omega, bit0]
      simp
    | succ j =>
      rw [bitdbl _ _ h, ih]
      simp [show i - (j + 1) = i-1-j by omega]

theorem pc_add (s t x : Nat) : pc (s+t) x = pc s x + pc t (x >>> s) := by
  induction s generalizing x with
  | zero => simp [pc]
  | succ s ih =>
    rw [Nat.succ_add,pc,pc,ih, ← Nat.shiftRight_add]
    rw [show 1+s=s+1 by omega]
    omega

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

theorem ordered_of {x e : Nat} (h : ∀ j, e.testBit j → x.testBit j → x.testBit (j+1)) :
    ordered x e = true := by
  apply beq_iff_eq.mpr
  apply Nat.eq_of_testBit_eq; intro j
  simp only [Nat.testBit_and,Nat.testBit_shiftRight,show 1+j=j+1 by omega]
  cases hx : x.testBit j <;> cases he : e.testBit j <;> simp [*]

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

/- Why the graph test covers every admissible ordered graph -/

namespace GSearch

def opts (n : Nat) := if n == 8 then [0,2] else [0,2,3]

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

def isCase (n : Nat) (f : List Nat → Bool) (d : List Nat) :=
  checkG (fun xs => f xs.reverse) d [] 10 (same d (n-1))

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

set_option maxHeartbeats 1200000 in
theorem degree_mem (g : OrderedGraph n X D) (l i d : Nat)
    (h : i+l=n) (hd : i < n → d ≤ D i) : rest D i l ∈ degrees n l d := by
  induction l generalizing i d with
  | zero => simp [rest,degrees]
  | succ l ih =>
    rw [rest_succ,degrees,List.mem_flatMap]
    refine ⟨D i,g.optsD i (by omega),?_⟩
    rw [if_pos (hd (by omega)), List.mem_map]
    exact ⟨_,ih (i+1) (D i) (by omega) (g.sorted i),rfl⟩

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
theorem shift_prefix (g : OrderedGraph n X D) (i k : Nat) (hi : n=i+(k+1)) :
    pr k (before X i) = X i >>> (k+1) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [pr_bit,Nat.testBit_shiftRight]
  split
  · rename_i hj
    rw [show k=n-1-i by omega,g.symm _ (by omega) _ (by omega),
      show n-1-(i-1-j)=k+1+j by omega]
    congr 1
    omega
  · symm
    apply Nat.testBit_lt_two_pow
    exact Nat.lt_of_lt_of_le (g.bound i (by omega)) (Nat.pow_le_pow_right (by decide) (by omega))

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
theorem same_start (D : Nat → Nat) (n : Nat) :
    EqualD D n (same (rest D 0 n) (n-1)) := by
  intro j hj he
  have hs := same_test _ _ _ he
  rw [rest_len, rest_get D (by omega), rest_get D (by omega)] at hs
  rw [show n-2-j=n-1-j-1 by omega]
  exact Option.some.inj hs

set_option maxHeartbeats 1200000 in
theorem follow_eqD {e x : Nat} (h : EqualD D n e) : EqualD D n (follow x e) := by
  intro j hj he
  apply h j hj
  cases hn : e.testBit j
  · simp [follow,hn] at he
  · rfl

set_option maxHeartbeats 1200000 in
theorem graph_transfer (g : OrderedGraph n X D) (f : List Nat → Bool)
    (i l p e : Nat) (hi : n=i+l) (hp : p = if i=0 then 10 else D (i-1))
    (hd : EqualD D n e) (he : Keeps X i e)
    (hc : checkG f (rest D i l) (before X i) p e = true) : f (before X n) = true := by
  induction l generalizing i p e with
  | zero =>
    have : n=i := by omega
    rw [this]
    simpa [checkG] using hc
  | succ k ih =>
    have hz := g.diag i (by omega)
    rw [show n-1-i=k by omega] at hz
    let a := X i >>> (k+1)
    have hs : X i % 2^k ∈ sel k (D i-pc i a) := by
      have hm := sel_mem (Nat.mod_lt (X i) (Nat.pow_pos (by decide) : 0 < 2^k))
      have heq := (split_word (X i) k i hz).2
      rw [← hi, g.pop i (by omega)] at heq
      rw [show D i - pc i a = pc k (X i % 2^k) by unfold a;omega]
      exact hm
    have hle : pc i a ≤ D i := by
      have heq := (split_word (X i) k i hz).2
      rw [← hi,g.pop i (by omega)] at heq
      unfold a;omega
    have hor := desc g i k e hi hd he
    have hpair : p = D i → X i ≤ (before X i).headD 0 + 2^k * (a &&& 1) := by
      intro hh
      cases i with
      | zero =>
        have hd' := g.optsD 0 (by omega)
        rw [← hh,hp] at hd'
        unfold opts at hd'
        split at hd' <;> simp at hd'
      | succ j =>
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hp
        rw [before_succ, List.headD_cons]
        have h := g.pair j (by omega) (hp.symm.trans hh)
        rw [show n-2-j=k by omega] at h
        unfold a
        rw [bit0,Nat.testBit_shiftRight,Nat.add_zero,
          show k+1=n-1-j by omega, g.symm (j+1) (by omega) j (by omega),
          show n-1-(j+1)=k by omega]
        exact h
    rw [rest_succ,checkG] at hc
    simp only [rest_len,before_len,shift_prefix g i k hi] at hc
    rw [if_neg (Nat.not_lt.mpr hle)] at hc
    have hs' := List.all_eq_true.mp hc _ hs
    have hfalse : ((p == D i) && decide (X i > (before X i).headD 0 + 2^k * (a &&& 1))) = false := by
      by_cases h : p=D i
      · simpa [h] using hpair h
      · simp [h]
    let E := e % (2^(k-1))
    have hn : Keeps X i E := by
      intro j hj
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at hj
      exact he j hj.2
    have hnd : EqualD D n E := by
      intro j hj h
      rw [Nat.testBit_mod_two_pow,Bool.and_eq_true] at h
      exact hd j hj h.2
    refine ih (i+1) (D i) (follow (X i) E) (by omega) (by simp) (follow_eqD hnd) (keeps_next hn) ?_
    rw [before_succ]
    unfold a at hfalse
    simpa only [(split_word (X i) k i hz).1, hfalse, hor, Bool.not_true, Bool.or_false,
      Bool.false_eq_true, if_false] using hs'

set_option maxHeartbeats 1200000 in
theorem reduce_graph (g : OrderedGraph n X D) (f : List Nat → Bool)
    (hc : ∀ d ∈ degrees n n 0, isCase n f d = true) : f (rest X 0 n) = true := by
  have h := graph_transfer g (fun xs => f xs.reverse) 0 n 10 _ (by omega) rfl
    (same_start D n) (by intro j hj l hl;omega)
    (hc _ (degree_mem g n 0 0 (by omega) (by intro;omega)))
  simpa only [before_rev] using h

end GSearch

/- Enumerating incidence rows for a fixed graph -/

namespace GSearch

def matchCell (x h b : Nat) : Bool :=
    let q := x &&& h
    if b == 1 then q == 0 else q != 0 && (q &&& (q-1)) == 0

def candidates (d : Nat) : Nat → List Nat → List Nat
  | _, [] => sel 12 d
  | p, h::xs => (candidates d (p >>> 1) xs).filter (fun x => matchCell x h (p &&& 1))

def checkI (f : List Nat → Bool) : List Nat → List Nat → Nat → Nat → Bool
  | [], xs, _, _ => f xs
  | g::gs, xs, budget, e =>
    let p := g >>> (gs.length+1)
    (List.range (budget+1)).all fun q =>
      (candidates (q+3) p xs).all fun x =>
        if ordered x e then
          checkI f gs (x::xs) (budget-q) (follow x e)
        else true

end GSearch

namespace GSearch

def charge3 (R : Nat → Nat) (i : Nat) := pc 12 (R i) - 3

structure OrderedRows (n : Nat) (X R : Nat → Nat) : Prop where
  bound : ∀ i < n, R i < 2^12
  sz : ∀ i < n, 3 ≤ pc 12 (R i)
  budget : (rest (charge3 R) 0 n).sum ≤ 10-n
  fits : ∀ i < n, ∀ j < i,
    matchCell (R i) (R j) (if (X i).testBit (n-1-j) then 1 else 0) = true
  cols : ∀ i < n, ∀ j < 11, (∀ l < i, (R l).testBit j = (R l).testBit (j+1)) →
    (R i).testBit j → (R i).testBit (j+1)

variable {n : Nat} {X R : Nat → Nat}

theorem good_row (h : OrderedRows n X R) (i : Nat) (hi : i < n) (l : Nat) (hl : l ≤ i) :
    R i ∈ candidates (pc 12 (R i)) (X i >>> (n-l)) (before R l) := by
  induction l with
  | zero => rw [before_zero, candidates]; exact sel_mem (h.bound _ hi)
  | succ l ih =>
    rw [before_succ, candidates, List.mem_filter, ← Nat.shiftRight_add,
      show n-(l+1)+1=n-l by omega,bit0,Nat.testBit_shiftRight,Nat.add_zero,
      show n-(l+1)=n-1-l by omega]
    exact ⟨ih (by omega),h.fits i hi l hl⟩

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
    rw [hd] at hq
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

theorem reduce_rows (h : OrderedRows n X R) (f : List Nat → Bool)
    (hc : checkI (fun xs => f xs.reverse) (rest X 0 n) [] (10-n) 2047 = true) :
    f (rest R 0 n) = true := by
  have he : ∀ j, (2047:Nat).testBit j → j < 11 := by
    intro j hj
    rw [show (2047:Nat)=2^11-1 by decide,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at hj
    exact hj
  have h := rows_transfer h (fun xs => f xs.reverse) 0 n _ _ (by omega)
    (by intro j hj l hl; omega) he h.budget hc
  simpa only [before_rev] using h

end GSearch

/- Encoding finite sets and ordered rows -/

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

theorem testBit_code_nat (A : Finset (Fin 13)) (j : Nat) :
    (code A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [code]
  | @insert a A ha ih =>
    rw [show code (insert a A) = 2 ^ a.val ||| code A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_code (A : Finset (Fin 13)) (i : Fin 13) :
    (code A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_code_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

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

theorem decode12_code (A : Finset (Fin 13)) : decode12 (code A) = A := by
  ext i; simp [decode12, testBit_code]

theorem code_injective : Function.Injective code := by
  intro A B eq; simpa only [decode12_code] using congrArg decode12 eq

theorem code_inter (A B : Finset (Fin 13)) : code (A ∩ B) = code A &&& code B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_code_nat, testBit_code_nat, testBit_code_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem code_eq_zero (A : Finset (Fin 13)) : code A = 0 ↔ A = ∅ := by
  have zero : code (∅ : Finset (Fin 13)) = 0 := rfl
  rw [← zero, code_injective.eq_iff]

theorem inter12_nonzero_iff (A B : Finset (Fin 13)) :
    (code A &&& code B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← code_inter, ne_eq, code_eq_zero, nonempty_iff_ne_empty]


def mask (A : Block) : Mask := BitVec.ofNat 12 (code A)
def Small (A : Block) : Prop := ∀ x ∈ A, x.val < 12

theorem nat_mask {A : Block} (h : Small A) : (mask A).toNat = code A :=
  Nat.mod_eq_of_lt (code_lt_of_dom h)

theorem bit_number (n j : ℕ) :
    (if n.testBit j then 1 else 0 : ℕ) = n / 2^j % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  simp only [decide_eq_true_eq]
  split <;> omega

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

theorem sum_cpop (x : Mask) (k : ℕ) :
    x.cpopNatRec k 0 =
      ∑ i ∈ range k, (if x.getLsbD i then 1 else 0 : ℕ) := by
  induction k with
  | zero => simp [BitVec.cpopNatRec]
  | succ k ih =>
    rw [sum_range_succ, BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq,
      ih, zero_add]
    cases x.getLsbD k <;> simp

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

theorem inter_mask {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B).toNat = code (A ∩ B) := by
  rw [BitVec.toNat_and, nat_mask hA, nat_mask hB, code_inter]

theorem inter_nonempty {A B : Block} (hA : Small A) (hB : Small B) :
    (mask A &&& mask B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [ne_eq, ← BitVec.toNat_inj, inter_mask hA hB, show (0:Mask).toNat = 0 by rfl, code_eq_zero, nonempty_iff_ne_empty]

def weight {n : ℕ} (i : Fin n) : ℕ := 2 ^ (n-1-i.val)

def word {n : ℕ} (b : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, weight i * (if b i then 1 else 0 : ℕ)

open GSearch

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

theorem word_bound {n : ℕ} (b : Fin n → Bool) : word b < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    have := ih (fun i => b i.castSucc)
    rw [word_succ,pow_succ];split <;> omega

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

theorem ext_bound {n : Nat} (a : Fin n → Nat) {i : Nat} (hi : i<n) :
    natExt a i = a ⟨i,hi⟩ := by simp [natExt,hi]

end SmallCritical

/- Ordering the disjointness graph -/

namespace SmallCritical

open Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
theorem miss_comm (A B : Block) : miss A B = miss B A := by
  simp [miss,inter_comm,ne_comm]

set_option maxHeartbeats 1200000 in
theorem miss_self (A : Block) : miss A A = false := by simp [miss]

def noNbr (C : Space) (x : C) : ℕ := ∑ y : C, (if miss x.val y.val then 1 else 0 : ℕ)

def graph {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :=
  word (fun j => miss (a i).val (a j).val)

set_option maxHeartbeats 1200000 in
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

/- Verified coloring and clique tests -/

namespace SmallCritical
open Finset

inductive T (α : Type) where
  | l (x : α)
  | b (s t : T α)

def T.all {α : Type} (p : α → Bool) : T α → Bool
  | .l x => p x
  | .b s t => s.all p && t.all p

def T.any {α : Type} (p : α → Bool) : T α → Bool
  | .l x => p x
  | .b s t => s.any p || t.any p

theorem T.move {α : Type} (s : T α) {p q : α → Bool}
    (h : ∀ x, p x → q x) (hh : s.all p) : s.all q := by
  induction s with
  | l x => exact h x hh
  | b _ _ ih ij => exact Bool.and_eq_true_iff.mpr ⟨ih (Bool.and_eq_true_iff.mp hh).1,ij (Bool.and_eq_true_iff.mp hh).2⟩

theorem T.pass {α : Type} [DecidableEq α] (s : T α) (p : α → Bool)
    (x : α) (hx : s.any (fun y => decide (x = y))) (hp : p x) : s.any p := by
  induction s with
  | l a => exact (of_decide_eq_true hx : x = a) ▸ hp
  | b _ _ ih ij => exact Bool.or_eq_true_iff.mpr ((Bool.or_eq_true_iff.mp hx).imp ih ij)

theorem T.fail {α : Type} [DecidableEq α] (s : T α) (p : α → Bool)
    (x : α) (hx : s.any (fun y => decide (x = y))) (hp : p x = false) : (!s.all p) = true := by
  induction s with
  | l a =>
    have ha : x = a := of_decide_eq_true hx
    simp [T.all, ← ha, hp]
  | b _ _ ih ij =>
    rcases Bool.or_eq_true_iff.mp hx with h|h
    · simp [T.all]; exact Or.inl (by simpa using ih h)
    · simp [T.all]; exact Or.inr (by simpa using ij h)

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev ColorTest (n : ℕ) := (Fin n → Fin 5) × T (Edge n)
abbrev CliqueTest (n : ℕ) := Finset (Fin n) × T (Edge n)


def colorOK {n : ℕ} (x : ColorTest n) : Bool := decide
  (∀ i j : Fin n, i < j → x.1 i = x.1 j → x.2.any (fun y => decide ((i,j) = y)) = true)
def cliqueOK {n : ℕ} (x : CliqueTest n) : Bool := decide
  (x.1.card = 6 ∧ ∀ i j : Fin n, i ∈ x.1 → j ∈ x.1 → i < j →
     x.2.any (fun y => decide ((i,j) = y)) = true)
open GSearch

def meet {n : Nat} (X : List Nat) (p : Edge n) :=
  !((X[p.1.val]?.getD 0).testBit (n-1-p.2.val))

structure Rules (n : Nat) (X : List Nat) : Prop where
  impossible : ∀ c : Fin n → Fin 5, ∃ i j, i < j ∧ c i = c j ∧ meet X (i,j)
  clique : ∀ U : Finset (Fin n), U.card = 6 →
    ∃ i ∈ U, ∃ j ∈ U, i < j ∧ meet X (i,j) = false

def screen {n : Nat} (C : T (ColorTest n)) (K : T (CliqueTest n)) (L : List (List Nat))
    (X : List Nat) : Bool :=
  if (C.all (fun t => t.2.any (meet X))) && (K.all (fun t => ! t.2.all (meet X)))
  then decide (X ∈ L) else true

theorem pass_screen {n : Nat} {X D : Nat → Nat}
    (g : OrderedGraph n X D) (hr : Rules n (rest X 0 n))
    (C : T (ColorTest n)) (K : T (CliqueTest n)) (L : List (List Nat))
    (hC : C.all colorOK) (hK : K.all cliqueOK)
    (hc : ∀ d ∈ degrees n n 0, isCase n (screen C K L) d = true) : rest X 0 n ∈ L := by
  have ht : C.all (fun t => t.2.any (meet (rest X 0 n))) := by
    apply T.move C _ hC
    intro x hx
    obtain ⟨i,j,hij,he,ha⟩ := hr.impossible x.1
    unfold colorOK at hx
    exact T.pass _ _ (i,j) ((of_decide_eq_true hx) i j hij he) ha
  have hk : K.all (fun x => ! x.2.all (meet (rest X 0 n))) := by
    apply T.move K _ hK
    intro x hx
    unfold cliqueOK at hx
    obtain ⟨hc',hv⟩ := of_decide_eq_true hx
    obtain ⟨i,hi,j,hj,hij,he⟩ := hr.clique _ hc'
    exact T.fail _ _ (i,j) (hv _ _ hi hj hij) he
  have h := reduce_graph g _ hc
  unfold screen at h
  rw [ht,hk] at h
  exact of_decide_eq_true h

end SmallCritical

/- Ordering incidence columns -/

namespace SmallCritical
open Finset
open scoped Classical

set_option maxHeartbeats 1200000 in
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

set_option maxHeartbeats 1200000 in
theorem col_total {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) :
    total a e = ∑ j : V, 2^j.val * contribution a e j := by
  simp only [total, contribution, weight_eq, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  split <;> simp [Nat.mul_comm]

open GSearch

set_option maxHeartbeats 1200000 in
theorem canonical {n : ℕ} {C : Space} (a : Fin n ≃ C) (hs : (C.biUnion id).card ≤ 12) :
    ∃ e : Equiv.Perm V, (∀ i, Small (labelled a e i)) ∧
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
  have hsmall : ∀ i, Small (labelled a e i) := by
    intro i v hv
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hv
    change (e y).val < 12
    have hne : e y ≠ 12 := by
      intro h
      have heq := e.injective (h.trans he.symm)
      exact hx (mem_biUnion.mpr ⟨(a i).val,(a i).property, heq ▸ hy⟩)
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

set_option maxHeartbeats 1200000 in
theorem card_normal {n : ℕ} {C : Space} (hc : Critical C) (a : Fin n ≃ C) :
    3 * (∑ i, (a i).val.card) ≤ 23 + 7 * n := by
  have h := hc.cost
  rw [← sum_attach] at h
  change (∑ b : C, (b.1.card * (b.1.card - 1) / 2 - 1)) ≤ 23 at h
  rw [← a.sum_comp] at h
  have hle : (∑ i, 3 * (a i).val.card) ≤
      ∑ i, ((a i).val.card * ((a i).val.card-1) / 2 - 1 + 7) := by
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h1,h2⟩ := hc.sz (a i).val (a i).property
    generalize (a i).val.card = q at *
    have hq : q = 3 ∨ q = 4 ∨ q = 5 := by omega
    rcases hq with rfl | rfl | rfl <;> decide
  rw [← Finset.mul_sum, sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin] at hle
  omega

set_option maxHeartbeats 1200000 in
theorem label_inter (A B : Block) (e : Equiv.Perm V) :
    A.map e.toEmbedding ∩ B.map e.toEmbedding = (A ∩ B).map e.toEmbedding := by
  ext x
  simp only [mem_inter, mem_map_equiv]


set_option maxHeartbeats 1200000 in
theorem graph_bit {n : ℕ} {C : Space} (a : Fin n ≃ C) (i j : Fin n) :
    (graph a i).testBit (n-1-j.val) = miss (a i).val (a j).val :=
  word_bit _ j

set_option maxHeartbeats 1200000 in
theorem graph_pc {n : ℕ} {C : Space} (a : Fin n ≃ C) (i : Fin n) :
    pc n (graph a i) = noNbr C (a i) := by
  unfold graph noNbr
  rw [word_pc,← a.sum_comp]

set_option maxHeartbeats 1200000 in
theorem graph_meet {n : ℕ} {C : Space} (a : Fin n ≃ C) (i j : Fin n) (hne : i ≠ j) :
    meet (rest (natExt (graph a)) 0 n) (i,j) = true ↔ ((a i).val ∩ (a j).val).Nonempty := by
  have hx : (a i).val ≠ (a j).val := fun he => hne (a.injective (Subtype.ext he))
  simp only [meet,rest_get _ i.isLt, Option.getD_some, ext_val,graph_bit]
  simp [miss,hx,nonempty_iff_ne_empty]

set_option maxHeartbeats 1200000 in
theorem col_word {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V) (j : Fin 12) :
    word (fun i => (code (labelled a e i)).testBit j.val) = contribution a e j.castSucc := by
  unfold word contribution
  exact sum_congr rfl fun i _ => by
    rw [← show j.castSucc.val = j.val from rfl]
    simp only [testBit_code]

set_option maxHeartbeats 1200000 in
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

/- Consequences of minimality -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

variable {C : Space} {n : Nat}

set_option maxHeartbeats 1200000 in
theorem restrictions (hc : Critical C) (a : Fin n ≃ C) (hn : n = 8 ∨ n = 9) :
    Rules n (rest (natExt (graph a)) 0 n) ∧ ∀ i, noNbr C (a i) ∈ opts n := by
  let A (i : Fin n) : Block := (a i).val
  have hA (i : Fin n) : A i ∈ C := (a i).property
  have hinj : Function.Injective A := fun _ _ he => a.injective (Subtype.ext he)
  have hbad : ∀ c : Fin n → Fin 5, ∃ i j, i < j ∧ c i = c j ∧ (A i ∩ A j).Nonempty := by
    intro c
    by_contra! h
    apply hc.bad
    refine ⟨fun b => if hb : b ∈ C then c (a.symm ⟨b,hb⟩) else 0, ?_⟩
    intro x hx y hy hxy hmeet
    simp only [dif_pos hx,dif_pos hy]
    let i := a.symm ⟨x,hx⟩
    let j := a.symm ⟨y,hy⟩
    have hi : A i = x := by simp [A,i]
    have hj : A j = y := by simp [A,j]
    have hne : i ≠ j := fun he => hxy (hi.symm.trans ((congrArg A he).trans hj))
    intro he
    rcases lt_or_gt_of_ne hne with hlt|hgt
    · have hh := h i j hlt he
      rw [hi,hj] at hh
      exact hmeet.ne_empty hh
    · have hh := h j i hgt he.symm
      rw [hj,hi,inter_comm] at hh
      exact hmeet.ne_empty hh
  have force (v : Fin n) : ∃ c : Fin n → Fin 5,
      (∀ j ≠ v, ∀ k ≠ v, j ≠ k → (A j ∩ A k).Nonempty → c j ≠ c k) ∧
      ∀ t, ∃ j ≠ v, (A v ∩ A j).Nonempty ∧ c j = t := by
    obtain ⟨c,hc'⟩ := hc.minimal (C.erase (A v)) (erase_ssubset (hA v))
    have pro (j) (hj : j ≠ v) (k) (hk : k ≠ v) (hne : j ≠ k) (hm : (A j ∩ A k).Nonempty) :
        c (A j) ≠ c (A k) :=
      hc' _ (mem_erase.mpr ⟨hinj.ne hj,hA _⟩) _ (mem_erase.mpr ⟨hinj.ne hk,hA _⟩) (hinj.ne hne) hm
    refine ⟨fun x => c (A x),pro,?_⟩
    intro t
    obtain ⟨j,k,hjk,heq,hadj⟩ := hbad (fun x => if x = v then t else c (A x))
    by_cases hjv : j = v
    · subst j
      rw [if_pos rfl, if_neg hjk.ne'] at heq
      exact ⟨k,hjk.ne',hadj,heq.symm⟩
    by_cases hkv : k = v
    · subst k
      rw [if_neg hjv,if_pos rfl] at heq
      rw [inter_comm] at hadj
      exact ⟨j,hjk.ne,hadj,heq⟩
    rw [if_neg hjv,if_neg hkv] at heq
    exact (pro j hjv k hkv hjk.ne hadj heq).elim
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro c
    obtain ⟨i,j,hij,hc',hh⟩ := hbad c
    exact ⟨i,j,hij,hc',(graph_meet a i j hij.ne).mpr hh⟩
  · intro U hU
    by_contra! h
    apply hc.noSix
    refine ⟨U.image A, image_subset_iff.mpr (fun i _ => hA i), ?_, ?_⟩
    · rw [card_image_of_injective U hinj,hU]
    · intro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rcases lt_or_gt_of_ne (show i ≠ j from fun e => hne (congrArg A e)) with hlt|hgt
      · exact (graph_meet a _ _ hlt.ne).mp (by simpa using h i hi j hj hlt)
      · rw [inter_comm]
        exact (graph_meet a _ _ hgt.ne).mp (by simpa using h j hj i hi hgt)
  · intro i
    let B := univ.filter (fun j => miss (A i) (A j) = true)
    have eq : noNbr C (a i) = B.card := by
      unfold noNbr
      rw [← a.sum_comp]
      simp [B,A]
    have hB (j : Fin n) : j ∈ B ↔ i ≠ j ∧ ¬ (A i ∩ A j).Nonempty := by
      simp [B,miss,hinj.eq_iff]
    have hi : i ∉ B := fun h => (hB i).mp h |>.1 <| rfl
    let N := (univ : Finset (Fin n)) \ insert i B
    have hN : 5 ≤ N.card := by
      obtain ⟨c,_,hf⟩ := force i
      have h : (univ : Finset (Fin 5)) ⊆ N.image c := by
        intro t _
        obtain ⟨j,hji,hm,hc'⟩ := hf t
        have hj : j ∉ B := fun h => ((hB j).mp h).2 hm
        exact mem_image.mpr ⟨j,mem_sdiff.mpr ⟨mem_univ _,by simp [hji,hj]⟩,hc'⟩
      simpa using (card_le_card h).trans card_image_le
    have hle : B.card + 6 ≤ n := by
      unfold N at hN
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem hi] at hN
      omega
    have hne : B.card ≠ 1 := by
      intro h
      obtain ⟨j,hj⟩ := card_eq_one.mp h
      have hij := (hB j).mp (by rw [hj];simp)
      obtain ⟨c,hc',hf⟩ := force j
      obtain ⟨k,hkj,hm,he⟩ := hf (c i)
      have hik : i ≠ k := by
        intro he'
        subst k
        exact hij.2 (by rw [inter_comm];exact hm)
      have hki : (A i ∩ A k).Nonempty := by
        by_contra hh
        exact hkj (mem_singleton.mp (hj ▸ (hB k).mpr ⟨hik,hh⟩))
      exact hc' i hij.1 k hkj hik hki he.symm
    rw [eq]
    rcases hn with rfl|rfl
    · have h : B.card = 0 ∨ B.card = 2 := by omega
      rcases h with h|h <;> rw [h] <;> decide
    · have h : B.card = 0 ∨ B.card = 2 ∨ B.card = 3 := by omega
      rcases h with h|h|h <;> rw [h] <;> decide

set_option maxHeartbeats 1200000 in
theorem graph_normal (hc : Critical C) (hn : n = 8 ∨ n = 9) (hc' : C.card = n) :
    ∃ a : Fin n ≃ C, ∃ D, OrderedGraph n (natExt (graph a)) D ∧
      Rules n (rest (natExt (graph a)) 0 n) := by
  obtain ⟨a,ha,hp⟩ := ordered_labels hc'
  obtain ⟨hr,ho⟩ := restrictions hc a hn
  let d : Fin n → Nat := fun i => noNbr C (a i)
  refine ⟨a,natExt d,?_,hr⟩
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

end SmallCritical

/- Transport of the subset and permutation witnesses -/

namespace SmallCritical
open Finset

def patterns : List ℕ := [23314413676055,5710882861847,51931875305467475462,449880127298635070727]
def target (z : ℕ) : Finset ℕ :=
  ([7,25,97] ++ (List.range 7).map fun j => ((z >>> (12*j)) &&& 4095) ^^^ 7).toFinset

def Covered (C : Space) : Prop :=
  ∃ (e : Equiv.Perm V) (S : Space), S ⊆ C ∧
    20 ≤ ∑ b ∈ S, (b.card * (b.card - 1) / 2 - 1) ∧
    ∃ z ∈ patterns, S.image (fun b => code (b.map e.toEmbedding)) = target z

structure Witness (n : ℕ) where
  rows : Rows n
  perm : V → V
  ids : Finset (Fin n)
  z : ℕ

def Witness.Valid {n : ℕ} (w : Witness n) : Prop :=
  (∀ i j, w.perm i = w.perm j → i = j) ∧
  w.z ∈ patterns ∧
  20 ≤ ∑ i ∈ w.ids, ((w.rows i).cpop.toNat * ((w.rows i).cpop.toNat - 1) / 2 - 1) ∧
  w.ids.image (fun i => code ((decode12 (w.rows i).toNat).image w.perm)) = target w.z

instance witnessDecidable {n : ℕ} (w : Witness n) : Decidable w.Valid := by
  unfold Witness.Valid
  infer_instance

def checkWitness {n : ℕ} (w : Witness n) : Bool := decide w.Valid

def Found {n : ℕ} (r : Rows n) : Prop := ∃ w : Witness n, w.Valid ∧ r = w.rows

theorem Witness.lift {n : ℕ} {C : Space} {a : Fin n ≃ C} {e : Equiv.Perm V}
    (hs : ∀ i, Small (labelled a e i))
    (h : Found (fun i => mask (labelled a e i))) : Covered C := by
  obtain ⟨w,⟨hinj,hz,hq,he⟩,hr⟩ := h
  let p : Equiv.Perm V := Equiv.ofBijective w.perm
    (Finite.injective_iff_bijective.mp (fun i j hij => hinj i j hij))
  let A (i : Fin n) : Block := (a i).val
  have hA : Function.Injective A := fun i j h => a.injective (Subtype.ext h)
  refine ⟨e.trans p, w.ids.image A, image_subset_iff.mpr (fun i _ => (a i).property), ?_,
    w.z, hz, ?_⟩
  · rw [sum_image hA.injOn]
    have heq (i : Fin n) : (w.rows i).cpop.toNat = (A i).card := by
      rw [← hr, pop_mask (hs i)]
      exact card_map _
    simpa only [heq] using hq
  · rw [image_image, ← he]
    apply image_congr
    intro i _
    have heq : decode12 (w.rows i).toNat = labelled a e i := by
      rw [← hr, nat_mask (hs i), decode12_code]
    simp only [heq]
    change code ((a i).val.map (e.trans p).toEmbedding) =
      code (((a i).val.map e.toEmbedding).image w.perm)
    rw [map_eq_image, map_eq_image, image_image]
    rfl

theorem contains {α : Type} {s : T α} {p q : α → Bool}
    (hp : s.all p) (hq : s.any q) : ∃ x, p x ∧ q x := by
  induction s with
  | l a => exact ⟨a,hp,hq⟩
  | b _ _ is it =>
    have hs := Bool.and_eq_true_iff.mp hp
    exact (Bool.or_eq_true_iff.mp hq).elim (is hs.1) (it hs.2)

open GSearch

def hit {n : ℕ} (W : T (Witness n)) (S : List Nat) :=
  W.any (fun w => S == (List.ofFn (fun i => (w.rows i).toNat)))

theorem found_of_hit {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V)
    (hs : ∀ i, Small (labelled a e i)) (W : T (Witness n)) (hw : W.all checkWitness)
    (h : hit W (rest (natExt (fun i => code (labelled a e i))) 0 n)) : Covered C := by
  apply Witness.lift hs
  unfold hit at h
  obtain ⟨w,hw',heq⟩ := contains hw h
  unfold checkWitness at hw'
  refine ⟨w,of_decide_eq_true hw',?_⟩
  funext i
  apply BitVec.eq_of_toNat_eq
  rw [nat_mask (hs i)]
  have he := congrArg (fun l : List Nat => l[i.val]?) (beq_iff_eq.mp heq)
  simp only [rest_get _ i.isLt,ext_val,List.getElem?_ofFn] at he
  simpa using he

theorem by_cases_list {n : ℕ} {C : Space} (a : Fin n ≃ C) (e : Equiv.Perm V)
    (hs : ∀ i, Small (labelled a e i)) (L : List (List Nat)) (W : T (Witness n))
    (hw : W.all checkWitness)
    (hc : L.all (fun g => checkI (fun xs => hit W xs.reverse) g [] (10-n) 2047))
    (hG : rest (natExt (graph a)) 0 n ∈ L)
    (hR : OrderedRows n (natExt (graph a)) (natExt (fun i => code (labelled a e i)))) :
    Covered C :=
  found_of_hit a e hs W hw (reduce_rows hR _ (List.all_eq_true.mp hc _ hG))

end SmallCritical

/- Finite graph certificates -/

namespace SmallCritical.Graph8
open GSearch

noncomputable def C : T (ColorTest 8) :=
  (.b (.b (.l (![0,1,2,1,3,4,3,4], (.b (.l (1,3)) (.b (.l (4,6)) (.l (5,7)))))) (.l (![0,1,2,3,2,4,4,4], (.b (.b (.l (2,4)) (.l (5,6))) (.b (.l (5,7)) (.l (6,7))))))) (.b (.l (![0,1,2,2,3,4,3,4], (.b (.l (2,3)) (.b (.l (4,6)) (.l (5,7)))))) (.l (![0,1,1,2,3,4,3,4], (.b (.l (1,2)) (.b (.l (4,6)) (.l (5,7))))))))

noncomputable def K : T (CliqueTest 8) :=
  (.l ({0,1,2,3,4,7}, (.b (.b (.b (.l (0,1)) (.b (.l (0,2)) (.l (0,3)))) (.b (.b (.l (0,4)) (.l (0,7))) (.b (.l (1,2)) (.l (1,3))))) (.b (.b (.b (.l (1,4)) (.l (1,7))) (.b (.l (2,3)) (.l (2,4)))) (.b (.b (.l (2,7)) (.l (3,4))) (.b (.l (3,7)) (.l (4,7))))))))

def catalog : List (List Nat) :=
  [[0,0,0,12,18,17,9,6]]

set_option maxHeartbeats 2000000 in
theorem validC : C.all colorOK = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem validK : K.all cliqueOK = true := by decide +kernel

def batch0 : List (List Nat) := [[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,2],[0,0,0,0,0,0,2,2],[0,0,0,0,0,2,2,2],[0,0,0,0,2,2,2,2]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done0 : batch0.all (isCase 8 (screen C K catalog)) = true := by decide +kernel

def batch1 : List (List Nat) := [[0,0,0,2,2,2,2,2],[0,0,2,2,2,2,2,2],[0,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done1 : batch1.all (isCase 8 (screen C K catalog)) = true := by decide +kernel

theorem member {X D : Nat → Nat} (g : OrderedGraph 8 X D)
    (hr : Rules 8 (rest X 0 8)) : rest X 0 8 ∈ catalog := by
  apply pass_screen g hr C K catalog validC validK
  have eq : degrees 8 8 0 = batch0 ++ batch1 := by decide +kernel
  apply List.all_eq_true.mp
  rw [eq]
  simp only [List.all_append,done0,done1,Bool.and_true]

end SmallCritical.Graph8

namespace SmallCritical.Graph9
open GSearch

noncomputable def C : T (ColorTest 9) :=
  (.b (.b (.b (.b (.b (.l (![0,1,2,1,3,2,4,3,4], (.b (.b (.l (1,3)) (.l (2,5))) (.b (.l (4,7)) (.l (6,8)))))) (.b (.l (![0,1,2,3,4,1,2,3,4], (.b (.b (.l (1,5)) (.l (2,6))) (.b (.l (3,7)) (.l (4,8)))))) (.l (![0,1,2,0,3,1,4,2,3], (.b (.b (.l (0,3)) (.l (1,5))) (.b (.l (2,7)) (.l (4,8)))))))) (.b (.l (![0,0,1,1,2,3,4,3,4], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (5,7)) (.l (6,8)))))) (.b (.l (![0,1,2,1,2,3,4,3,4], (.b (.b (.l (1,3)) (.l (2,4))) (.b (.l (5,7)) (.l (6,8)))))) (.l (![0,0,1,2,3,1,4,2,4], (.b (.b (.l (0,1)) (.l (2,5))) (.b (.l (3,7)) (.l (6,8))))))))) (.b (.b (.l (![0,0,1,2,3,2,4,3,4], (.b (.b (.l (0,1)) (.l (3,5))) (.b (.l (4,7)) (.l (6,8)))))) (.b (.l (![0,1,2,3,4,0,1,2,4], (.b (.b (.l (0,5)) (.l (1,6))) (.b (.l (2,7)) (.l (4,8)))))) (.l (![0,1,2,0,3,1,4,3,4], (.b (.b (.l (0,3)) (.l (1,5))) (.b (.l (4,7)) (.l (6,8)))))))) (.b (.l (![0,1,2,1,3,3,4,4,4], (.b (.b (.l (1,3)) (.l (4,5))) (.b (.l (6,7)) (.b (.l (6,8)) (.l (7,8))))))) (.b (.l (![0,1,2,3,4,1,3,2,4], (.b (.b (.l (1,5)) (.l (3,6))) (.b (.l (2,7)) (.l (4,8)))))) (.l (![0,0,1,2,2,3,4,3,4], (.b (.b (.l (0,1)) (.l (3,4))) (.b (.l (5,7)) (.l (6,8)))))))))) (.b (.b (.b (.l (![0,1,2,2,3,0,1,4,4], (.b (.b (.l (2,3)) (.l (0,5))) (.b (.l (1,6)) (.l (7,8)))))) (.b (.l (![0,1,2,1,3,3,4,2,4], (.b (.b (.l (1,3)) (.l (4,5))) (.b (.l (2,7)) (.l (6,8)))))) (.l (![0,1,2,3,2,3,4,4,4], (.b (.b (.l (2,4)) (.l (3,5))) (.b (.l (6,7)) (.b (.l (6,8)) (.l (7,8))))))))) (.b (.l (![0,1,2,1,3,2,3,4,4], (.b (.b (.l (1,3)) (.l (2,5))) (.b (.l (4,6)) (.l (7,8)))))) (.b (.l (![0,0,1,2,3,4,4,2,4], (.b (.b (.l (0,1)) (.l (5,6))) (.b (.l (3,7)) (.b (.l (5,8)) (.l (6,8))))))) (.l (![0,1,2,3,3,3,4,4,4], (.b (.b (.l (3,4)) (.b (.l (3,5)) (.l (4,5)))) (.b (.l (6,7)) (.b (.l (6,8)) (.l (7,8)))))))))) (.b (.b (.l (![0,0,1,2,3,1,2,4,4], (.b (.b (.l (0,1)) (.l (2,5))) (.b (.l (3,6)) (.l (7,8)))))) (.b (.l (![0,1,2,3,4,2,2,3,4], (.b (.b (.l (2,5)) (.l (2,6))) (.b (.l (5,6)) (.b (.l (3,7)) (.l (4,8))))))) (.l (![0,1,1,2,2,3,4,4,3], (.b (.b (.l (1,2)) (.l (3,4))) (.b (.l (6,7)) (.l (5,8)))))))) (.b (.b (.l (![0,0,1,2,3,2,3,4,4], (.b (.b (.l (0,1)) (.l (3,5))) (.b (.l (4,6)) (.l (7,8)))))) (.l (![0,0,1,1,2,3,3,4,4], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (5,6)) (.l (7,8))))))) (.b (.l (![0,1,2,1,0,3,2,4,3], (.b (.b (.l (1,3)) (.l (0,4))) (.b (.l (2,6)) (.l (5,8)))))) (.l (![0,1,1,2,2,3,4,3,4], (.b (.b (.l (1,2)) (.l (3,4))) (.b (.l (5,7)) (.l (6,8))))))))))) (.b (.b (.b (.b (.l (![0,1,1,2,3,4,4,2,4], (.b (.b (.l (1,2)) (.l (5,6))) (.b (.l (3,7)) (.b (.l (5,8)) (.l (6,8))))))) (.b (.l (![0,1,1,2,3,1,2,4,4], (.b (.b (.l (1,2)) (.l (1,5))) (.b (.l (2,5)) (.b (.l (3,6)) (.l (7,8))))))) (.l (![0,1,2,3,4,0,3,1,4], (.b (.b (.l (0,5)) (.l (3,6))) (.b (.l (1,7)) (.l (4,8)))))))) (.b (.l (![0,1,2,2,2,3,4,3,4], (.b (.b (.l (2,3)) (.l (2,4))) (.b (.l (3,4)) (.b (.l (5,7)) (.l (6,8))))))) (.b (.l (![0,1,2,2,3,3,4,2,4], (.b (.b (.l (2,3)) (.l (4,5))) (.b (.l (2,7)) (.b (.l (3,7)) (.l (6,8))))))) (.l (![0,1,2,3,4,2,1,4,3], (.b (.b (.l (2,5)) (.l (1,6))) (.b (.l (4,7)) (.l (3,8))))))))) (.b (.b (.l (![0,0,1,1,2,3,4,2,3], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (4,7)) (.l (5,8)))))) (.b (.l (![0,1,2,3,4,3,3,4,4], (.b (.b (.l (3,5)) (.b (.l (3,6)) (.l (5,6)))) (.b (.l (4,7)) (.b (.l (4,8)) (.l (7,8))))))) (.l (![0,1,2,3,4,2,3,4,4], (.b (.b (.l (2,5)) (.l (3,6))) (.b (.l (4,7)) (.b (.l (4,8)) (.l (7,8))))))))) (.b (.b (.l (![0,1,2,3,4,2,4,3,4], (.b (.b (.l (2,5)) (.l (4,6))) (.b (.l (3,7)) (.b (.l (4,8)) (.l (6,8))))))) (.l (![0,1,1,1,2,3,4,3,4], (.b (.b (.l (1,2)) (.l (1,3))) (.b (.l (2,3)) (.b (.l (5,7)) (.l (6,8)))))))) (.b (.l (![0,1,1,2,3,2,3,4,4], (.b (.b (.l (1,2)) (.l (3,5))) (.b (.l (4,6)) (.l (7,8)))))) (.l (![0,1,2,3,3,4,4,1,3], (.b (.b (.l (3,4)) (.l (5,6))) (.b (.l (1,7)) (.b (.l (3,8)) (.l (4,8))))))))))) (.b (.b (.b (.l (![0,0,1,1,2,3,4,4,2], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (6,7)) (.l (4,8)))))) (.b (.l (![0,0,1,2,2,3,4,1,3], (.b (.b (.l (0,1)) (.l (3,4))) (.b (.l (2,7)) (.l (5,8)))))) (.l (![0,1,2,3,3,4,4,3,4], (.b (.b (.l (3,4)) (.b (.l (5,6)) (.l (3,7)))) (.b (.l (4,7)) (.b (.l (5,8)) (.l (6,8))))))))) (.b (.l (![0,1,2,2,3,3,4,4,4], (.b (.b (.l (2,3)) (.l (4,5))) (.b (.l (6,7)) (.b (.l (6,8)) (.l (7,8))))))) (.b (.l (![0,1,2,2,3,4,4,3,4], (.b (.b (.l (2,3)) (.l (5,6))) (.b (.l (4,7)) (.b (.l (5,8)) (.l (6,8))))))) (.l (![0,1,2,2,3,4,3,4,4], (.b (.b (.l (2,3)) (.l (4,6))) (.b (.l (5,7)) (.b (.l (5,8)) (.l (7,8)))))))))) (.b (.b (.l (![0,1,2,2,3,2,3,3,4], (.b (.b (.l (2,3)) (.b (.l (2,5)) (.l (3,5)))) (.b (.l (4,6)) (.b (.l (4,7)) (.l (6,7))))))) (.b (.l (![0,1,2,3,4,3,2,4,4], (.b (.b (.l (3,5)) (.l (2,6))) (.b (.l (4,7)) (.b (.l (4,8)) (.l (7,8))))))) (.l (![0,1,2,1,3,2,4,4,3], (.b (.b (.l (1,3)) (.l (2,5))) (.b (.l (6,7)) (.l (4,8)))))))) (.b (.b (.l (![0,1,2,3,4,3,1,2,4], (.b (.b (.l (3,5)) (.l (1,6))) (.b (.l (2,7)) (.l (4,8)))))) (.l (![0,0,1,1,2,2,3,4,3], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (4,5)) (.l (6,8))))))) (.b (.l (![0,0,1,1,2,3,2,3,4], (.b (.b (.l (0,1)) (.l (2,3))) (.b (.l (4,6)) (.l (5,7)))))) (.l (![0,1,2,0,0,3,4,3,4], (.b (.b (.l (0,3)) (.l (0,4))) (.b (.l (3,4)) (.b (.l (5,7)) (.l (6,8)))))))))))))

noncomputable def K : T (CliqueTest 9) :=
  (.b (.b (.l ({0,1,2,3,4,8}, (.b (.b (.b (.l (0,1)) (.b (.l (0,2)) (.l (0,3)))) (.b (.b (.l (0,4)) (.l (0,8))) (.b (.l (1,2)) (.l (1,3))))) (.b (.b (.b (.l (1,4)) (.l (1,8))) (.b (.l (2,3)) (.l (2,4)))) (.b (.b (.l (2,8)) (.l (3,4))) (.b (.l (3,8)) (.l (4,8)))))))) (.l ({0,1,2,4,5,6}, (.b (.b (.b (.l (0,1)) (.b (.l (0,2)) (.l (0,4)))) (.b (.b (.l (0,5)) (.l (0,6))) (.b (.l (1,2)) (.l (1,4))))) (.b (.b (.b (.l (1,5)) (.l (1,6))) (.b (.l (2,4)) (.l (2,5)))) (.b (.b (.l (2,6)) (.l (4,5))) (.b (.l (4,6)) (.l (5,6))))))))) (.b (.l ({0,1,2,3,5,8}, (.b (.b (.b (.l (0,1)) (.b (.l (0,2)) (.l (0,3)))) (.b (.b (.l (0,5)) (.l (0,8))) (.b (.l (1,2)) (.l (1,3))))) (.b (.b (.b (.l (1,5)) (.l (1,8))) (.b (.l (2,3)) (.l (2,5)))) (.b (.b (.l (2,8)) (.l (3,5))) (.b (.l (3,8)) (.l (5,8)))))))) (.b (.l ({0,1,2,3,6,7}, (.b (.b (.b (.l (0,1)) (.b (.l (0,2)) (.l (0,3)))) (.b (.b (.l (0,6)) (.l (0,7))) (.b (.l (1,2)) (.l (1,3))))) (.b (.b (.b (.l (1,6)) (.l (1,7))) (.b (.l (2,3)) (.l (2,6)))) (.b (.b (.l (2,7)) (.l (3,6))) (.b (.l (3,7)) (.l (6,7)))))))) (.l ({0,1,3,4,5,6}, (.b (.b (.b (.l (0,1)) (.b (.l (0,3)) (.l (0,4)))) (.b (.b (.l (0,5)) (.l (0,6))) (.b (.l (1,3)) (.l (1,4))))) (.b (.b (.b (.l (1,5)) (.l (1,6))) (.b (.l (3,4)) (.l (3,5)))) (.b (.b (.l (3,6)) (.l (4,5))) (.b (.l (4,6)) (.l (5,6)))))))))))

def catalog : List (List Nat) :=
  [[0,0,0,24,36,35,19,13,14],[0,0,48,72,68,34,17,9,6],[0,0,48,66,65,6,9,41,22],[0,0,34,65,12,18,17,73,38],[0,0,34,65,10,17,3,84,44],[0,0,40,68,3,67,35,28,28],[0,0,12,10,9,112,67,37,22],[0,0,12,10,5,97,82,37,26],[0,0,12,10,3,97,67,52,28],[0,0,48,76,67,35,35,28,28]]

set_option maxHeartbeats 2000000 in
theorem validC : C.all colorOK = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem validK : K.all cliqueOK = true := by decide +kernel

def batch0 : List (List Nat) := [[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,2],[0,0,0,0,0,0,0,0,3],[0,0,0,0,0,0,0,2,2],[0,0,0,0,0,0,0,2,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done0 : batch0.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch1 : List (List Nat) := [[0,0,0,0,0,0,0,3,3],[0,0,0,0,0,0,2,2,2],[0,0,0,0,0,0,2,2,3],[0,0,0,0,0,0,2,3,3],[0,0,0,0,0,0,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done1 : batch1.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch2 : List (List Nat) := [[0,0,0,0,0,2,2,2,2],[0,0,0,0,0,2,2,2,3],[0,0,0,0,0,2,2,3,3],[0,0,0,0,0,2,3,3,3],[0,0,0,0,0,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done2 : batch2.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch3 : List (List Nat) := [[0,0,0,0,2,2,2,2,2],[0,0,0,0,2,2,2,2,3],[0,0,0,0,2,2,2,3,3],[0,0,0,0,2,2,3,3,3],[0,0,0,0,2,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done3 : batch3.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch4 : List (List Nat) := [[0,0,0,0,3,3,3,3,3],[0,0,0,2,2,2,2,2,2],[0,0,0,2,2,2,2,2,3],[0,0,0,2,2,2,2,3,3],[0,0,0,2,2,2,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done4 : batch4.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch5 : List (List Nat) := [[0,0,0,2,2,3,3,3,3],[0,0,0,2,3,3,3,3,3],[0,0,0,3,3,3,3,3,3],[0,0,2,2,2,2,2,2,2],[0,0,2,2,2,2,2,2,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done5 : batch5.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch6 : List (List Nat) := [[0,0,2,2,2,2,2,3,3],[0,0,2,2,2,2,3,3,3],[0,0,2,2,2,3,3,3,3],[0,0,2,2,3,3,3,3,3],[0,0,2,3,3,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done6 : batch6.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch7 : List (List Nat) := [[0,0,3,3,3,3,3,3,3],[0,2,2,2,2,2,2,2,2],[0,2,2,2,2,2,2,2,3],[0,2,2,2,2,2,2,3,3],[0,2,2,2,2,2,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done7 : batch7.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch8 : List (List Nat) := [[0,2,2,2,2,3,3,3,3],[0,2,2,2,3,3,3,3,3],[0,2,2,3,3,3,3,3,3],[0,2,3,3,3,3,3,3,3],[0,3,3,3,3,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done8 : batch8.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch9 : List (List Nat) := [[2,2,2,2,2,2,2,2,2],[2,2,2,2,2,2,2,2,3],[2,2,2,2,2,2,2,3,3],[2,2,2,2,2,2,3,3,3],[2,2,2,2,2,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done9 : batch9.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

def batch10 : List (List Nat) := [[2,2,2,2,3,3,3,3,3],[2,2,2,3,3,3,3,3,3],[2,2,3,3,3,3,3,3,3],[2,3,3,3,3,3,3,3,3],[3,3,3,3,3,3,3,3,3]]

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem done10 : batch10.all (isCase 9 (screen C K catalog)) = true := by decide +kernel

theorem member {X D : Nat → Nat} (g : OrderedGraph 9 X D)
    (hr : Rules 9 (rest X 0 9)) : rest X 0 9 ∈ catalog := by
  apply pass_screen g hr C K catalog validC validK
  have eq : degrees 9 9 0 = batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5 ++ batch6 ++ batch7 ++ batch8 ++ batch9 ++ batch10 := by decide +kernel
  apply List.all_eq_true.mp
  rw [eq]
  simp only [List.all_append,done0,done1,done2,done3,done4,done5,done6,done7,done8,done9,done10,Bool.and_true]

end SmallCritical.Graph9

/- Finite incidence certificates -/

namespace SmallCritical.Graph8
open GSearch

noncomputable def witnesses : T (Witness 8) :=
  (.b (.b (.b (.b (.b (.l ⟨![3584,2432,1392,704,2088,2068,772,1160],![10,11,1,9,7,8,5,6,2,0,3,4,12],{0,1,2,3,4,6,7},5710882861847⟩) (.b (.l ⟨![3584,2432,1392,704,2088,2068,1156,776],![10,11,1,9,7,8,5,0,3,6,2,4,12],{0,1,2,3,4,6,7},5710882861847⟩) (.l ⟨![3584,2432,1392,776,1156,2116,2088,656],![10,11,9,1,5,7,8,6,2,0,3,4,12],{0,1,2,3,4,5,7},5710882861847⟩))) (.b (.b (.l ⟨![3584,2432,1392,776,2116,1156,672,2072],![10,11,9,1,7,5,8,6,2,0,3,4,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3584,2432,1392,1160,772,2116,2088,656],![10,11,9,1,5,7,8,0,3,6,2,4,12],{0,1,2,3,4,5,7},5710882861847⟩)) (.b (.l ⟨![3584,2432,1392,1160,2116,772,672,2072],![10,11,9,1,7,5,8,0,3,6,2,4,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3584,2432,1392,2120,672,772,2068,1160],![10,11,1,9,7,5,8,6,2,0,3,4,12],{0,1,2,3,4,5,7},5710882861847⟩)))) (.b (.b (.b (.l ⟨![3584,2432,1392,2120,672,1156,2068,776],![10,11,1,9,7,5,8,0,3,6,2,4,12],{0,1,2,3,4,5,7},5710882861847⟩) (.l ⟨![3584,2432,1392,2120,772,672,1160,2068],![10,11,1,9,7,5,8,6,2,0,3,4,12],{0,1,2,3,4,5,6},5710882861847⟩)) (.b (.l ⟨![3584,2432,1392,2120,1156,672,776,2068],![10,11,1,9,7,5,8,0,3,6,2,4,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3584,2496,1328,672,1096,2072,2084,1154],![11,5,9,1,7,10,2,6,8,3,0,4,12],{0,1,2,3,4,6,7},23314413676055⟩))) (.b (.b (.l ⟨![3584,2496,1328,672,2072,1096,1156,2082],![11,5,9,1,2,6,7,10,8,3,4,0,12],{0,1,2,3,4,6,7},23314413676055⟩) (.l ⟨![3584,2496,1328,1160,608,2084,2072,1090],![11,5,9,1,7,10,6,2,8,3,0,4,12],{0,1,2,3,4,5,7},23314413676055⟩)) (.b (.l ⟨![3584,2496,1328,1160,2084,608,1090,2072],![11,5,9,1,7,10,6,2,8,3,0,4,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3584,2496,1328,1160,2084,2066,656,1092],![11,5,1,9,6,2,7,10,8,3,4,0,12],{0,1,2,3,4,5,6},23314413676055⟩))))) (.b (.b (.b (.l ⟨![3584,2496,1328,1160,2084,2066,1090,672],![11,1,5,9,2,6,7,10,8,3,4,0,12],{0,1,2,3,4,5,7},23314413676055⟩) (.b (.l ⟨![3584,2496,1328,2088,656,1156,1096,2066],![11,5,9,1,6,2,7,10,8,3,4,0,12],{0,1,2,3,4,5,7},23314413676055⟩) (.l ⟨![3584,2496,1328,2088,1156,656,2066,1096],![11,5,9,1,6,2,7,10,8,3,4,0,12],{0,1,2,3,4,5,6},23314413676055⟩))) (.b (.b (.l ⟨![3584,2496,1328,2088,1156,1090,608,2068],![11,5,1,9,7,10,6,2,8,3,0,4,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3584,2496,1328,2088,1156,1090,2066,672],![11,1,5,9,7,10,2,6,8,3,0,4,12],{0,1,2,3,4,5,7},23314413676055⟩)) (.b (.l ⟨![3584,2528,1296,656,1096,1060,772,2072],![10,11,1,9,6,7,8,5,2,0,4,3,12],{0,1,2,3,4,6,7},5710882861847⟩) (.l ⟨![3584,2528,1296,656,1096,1060,2068,776],![10,11,1,9,0,7,8,5,3,6,4,2,12],{0,1,2,3,4,6,7},5710882861847⟩)))) (.b (.b (.b (.l ⟨![3584,2528,1296,776,1156,2068,592,1064],![10,11,9,1,6,7,5,8,2,0,4,3,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3584,2528,1296,776,2068,1156,1096,560],![10,11,9,1,6,5,7,8,2,0,4,3,12],{0,1,2,3,4,5,7},5710882861847⟩)) (.b (.l ⟨![3584,2528,1296,1160,592,772,1060,2072],![10,11,1,9,6,7,5,8,2,0,4,3,12],{0,1,2,3,4,5,7},5710882861847⟩) (.l ⟨![3584,2528,1296,1160,592,2068,1060,776],![10,11,1,9,0,7,5,8,3,6,4,2,12],{0,1,2,3,4,5,7},5710882861847⟩))) (.b (.b (.l ⟨![3584,2528,1296,1160,772,592,2072,1060],![10,11,1,9,6,7,5,8,2,0,4,3,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3584,2528,1296,1160,2068,592,776,1060],![10,11,1,9,0,7,5,8,3,6,4,2,12],{0,1,2,3,4,5,6},5710882861847⟩)) (.b (.l ⟨![3584,2528,1296,2072,772,1156,1096,560],![10,11,9,1,0,5,7,8,3,6,4,2,12],{0,1,2,3,4,5,7},5710882861847⟩) (.l ⟨![3584,2528,1296,2072,1156,772,592,1064],![10,11,9,1,0,7,5,8,3,6,4,2,12],{0,1,2,3,4,5,6},5710882861847⟩)))))) (.b (.b (.b (.b (.l ⟨![3840,2240,1200,608,392,2072,2084,642],![11,5,9,1,7,10,3,0,2,6,8,4,12],{0,1,2,3,4,6,7},23314413676055⟩) (.b (.l ⟨![3840,2240,1200,608,2072,392,644,2082],![11,5,9,1,2,6,3,4,7,10,8,0,12],{0,1,2,3,4,6,7},23314413676055⟩) (.l ⟨![3840,2240,1200,648,352,2084,2072,386],![11,5,9,1,7,10,3,0,6,2,8,4,12],{0,1,2,3,4,5,7},23314413676055⟩))) (.b (.b (.l ⟨![3840,2240,1200,648,2084,352,386,2072],![11,5,9,1,7,10,3,0,6,2,8,4,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3840,2240,1200,648,2084,2066,386,608],![11,1,5,9,2,6,3,4,7,10,8,0,12],{0,1,2,3,4,5,7},23314413676055⟩)) (.b (.l ⟨![3840,2240,1200,648,2084,2066,592,388],![11,5,1,9,6,2,3,4,7,10,8,0,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3840,2240,1200,2088,592,644,392,2066],![11,5,9,1,6,2,3,4,7,10,8,0,12],{0,1,2,3,4,5,7},23314413676055⟩)))) (.b (.b (.b (.l ⟨![3840,2240,1200,2088,644,386,352,2068],![11,5,1,9,7,10,3,0,6,2,8,4,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3840,2240,1200,2088,644,386,2066,608],![11,1,5,9,7,10,3,0,2,6,8,4,12],{0,1,2,3,4,5,7},23314413676055⟩)) (.b (.l ⟨![3840,2240,1200,2088,644,592,2066,392],![11,5,9,1,6,2,3,4,7,10,8,0,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3840,2272,1168,592,392,1064,1092,642],![11,5,9,1,3,7,10,0,2,6,4,8,12],{0,1,2,3,4,6,7},23314413676055⟩))) (.b (.b (.l ⟨![3840,2272,1168,592,1064,392,644,1090],![11,5,9,1,3,2,6,4,7,10,0,8,12],{0,1,2,3,4,6,7},23314413676055⟩) (.l ⟨![3840,2272,1168,648,336,1092,1064,386],![11,5,9,1,3,7,10,0,6,2,4,8,12],{0,1,2,3,4,5,7},23314413676055⟩)) (.b (.l ⟨![3840,2272,1168,648,1092,336,386,1064],![11,5,9,1,3,7,10,0,6,2,4,8,12],{0,1,2,3,4,5,6},23314413676055⟩) (.l ⟨![3840,2272,1168,648,1092,1058,386,592],![11,1,5,9,3,2,6,4,7,10,0,8,12],{0,1,2,3,4,5,7},23314413676055⟩))))) (.b (.b (.b (.l ⟨![3840,2272,1168,648,1092,1058,560,388],![11,5,1,9,3,6,2,4,7,10,0,8,12],{0,1,2,3,4,5,6},23314413676055⟩) (.b (.l ⟨![3840,2272,1168,1096,560,644,392,1058],![11,5,9,1,3,6,2,4,7,10,0,8,12],{0,1,2,3,4,5,7},23314413676055⟩) (.l ⟨![3840,2272,1168,1096,644,386,336,1060],![11,5,1,9,3,7,10,0,6,2,4,8,12],{0,1,2,3,4,5,6},23314413676055⟩))) (.b (.b (.l ⟨![3840,2272,1168,1096,644,386,1058,592],![11,1,5,9,3,7,10,0,2,6,4,8,12],{0,1,2,3,4,5,7},23314413676055⟩) (.l ⟨![3840,2272,1168,1096,644,560,1058,392],![11,5,9,1,3,6,2,4,7,10,0,8,12],{0,1,2,3,4,5,6},23314413676055⟩)) (.b (.l ⟨![3968,2144,1104,560,328,196,1060,2072],![10,11,1,9,6,0,4,7,8,5,2,3,12],{0,1,2,3,4,6,7},5710882861847⟩) (.l ⟨![3968,2144,1104,560,328,196,2068,1064],![10,11,1,9,0,6,4,7,8,5,3,2,12],{0,1,2,3,4,6,7},5710882861847⟩)))) (.b (.b (.b (.l ⟨![3968,2144,1104,584,304,1060,196,2072],![10,11,1,9,6,0,4,7,5,8,2,3,12],{0,1,2,3,4,5,7},5710882861847⟩) (.l ⟨![3968,2144,1104,584,304,2068,196,1064],![10,11,1,9,0,6,4,7,5,8,3,2,12],{0,1,2,3,4,5,7},5710882861847⟩)) (.b (.l ⟨![3968,2144,1104,584,1060,304,2072,196],![10,11,1,9,6,0,4,7,5,8,2,3,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3968,2144,1104,584,2068,304,1064,196],![10,11,1,9,0,6,4,7,5,8,3,2,12],{0,1,2,3,4,5,6},5710882861847⟩))) (.b (.b (.l ⟨![3968,2144,1104,1064,580,2068,304,200],![10,11,9,1,6,0,4,7,5,8,2,3,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3968,2144,1104,1064,2068,580,328,176],![10,11,9,1,6,0,4,5,7,8,2,3,12],{0,1,2,3,4,5,7},5710882861847⟩)) (.b (.l ⟨![3968,2144,1104,2072,580,1060,304,200],![10,11,9,1,0,6,4,7,5,8,3,2,12],{0,1,2,3,4,5,6},5710882861847⟩) (.l ⟨![3968,2144,1104,2072,1060,580,328,176],![10,11,9,1,0,6,4,5,7,8,3,2,12],{0,1,2,3,4,5,7},5710882861847⟩)))))))

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem verified : witnesses.all checkWitness = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows0 : checkI (fun xs => hit witnesses xs.reverse) [0,0,0,12,18,17,9,6] [] (10-8) 2047 = true := by
  decide +kernel

theorem verify_all : catalog.all
    (fun g => checkI (fun xs => hit witnesses xs.reverse) g [] (10-8) 2047) = true := by
  simp only [catalog,List.all_cons,List.all_nil,rows0,Bool.and_true]

end SmallCritical.Graph8

namespace SmallCritical.Graph9
open GSearch

noncomputable def witnesses : T (Witness 9) :=
  (.b (.b (.b (.l ⟨![3584,2432,2144,2072,1360,644,776,1184,2054],![11,9,10,8,7,1,2,3,4,6,5,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩) (.l ⟨![3584,2432,2144,2072,1360,644,1160,800,2054],![11,9,10,8,7,1,2,6,5,3,4,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩)) (.b (.l ⟨![3584,2432,2144,1360,2072,644,776,2054,1184],![11,9,10,8,7,1,2,3,4,6,5,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩) (.b (.l ⟨![3584,2432,2144,1360,2072,644,1160,2054,800],![11,9,10,8,7,1,2,6,5,3,4,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩) (.l ⟨![3584,2432,1376,2128,2088,644,2054,776,1168],![11,9,10,8,1,7,2,3,4,6,5,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩)))) (.b (.b (.l ⟨![3584,2432,1376,2128,2088,644,2054,1160,784],![11,9,10,8,1,7,2,6,5,3,4,0,12],{0,1,2,3,4,5,6,7,8},51931875305467475462⟩) (.l ⟨![3584,2432,1376,656,2072,2116,2082,769,1153],![11,5,3,1,2,6,4,10,9,7,8,0,12],{0,1,2,3,4,5,6,7,8},449880127298635070727⟩)) (.b (.l ⟨![3584,2432,1376,656,2072,2116,2082,1153,769],![11,5,3,1,2,6,4,10,9,7,8,0,12],{0,1,2,3,4,5,6,7,8},449880127298635070727⟩) (.b (.l ⟨![3584,2432,1376,2072,656,772,1156,2114,2081],![5,3,11,1,2,6,4,10,9,7,8,0,12],{0,1,2,3,4,5,6,7,8},449880127298635070727⟩) (.l ⟨![3584,2432,1376,2072,656,1156,772,2114,2081],![5,3,11,1,2,6,4,10,9,7,8,0,12],{0,1,2,3,4,5,6,7,8},449880127298635070727⟩)))))

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem verified : witnesses.all checkWitness = true := by decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows0 : checkI (fun xs => hit witnesses xs.reverse) [0,0,0,24,36,35,19,13,14] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows1 : checkI (fun xs => hit witnesses xs.reverse) [0,0,48,72,68,34,17,9,6] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows2 : checkI (fun xs => hit witnesses xs.reverse) [0,0,48,66,65,6,9,41,22] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows3 : checkI (fun xs => hit witnesses xs.reverse) [0,0,34,65,12,18,17,73,38] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows4 : checkI (fun xs => hit witnesses xs.reverse) [0,0,34,65,10,17,3,84,44] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows5 : checkI (fun xs => hit witnesses xs.reverse) [0,0,40,68,3,67,35,28,28] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows6 : checkI (fun xs => hit witnesses xs.reverse) [0,0,12,10,9,112,67,37,22] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows7 : checkI (fun xs => hit witnesses xs.reverse) [0,0,12,10,5,97,82,37,26] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows8 : checkI (fun xs => hit witnesses xs.reverse) [0,0,12,10,3,97,67,52,28] [] (10-9) 2047 = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 5000 in
theorem rows9 : checkI (fun xs => hit witnesses xs.reverse) [0,0,48,76,67,35,35,28,28] [] (10-9) 2047 = true := by
  decide +kernel

theorem verify_all : catalog.all
    (fun g => checkI (fun xs => hit witnesses xs.reverse) g [] (10-9) 2047) = true := by
  simp only [catalog,List.all_cons,List.all_nil,rows0,rows1,rows2,rows3,rows4,rows5,rows6,rows7,rows8,rows9,Bool.and_true]

end SmallCritical.Graph9

/- From a critical family to both certificates -/

namespace SmallCritical
open GSearch Finset
open scoped Classical

variable {C : Space} {n : Nat}

set_option maxHeartbeats 1200000 in
theorem rest_sum (X : Nat → Nat) (n : Nat) :
    (rest X 0 n).sum = ∑ i : Fin n, X i.val := by
  rw [← before_rev,List.sum_reverse]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [before_succ,List.sum_cons,Fin.sum_univ_castSucc,ih]
    simp [Nat.add_comm]

set_option maxHeartbeats 1200000 in
theorem cell_ok (hc : Critical C) (a : Fin n ≃ C) (e : Equiv.Perm V)
    (i j : Fin n) (hne : i ≠ j) :
    matchCell (code (labelled a e i)) (code (labelled a e j))
      (if miss (a i).val (a j).val then 1 else 0) = true := by
  have hd : (a i).val ≠ (a j).val := fun he => hne (a.injective (Subtype.ext he))
  unfold matchCell
  rw [← code_inter,labelled,labelled,label_inter]
  by_cases h : ((a i).val ∩ (a j).val).Nonempty
  · have ht : ((a i).val ∩ (a j).val).card ≤ 1 :=
      hc.linear _ (a i).property _ (a j).property hd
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

set_option maxHeartbeats 1200000 in
theorem matrix_normal (hc : Critical C) (hn : n = 8 ∨ n = 9)
    (a : Fin n ≃ C) : ∃ e : Equiv.Perm V, (∀ i, Small (labelled a e i)) ∧
    OrderedRows n (natExt (graph a)) (natExt (fun i => code (labelled a e i))) := by
  obtain ⟨e,hs,hc'⟩ := canonical a hc.support
  let R := natExt (fun i => code (labelled a e i))
  have he (i : Fin n) : pc 12 (R i.val) = (a i).val.card := by
    unfold R
    rw [ext_val,pc_mask _ (hs i)]
    exact card_map _
  refine ⟨e,hs,?_,?_,?_,?_,?_⟩
  · intro i hi
    rw [ext_bound _ hi]
    exact code_lt_of_dom (hs _)
  · intro i hi
    rw [ext_bound _ hi,pc_mask _ (hs _),labelled,card_map]
    exact (hc.sz _ (a ⟨i,hi⟩).property).1
  · rw [rest_sum]
    have h :
        (∑ i : Fin n, charge3 R i.val) + 3*n = ∑ i, (a i).val.card := by
      have hx : 3*n = ∑ _i : Fin n, (3:Nat) := by simp [Nat.mul_comm]
      rw [hx,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold charge3
      rw [he]
      exact Nat.sub_add_cancel (hc.sz _ (a i).property).1
    change (∑ i : Fin n, charge3 R i.val) ≤ 10-n
    have := card_normal hc a
    omega
  · intro i hi j hj
    let I : Fin n := ⟨i,hi⟩
    let J : Fin n := ⟨j,by omega⟩
    rw [ext_bound _ hi,ext_bound _ (by omega : j<n),ext_bound _ hi,graph_bit _ _ J]
    exact cell_ok hc a e I J (fun h => (show i ≠ j by omega) (congrArg Fin.val h))
  · intro i hi j hj
    exact col_order a e hc' i j hi hj

set_option maxHeartbeats 1200000 in
theorem finish8 (hc : Critical C) (he : C.card = 8) : Covered C := by
  obtain ⟨a,D,g,hr⟩ := graph_normal hc (Or.inl rfl) he
  obtain ⟨e,hs,hN⟩ := matrix_normal hc (Or.inl rfl) a
  exact by_cases_list a e hs Graph8.catalog Graph8.witnesses Graph8.verified
    Graph8.verify_all (Graph8.member g hr) hN

set_option maxHeartbeats 1200000 in
theorem finish9 (hc : Critical C) (he : C.card = 9) : Covered C := by
  obtain ⟨a,D,g,hr⟩ := graph_normal hc (Or.inr rfl) he
  obtain ⟨e,hs,hN⟩ := matrix_normal hc (Or.inr rfl) a
  exact by_cases_list a e hs Graph9.catalog Graph9.witnesses Graph9.verified
    Graph9.verify_all (Graph9.member g hr) hN

end SmallCritical

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro C h8 h9 hs hl hu hq hk _paint hb hm
  have h : SmallCritical.Critical C := ⟨hs,hl,hu,hq,hk,hb,hm⟩
  change SmallCritical.Covered C
  rcases (show C.card = 8 ∨ C.card = 9 by omega) with he|he
  · exact SmallCritical.finish8 h he
  · exact SmallCritical.finish9 h he
