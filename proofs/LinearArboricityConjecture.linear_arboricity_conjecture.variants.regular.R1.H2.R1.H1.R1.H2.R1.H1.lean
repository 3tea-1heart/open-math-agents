import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @yi908478-oss
-- Source: https://doi.org/10.1002/jgt.3190080211
/-!
The constraints force degree five and ten vertices. Enumerate the
four-regular complement. The proof works even if the graph admits
a Hamilton decomposition.

Give vertex i weight 2^i. Maximise the sum of products of weights
over oriented edges by choosing the labelling. Comparing two labels
before and after a swap shows that their binary neighbourhood rows,
with the mutual edge removed, are ordered. Hence among unprocessed
columns with equal prefixes each new row must be nondecreasing.

RowScan generates every row with the prescribed degree compatible
with these inequalities. The hexadecimal integers are hints for the
positions of vertices along linear forests. The kernel checks the
enumeration, the rank tables, and unique coverage of each required edge.
-/

namespace RowScan

/-- Low i bits with exactly d ones. -/
def low : ℕ → ℕ → List ℕ
  | 0, d => if d == 0 then [0] else []
  | i+1, d => low i d ++ if d == 0 then [] else (low i (d-1)).map (2^i + ·)

/-- Collect the bits already specified, in increasing row order. -/
def col (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::t => (if m.testBit x then 1 else 0) + 2 * col x t

def cnt (x : ℕ) : List ℕ → ℕ
  | [] => 0
  | m::t => (if m.testBit x then 1 else 0) + cnt x t

/-- Adjacent unprocessed columns with identical old entries must be sorted. -/
def sorted (t : List ℕ) (m : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (!(m.testBit j) || m.testBit (j+1) || col j t != col (j+1) t) && sorted t m j

/-- Compare the current row with each previous row, skipping the mutual edge. -/
def compareOld (i m : ℕ) (j : ℕ) (t : List ℕ) : Bool :=
  match t with
  | [] => true
  | a::s => (if a.testBit i then decide (m + 2^i ≤ a + 2^j)
             else decide (m ≤ a)) && compareOld i m (j+1) s

def options (i d : ℕ) (t : List ℕ) : List ℕ :=
  let h := cnt i t
  if d < h then [] else
    let high := 2^(i+1) * col i t
    ((low i (d-h)).filter (fun a => sorted t a (i-1))).map (high + ·)
      |>.filter (fun a => compareOld i a (i+1) t)

def complete (d : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, t => [t]
  | i+1, t => (options i d t).flatMap (fun m => complete d i (m :: t))

def word (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if p i then 2^i else 0) + word p i

def weight (p : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => weight p i + if p i then 1 else 0

theorem small (p : ℕ → Bool) (n : ℕ) : word p n < 2^n := by
  induction n with
  | zero => simp [word]
  | succ n ih => rw [word, pow_succ]; split <;> omega

theorem bit (p : ℕ → Bool) {i n : ℕ} (h : i < n) :
    (word p n).testBit i = p i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [word]
    rcases (show i ≤ n by omega).eq_or_lt with rfl|lt
    · split <;> simp_all [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (small p i)]
    · split
      · rw [Nat.testBit_two_pow_add_gt lt, ih lt]
      · rw [zero_add, ih lt]

theorem place (p : ℕ → Bool) {i n : ℕ} (h : i < n) (yes : p i = true) :
    2^i ≤ word p n := by
  by_contra! lt
  have f := Nat.testBit_lt_two_pow lt
  rw [bit _ h,yes] at f
  contradiction

theorem low_mem (p : ℕ → Bool) (i) : word p i ∈ low i (weight p i) := by
  induction i with
  | zero => simp [word,weight,low]
  | succ i ih =>
    rw [word,weight,low]
    rw [List.mem_append]
    cases h : p i
    · left; simpa using ih
    · right; simp [ih]

structure Canonical (n d : ℕ) (p : ℕ → ℕ → Bool) : Prop where
  diag : ∀ i < n, p i i = false
  rev : ∀ i < n, ∀ j < n, p i j = p j i
  deg : ∀ i < n, weight (p i) n = d
  ord : ∀ i j, i < j → j < n →
    if p j i then word (p i) n + 2^i ≤ word (p j) n + 2^j
    else word (p i) n ≤ word (p j) n

variable {n d : ℕ} {p : ℕ → ℕ → Bool}

def past (n : ℕ) (p : ℕ → ℕ → Bool) (k : ℕ) : List ℕ :=
  (List.range' k (n-k)).map (fun j => word (p j) n)

theorem past_eq {k : ℕ} (h : k < n) :
    past n p k = word (p k) n :: past n p (k+1) := by
  unfold past
  rw [show n-k = n-(k+1)+1 by omega, List.range'_succ, List.map_cons]

theorem split_high (H : Canonical n d p) (x : ℕ) (hx : x < n) {k : ℕ} (hk : k ≤ n) :
    word (p x) n = 2^k * col x (past n p k) + word (p x) k ∧
    weight (p x) n = cnt x (past n p k) + weight (p x) k := by
  induction hk using Nat.decreasingInduction with
  | self => simp [past,col,cnt]
  | of_succ k hk ih =>
    rw [past_eq hk,col,cnt,bit _ hx,H.rev k hk x hx]
    rw [word,weight,pow_succ] at ih
    cases h : p x k <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at ih ⊢ <;>
      constructor <;> nlinarith [ih.1,ih.2]

theorem columns (H : Canonical n d p) {i j : ℕ} (hi : i < n) (hj : j+1 < i)
    (left : p i j = true) (right : p i (j+1) = false)
    (same : col j (past n p (i+1)) = col (j+1) (past n p (i+1))) : False := by
  have a := (split_high (k := i+1) H j (by omega) hi).1
  have b := (split_high (k := i+1) H (j+1) (by omega) hi).1
  have l : p j i = true := (H.rev _ (by omega) _ hi).trans left
  have r : p (j+1) i = false := (H.rev _ (by omega) _ hi).trans right
  rw [word,l,same] at a
  rw [word,r] at b
  simp only [Bool.false_eq_true, ↓reduceIte] at a b
  have ord := H.ord j (j+1) (by omega) (by omega)
  have lt := small (p (j+1)) i
  split at ord
  · rename_i h
    have := place (p j) hj ((H.rev _ (by omega) _ (by omega)).trans h)
    omega
  · omega

theorem sorted_rows (H : Canonical n d p) {i : ℕ} (hi : i < n) {k : ℕ} (hk : k ≤ i-1) :
    sorted (past n p (i+1)) (word (p i) i) k = true := by
  induction k with
  | zero => rfl
  | succ j ih =>
    have hj : j+1 < i := by omega
    rw [sorted, Bool.and_eq_true]
    refine ⟨?_, ih (by omega)⟩
    rw [bit _ (by omega),bit _ hj]
    cases l : p i j
    · simp
    cases r : p i (j+1)
    · have ne := fun h => columns H hi hj l r h
      simpa using (show col j (past n p (i+1)) ≠ col (j+1) (past n p (i+1)) from ne)
    · simp

theorem compare_rows (H : Canonical n d p) {i k : ℕ} (lt : i < k) (hk : k ≤ n) :
    compareOld i (word (p i) n) k (past n p k) = true := by
  induction hk using Nat.decreasingInduction with
  | self => simp [past,compareOld]
  | of_succ k hk ih =>
    rw [past_eq hk,compareOld, Bool.and_eq_true,bit _ (by omega)]
    refine ⟨?_, ih (by omega)⟩
    have q := H.ord _ _ lt hk
    split at q <;> rename_i h <;> simpa [h] using q

theorem select (H : Canonical n d p) {i : ℕ} (hi : i < n) :
    word (p i) n ∈ options i d (past n p (i+1)) := by
  obtain ⟨a,b⟩ := split_high (k := i+1) H i hi hi
  rw [word,H.diag _ hi,if_neg Bool.false_ne_true,zero_add] at a
  rw [H.deg _ hi,weight,H.diag _ hi,if_neg Bool.false_ne_true,add_zero] at b
  unfold options
  dsimp only
  rw [if_neg (by omega),List.mem_filter]
  refine ⟨List.mem_map.mpr ⟨word (p i) i, List.mem_filter.mpr ⟨?_,sorted_rows H hi (le_refl _)⟩,
    a.symm⟩,compare_rows H (by omega) hi⟩
  rw [show d - cnt i (past n p (i+1)) = weight (p i) i by omega]
  exact low_mem _ _

theorem exhaust (H : Canonical n d p) {k : ℕ} (hk : k ≤ n) :
    past n p 0 ∈ complete d k (past n p k) := by
  induction k with
  | zero => simp [complete]
  | succ i ih =>
    rw [complete,List.mem_flatMap]
    refine ⟨_,select H hk,?_⟩
    rw [← past_eq hk]
    exact ih (by omega)

theorem generate (H : Canonical n d p) : past n p 0 ∈ complete d n [] := by
  simpa [show past n p n = [] by simp [past]] using exhaust H (le_refl _)


end RowScan

section
open SimpleGraph Finset
open scoped Classical

namespace RowScan

variable {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

def around (f : V → ℕ) (x : V) : ℕ := ∑ y, if G.Adj x y then f y else 0

def score (f g : V → ℕ) : ℕ := ∑ x, f x * around G g x

theorem mirror (f g : V → ℕ) : score G f g = score G g f := by
  simp only [score,around,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  by_cases h : G.Adj x y
  · simp [h,h.symm,mul_comm]
  · simp [h,show ¬ G.Adj y x from fun a => h a.symm]

variable {G}

def Trade (x y : V) (s : ℕ) (f g : V → ℕ) : Prop :=
  ∀ z, g z + (if z = y then s else 0) = f z + (if z = x then s else 0)

theorem exchange {x y : V} {s : ℕ} {f g : V → ℕ} (h : Trade x y s f g)
    (u : V → ℕ) :
    (∑ z, g z * u z) + s * u y = (∑ z, f z * u z) + s * u x := by
  have e := sum_congr (s₁ := univ) rfl fun z _ => congrArg (· * u z) (h z)
  simpa only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte] using e

theorem exchange_at {x y : V} {s : ℕ} {f g : V → ℕ} (h : Trade x y s f g)
    (v : V) :
    around G g v + (if G.Adj v y then s else 0) =
    around G f v + (if G.Adj v x then s else 0) := by
  have e := exchange h (fun z => if G.Adj v z then 1 else 0)
  simpa only [around,mul_ite,mul_one,mul_zero] using e

theorem improves {x y : V} {s : ℕ} {f g : V → ℕ}
    (h : Trade x y s f g) (step : f y = f x + s) (hs : 0 < s)
    (maximal : score G g g ≤ score G f f) :
    if G.Adj y x then around G f x + f x ≤ around G f y + f y
    else around G f x ≤ around G f y := by
  have a : score G g g + s * around G g y =
      score G f g + s * around G g x := exchange h _
  have b : score G g f + s * around G f y =
      score G f f + s * around G f x := exchange h _
  rw [mirror] at b
  have c := exchange_at (G := G) h x
  have d := exchange_at (G := G) h y
  split
  · rename_i adj
    simp only [adj,adj.symm,G.irrefl,↓reduceIte,add_zero] at c d
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith [congrArg (s * ·) c, congrArg (s * ·) d, congrArg (s * ·) step]
  · rename_i nadj
    simp only [nadj,show ¬G.Adj x y from fun h => nadj h.symm,G.irrefl,
      ↓reduceIte,add_zero] at c d
    apply Nat.le_of_mul_le_mul_left _ hs
    linarith [congrArg (s * ·) c, congrArg (s * ·) d, congrArg (s * ·) step]


variable {n : ℕ}

def power (e : V ≃ Fin n) (x : V) : ℕ := 2 ^ (e x).val

def matrix (G : SimpleGraph V) [DecidableRel G.Adj] (e : V ≃ Fin n) (i j : ℕ) : Bool :=
  if hi : i < n then
    if hj : j < n then decide (G.Adj (e.symm ⟨i,hi⟩) (e.symm ⟨j,hj⟩)) else false
  else false

omit [Fintype V] in
theorem at_indices (e : V ≃ Fin n) (i j : Fin n) :
    matrix G e i.val j.val = decide (G.Adj (e.symm i) (e.symm j)) := by
  simp [matrix]

theorem word_as_sum (b : ℕ → Bool) (m : ℕ) :
    word b m = ∑ i ∈ range m, if b i then 2^i else 0 := by
  induction m with
  | zero => simp [word]
  | succ m ih => rw [word, sum_range_succ, ih,add_comm]

theorem count_as_sum (b : ℕ → Bool) (m : ℕ) :
    weight b m = ∑ i ∈ range m, if b i then 1 else 0 := by
  induction m with
  | zero => simp [weight]
  | succ m ih => rw [weight, sum_range_succ, ih]

theorem word_row (e : V ≃ Fin n) (i : Fin n) :
    word (matrix G e i.val) n = around G (power e) (e.symm i) := by
  rw [word_as_sum, ← Fin.sum_univ_eq_sum_range,around]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp [at_indices, power]

theorem weight_row (e : V ≃ Fin n) (i : Fin n) :
    weight (matrix G e i.val) n = G.degree (e.symm i) := by
  rw [count_as_sum, ← Fin.sum_univ_eq_sum_range, ← G.card_neighborFinset_eq_degree]
  have eq : G.neighborFinset (e.symm i) = univ.filter (G.Adj (e.symm i)) := by
    ext x; simp
  have aux : (univ.filter (G.Adj (e.symm i))).card =
      ∑ x, if G.Adj (e.symm i) x then (1 : ℕ) else 0 := by
    rw [← sum_filter]; simp
  rw [eq, aux]
  refine Fintype.sum_equiv e.symm _ _ fun j => ?_
  simp [at_indices]

theorem swap_best (e : V ≃ Fin n)
    (best : ∀ f : V ≃ Fin n, score G (power f) (power f) ≤ score G (power e) (power e))
    (x y : V) (hlt : (e x).val < (e y).val) :
    if G.Adj y x then around G (power e) x + power e x ≤ around G (power e) y + power e y
    else around G (power e) x ≤ around G (power e) y := by
  have h : power e x < power e y := Nat.pow_lt_pow_right (by decide) hlt
  let s := power e y - power e x
  let g := (Equiv.swap x y).trans e
  have step : power e y = power e x + s := by unfold s; omega
  have ne : x ≠ y := by rintro rfl; omega
  refine improves (s := s) (g := power g) ?_ step (by omega) (best g)
  intro z
  have same (z : V) : power g z = power e (Equiv.swap x y z) := rfl
  rw [same]
  by_cases a : z = x
  · subst z; simp [ne, step]
  by_cases b : z = y
  · subst z; simp [ne.symm, step]
  simp [a,b,Equiv.swap_apply_of_ne_of_ne a b]

theorem relabel (hn : Fintype.card V = n) {d : ℕ} (regular : ∀ v, G.degree v = d) :
    ∃ e : V ≃ Fin n, Canonical n d (matrix G e) := by
  let f := fun e : V ≃ Fin n => score G (power e) (power e)
  obtain ⟨e,_,h⟩ := exists_max_image (univ : Finset (V ≃ Fin n)) f
    ⟨Fintype.equivFinOfCardEq hn,mem_univ _⟩
  refine ⟨e,?_,?_,?_,?_⟩
  · intro i hi; simp [matrix,hi]
  · intro i hi j hj; simp [matrix,hi,hj,adj_comm]
  · intro i hi; exact (weight_row (G := G) e ⟨i,hi⟩).trans (regular _)
  · intro i j lt hj
    let a : Fin n := ⟨i,lt.trans hj⟩
    let b : Fin n := ⟨j,hj⟩
    have o := swap_best (G := G) e (fun g => h g (mem_univ _)) (e.symm a) (e.symm b)
      (by simpa using (show a.val < b.val from lt))
    change if matrix G e b.val a.val then
      word (matrix G e a.val) n + 2^a.val ≤ word (matrix G e b.val) n + 2^b.val
      else word (matrix G e a.val) n ≤ word (matrix G e b.val) n
    rw [at_indices,word_row,word_row]
    simpa [power] using o


end RowScan

end

namespace RowScan

/-- Five bits per vertex position, ten slots per colour. -/
def atRank (u a x : ℕ) : ℕ := (u >>> (5 * (10*a + x))) % 32

def allN (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | i+1 => f i && allN f i

def someN (f : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | i+1 => f i || someN f i

def consecutive (u x y a : ℕ) : Bool :=
  let s := atRank u a x
  let t := atRank u a y
  s+1 == t || t+1 == s

def edgeOK (k u x y : ℕ) : Bool :=
  someN (fun a => consecutive u x y a &&
    allN (fun b => !consecutive u x y b || b == a) k) k

def verify (n k : ℕ) (inv : Bool) (rows : List ℕ) (u : ℕ) : Bool :=
  allN (fun x => allN (fun y =>
    allN (fun a => atRank u a x != atRank u a y) k &&
      ((rows[x]?.getD 0).testBit y == inv || edgeOK k u x y)) x) n

def verifyAll (n k : ℕ) (inv : Bool) : List (List ℕ) → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | t::ts, u::us => verify n k inv t u && verifyAll n k inv ts us

theorem allN_spec (f : ℕ → Bool) (i : ℕ) :
    allN f i = true ↔ ∀ x < i, f x = true := by
  induction i with
  | zero => simp [allN]
  | succ i ih => rw [allN, Bool.and_eq_true, ih, Nat.forall_lt_succ_right, and_comm]

theorem someN_spec (f : ℕ → Bool) (i : ℕ) :
    someN f i = true ↔ ∃ x < i, f x = true := by
  induction i with
  | zero => simp [someN]
  | succ i ih =>
    rw [someN,Bool.or_eq_true,ih]
    constructor
    · rintro (h|⟨j,h,e⟩)
      · exact ⟨i,by omega,h⟩
      · exact ⟨j,by omega,e⟩
    · rintro ⟨j,h,e⟩
      rcases (show j ≤ i by omega).eq_or_lt with rfl|lt
      · exact Or.inl e
      · exact Or.inr ⟨j,lt,e⟩

def Solved (n k : ℕ) (inv : Bool) (ts : List (List ℕ)) : Prop :=
  ∀ t ∈ ts, ∃ u, verify n k inv t u = true

theorem validated {n k : ℕ} {inv : Bool} {ts : List (List ℕ)} (us : List ℕ)
    (h : verifyAll n k inv ts us = true) : Solved n k inv ts := by
  induction ts generalizing us with
  | nil => simp [Solved]
  | cons t ts ih =>
    cases us with
    | nil => simp [verifyAll] at h
    | cons u us =>
      rw [verifyAll, Bool.and_eq_true] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl|ht
      · exact ⟨u,h.1⟩
      · exact ih _ h.2 _ ht

def fronts (d c : ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, t => [t]
  | i+1, t => (options (c+i) d t).flatMap (fun m => fronts d c i (m::t))

theorem cut_rows (d c i : ℕ) (t : List ℕ) :
    complete d (c+i) t = (fronts d c i t).flatMap (complete d c) := by
  induction i generalizing t with
  | zero => simp [fronts]
  | succ i ih =>
    rw [Nat.add_succ,complete,fronts,List.flatMap_assoc]
    exact congrArg (fun f => (options (c+i) d t).flatMap f) (funext fun a => ih (a::t))

theorem join {n k d c i : ℕ} {inv : Bool} (ts : List (List ℕ))
    (split : fronts d c i [] = ts)
    (done : ∀ t ∈ ts, Solved n k inv (complete d c t)) :
    Solved n k inv (complete d (c+i) []) := by
  intro rows hr
  rw [cut_rows,split,List.mem_flatMap] at hr
  obtain ⟨t,ht,h⟩ := hr
  exact done _ ht _ h


end RowScan

open SimpleGraph LinearArboricityConjecture

namespace PathRanks

variable {V : Type}

def Next (a b : ℕ) : Prop := a + 1 = b ∨ b + 1 = a

local instance (a b : ℕ) : Decidable (Next a b) := by unfold Next; infer_instance

theorem linear (G : SimpleGraph V) (f : V → ℕ) (inj : Function.Injective f)
    (step : ∀ x y, G.Adj x y → Next (f x) (f y)) : IsLinearForest G := by
  have bridge (x y : V) (e : f x + 1 = f y) : G.IsBridge s(x, y) := by
    apply isBridge_iff.mpr
    rintro ⟨p⟩
    have cut {a b : V} (p : (G.deleteEdges {s(x,y)}).Walk a b) : f a ≤ f x → f b ≤ f x := by
      induction p with
      | nil => exact id
      | @cons a b c h q ih =>
        intro ha
        apply ih
        obtain ⟨hadj,havoid⟩ := deleteEdges_adj.mp h
        have hstep := step _ _ hadj
        unfold Next at hstep
        by_contra! bad
        have ha' : a = x := inj (by omega)
        have hb' : b = y := inj (by omega)
        apply havoid
        rw [ha',hb']
        exact Set.mem_singleton _
    have := cut p (le_refl _)
    omega
  constructor
  · rw [isAcyclic_iff_forall_isBridge]
    rintro ⟨x,y⟩ he
    rcases step x y ((G.mem_edgeSet).mp he) with h|h
    · exact bridge _ _ h
    · change G.IsBridge s(x,y)
      rw [Sym2.eq_swap]
      exact bridge _ _ h
  · intro v
    have h : (G.neighborSet v).ncard ≤ ({f v - 1, f v + 1} : Set ℕ).ncard := by
      apply Set.ncard_le_ncard_of_injOn f _ (inj.injOn)
      intro x hx
      have h := step v x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      unfold Next at h
      omega
    apply h.trans
    exact (Set.ncard_insert_le (f v - 1) ({f v + 1} : Set ℕ)).trans (by simp)

theorem arrange {n k : ℕ} (G : SimpleGraph V) (f : V → Fin n) (finj : Function.Injective f)
    (pos : Fin k → Fin n → ℕ)
    (hinj : ∀ i x y, pos i x = pos i y → x = y)
    (covers : ∀ u v, G.Adj u v → ∃ i, Next (pos i (f u)) (pos i (f v)) ∧
      ∀ j, Next (pos j (f u)) (pos j (f v)) → j = i) :
    HasLinearForestDecomposition G k := by
  let D : Fin k → SimpleGraph V := fun i => {
    Adj u v := G.Adj u v ∧ Next (pos i (f u)) (pos i (f v))
    symm := ⟨fun _ _ h => ⟨h.1.symm,(show _ ∨ _ from h.2).elim (fun e => Or.inr e) (fun e => Or.inl e)⟩⟩
    loopless := ⟨fun x h => h.1.ne rfl⟩ }
  refine ⟨D, fun i => ⟨linear (D i) (fun u => pos i (f u)) ?_ (fun _ _ h => h.2),
    fun _ _ h => h.1⟩, fun u v => ?_⟩
  · exact fun {_ _} h => finj (hinj i _ _ h)
  · constructor
    · intro e
      obtain ⟨i,h,unique⟩ := covers u v e
      exact ⟨i,⟨e,h⟩,fun j hj => unique _ hj.2⟩
    · rintro ⟨i,h,_⟩
      exact h.1

open RowScan

theorem bits_in_row {n : ℕ} {p : ℕ → ℕ → Bool} (x y : Fin n) :
    ((past n p 0)[x.val]?.getD 0).testBit y.val = p x.val y.val := by
  have h : (past n p 0)[x.val]? = some (word (p x.val) n) := by
    rw [List.getElem?_eq_getElem (by simp [past])]
    simp [past]
  rw [h]
  exact bit _ y.isLt

theorem compare_edge {u x y k : ℕ} (h : edgeOK k u x y = true) :
    ∃ i : Fin k, Next (atRank u i.val x) (atRank u i.val y) ∧
      ∀ j : Fin k, Next (atRank u j.val x) (atRank u j.val y) → j = i := by
  rw [edgeOK,someN_spec] at h
  obtain ⟨i,lt,hi⟩ := h
  rw [Bool.and_eq_true,allN_spec] at hi
  refine ⟨⟨i,lt⟩,?_,?_⟩
  · simpa [consecutive, Next] using hi.1
  · intro j hj
    have e : consecutive u x y j.val = true := by simpa [consecutive, Next] using hj
    exact Fin.ext (by simpa [e] using hi.2 j.val j.isLt)

theorem checked [Fintype V] (G H : SimpleGraph V) [DecidableRel H.Adj]
    {n d k : ℕ} {inv : Bool} (hn : Fintype.card V = n)
    (reg : ∀ v, H.degree v = d)
    (sub : ∀ x y, G.Adj x y → decide (H.Adj x y) ≠ inv)
    (sol : Solved n k inv (complete d n [])) : HasLinearForestDecomposition G k := by
  obtain ⟨e,prop⟩ := relabel hn reg
  obtain ⟨u,ok⟩ := sol _ (generate prop)
  have rel (x y : Fin n) (lt : y.val < x.val) :
      (∀ i < k, atRank u i x.val ≠ atRank u i y.val) ∧
      (decide (H.Adj (e.symm x) (e.symm y)) ≠ inv → edgeOK k u x.val y.val = true) := by
    have z := (allN_spec _ _).mp ((allN_spec _ _).mp ok x.val x.isLt) y.val lt
    rw [Bool.and_eq_true,allN_spec,bits_in_row,at_indices,Bool.or_eq_true,beq_iff_eq] at z
    exact ⟨fun i hi => by simpa using z.1 _ hi, fun h => z.2.resolve_left h⟩
  have okEdge (x y : V) (h : G.Adj x y) (lt : (e y).val < (e x).val) :
      edgeOK k u (e x).val (e y).val = true := by
    apply (rel _ _ lt).2
    simpa using sub _ _ h
  apply arrange G e e.injective (fun a x => atRank u a.val x.val)
  · intro i x y h
    rcases lt_trichotomy x.val y.val with l|l|l
    · exact ((rel y x l).1 i.val i.isLt h.symm).elim
    · exact Fin.ext l
    · exact ((rel x y l).1 i.val i.isLt h).elim
  · intro x y h
    rcases lt_trichotomy (e y).val (e x).val with l|l|l
    · exact compare_edge (okEdge x y h l)
    · exact (h.ne (e.injective (Fin.ext l.symm))).elim
    · obtain ⟨i,a,b⟩ := compare_edge (okEdge y x h.symm l)
      refine ⟨i,?_,fun j hj => b j ?_⟩
      · exact Or.symm a
      · exact Or.symm hj

end PathRanks

namespace RowScan

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_0 : Solved 10 3 true (complete 4 6 [523,531,540,480]) := by
  apply validated
    [0x125208c150d00209463a12008c293a0c028883,
     0x14828861219201114549c2600c87424c500c41,
     0x2a2250728c40118aa2050901c244a067100a6,
     0xe31114909900488050910638d213148a19c08,
     0xc312889094e03a402098a322143088e648085,
     0x10351041494e0520260146222503214c901c41]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_1 : Solved 10 3 true (complete 4 6 [526,531,540,480]) := by
  apply validated
    [0xaa4a0e608c8051c4518121418454988740c01,
     0x2a49883020475208719822025022906732420,
     0x462a9280106128523410c700946214e21a420,
     0x4629d49200233286821c250252510c87404c0,
     0xca48c412a0e0494070a062218493a14530c01,
     0xa23852a32080218ea48c20115232988702041,
     0xc15104349c05094c940067110aa424e120c40,
     0xe22852a21900510a83a44100c66424e1100a4,
     0x8a5a4c708ca02a427018821a12120c4629c08,
     0xea0a4a4100c850ca722029008663a124104a0,
     0x12111cc5510080a069200c229cea18921214c0,
     0x2922907194401a1253104101c6a31ca100928,
     0x814092a3940332861015043a5221902541cc0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_2 : Solved 10 3 true (complete 4 6 [531,531,540,480]) := by
  apply validated
    [0x294286538806520c428403124a241c6432420,
     0x2732d035144020528398650092020468288c7,
     0x252212a38c40488e6011051848851d2311401,
     0x252194938c4048c062a0271108a41d2219401,
     0x25328833a40249803220413946a424e511020,
     0x283a464518025186102089394493990119480]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_3 : Solved 10 3 true (complete 4 6 [519,538,540,480]) := by
  apply validated
    [0x6a0a4e640880218ea48c01115232988740041,
     0x25510c71a44048ca0304e81108a4a0e328801,
     0x254112a19c4048807320a4184884a8e228c01,
     0x23224e640045504c228d274004a3a12129003]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_4 : Solved 10 3 true (complete 4 6 [531,538,540,480]) := by
  apply validated
    [0xa712904484c048c24019053884a4a0e628c01,
     0x10428c49098e00988a1a0093944a2992838c01,
     0xea22422014c320527414661004941d4530c01,
     0xa80a4e65088020947480a608d2008865220e6,
     0xea0a443414c03254411c25021233148101c48,
     0x254112a19c4021d200944332146290e248c01,
     0xa1389492200641061124c03948a31d2140c40,
     0x283952a218403290008ca22242641d22180a4,
     0xea0a4432a0c050c8638528008a808924180e6,
     0xa1389095100609548380691112531c8140c40,
     0xe90a8853090042865204c7025242986801c41,
     0x8209d093006520542494c33802a20d2701905,
     0xe950c41311003904a0992800d2118805310e8,
     0x291a8e62810250c863a425008893990128860,
     0xca0a483400a23a5452082602066424e4104a0,
     0x6509949400824840532064388aa41d2131060,
     0xa20a8e8224c008d4921900389212086831407,
     0xc20a8643a4a018547311090092010467320a4,
     0x690a8c72010230d4849427009221902629d00,
     0xa13a8444a0060a8a63a0601252311027414c0,
     0xea124802a0c15044819524300e408868480a6]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_5 : Solved 10 3 true (complete 4 6 [533,538,540,480]) := by
  apply validated
    [0x6a0a4c740880520e31142022426424e200ca4,
     0x2428d09380464288111c05324874a902184c0,
     0x1440a0a6389203a544198410202641d23008a4,
     0x870990950ca051c25024821a0c110c892a007,
     0x1042a86111d2052061118042a4e11892831404,
     0xa740c41224c03a46a11426020ea19126004a2,
     0x281a4e651402498400a083394aa4a061218e0,
     0x49428c509c602a902390201a4664a0e1008a4,
     0x292290730c05484463a888280890880719905,
     0x103228413952030469515070092010465310e8,
     0x2a1a08530122518452010149c46290e11a120,
     0x6a09528380822a54219c240206641d24104a0,
     0xc12292838c0509123400c71148941d4130c40,
     0xe92284130d004804419ca8305231048a39808,
     0xa209d49410c04982028d0221d212086a31c08,
     0xaa48c413208011125400c138d412904941c06,
     0x12138864518082a823019072252520cc1120e0,
     0x10a090a63892050cc22a0290106839924004a2,
     0x271a0c54900209547480623114418828498e0,
     0x1243886a098081254431c011a12410c27418a0,
     0xca22121394401950748820311463942300928,
     0x2652124180e50a885488c3380483a48019426,
     0x2550c8838049124aa30c24401273146020828,
     0xaa0a5063888029d2140c04118884a8c0188e1]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_6 : Solved 10 3 true (complete 4 6 [534,538,540,480]) := by
  apply validated
    [0x4a2192838025110a9404e600d0220caa3a420,
     0x8250528394600a904180a732487424c128803,
     0xc82242010ce5518a21a02901d2410468518e0,
     0x88484e62a860508873010908c693a0c401422,
     0xa138949220060a8a730d001252310488394c0,
     0x10150c4721409118854a00309d43204a8498e0,
     0x650a12a38082504822a0e9300483992119005,
     0x12438c415180812546200e11a12410468398a0,
     0x29198e0291021212a2982301d422046732120,
     0xa849c223288051423020e93108931d0300445,
     0x650994848082518821a02901d0310487494c0,
     0x650994848082221220986501d441046931d00]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_7 : Solved 10 3 true (complete 4 6 [537,538,540,480]) := by
  apply validated
    [0x12408ca65090028920410e608caa4a0e110064,
     0xe90a8851810650448194c93804931d0119005,
     0x6909cc520102098aa2090901c88524e130c40,
     0xca5912138ca02a4e0090461a1211888539808,
     0x69428e111880209270940830c4a3148040527,
     0xe20a868224c028c2249cc04108a320e010d21,
     0x10131449510074840730ca44088a1242728cc0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_8 : Solved 10 3 true (complete 4 6 [538,538,540,480]) := by
  apply validated
    [0xc2504642a4e0498801a0413946a4a0e501022,
     0xa13890a49006518a21a00149cc91050728c80,
     0x811212551c0311d49014830992220466414e0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_9 : Solved 10 3 true (complete 4 6 [531,540,540,480]) := by
  apply validated
    [0x12208ca65110030c2901507110aa3a12110064,
     0xa13890951006490062a04708cca4a061390a0,
     0x883244100ce512545204e6020aa41d2130c80,
     0xea4904130d0008d4449ca03092120c4831c05,
     0x271a0c54808208d47480a6111441882849cc0,
     0x251a8c8480820a1242984301d4410c29320e0,
     0xa1508682180928469119072008a4a0c101c43,
     0x8809cca28c094288519c2648126380a209068]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_10 : Solved 10 3 true (complete 4 6 [538,540,540,480]) := by
  apply validated
    [0x65304e8480822a14700c241246a3a124104c0,
     0x1015088729809414c110d2039144104663a500,
     0x10651423008e930828490a700d441046939900]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_11 : Solved 10 3 true (complete 4 6 [540,540,540,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_12 : Solved 10 3 true (complete 4 6 [519,774,664,480]) := by
  apply validated
    [0xc251128284e0184e9520c50090220c2901cc5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_13 : Solved 10 3 true (complete 4 6 [533,774,664,480]) := by
  apply validated
    [0xc250d07484a0418441852029cea18920098a4,
     0x245152830c021a90501c22324e22906832420,
     0xc35104909ca038c290190428941214c71a009,
     0x245152830c4028469410e6008ea2912130062,
     0x292a90720806504e5324821804931c0509103,
     0x1051288119d205206111407324e11892831404,
     0x25428c74904032903100a12244641d2100ca4,
     0xc40a12a38ca04284129c6602521180442a0e6,
     0x2a38c8512408505033a4a61002831d2428062,
     0x61399492804412905204e30252430ca740440,
     0x665200149482508812a4e600d02290663a420,
     0x10551841490e0218291010339546190a940402,
     0x1471208309520304695150700826424e401462,
     0xa90a0e61288022826101033a4c14a00339045,
     0xe15088548106484e3320851010510c8a3a401,
     0x6a0a0c50112238d420a4a031047290c11a120,
     0x61518e820049404a232487180ea10d2121406,
     0x291a8e62200250ca732420408a810d21218e0,
     0x44494c7400615048728d09300c910d472a001,
     0x141309072012528d2111d06010c34a14538440,
     0x141289071812642881194c7025033148938440,
     0x10b08c85128e02052801865388682a4c4004e2,
     0x14828c4121d2030469010e54092410c2a31c08,
     0x291a8c72200249423100e82184a2912119d00,
     0x4a224e628023504a731109100244a0a200ce6,
     0xa809d2a110c0194290090639141190a849c06,
     0x4a2212538023184aa3a082481211888839805,
     0x2a3948332440514e222009099011888939805,
     0x291a8c72200249403204e8118aa10c2622120,
     0x271a5045180250ca6005093888812425198e0,
     0x14511828011231952132047010a24254639020,
     0x4551901490601a9013944602424398a848062,
     0xe912861220c0209270950030c4a314800a127,
     0x8931d012a8605146712401410c34880809c85,
     0x235148830809504c22a4e44004931c0509103,
     0x1213906a3080850c26020a9390e410ca132500,
     0xe1508a9200c84846521cc8008ca20d2728440,
     0xca1248119ca028d48484e2010282992010ce4]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_14 : Solved 10 3 true (complete 4 6 [534,774,664,480]) := by
  apply validated
    [0x255208338049384aa49882180c1188892a007,
     0x45510e848023504a73110910024424a200cc7,
     0x47520c518029184a931102381412906732009,
     0x4921d05300233202a194072246641d2a104a0,
     0x61514c748044514e222029018693a0c4104a0,
     0x271a12a2180250ca0320293888810523298e0,
     0x14240c2721409311200890538cca104672a120,
     0xa750d20104c4410c5104e900c680a92229cc0,
     0x125098821a90038d414980428869298e020502,
     0xe1488aa200c82852740cc4008ea10526190a0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_15 : Solved 10 3 true (complete 4 6 [537,774,664,480]) := by
  apply validated
    [0x12230c855050008d05480e62082a20d27400c5,
     0xc90a8432a0e05144838c29010464a0a3200e1,
     0x12609c43515003a8452202602524080a231c68,
     0xe12894920106484e532064008ea19121418a0,
     0x101328a3201273848950cc81012220c2829c06,
     0x10a090671152038949090a600c254112701862,
     0x27221225180328d0748026110aa19d2220500,
     0x12138c4a3100811d28010a3098aa11c6122500,
     0x29228a23200340546111272812020c4531c28,
     0x44518a149c603946248106090ea1242329006,
     0x1045082648ce00a0c54886021d41308a722009,
     0x1013086a2a407484a622060388e251029414c0,
     0x81328471a40519921011071154410c2732500,
     0xe34848a300480954740d220112410c28314e0,
     0x2648c8a414400a14728c40225211904831407]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_16 : Solved 10 3 true (complete 4 6 [540,774,664,480]) := by
  apply validated
    [0x2a3112838805504e2324a4180243a12601462,
     0x125098821a90048ce5301020906a3a0a400522,
     0xaa3844332480514e222009099011888929807,
     0x271a164518022a40209c861a126104e8190a0,
     0x1270906a11900520c500c41225032888649c01,
     0x2b321232a8400a0c54886021d21308e541003,
     0xc14292419407504c722460408c240469390a0,
     0xe1488aa310081952101d041194410469320e0,
     0x101508a731009310284880538d44104664a0e0,
     0x2a1a4a72180209d45224403212410468314e0,
     0xa70a122510c01942901c46411422142941c06,
     0xe1289444a00638d2520500309461046941480,
     0x2a224e32804852061218a70250408869398a0,
     0x101308aa490071a8a1020c712486104e349500,
     0xe122925180c8508813212700d041046931ca0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_17 : Solved 10 3 true (complete 4 6 [549,774,664,480]) := by
  apply validated
    [0xc820543024e5221414886601c693a0a430820,
     0x14238ca4305203110249c20194244a866008e8,
     0xe9228411a0c031122520201942920d0201cc5,
     0x1460946222120111474982301504088a901867,
     0x2351d2831040508813950900c6908104114e6,
     0x4a395243002308ca642402390c92286510500]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_18 : Solved 10 3 true (complete 4 6 [550,774,664,480]) := by
  apply validated
    [0x245152830c402290609c430244821521180e6,
     0x142284662212029d2250486020a9004e610d04]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_19 : Solved 10 3 true (complete 4 6 [561,774,664,480]) := by
  apply validated
    [0x14238ca620520099044880329c254a88740062,
     0xa80a4e2510c028d2141cc20114510c0909cc8,
     0x12609c4a1950051448204e901869080e611504,
     0x235152831040220c90944301cea2912130062,
     0x254996a410403240409c6512126190e0404a2,
     0x102504a438c0909c8a28d20320493150139060,
     0xe151448180c920906480e508c6a424c7104a0,
     0x2448d0a3944038ca9004c81114431c6940402,
     0x101228c71812550468110e9300474a005090c3,
     0x102504a438c090988928d0011d4719029114c0,
     0xc12214349c052a1434982021d253982241060,
     0xc80892a194e02a8e0111011a4a24052730c04,
     0xc351041494e02184908d003944a398800a4a8,
     0x121388a65100808d26400a2390ea19121114c0,
     0xa70a143024c44046a1112728120214e8104c3,
     0xa80a8e6124805142718109310693a0c1100a4,
     0x2a38cc522440124e45182302123088a801c86,
     0x102304854806709147488c30154231c242a500,
     0x24428674944030928010a7185423850921406,
     0x8a3092708065510e60892500ca812424198e0,
     0xa80a8e4124c02a047504c4025201888539828,
     0x2919d44320020a8653a0403252410c2831ca0,
     0xea124811990008d4749408209222982838c04,
     0x8611d411a4a011126404e500d4610ca802481]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_20 : Solved 10 3 true (complete 4 6 [564,774,664,480]) := by
  apply validated
    [0x23519093904050cc13a4a80084831d2008c85,
     0xc250509390a0520a330487024482992100ce4,
     0x89008e61a0a1505023a4c5180c90894401507,
     0x29328832a04022427100a3321413144922007,
     0xe3490415180851428180e4498a91046621d00,
     0x121388aa3100819d41494041192510483418e0,
     0x291a8c53a002099245206029c891050519cc0,
     0x6a384a6124804888129cc800ca90894401d06,
     0x10609462224e05110600923095241046a31c08,
     0x14441447080691952141c041188a10525198e0,
     0x6550527010c2094643a0490186a0952241cc0,
     0x2a1a4c521c023052352085100244a0a200cc7,
     0x2440d49394403092041487185423a02449406,
     0x8a3244138065510e13244500ca810523218e0,
     0x2a190e62a40240542311272812538cc800482,
     0x1023102928067091493984301542304e522500,
     0x1060a8a3010e9205225206538120214e8104c3,
     0xe12892a2200621d424942019925104c3410e0,
     0xa9128261a08030d21220e50088a104c702123,
     0x81309092806738544498a8100ea2152300446,
     0x654982a408801a141390450252031ca410468,
     0x23410c74804551882021270942a41d2231480,
     0xa90a866120800a8a8198023a5211904629c08,
     0x291a8e4301021992141047014ea10524194c0,
     0x2a1a4c4380a251c612a446020c4104693a0a0,
     0x613a9043004911d26010612a02a31d2541060]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_21 : Solved 10 3 true (complete 4 6 [568,774,664,480]) := by
  apply validated
    [0xca0a48311ca0504e3324a4008282912601c62,
     0x61428e430049204c249ca340144104a63a009,
     0x161488c82900a0952341c04118a910504198e0,
     0x1033048928807111493982019542384c8224a0,
     0x1012284728123285433a504008293a0c510c80,
     0x1480988201d25428a3304e0124c30888541d20,
     0x1222848650d002192138d0011542290083a426,
     0xca224233804530d4141522010c41046941ca0,
     0xc80a865024e209d2540c402182a4248729860]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_22 : Solved 10 3 true (complete 4 6 [519,788,664,480]) := by
  apply validated
    [0xa250d04484c02190a4846039520290221a0e6,
     0x245152830c4050c283a4c5008c14240439443,
     0x123310412a90050ca732402090493980509103,
     0x23518882804949c23110062a06a424a4104e0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_23 : Solved 10 3 true (complete 4 6 [523,788,664,480]) := by
  apply validated
    [0x61518e5400494282510ce40246831d2428820,
     0x660a92811480498251206401c24524a838062,
     0xc90a8432a0e05146801c29118e120c462a408,
     0xe150c854810648467220a61010410caa3a401,
     0x8230549380654808629c481844552481198e0,
     0x14140c85388092202900cc511cea18921414c0,
     0x124398aa08d0012905390230252601462090e8,
     0xea1a4412a0c008ca9400c7208c910d442a001,
     0x6a0a4e622002285474986020926190a1120e0,
     0x8659c29180aa4846711888280a9088643a006]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_24 : Solved 10 3 true (complete 4 6 [526,788,664,480]) := by
  apply validated
    [0x823052838ca0504683a4c50082a41d2501062,
     0x234288538049285274188218143088a732009,
     0x235208628049484e531102181030894929807,
     0xc12212a180a712145390230252621468104e0,
     0x10651441180e93102849c4500d44104664a0e0,
     0x10450c470940911caa224013208910507198a0,
     0x2a195071240428543111074806641d21008a4,
     0xa93a8412010608d27418a201147104c919480,
     0x10132843280e919d26288240206a31ca810520,
     0xe1488a651008395210086641144104664a0e0,
     0x25198ea480824942010ce64106a28522220e0,
     0x2331148024455046711889280a9088643a006,
     0x61514c74804430469020a72088a424e3104c0,
     0x281a4a601c82384895206600944104663a120,
     0x10450c22494e03282801065125033148900447]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_25 : Solved 10 3 true (complete 4 6 [531,788,664,480]) := by
  apply validated
    [0x1260948a19d001942931c480102a2146730128,
     0x45499013906032904184e5024474a8c520101,
     0x2a2a0833a40249045300e808ce24a86641420,
     0xe34904151808488062a08708cea2146132500,
     0x1433944131120224e008ca232024314ea48062,
     0x10a1984129d203a42a218430212120c47400c5,
     0x14140c8530809224ca08ce02a0893990128c40,
     0x444950151c6049467005061106a3a12509002,
     0xa80a8e61248051047301090946641d21100a4,
     0x291a88532040221423942302520398a240c24,
     0x6a0a5072180211147480c3095223142839060,
     0x670a5045180238d45005264092410c27418a0,
     0xa938544101060912839843014ea12424198a0,
     0xa938544101060912839843014ea1242519880,
     0x10a1988129d203a42a218450212120c47400c5]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_26 : Solved 10 3 true (complete 4 6 [534,788,664,480]) := by
  apply validated
    [0x26194e94004428547490c218141214c71a009,
     0x291a8a62200219d2101444419441046931d00,
     0x148184c521d204282311c850242831d2300885,
     0x271a12a218401a8c8288240252131c0341045,
     0x1444142238069391210184540d041046a49cc0,
     0x6129d49300443244321c050a1422046849cc0,
     0x650a8c74900249c0111483418e248546410a0,
     0x8832443004e50a0a322847024ea1052519880,
     0xc81852a114e008ce849404308ea1242629003,
     0x10150c4521c0930d09004a438942284c9220e0,
     0x292a8623200448c2501cc81102a3a12510c80,
     0x291a8862a002518811200929c891050519cc0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_27 : Solved 10 3 true (complete 4 6 [538,788,664,480]) := by
  apply validated
    [0x1433848530920320491808509c4a398a118128,
     0x271a12a2180228523018e4409443990248460,
     0x680a4a621c0249c61128a0418ea10524198a0,
     0x690a8a73200232061128a03a4c91050719480,
     0x690a8c42a002520821980149c8910507194c0,
     0x6809d2a218023954900c22310e918446220a0,
     0xe2504a64910008ce53240440941290483a406,
     0xe92a82220106328241a0e50252410468314e0,
     0x8b0a5072a86008d09218e0289230900831c45,
     0x101328442a407488e62900140cc25052539100,
     0x292a8623200448c2501d061102a3a12518880,
     0x291a90621c02518811212029ce910466220a0,
     0x690a8e5011025190111060494e41046831520]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_28 : Solved 10 3 true (complete 4 6 [540,788,664,480]) := by
  apply validated
    [0x690a8a622002328241a0072a52410468398a0,
     0x2519948024820a4a321cc0121471050929880,
     0x141418a3200e930d49204e5008824052539860]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_29 : Solved 10 3 true (complete 4 6 [547,788,664,480]) := by
  apply validated
    [0x47228a1498602a14238c81024243150938062,
     0x4a224a1320602a14238c24024c34242038885,
     0x1480988511d20321434848501c693a024100c5,
     0x612a9093880448cc2020a1390aa41d2130c80]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_30 : Solved 10 3 true (complete 4 6 [550,788,664,480]) := by
  apply validated
    [0x245150748c4051c25111230182829122180e6,
     0x82505074946008cc92a004388ea1912628402,
     0x870992a2a0603a460204a6120492994120107,
     0x292a8833204038d4128106489212904819c06,
     0xe34904151808511013004548ca91046621d00,
     0xa13892a4100638925010c140d4410469320e0,
     0x690a8c43a002520450988049c8910507194c0,
     0xc120909180e5504a3320e9008ca1912538440,
     0x6a0a4e8310405110600923095011904929807,
     0x121388ca29008311414080548c8910507198a0,
     0x14508cc71240428d20384c22202a424e229060]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_31 : Solved 10 3 true (complete 4 6 [554,788,664,480]) := by
  apply validated
    [0xe90946411900320491940409d66188e951401,
     0xea0a464120c039469120012194121448480e6,
     0xa23852a410c0209264140708c664a8a111c08,
     0x6a0a4a63900239141488c01950510489198e0,
     0x10451427100691a0254980411cca104642a500,
     0x82504c749460184c92a080388ea1912609402,
     0xa93a844005060a8871a04602527104c51a080,
     0x2550ce8490024988712020195022146a3a420,
     0x2649c625140830468124a720143080a732089,
     0x690a8c5220023894549006405251048819cc0,
     0x61428e4300494054619527201230888531c08,
     0xa93a844081062242611c051a146104e849480,
     0x10a184c7201222050911865381461142441c09,
     0xc1228471a405118854a00119d44304e248d00,
     0x141388a3401262854710c86480a910c2601d04,
     0xc150904380a93202448c4501caa104643a120,
     0x6a2a422320803854349506009213980518888,
     0x6909ca602082504a33212700925190ca0a040,
     0x2a1a4e8218022852301cc44094331ca908880,
     0xa1389444240639141488c040d27104c522060,
     0x670950901046504a71a1220102a424e221460]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_32 : Solved 10 3 true (complete 4 6 [556,788,664,480]) := by
  apply validated
    [0x2a1a4c521c4051881389090142441d2200ca6,
     0xc822441180e519541488e401946104a849060,
     0x690a8e4320023052400d07288ca104642a120,
     0x690a8e43200211d444942019925104c71a080,
     0x2a2a4e82080631148008234950410469398a0,
     0x23410c54804751423321270102a29882424e0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_33 : Solved 10 3 true (complete 4 6 [562,788,664,480]) := by
  apply validated
    [0x10a0986411d2029c28111230194121448480e6,
     0x251992a40082091483092700d2410467414c0,
     0x690a90621c02520612984049ce910466220a0,
     0x25419225100750488118e928069080e611504,
     0x14641461100e90a1434988201c89104c51a0e0,
     0xe12892a201063854548cc4008a91050439860,
     0x25419423900950468114c920069004a621d02,
     0x10a2848730d205188810127094e30888549808,
     0x690a90521c023954148c02310e9104a61a080,
     0xe12892a201063854548c86008a91050431c60,
     0x292a8e22200649467205001182a20cc740920,
     0xa750504100c9520662044901c293a0a410cc0,
     0x1270944a2190029d4908c80119240946712006]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_34 : Solved 10 3 true (complete 4 6 [564,788,664,480]) := by
  apply validated
    [0x251992a400821992141047014ea10524194c0,
     0xa138d492004648ca4384c8008ca40525190e0,
     0x292a8e222006091461a0e04942931ca410d00]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_35 : Solved 10 3 true (complete 4 6 [568,788,664,480]) := by
  apply validated
    [0xa93a822201061994141122015241046639500,
     0x261910901ca230d4440525008ca4052520ce0,
     0x1271182a19500520860082919c891050729803]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_36 : Solved 10 3 true (complete 4 6 [519,792,664,480]) := by
  apply validated
    [0xea2a441410c028d484980209121314441a007,
     0x670a16a218024808629c43404454a0c138c80]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_37 : Solved 10 3 true (complete 4 6 [534,792,664,480]) := by
  apply validated
    [0x8132043480a73a4aa208260214431d0248460,
     0xa138949220060a8a730d0012525104c839060,
     0x680a4a431c0208d48494e0110ea1052530c80,
     0x67094ca22402111493980119522204a830ce0,
     0x1061844a494e0510c11a009394693a02229804,
     0x2a194883240211d2a21420418e2484662a080,
     0x6851c22324801a0ca284403a48931d0010c25,
     0x89328e1181050a144198a901ca91050439860]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_38 : Solved 10 3 true (complete 4 6 [540,792,664,480]) := by
  apply validated
    [0x670a12521802508c438109184ea1052828cc0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_39 : Solved 10 3 true (complete 4 6 [550,792,664,480]) := by
  apply validated
    [0x120110e628503184ea324a40092410ca851c20,
     0x61428e43004940546194e9201230888531c08,
     0x650994849002514e240c2049105104c748c80,
     0xa93a824120060a90331440491211904539900,
     0x1012888a38123384aa12126201203988518828,
     0x6a09d24300483854449506101253980119048]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_40 : Solved 10 3 true (complete 4 6 [564,792,664,480]) := by
  apply validated
    [0x101508c521c092a42351c80120c910467220a0,
     0x10150cc72004948ca438506008ca40523214e0,
     0x1271182a28d00520860082919c891050729803]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_41 : Solved 10 3 true (complete 4 6 [568,792,664,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_42 : Solved 10 3 true (complete 4 6 [771,780,720,480]) := by
  apply validated
    [0x82520c9094603942312924018c91910728022,
     0xca2092309ca0520642982702423324e012085,
     0x61514e80104928c291290701069298e412020,
     0x2a414833012249423008e441927088ca41480,
     0x61515070104919427309090106a31ca812420,
     0x1423110700c292a82711904024c4088692a0e0,
     0x10a208c50052751428124e4018c40886929d00,
     0xe12a8444810609d2321402418aa10c244a0e0,
     0xa8128e132480520a23046022501214c901c43,
     0x106508a119d20185283a8c5008e918046404a4,
     0x8a09d061a4050a08548cc011d4409c49198a0,
     0x10330545008e9508863a42800d02214663a420,
     0x144418271952012906284640242431ca940062,
     0xa90894341880395221a0240184a410e009526,
     0x126188e15140850c26400a9110c908c47410a0,
     0x6909544320022892838066204aa11c2322120,
     0x2a1988749402385451a0c048923314870a040,
     0x2a198874940251ca21a420320824242728cc0,
     0x6a394264904050c263a4a400866424e1100a4,
     0x815244829c0352025180c911cc908c47410a0,
     0x101514472180908cc9414403914610c2441d20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_43 : Solved 10 3 true (complete 4 6 [778,780,720,480]) := by
  apply validated
    [0x24520e600c4950505124643802441d2628062,
     0x24428e600c49304884944718141314441a009,
     0x147090c540d202a82811864024243a12601462,
     0x10a198850a4073248150ce02a1250886821cc0,
     0x292186252005385451110648120190a231c28,
     0x81519281880509c6531120120ca0890548c80,
     0x2a198e4401225102719928014a81046449cc0,
     0x6550528308803a4a009862220c910d442a001,
     0xa150d283080409c6a488a021925088c321d00,
     0x6a09d2622040095434a0c0390a13a12618804,
     0x29218625200538545111064812020c4531c28,
     0xa150d28398045090429c0348486088e32a500,
     0x8a0984749460504c321d280088142443300e5,
     0x101518871012551888188290142541cc910c80,
     0x654850a388802192008ce2414c910d442a001,
     0x26520a921c40490c00a0623942a31ca310128,
     0xa9089433208052026200651248149d0311406,
     0x2a28d043a402094e848860310a30a84722500,
     0x8132d4748c053952200cc14112410468394c0,
     0xc452027180a9504e3419222804931d00204a3,
     0x2a198e44a002099034900239545104c939100,
     0x141311031012518507324a4008e41286832420,
     0x2652468394405188838c2901489380c328901,
     0xa708d02498041154938460310ca08c48490a0,
     0x61428e5300492854712086480a91882441c06,
     0x2a198e442402099034900239547104c9410a0,
     0x660a8a23a48029d4918486021201106539828,
     0x6a0a12621c021952801c2221944404e928cc0,
     0x813250a180a7518682882901c25424e230c80,
     0x6151d262004830c28494870082a20d2541cc0,
     0x1065082928ce02282811865025213980518888,
     0xaa08ce2490c0504a3321270090120c49300a7,
     0x890990551c60184e941480308ca0890021523,
     0x2a198e44a002099034900239545104c9410e0,
     0xa140d26008e40a8c7410620254708cc249500,
     0x14130d040092742823118e50248810523314e0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_44 : Solved 10 3 true (complete 4 6 [780,780,720,480]) := by
  apply validated
    [0x1412a0c7188090910a29c4048cc908867410a0,
     0xc152083014e9504c521d28100e11a44828086,
     0x10151865009272a4e111864021422146849c20,
     0x6139546488042a462098e0220a30a84722120,
     0x1253882a200c839141488c500ca910503390c0,
     0xaa19c264808238d41494c40082541cc918880]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_45 : Solved 10 3 true (complete 4 6 [774,792,720,480]) := by
  apply validated
    [0xca18507490a0184e532480409413984522408,
     0xe550528110c0308895202500cc90810339045,
     0x1012a88338809484e401468309250886a21d00,
     0xca40824024a748c26114e80110610549390a0,
     0x2351cc52244040c25124c70102a31c6802485,
     0x261a9283940222447518030a069314e220500,
     0xe15152820806204c902067288ca0886849480,
     0x8909d0532860184a652004489201146441c26,
     0x12138c4a2180830d09004853888a304e21a500,
     0x8930443520a038c2901506209423142441c09,
     0x28198ea2a40211d2a2142041869284c2410e0,
     0x2930ca25200450504118a9380a91882031d04,
     0x6151d05008893202448ca201caa1046441d20,
     0x89098e5428600a06a218023a5201902629c48,
     0x251a92741002099034904039545104c9220e0,
     0x2a19d05011220914749903014a81052439860,
     0xc122847480a350d0530449010292146611d00,
     0x14811026381233846951902280493150400ce1,
     0x271a9253010209d2451468018a91050431c60,
     0x883282349ca00952740c402194241c2621409]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_46 : Solved 10 3 true (complete 4 6 [780,792,720,480]) := by
  apply validated
    [0x264286429c0929d2311020419051888a3a420,
     0x6151528380444982428d0201caa0890649060,
     0x670a924418025144821c01498c91046429d00,
     0x650a50a390021154748c2031126104a438d00,
     0xaa09c64488c0518241a127014253a0c918082,
     0x6a09d042a402389454902030c871050928cc0,
     0xc40a909180a74942301d06111240886a3a0c0,
     0x2a198a8490020954821c40499261046821ca0,
     0x102510253806948ce628488008ca20467424a0,
     0x1011a8a7009240952740c402182a2152641c60]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_47 : Solved 10 3 true (complete 4 6 [788,792,720,480]) := by
  apply validated
    [0x4622500384a351ca122446020ca10528390a0,
     0x6909d443010228d28384c400943404e621520,
     0x6a098a8490022054648ce028926104a440ce0,
     0x670a5443010230d28204e500943404e629120,
     0x127090ca18105184e9414823008a104c74a003,
     0x12119c8a3090030509110a301c2a19d0548086]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_48 : Solved 10 3 true (complete 4 6 [792,792,720,480]) := by
  apply validated
    [0x6a0a0e620122508c80102928d041046731520]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_49 : Solved 10 3 true (complete 4 6 [774,808,720,480]) := by
  apply validated
    [0x2a310674804528c2a3a502010c34a08538440,
     0x6a384a61248008ca9400e6208c910d4441401,
     0x68284e612480208c95200508d433142912007,
     0x61515093080422846381011a486088e32a500,
     0x682852251c8032904184a7025250806231c88,
     0xca40c450812738925090c800d471048332120,
     0xe151468201263852a190c80092508c8231d00,
     0x23520e6110092090a3240708c4931503204e0,
     0x2750d092180250d053002938886089232a0e0,
     0x6141945024472854312486400a9080643a046,
     0xe14906a3080848c06114e8090ea104a648d00,
     0x1015104538123208c901d0508caa088644a0e0,
     0x253a922218085048811d26180a910c0139904,
     0x2828d4249c0408cc9414072084a3992428500,
     0x650a927400825142819d2401888104e3494c0,
     0x2550cc921c025190408c0911c453a123090c0,
     0x670a92430102520251988901ca91050331c80,
     0x61514e9200463048a1250518069298e240404,
     0x243a4a850c0641944100e909429398a220d00,
     0x271a904308095046829d2030829398a219100]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_50 : Solved 10 3 true (complete 4 6 [780,808,720,480]) := by
  apply validated
    [0x6a0950748880494e31200131049315441a001,
     0xc1511093880550d062802938888088e3498a0,
     0xc11a149288e0305091944401c2a22123300a7,
     0x6a098e44a0022242651c602a127104832a0c0,
     0x14141466101243a4a151066020a90886431d00,
     0x8650829394602282830ca2025233988508048,
     0x8748801299030a464389460206a0a125308e0,
     0x23428c92080742865304e0225251048838cc0,
     0x612a147008891a90509c4032428298e219120,
     0x4a31100484a3394221a1203114708cc24a0a0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_51 : Solved 10 3 true (complete 4 6 [788,808,720,480]) := by
  apply validated
    [0x650a9074888049c2520903018c15244520107,
     0x251a927400821a1412984901c88104e3498a0,
     0x251a927020825048830ce048887104c540d20,
     0xc1520832812729c490110130d4120c45424c0,
     0xc151049380a32846a3a12410069298e240404,
     0x6151d043004929c69004c41202a2912641c60,
     0x29198a25200430548110e54812031c8311428,
     0xca09067480a2185453a0824812131c4520c08,
     0x2a28ce84808208ce62a408110670a8c24a0a0,
     0x670952232004219494046029c6a09527408c0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_52 : Solved 10 3 true (complete 4 6 [792,808,720,480]) := by
  apply validated
    [0x8a3082549c602092031ca34054141c4429809]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_53 : Solved 10 3 true (complete 4 6 [804,808,720,480]) := by
  apply validated
    [0xc24282928ce050d013148900829190c029d02,
     0x25428c911007504a33a0492002920cc039502,
     0x1013288301d25185472a0c048888104e329920,
     0xe15146802486284e81a4803094409c62424a0,
     0xc252080095274182220d20394670a8c24a0a0,
     0x10a184c229c09520c220027494e51048832460]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_54 : Solved 10 3 true (complete 4 6 [808,808,720,480]) := by
  apply validated
    [0x14132064100e929c62484043206a0992221500]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_55 : Solved 10 3 true (complete 4 6 [780,816,720,480]) := by
  apply validated
    [0x650a9093888048c2532047010c15244428107,
     0x670a92432002099434112011526104a440ce0,
     0x12708c8a300485186440527008c44846241ca0,
     0x101510c71012532081488a301caa0886741120,
     0x2351907208091a4275144032029398a219100,
     0x61520c720122504662a049010c91050520ce0,
     0x251a4c8390020a90728c024994119cc911500]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_56 : Solved 10 3 true (complete 4 6 [792,816,720,480]) := by
  apply validated
    [0x6a404a43012209c642a502018660a8a811d20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_57 : Solved 10 3 true (complete 4 6 [808,816,720,480]) := by
  apply validated
    [0x14132064100e929c62484043206a0992411500]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_58 : Solved 10 3 true (complete 4 6 [816,816,720,480]) := by
  apply validated []
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_59 : Solved 10 3 true (complete 4 6 [900,840,720,480]) := by
  apply validated
    [0x67505093104028c2a3a5020102928c8011d06,
     0x2551d09110c050c272190900869300e441441,
     0x2622862395200a465310e0121433208048447,
     0xc80914549c601a8263a0a0124e30a44031488,
     0x27224625190030c2952085008693010521c41,
     0x2921c62428c050886414091844929d0009066,
     0x12509cca20900285433a488008e9180412a086,
     0x6809542224e01a026395201114411820424e5,
     0xe911426520801942a3a1201112508c8041cc2,
     0x142220c7005250a0ca38923280660a120208a7,
     0x244192750ca038c25224c8008ea11008484c5,
     0x612a50638804228470a0c01a4e92054640c40,
     0x146404891140731102184a93804a310e040523,
     0x6a28502498041152021c23419481844431d20,
     0x61498ea288081942a3a500110a74850430c40,
     0xa712829220c05202628ce0124a91850439802,
     0xe15152620808384aa48c44300c908d0029c82,
     0x1480946638122385442a06648066404e921402,
     0xca0a04428127391211180540d4708cc2424a0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_60 : Solved 10 3 true (complete 4 6 [904,840,720,480]) := by
  apply validated
    [0x880a8433a4a00a4e5218604084551c800a506,
     0x14640482280e909d453246202089384c51a040,
     0xc1520642a4070950a388804992508c8239900,
     0x1483088101d25385442a0c348066404e929002]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_61 : Solved 10 3 true (complete 4 6 [904,848,720,480]) := by
  apply validated
    [0x12538482198081a8253a004125271844a414c0,
     0x6909d462010249007308a808c8a384c542460,
     0x14309506100892a42740c86100282286231c09,
     0xe1515231100630d0a0940748868098e512480]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_62 : Solved 10 3 true (complete 4 6 [912,848,720,480]) := by
  apply validated
    [0x814192311c0508d48298024914508c8811d20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_63 : Solved 10 3 true (complete 4 6 [774,792,736,480]) := by
  apply validated
    [0xe5505222190042824298e20252718808094c4,
     0x65404e6124802182a48d070154131c6802485,
     0x65505224188032904184a7025250806431c48,
     0xe1515244080621c4a4940119924088c51a0e0,
     0x101518832a407184e6494402206142922298e0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_64 : Solved 10 3 true (complete 4 6 [788,792,736,480]) := by
  apply validated
    [0x6a095074888009d2520803418454a14639001,
     0xc15112740805484e520c083088a088e9198a0,
     0xc151127120051a8253208012527088a622060,
     0xc1520651012708d0931407110ca08c4921500,
     0xa151d22200c82846a3a12410069298e240404,
     0x10130c89100e50a868298023a4244a90539860,
     0xc90906a400a24046a2992710069314e20a004,
     0x101198a9008e4095433a040490244a90531c60,
     0xca4104102465110e6480a11a06142922214e0,
     0x2a1948732402099092080339544404c32a440]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_65 : Solved 10 3 true (complete 4 6 [792,792,736,480]) := by
  apply validated
    [0x891182a40ca03052321ca04094141c6429809]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_66 : Solved 10 3 true (complete 4 6 [904,848,736,480]) := by
  apply validated
    [0x1481982501d220a8c43a122280861212518407,
     0x2551d04100c949c45010261a08a384c54a060,
     0x10a09883480a729c49010683054128c82424c0,
     0x680a8c4381224902611d0500c875044649460]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_67 : Solved 10 3 true (complete 4 6 [912,848,736,480]) := by
  apply validated
    [0x670a54430102514233a124018c91848811ca0]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_68 : Solved 10 3 true (complete 4 6 [912,864,736,480]) := by
  apply validated
    [0xe148c8a3004828d270910600943404c521d20]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1_69 : Solved 10 3 true (complete 4 6 [928,864,736,480]) := by
  apply validated
    [0x141418623a4803288809c404946509d2021848]
  decide +kernel

set_option maxRecDepth 5000 in
set_option maxHeartbeats 4000000 in
theorem w10_4_3_1 : Solved 10 3 true (complete 4 10 []) := by
  refine join (d := 4) (c := 6) (i := 4)
    [[523,531,540,480],
      [526,531,540,480],
      [531,531,540,480],
      [519,538,540,480],
      [531,538,540,480],
      [533,538,540,480],
      [534,538,540,480],
      [537,538,540,480],
      [538,538,540,480],
      [531,540,540,480],
      [538,540,540,480],
      [540,540,540,480],
      [519,774,664,480],
      [533,774,664,480],
      [534,774,664,480],
      [537,774,664,480],
      [540,774,664,480],
      [549,774,664,480],
      [550,774,664,480],
      [561,774,664,480],
      [564,774,664,480],
      [568,774,664,480],
      [519,788,664,480],
      [523,788,664,480],
      [526,788,664,480],
      [531,788,664,480],
      [534,788,664,480],
      [538,788,664,480],
      [540,788,664,480],
      [547,788,664,480],
      [550,788,664,480],
      [554,788,664,480],
      [556,788,664,480],
      [562,788,664,480],
      [564,788,664,480],
      [568,788,664,480],
      [519,792,664,480],
      [534,792,664,480],
      [540,792,664,480],
      [550,792,664,480],
      [564,792,664,480],
      [568,792,664,480],
      [771,780,720,480],
      [778,780,720,480],
      [780,780,720,480],
      [774,792,720,480],
      [780,792,720,480],
      [788,792,720,480],
      [792,792,720,480],
      [774,808,720,480],
      [780,808,720,480],
      [788,808,720,480],
      [792,808,720,480],
      [804,808,720,480],
      [808,808,720,480],
      [780,816,720,480],
      [792,816,720,480],
      [808,816,720,480],
      [816,816,720,480],
      [900,840,720,480],
      [904,840,720,480],
      [904,848,720,480],
      [912,848,720,480],
      [774,792,736,480],
      [788,792,736,480],
      [792,792,736,480],
      [904,848,736,480],
      [912,848,736,480],
      [912,864,736,480],
      [928,864,736,480]] (by decide +kernel) ?_
  simp only [List.forall_mem_cons]
  exact ⟨w10_4_3_1_0,w10_4_3_1_1,w10_4_3_1_2,w10_4_3_1_3,w10_4_3_1_4,
    w10_4_3_1_5,w10_4_3_1_6,w10_4_3_1_7,w10_4_3_1_8,w10_4_3_1_9,
    w10_4_3_1_10,w10_4_3_1_11,w10_4_3_1_12,w10_4_3_1_13,w10_4_3_1_14,
    w10_4_3_1_15,w10_4_3_1_16,w10_4_3_1_17,w10_4_3_1_18,w10_4_3_1_19,
    w10_4_3_1_20,w10_4_3_1_21,w10_4_3_1_22,w10_4_3_1_23,w10_4_3_1_24,
    w10_4_3_1_25,w10_4_3_1_26,w10_4_3_1_27,w10_4_3_1_28,w10_4_3_1_29,
    w10_4_3_1_30,w10_4_3_1_31,w10_4_3_1_32,w10_4_3_1_33,w10_4_3_1_34,
    w10_4_3_1_35,w10_4_3_1_36,w10_4_3_1_37,w10_4_3_1_38,w10_4_3_1_39,
    w10_4_3_1_40,w10_4_3_1_41,w10_4_3_1_42,w10_4_3_1_43,w10_4_3_1_44,
    w10_4_3_1_45,w10_4_3_1_46,w10_4_3_1_47,w10_4_3_1_48,w10_4_3_1_49,
    w10_4_3_1_50,w10_4_3_1_51,w10_4_3_1_52,w10_4_3_1_53,w10_4_3_1_54,
    w10_4_3_1_55,w10_4_3_1_56,w10_4_3_1_57,w10_4_3_1_58,w10_4_3_1_59,
    w10_4_3_1_60,w10_4_3_1_61,w10_4_3_1_62,w10_4_3_1_63,w10_4_3_1_64,
    w10_4_3_1_65,w10_4_3_1_66,w10_4_3_1_67,w10_4_3_1_68,w10_4_3_1_69,by simp⟩

end RowScan

namespace FiniteRankCase

theorem sparseOdd {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (small : Fintype.card V ≤ 10)
    (hk : 2 ≤ k) (reg : ∀ v, (G.neighborSet v).ncard = 2 * k + 1)
    (lo : 8*k ≤ Fintype.card V + 7) : HasLinearForestDecomposition G (k+1) := by
  classical
  have eq : k = 2 := by omega
  subst k
  have deg (v : V) : G.degree v = 5 := by
    have h := reg v
    rw [Set.ncard_eq_toFinset_card'] at h
    change (G.neighborFinset v).card = 5 at h
    rwa [G.card_neighborFinset_eq_degree] at h
  have ds := G.sum_degrees_eq_twice_card_edges
  simp only [deg, Finset.sum_const, Finset.card_univ, smul_eq_mul] at ds
  have hn : Fintype.card V = 10 := by omega
  have comp (v : V) : Gᶜ.degree v = 4 := by rw [degree_compl,hn,deg]
  exact PathRanks.checked G Gᶜ hn comp (fun _ _ adj e => (of_decide_eq_true e).2 adj)
    RowScan.w10_4_3_1

end FiniteRankCase

theorem OMA.solution : OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_variants_regular_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro V fin ne G dec k small hk reg lo _
  exact FiniteRankCase.sparseOdd G k small hk reg lo
