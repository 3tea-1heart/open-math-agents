import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H1
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386162
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387410
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387817
-- For 1 ≤ b < 4 and total width at most 118. Unlike the two higher
-- width bands, start from 0,b,c,d and leave the right endpoint free.
-- A surviving eight-point list must pass every filter. Successive sublists
-- supply the witnesses for subpool, filtered and peel in the soundness proof.
-- I use the masks from my preceding three checks for the reduction of
-- @science-prince, with integer scaling inspired by Javier Múgica's medias.c.

namespace DistinctMeans

-- The bit at position i in t records a previously attained mean i/12.
-- The other masks record scaled sums used to extend sublists by one entry.
structure Masks where
  t : Nat
  a6 : Nat
  a4 : Nat
  a3 : Nat
  b4 : Nat
  b3 : Nat
  c3 : Nat

def init : Masks := ⟨0,0,0,0,0,0,0⟩

def singles (v : Nat) := Nat.shiftLeft 1 (Nat.mul 12 v)
def pairs (s : Masks) (v : Nat) := Nat.shiftLeft s.a6 (Nat.mul 6 v)
def triples (s : Masks) (v : Nat) := Nat.shiftLeft s.b4 (Nat.mul 4 v)
def fours (s : Masks) (v : Nat) := Nat.shiftLeft s.c3 (Nat.mul 3 v)

def add (s : Masks) (v : Nat) : Masks :=
  ⟨Nat.lor (Nat.lor (Nat.lor (Nat.lor s.t (Nat.shiftLeft s.a6 (Nat.mul 6 v))) (Nat.shiftLeft s.b4 (Nat.mul 4 v))) (Nat.shiftLeft s.c3 (Nat.mul 3 v))) (Nat.shiftLeft 1 (Nat.mul 12 v)),
   Nat.lor s.a6 (Nat.shiftLeft 1 (Nat.mul 6 v)),
   Nat.lor s.a4 (Nat.shiftLeft 1 (Nat.mul 4 v)),
   Nat.lor s.a3 (Nat.shiftLeft 1 (Nat.mul 3 v)),
   Nat.lor s.b4 (Nat.shiftLeft s.a4 (Nat.mul 4 v)),
   Nat.lor s.b3 (Nat.shiftLeft s.a3 (Nat.mul 3 v)),
   Nat.lor s.c3 (Nat.shiftLeft s.b3 (Nat.mul 3 v))⟩

def passes (s : Masks) (v : Nat) : Bool :=
  let p := Nat.shiftLeft s.a6 (Nat.mul 6 v)
  let q := Nat.shiftLeft s.b4 (Nat.mul 4 v)
  let r := Nat.shiftLeft s.c3 (Nat.mul 3 v)
  let m := Nat.shiftLeft 1 (Nat.mul 12 v)
  Nat.beq (Nat.lor (Nat.lor (Nat.lor (Nat.lor s.t p) q) r) m)
    (Nat.add (Nat.add (Nat.add (Nat.add s.t p) q) r) m)

def every (lo hi : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i a => a && f (Nat.add lo i)) (Nat.sub hi lo)

noncomputable def eligible (s : Masks) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun x _ rest => Bool.rec rest (Bool.rec rest (Bool.rec rest (x :: rest) (Nat.beq (Nat.lor (Nat.lor (Nat.lor (Nat.lor s.t (Nat.shiftLeft s.a6 (Nat.mul 6 x))) (Nat.shiftLeft s.b4 (Nat.mul 4 x))) (Nat.shiftLeft s.c3 (Nat.mul 3 x))) (Nat.shiftLeft 1 (Nat.mul 12 x)))
    (Nat.add (Nat.add (Nat.add (Nat.add s.t (Nat.shiftLeft s.a6 (Nat.mul 6 x))) (Nat.shiftLeft s.b4 (Nat.mul 4 x))) (Nat.shiftLeft s.c3 (Nat.mul 3 x))) (Nat.shiftLeft 1 (Nat.mul 12 x)))))
       (Nat.beq (Nat.land s.t (Nat.shiftLeft s.b4 (Nat.mul 4 x))) 0))
      (Nat.beq (Nat.land s.t (Nat.shiftLeft s.c3 (Nat.mul 3 x))) 0)) l

noncomputable def eachTail (l : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x xs rest => Bool.rec false rest (f x xs)) l

noncomputable def pool (sd : Masks) (h n : Nat) :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun i a => let j := Nat.sub h (Nat.add i 1)
                Bool.rec a (j :: a) (passes sd j)) n

noncomputable def search (b c d : Nat) : Bool :=
  let sb := add (add init 0) b
  let sc := add sb c
  let sd := add sc d
  Bool.rec true (Bool.rec true (
    eachTail (pool sd 119 (118-d)) fun x l =>
      let sx := add sd x
      Bool.rec true (
        eachTail (eligible sx l) fun y m =>
          let sy := add sx y
          Bool.rec true (
            eachTail (eligible sy m) fun z t =>
              let sz := add sy z
              Bool.rec true (eachTail t fun w _ => Bool.not (passes sz w))
                (Nat.blt (b+z) 118)) (Nat.blt (b+y) 117))
        (Nat.blt (b+x) 116)) (passes sc d)) (passes sb c)

noncomputable def run (i : Nat) : Bool :=
  let b := i / 16384
  let c := i / 128 % 128
  let d := i % 128
  Bool.rec true (search b c d) (Nat.blt b c && Nat.blt c d && Nat.blt (b+d) 115)

theorem each {lo hi : Nat} {f : Nat → Bool} (h : every lo hi f = true)
    (n : Nat) (hl : lo < n+1) (hh : n < hi) : f n = true := by
  have aux (k : Nat) :
      Nat.rec (motive := fun _ => Bool) true (fun i a => a && f (lo+i)) k = true →
      ∀ j < k, f (lo+j) = true := by
    induction k with
    | zero => intro _ j hj; omega
    | succ k ih =>
      intro e j hj
      change (_ && f (lo+k)) = true at e
      rw [Bool.and_eq_true] at e
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|hlt
      · exact e.2
      · exact ih e.1 j hlt
  have q := aux (hi-lo) h (n-lo) (by omega)
  rwa [Nat.add_sub_of_le (by omega)] at q

def Segment (lo hi : Nat) : Prop := ∀ i, lo ≤ i → i < hi → run i = true

theorem leaf (lo hi : Nat) (e : every lo hi run = true) : Segment lo hi :=
  fun i hl hu => each e i (by omega) hu

theorem link {l m h : Nat} (a : Segment l m) (b : Segment m h) : Segment l h := by
  intro i hi he
  rcases Nat.lt_or_ge i m with hm|hm
  · exact a i hi hm
  · exact b i hm he
def Sums (l : List Nat) (k d m : Nat) : Prop :=
  ∀ i, m.testBit i = true → ∃ u : List Nat, u.Sublist l ∧ u.length = k ∧ d * u.sum = i

def Hits (l : List Nat) (m : Nat) (P : List Nat → Prop) : Prop :=
  ∀ i, m.testBit i = true → ∃ u : List Nat, u.Sublist l ∧ 0 < u.length ∧
    12 * u.sum = i * u.length ∧ u.length ≤ 4 ∧ P u

def Good (l : List Nat) : Prop :=
  ∀ u v : List Nat, u.Sublist l → v.Sublist l → 0 < u.length → 0 < v.length →
    u.length ≤ 4 → v.length ≤ 4 → u.sum * v.length = v.sum * u.length → u.Perm v

structure Valid (l : List Nat) (s : Masks) : Prop where
  t : Hits l s.t (fun _ => True)
  a6 : Sums l 1 6 s.a6
  a4 : Sums l 1 4 s.a4
  a3 : Sums l 1 3 s.a3
  b4 : Sums l 2 4 s.b4
  b3 : Sums l 2 3 s.b3
  c3 : Sums l 3 3 s.c3

theorem initial : Valid [] init := by
  constructor <;> simp [Hits, Sums, init]

variable {l : List Nat} {s : Masks} {v k d m a b : Nat} {P Q : List Nat → Prop}

theorem nilSums : Sums l 0 d 1 := by
  intro i hi
  rw [Nat.testBit_one_eq_true_iff_self_eq_zero] at hi
  exact ⟨[], List.nil_sublist _, rfl, by simp [hi]⟩

theorem extend (h : Sums l k d a) (i : Nat) (hi : (a <<< (d*v)).testBit i = true) :
    ∃ u : List Nat, u.Sublist (l ++ [v]) ∧ u.length = k+1 ∧ d * u.sum = i ∧ v ∈ u := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hi
  obtain ⟨u, hu, he, ht⟩ := h _ hi.2
  exact ⟨u ++ [v], hu.append (List.Sublist.refl _), by simp [he], by
    rw [List.sum_append, Nat.mul_add, ht, List.sum_singleton]; omega, by simp⟩

theorem build (hb : Sums l (k+1) d b) (ha : Sums l k d a) :
    Sums (l ++ [v]) (k+1) d (b ||| (a <<< (d*v))) := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  rcases hi with h|h
  · obtain ⟨u, hu, he, ht⟩ := hb i h
    exact ⟨u, hu.trans (List.sublist_append_left _ _), he, ht⟩
  · obtain ⟨u, hu, he, ht, _⟩ := extend ha i h
    exact ⟨u, hu, he, ht⟩

theorem newHit (ha : Sums l k d a) (hd : (k+1)*d = 12) (hk : k+1 ≤ 4) :
    Hits (l ++ [v]) (a <<< (d*v)) (fun u => v ∈ u ∧ u.length = k+1) := by
  intro i hi
  obtain ⟨u,hu,he,ht,hv⟩ := extend ha i hi
  refine ⟨u, hu, by omega, ?_, by omega, hv, he⟩
  rw [he, ← hd, Nat.mul_assoc, ht, Nat.mul_comm]

theorem merge (ha : Hits l a P) (hb : Hits l b P) : Hits l (a ||| b) P := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem relax (ha : Hits l a P) (h : ∀ u, P u → Q u) : Hits l a Q := by
  intro i hi
  obtain ⟨u,hu,hp,he,h4,hq⟩ := ha i hi
  exact ⟨u,hu,hp,he,h4,h u hq⟩

theorem previous (hs : Valid l s) (hv : v ∉ l) :
    Hits (l ++ [v]) s.t (fun u => v ∉ u) := by
  intro i hi
  obtain ⟨u,hu,hp,he,h4,_⟩ := hs.t i hi
  exact ⟨u,hu.trans (List.sublist_append_left _ _),hp,he,h4,fun h => hv (hu.subset h)⟩

theorem advance (hs : Valid l s) (hv : v ∉ l) : Valid (l ++ [v]) (add s v) := by
  refine ⟨?_, build hs.a6 nilSums, build hs.a4 nilSums, build hs.a3 nilSums,
    build hs.b4 hs.a4, build hs.b3 hs.a3, build hs.c3 hs.b3⟩
  exact merge (merge (merge (merge (relax (previous hs hv) (fun _ _ => trivial))
    (relax (newHit hs.a6 rfl (by decide)) (fun _ _ => trivial)))
    (relax (newHit hs.b4 rfl (by decide)) (fun _ _ => trivial)))
    (relax (newHit hs.c3 rfl (by decide)) (fun _ _ => trivial)))
    (relax (newHit (d := 12) nilSums rfl (by decide)) (fun _ _ => trivial))

theorem apart (hg : Good l) (ha : Hits l a P) (hb : Hits l b Q)
    (h : ∀ u w, u.Perm w → P u → Q w → False) : a &&& b = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases h1 : a.testBit i with
  | false => rfl
  | true =>
    cases h2 : b.testBit i with
    | false => rfl
    | true =>
      obtain ⟨u,hu,pu,eu,su,ru⟩ := ha i h1
      obtain ⟨w,hw,pw,ew,sw,rw'⟩ := hb i h2
      have eq : u.Perm w := by
        apply hg _ _ hu hw pu pw su sw
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 12 by decide)
        rw [← Nat.mul_assoc, eu, ← Nat.mul_assoc 12, ew, Nat.mul_right_comm]
      exact (h u w eq ru rw').elim

theorem bitCount (a b : Nat) : (a ||| b) + (a &&& b) = a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit u x ih =>
    induction b using Nat.binaryRec with
    | zero => simp
    | bit v y _ =>
      rw [Nat.lor_bit, Nat.land_bit]
      specialize ih y
      cases u <;> cases v <;> simp only [Nat.bit_val, Bool.false_or, Bool.true_or,
        Bool.false_and, Bool.true_and, Bool.toNat_false, Bool.toNat_true] <;> omega

theorem keep (hs : Valid l s) (hv : v ∉ l) (hg : Good (l ++ [v])) : passes s v = true := by
  have old := previous hs hv
  have p := newHit (v := v) hs.a6 rfl (by decide)
  have q := newHit (v := v) hs.b4 rfl (by decide)
  have r := newHit (v := v) hs.c3 rfl (by decide)
  have one := newHit (v := v) (l := l) (d := 12) nilSums rfl (by decide)
  have pre : Hits (l ++ [v]) (s.t ||| pairs s v) (fun u => v ∉ u ∨ u.length = 2) :=
    merge (relax old (fun _ hu => .inl hu)) (relax p (fun _ hu => .inr hu.2))
  have more : Hits (l ++ [v]) ((s.t ||| pairs s v) ||| triples s v)
      (fun u => v ∉ u ∨ (2 ≤ u.length ∧ u.length ≤ 3)) :=
    merge (relax pre (fun _ hu => hu.imp_right (fun h => by omega)))
      (relax q (fun _ hu => .inr (by omega)))
  have many : Hits (l ++ [v]) (((s.t ||| pairs s v) ||| triples s v) ||| fours s v)
      (fun u => v ∉ u ∨ 2 ≤ u.length) :=
    merge (relax more (fun _ hu => hu.imp_right And.left))
      (relax r (fun _ hu => .inr (by omega)))
  have aux {a b : Nat} {P Q : List Nat → Prop} (ha : Hits (l ++ [v]) a P)
      (hb : Hits (l ++ [v]) b Q) (h : ∀ u w, u.Perm w → P u → Q w → False) :
      a ||| b = a + b := by
    simpa [apart hg ha hb h] using bitCount a b
  have e1 : s.t ||| pairs s v = s.t + pairs s v :=
    aux old p (fun _ _ e h1 h2 => h1 (e.mem_iff.mpr h2.1))
  have e2 : (s.t ||| pairs s v) ||| triples s v = (s.t ||| pairs s v) + triples s v := by
    apply aux pre q
    intro u w e hu hw
    have := e.length_eq
    exact hu.elim (fun h => h (e.mem_iff.mpr hw.1)) (fun h => by omega)
  have e3 := aux more r (fun u w e hu hw => hu.elim (fun h => h (e.mem_iff.mpr hw.1))
    (fun h => by have := e.length_eq; omega))
  have e4 := aux many one (fun u w e hu hw => hu.elim (fun h => h (e.mem_iff.mpr hw.1))
    (fun h => by have := e.length_eq; omega))
  unfold passes
  rw [Nat.beq_eq]
  change (((s.t ||| pairs s v) ||| triples s v) ||| fours s v) ||| singles v =
    s.t + pairs s v + triples s v + fours s v + singles v
  change _ ||| fours s v = _ + fours s v at e3
  change _ ||| singles v = _ + singles v at e4
  rw [e4, e3, e2, e1]

theorem subpool {u : List Nat} {h n : Nat} (hi : v < h) (lo : h - v ≤ n)
    (e : passes s v = true) (hu : u.Sublist (pool s h (h-v-1))) :
    (v :: u).Sublist (pool s h n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (v :: u).Sublist (Bool.rec (motive := fun _ => List Nat) (pool s h n)
      ((h-(n+1)) :: pool s h n) (passes s (h-(n+1))))
    by_cases hz : n+1 = h-v
    · have h1 : h-(n+1) = v := by omega
      have h2 : h-v-1 = n := by omega
      rw [h1,e]
      rw [h2] at hu
      exact hu.cons_cons _
    · have t := ih (by omega)
      cases passes s (h-(n+1))
      · exact t
      · exact t.cons _

-- Most extensions fail from an old mean meeting a new four or triple.
-- These two cheap tests can run before the complete mask comparison.
def Fits (s : Masks) (v : Nat) : Prop :=
  Nat.beq (Nat.land s.t (fours s v)) 0 = true ∧
  Nat.beq (Nat.land s.t (triples s v)) 0 = true ∧ passes s v = true

theorem fit (hs : Valid l s) (hv : v ∉ l) (hg : Good (l ++ [v])) : Fits s v := by
  refine ⟨?_, ?_, keep hs hv hg⟩
  · rw [Nat.beq_eq]
    exact apart hg (previous hs hv) (newHit hs.c3 rfl (by decide))
      (fun _ _ e h1 h2 => h1 (e.mem_iff.mpr h2.1))
  · rw [Nat.beq_eq]
    exact apart hg (previous hs hv) (newHit hs.b4 rfl (by decide))
      (fun _ _ e h1 h2 => h1 (e.mem_iff.mpr h2.1))

noncomputable def push (s : Masks) (a : Nat) (r : List Nat) : List Nat :=
  Bool.rec r (Bool.rec r (Bool.rec r (a :: r) (passes s a))
    (Nat.beq (Nat.land s.t (triples s a)) 0))
    (Nat.beq (Nat.land s.t (fours s a)) 0)

theorem filtered {u : List Nat} (hu : u.Sublist l) (e : ∀ i ∈ u, Fits s i) :
    u.Sublist (eligible s l) := by
  induction hu with
  | slnil => exact List.nil_sublist _
  | @cons u r a _ ih =>
    change u.Sublist (push s a (eligible s r))
    unfold push
    cases Nat.beq (Nat.land s.t (fours s a)) 0
    · exact ih e
    cases Nat.beq (Nat.land s.t (triples s a)) 0
    · exact ih e
    cases passes s a
    · exact ih e
    · exact (ih e).cons a
  | @cons_cons u r a _ ih =>
    change (a :: u).Sublist (push s a (eligible s r))
    obtain ⟨h1,h2,h3⟩ := e a (by simp)
    unfold push
    rw [h1,h2,h3]
    exact (ih (fun i hi => e i (List.mem_cons_of_mem _ hi))).cons_cons _

theorem peel {u : List Nat} {f : Nat → List Nat → Bool}
    (e : eachTail l f = true) (hu : (v :: u).Sublist l) :
    ∃ r, u.Sublist r ∧ f v r = true := by
  induction l with
  | nil => simp at hu
  | cons a l ih =>
    change Bool.rec (motive := fun _ => Bool) false (eachTail l f) (f a l) = true at e
    cases ea : f a l <;> rw [ea] at e
    · contradiction
    rcases List.sublist_cons_iff.mp hu with h | ⟨r,h,hr⟩
    · exact ih e h
    · cases h
      exact ⟨_,hr,ea⟩

theorem restrict {r : List Nat} (h : Good l) (hr : r.Sublist l) : Good r :=
  fun u w hu hw => h u w (hu.trans hr) (hw.trans hr)

theorem nextStep {test rest : Bool}
    (e : Bool.rec (motive := fun _ => Bool) true rest test = true) (h : test = true) :
    rest = true := by rwa [h] at e

theorem getSearch {lo hi : Nat} (checked : Segment (lo*16384) (hi*16384))
    {b c d : Nat} (hl : lo ≤ b) (hu : b < hi)
    (hbc : b < c) (hcd : c < d) (hd : b+d < 115) :
    search b c d = true := by
  let i := b*16384 + c*128 + d
  have hb : i / 16384 = b := by unfold i; omega
  have hc : i / 128 % 128 = c := by
    have hh : i / 128 = c + 128*b := by unfold i; omega
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have he : i % 128 = d := by unfold i; omega
  have e := checked i (by unfold i; omega) (by unfold i; omega)
  unfold run at e
  simp only [hb,hc,he] at e
  apply nextStep e
  simp only [Bool.and_eq_true, Nat.blt_eq]
  exact ⟨⟨hbc,hcd⟩,hd⟩
set_option maxHeartbeats 1500000 in
theorem sound (lo hi : Nat) (cert : Segment (lo*16384) (hi*16384)) :
  ∀ b c d x y z w : Nat,
    lo ≤ b → b < hi → 0 < b → b < c → c < d → d < x → x < y → y < z → z < w →
    b+z<w → w≤118 →
    (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z,w] → v.Sublist [0,b,c,d,x,y,z,w] →
        0 < u.length → 0 < v.length → u.length ≤ 4 → v.length ≤ 4 →
        u.sum * v.length = v.sum * u.length → u = v) → False
 := by
  intro b c d x y z w hl hu hb hbc hcd hdx hxy hyz hzw hbw hw hg
  have full : Good [0,b,c,d,x,y,z,w] := by
    intro u v hu hv pu pv su sv e
    exact (hg u v hu hv pu pv su sv e) ▸ List.Perm.refl _
  have ha := advance initial (v := 0) (by simp)
  have hB := advance ha (v := b) (by simp; omega)
  have hC := advance hB (v := c) (by simp; omega)
  have hD := advance hC (v := d) (by simp; omega)
  have hX := advance hD (v := x) (by simp; omega)
  have hY := advance hX (v := y) (by simp; omega)
  have hZ := advance hY (v := z) (by simp; omega)
  have ec := getSearch cert hl hu hbc hcd (by omega)
  unfold search at ec
  have ec' := nextStep ec (keep hB (v := c) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons z).cons y).cons x).cons d).cons_cons c).cons_cons b).cons_cons 0)))
  have ed := nextStep ec' (keep hC (v := d) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
  have hp := subpool (v := x) (h := 119) (n := 118-d) (by omega) (by omega)
    (keep hD (v := x) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
    (subpool (v := y) (by omega) (by omega)
      (keep hD (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons z).cons_cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
      (subpool (v := z) (by omega) (by omega)
        (keep hD (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons_cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
        (subpool (v := w) (by omega) (by omega)
          (keep hD (v := w) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons w).cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0))) (List.nil_sublist _))))
  obtain ⟨l,hl',ex⟩ := peel ed hp
  have ex' := nextStep ex (by rw [Nat.blt_eq]; omega)
  have hq := filtered (s := add (add (add (add (add init 0) b) c) d) x) hl' (by
    intro i hi
    simp at hi
    rcases hi with hi | hi | hi <;> subst i
    · exact (fit hX (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons z).cons_cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
    · exact (fit hX (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons_cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
    · exact (fit hX (v := w) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons w).cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0))))
  obtain ⟨m,hm,ey⟩ := peel ex' hq
  have ey' := nextStep ey (by rw [Nat.blt_eq]; omega)
  have hr := filtered (s := add (add (add (add (add (add init 0) b) c) d) x) y) hm (by
    intro i hi
    simp at hi
    rcases hi with hi | hi <;> subst i
    · exact (fit hY (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons w).cons_cons z).cons_cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0)))
    · exact (fit hY (v := w) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons w).cons z).cons_cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons 0))))
  obtain ⟨t,ht,ez⟩ := peel ey' hr
  have ez' := nextStep ez (by rw [Nat.blt_eq]; omega)
  obtain ⟨_,_,ew⟩ := peel ez' ht
  have g := keep hZ (v := w) (by simp; omega) full
  simp [g] at ew

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block0 : Segment 16384 17165 :=
  (link (link (link (link
    (leaf 16384 16777 (by decide +kernel)) (link
    (leaf 16777 16779 (by decide +kernel))
    (leaf 16779 16781 (by decide +kernel)))) (link (link
    (leaf 16781 16784 (by decide +kernel))
    (leaf 16784 16787 (by decide +kernel))) (link
    (leaf 16787 16791 (by decide +kernel))
    (leaf 16791 16796 (by decide +kernel))))) (link (link (link
    (leaf 16796 16802 (by decide +kernel))
    (leaf 16802 16811 (by decide +kernel))) (link
    (leaf 16811 16823 (by decide +kernel))
    (leaf 16823 16838 (by decide +kernel)))) (link (link
    (leaf 16838 16902 (by decide +kernel))
    (leaf 16902 16905 (by decide +kernel))) (link
    (leaf 16905 16909 (by decide +kernel))
    (leaf 16909 16912 (by decide +kernel)))))) (link (link (link
    (leaf 16912 16916 (by decide +kernel)) (link
    (leaf 16916 16921 (by decide +kernel))
    (leaf 16921 16927 (by decide +kernel)))) (link (link
    (leaf 16927 16935 (by decide +kernel))
    (leaf 16935 16947 (by decide +kernel))) (link
    (leaf 16947 16964 (by decide +kernel))
    (leaf 16964 17035 (by decide +kernel))))) (link (link (link
    (leaf 17035 17040 (by decide +kernel))
    (leaf 17040 17044 (by decide +kernel))) (link
    (leaf 17044 17049 (by decide +kernel))
    (leaf 17049 17056 (by decide +kernel)))) (link (link
    (leaf 17056 17066 (by decide +kernel))
    (leaf 17066 17081 (by decide +kernel))) (link
    (leaf 17081 17102 (by decide +kernel))
    (leaf 17102 17165 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block1 : Segment 17165 17585 :=
  (link (link (link (link
    (leaf 17165 17168 (by decide +kernel)) (link
    (leaf 17168 17172 (by decide +kernel))
    (leaf 17172 17176 (by decide +kernel)))) (link (link
    (leaf 17176 17181 (by decide +kernel))
    (leaf 17181 17188 (by decide +kernel))) (link
    (leaf 17188 17198 (by decide +kernel))
    (leaf 17198 17213 (by decide +kernel))))) (link (link (link
    (leaf 17213 17233 (by decide +kernel))
    (leaf 17233 17290 (by decide +kernel))) (link
    (leaf 17290 17295 (by decide +kernel))
    (leaf 17295 17299 (by decide +kernel)))) (link (link
    (leaf 17299 17304 (by decide +kernel))
    (leaf 17304 17309 (by decide +kernel))) (link
    (leaf 17309 17317 (by decide +kernel))
    (leaf 17317 17328 (by decide +kernel)))))) (link (link (link
    (leaf 17328 17344 (by decide +kernel)) (link
    (leaf 17344 17370 (by decide +kernel))
    (leaf 17370 17422 (by decide +kernel)))) (link (link
    (leaf 17422 17428 (by decide +kernel))
    (leaf 17428 17433 (by decide +kernel))) (link
    (leaf 17433 17439 (by decide +kernel))
    (leaf 17439 17448 (by decide +kernel))))) (link (link (link
    (leaf 17448 17462 (by decide +kernel))
    (leaf 17462 17481 (by decide +kernel))) (link
    (leaf 17481 17548 (by decide +kernel))
    (leaf 17548 17555 (by decide +kernel)))) (link (link
    (leaf 17555 17560 (by decide +kernel))
    (leaf 17560 17566 (by decide +kernel))) (link
    (leaf 17566 17573 (by decide +kernel))
    (leaf 17573 17585 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block2 : Segment 17585 18202 :=
  (link (link (link (link
    (leaf 17585 17601 (by decide +kernel)) (link
    (leaf 17601 17676 (by decide +kernel))
    (leaf 17676 17680 (by decide +kernel)))) (link (link
    (leaf 17680 17687 (by decide +kernel))
    (leaf 17687 17692 (by decide +kernel))) (link
    (leaf 17692 17700 (by decide +kernel))
    (leaf 17700 17711 (by decide +kernel))))) (link (link (link
    (leaf 17711 17728 (by decide +kernel))
    (leaf 17728 17786 (by decide +kernel))) (link
    (leaf 17786 17810 (by decide +kernel))
    (leaf 17810 17818 (by decide +kernel)))) (link (link
    (leaf 17818 17826 (by decide +kernel))
    (leaf 17826 17838 (by decide +kernel))) (link
    (leaf 17838 17857 (by decide +kernel))
    (leaf 17857 17934 (by decide +kernel)))))) (link (link (link
    (leaf 17934 17938 (by decide +kernel)) (link
    (leaf 17938 17945 (by decide +kernel))
    (leaf 17945 17951 (by decide +kernel)))) (link (link
    (leaf 17951 17960 (by decide +kernel))
    (leaf 17960 17972 (by decide +kernel))) (link
    (leaf 17972 17990 (by decide +kernel))
    (leaf 17990 18063 (by decide +kernel))))) (link (link (link
    (leaf 18063 18066 (by decide +kernel))
    (leaf 18066 18072 (by decide +kernel))) (link
    (leaf 18072 18080 (by decide +kernel))
    (leaf 18080 18089 (by decide +kernel)))) (link (link
    (leaf 18089 18103 (by decide +kernel))
    (leaf 18103 18123 (by decide +kernel))) (link
    (leaf 18123 18194 (by decide +kernel))
    (leaf 18194 18202 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block3 : Segment 18202 18966 :=
  (link (link (link (link
    (leaf 18202 18213 (by decide +kernel)) (link
    (leaf 18213 18228 (by decide +kernel))
    (leaf 18228 18248 (by decide +kernel)))) (link (link
    (leaf 18248 18323 (by decide +kernel))
    (leaf 18323 18328 (by decide +kernel))) (link
    (leaf 18328 18337 (by decide +kernel))
    (leaf 18337 18347 (by decide +kernel))))) (link (link (link
    (leaf 18347 18362 (by decide +kernel))
    (leaf 18362 18384 (by decide +kernel))) (link
    (leaf 18384 18452 (by decide +kernel))
    (leaf 18452 18458 (by decide +kernel)))) (link (link
    (leaf 18458 18468 (by decide +kernel))
    (leaf 18468 18480 (by decide +kernel))) (link
    (leaf 18480 18496 (by decide +kernel))
    (leaf 18496 18579 (by decide +kernel)))))) (link (link (link
    (leaf 18579 18584 (by decide +kernel)) (link
    (leaf 18584 18595 (by decide +kernel))
    (leaf 18595 18609 (by decide +kernel)))) (link (link
    (leaf 18609 18629 (by decide +kernel))
    (leaf 18629 18709 (by decide +kernel))) (link
    (leaf 18709 18715 (by decide +kernel))
    (leaf 18715 18725 (by decide +kernel))))) (link (link (link
    (leaf 18725 18737 (by decide +kernel))
    (leaf 18737 18755 (by decide +kernel))) (link
    (leaf 18755 18837 (by decide +kernel))
    (leaf 18837 18841 (by decide +kernel)))) (link (link
    (leaf 18841 18849 (by decide +kernel))
    (leaf 18849 18864 (by decide +kernel))) (link
    (leaf 18864 18882 (by decide +kernel))
    (leaf 18882 18966 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block4 : Segment 18966 19902 :=
  (link (link (link (link
    (leaf 18966 18971 (by decide +kernel)) (link
    (leaf 18971 18982 (by decide +kernel))
    (leaf 18982 18998 (by decide +kernel)))) (link (link
    (leaf 18998 19022 (by decide +kernel))
    (leaf 19022 19098 (by decide +kernel))) (link
    (leaf 19098 19106 (by decide +kernel))
    (leaf 19106 19120 (by decide +kernel))))) (link (link (link
    (leaf 19120 19136 (by decide +kernel))
    (leaf 19136 19224 (by decide +kernel))) (link
    (leaf 19224 19230 (by decide +kernel))
    (leaf 19230 19240 (by decide +kernel)))) (link (link
    (leaf 19240 19257 (by decide +kernel))
    (leaf 19257 19281 (by decide +kernel))) (link
    (leaf 19281 19358 (by decide +kernel))
    (leaf 19358 19370 (by decide +kernel)))))) (link (link (link
    (leaf 19370 19391 (by decide +kernel)) (link
    (leaf 19391 19482 (by decide +kernel))
    (leaf 19482 19489 (by decide +kernel)))) (link (link
    (leaf 19489 19500 (by decide +kernel))
    (leaf 19500 19519 (by decide +kernel))) (link
    (leaf 19519 19611 (by decide +kernel))
    (leaf 19611 19619 (by decide +kernel))))) (link (link (link
    (leaf 19619 19632 (by decide +kernel))
    (leaf 19632 19653 (by decide +kernel))) (link
    (leaf 19653 19742 (by decide +kernel))
    (leaf 19742 19755 (by decide +kernel)))) (link (link
    (leaf 19755 19778 (by decide +kernel))
    (leaf 19778 19871 (by decide +kernel))) (link
    (leaf 19871 19882 (by decide +kernel))
    (leaf 19882 19902 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block5 : Segment 19902 21562 :=
  (link (link (link (link
    (leaf 19902 19998 (by decide +kernel)) (link
    (leaf 19998 20008 (by decide +kernel))
    (leaf 20008 20028 (by decide +kernel)))) (link (link
    (leaf 20028 20063 (by decide +kernel))
    (leaf 20063 20139 (by decide +kernel))) (link
    (leaf 20139 20163 (by decide +kernel))
    (leaf 20163 20259 (by decide +kernel))))) (link (link (link
    (leaf 20259 20274 (by decide +kernel))
    (leaf 20274 20300 (by decide +kernel))) (link
    (leaf 20300 20391 (by decide +kernel))
    (leaf 20391 20408 (by decide +kernel)))) (link (link
    (leaf 20408 20443 (by decide +kernel))
    (leaf 20443 20528 (by decide +kernel))) (link
    (leaf 20528 20556 (by decide +kernel))
    (leaf 20556 20650 (by decide +kernel)))))) (link (link (link
    (leaf 20650 20669 (by decide +kernel)) (link
    (leaf 20669 20772 (by decide +kernel))
    (leaf 20772 20787 (by decide +kernel)))) (link (link
    (leaf 20787 20815 (by decide +kernel))
    (leaf 20815 20912 (by decide +kernel))) (link
    (leaf 20912 20944 (by decide +kernel))
    (leaf 20944 21040 (by decide +kernel))))) (link (link (link
    (leaf 21040 21067 (by decide +kernel))
    (leaf 21067 21166 (by decide +kernel))) (link
    (leaf 21166 21189 (by decide +kernel))
    (leaf 21189 21295 (by decide +kernel)))) (link (link
    (leaf 21295 21329 (by decide +kernel))
    (leaf 21329 21430 (by decide +kernel))) (link
    (leaf 21430 21466 (by decide +kernel))
    (leaf 21466 21562 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block6 : Segment 21562 25038 :=
  (link (link (link (link
    (leaf 21562 21675 (by decide +kernel)) (link
    (leaf 21675 21700 (by decide +kernel))
    (leaf 21700 21813 (by decide +kernel)))) (link (link
    (leaf 21813 21856 (by decide +kernel))
    (leaf 21856 21956 (by decide +kernel))) (link
    (leaf 21956 22072 (by decide +kernel))
    (leaf 22072 22193 (by decide +kernel))))) (link (link (link
    (leaf 22193 22225 (by decide +kernel))
    (leaf 22225 22339 (by decide +kernel))) (link
    (leaf 22339 22461 (by decide +kernel))
    (leaf 22461 22585 (by decide +kernel)))) (link (link
    (leaf 22585 22707 (by decide +kernel))
    (leaf 22707 22738 (by decide +kernel))) (link
    (leaf 22738 22863 (by decide +kernel))
    (leaf 22863 22986 (by decide +kernel)))))) (link (link (link
    (leaf 22986 23110 (by decide +kernel)) (link
    (leaf 23110 23237 (by decide +kernel))
    (leaf 23237 23366 (by decide +kernel)))) (link (link
    (leaf 23366 23494 (by decide +kernel))
    (leaf 23494 23623 (by decide +kernel))) (link
    (leaf 23623 23753 (by decide +kernel))
    (leaf 23753 23884 (by decide +kernel))))) (link (link (link
    (leaf 23884 24022 (by decide +kernel))
    (leaf 24022 24151 (by decide +kernel))) (link
    (leaf 24151 24277 (by decide +kernel))
    (leaf 24277 24414 (by decide +kernel)))) (link (link
    (leaf 24414 24642 (by decide +kernel))
    (leaf 24642 24772 (by decide +kernel))) (link
    (leaf 24772 24904 (by decide +kernel))
    (leaf 24904 25038 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block7 : Segment 25038 33417 :=
  (link (link (link (link
    (leaf 25038 25191 (by decide +kernel)) (link
    (leaf 25191 25421 (by decide +kernel))
    (leaf 25421 25564 (by decide +kernel)))) (link (link
    (leaf 25564 25810 (by decide +kernel))
    (leaf 25810 26066 (by decide +kernel))) (link
    (leaf 26066 26325 (by decide +kernel))
    (leaf 26325 26631 (by decide +kernel))))) (link (link (link
    (leaf 26631 27095 (by decide +kernel))
    (leaf 27095 27655 (by decide +kernel))) (link
    (leaf 27655 28215 (by decide +kernel))
    (leaf 28215 28775 (by decide +kernel)))) (link (link
    (leaf 28775 29335 (by decide +kernel))
    (leaf 29335 29895 (by decide +kernel))) (link
    (leaf 29895 30455 (by decide +kernel))
    (leaf 30455 31015 (by decide +kernel)))))) (link (link (link
    (leaf 31015 31575 (by decide +kernel)) (link
    (leaf 31575 32135 (by decide +kernel))
    (leaf 32135 32695 (by decide +kernel)))) (link (link
    (leaf 32695 33161 (by decide +kernel))
    (leaf 33161 33164 (by decide +kernel))) (link
    (leaf 33164 33167 (by decide +kernel))
    (leaf 33167 33170 (by decide +kernel))))) (link (link (link
    (leaf 33170 33173 (by decide +kernel))
    (leaf 33173 33177 (by decide +kernel))) (link
    (leaf 33177 33183 (by decide +kernel))
    (leaf 33183 33191 (by decide +kernel)))) (link (link
    (leaf 33191 33202 (by decide +kernel))
    (leaf 33202 33217 (by decide +kernel))) (link
    (leaf 33217 33241 (by decide +kernel))
    (leaf 33241 33417 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block8 : Segment 33417 33804 :=
  (link (link (link (link
    (leaf 33417 33420 (by decide +kernel)) (link
    (leaf 33420 33425 (by decide +kernel))
    (leaf 33425 33428 (by decide +kernel)))) (link (link
    (leaf 33428 33432 (by decide +kernel))
    (leaf 33432 33437 (by decide +kernel))) (link
    (leaf 33437 33444 (by decide +kernel))
    (leaf 33444 33455 (by decide +kernel))))) (link (link (link
    (leaf 33455 33471 (by decide +kernel))
    (leaf 33471 33497 (by decide +kernel))) (link
    (leaf 33497 33549 (by decide +kernel))
    (leaf 33549 33551 (by decide +kernel)))) (link (link
    (leaf 33551 33554 (by decide +kernel))
    (leaf 33554 33556 (by decide +kernel))) (link
    (leaf 33556 33559 (by decide +kernel))
    (leaf 33559 33562 (by decide +kernel)))))) (link (link (link
    (leaf 33562 33566 (by decide +kernel)) (link
    (leaf 33566 33572 (by decide +kernel))
    (leaf 33572 33580 (by decide +kernel)))) (link (link
    (leaf 33580 33590 (by decide +kernel))
    (leaf 33590 33603 (by decide +kernel))) (link
    (leaf 33603 33624 (by decide +kernel))
    (leaf 33624 33677 (by decide +kernel))))) (link (link (link
    (leaf 33677 33681 (by decide +kernel))
    (leaf 33681 33687 (by decide +kernel))) (link
    (leaf 33687 33692 (by decide +kernel))
    (leaf 33692 33700 (by decide +kernel)))) (link (link
    (leaf 33700 33713 (by decide +kernel))
    (leaf 33713 33731 (by decide +kernel))) (link
    (leaf 33731 33801 (by decide +kernel))
    (leaf 33801 33804 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block9 : Segment 33804 34259 :=
  (link (link (link (link
    (leaf 33804 33807 (by decide +kernel)) (link
    (leaf 33807 33811 (by decide +kernel))
    (leaf 33811 33816 (by decide +kernel)))) (link (link
    (leaf 33816 33820 (by decide +kernel))
    (leaf 33820 33826 (by decide +kernel))) (link
    (leaf 33826 33834 (by decide +kernel))
    (leaf 33834 33845 (by decide +kernel))))) (link (link (link
    (leaf 33845 33860 (by decide +kernel))
    (leaf 33860 33930 (by decide +kernel))) (link
    (leaf 33930 33935 (by decide +kernel))
    (leaf 33935 33941 (by decide +kernel)))) (link (link
    (leaf 33941 33947 (by decide +kernel))
    (leaf 33947 33953 (by decide +kernel))) (link
    (leaf 33953 33962 (by decide +kernel))
    (leaf 33962 33977 (by decide +kernel)))))) (link (link (link
    (leaf 33977 33996 (by decide +kernel)) (link
    (leaf 33996 34065 (by decide +kernel))
    (leaf 34065 34071 (by decide +kernel)))) (link (link
    (leaf 34071 34078 (by decide +kernel))
    (leaf 34078 34085 (by decide +kernel))) (link
    (leaf 34085 34095 (by decide +kernel))
    (leaf 34095 34110 (by decide +kernel))))) (link (link (link
    (leaf 34110 34133 (by decide +kernel))
    (leaf 34133 34191 (by decide +kernel))) (link
    (leaf 34191 34195 (by decide +kernel))
    (leaf 34195 34203 (by decide +kernel)))) (link (link
    (leaf 34203 34210 (by decide +kernel))
    (leaf 34210 34220 (by decide +kernel))) (link
    (leaf 34220 34236 (by decide +kernel))
    (leaf 34236 34259 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block10 : Segment 34259 34868 :=
  (link (link (link (link
    (leaf 34259 34321 (by decide +kernel)) (link
    (leaf 34321 34327 (by decide +kernel))
    (leaf 34327 34333 (by decide +kernel)))) (link (link
    (leaf 34333 34340 (by decide +kernel))
    (leaf 34340 34348 (by decide +kernel))) (link
    (leaf 34348 34359 (by decide +kernel))
    (leaf 34359 34375 (by decide +kernel))))) (link (link (link
    (leaf 34375 34448 (by decide +kernel))
    (leaf 34448 34453 (by decide +kernel))) (link
    (leaf 34453 34461 (by decide +kernel))
    (leaf 34461 34473 (by decide +kernel)))) (link (link
    (leaf 34473 34490 (by decide +kernel))
    (leaf 34490 34516 (by decide +kernel))) (link
    (leaf 34516 34578 (by decide +kernel))
    (leaf 34578 34583 (by decide +kernel)))))) (link (link (link
    (leaf 34583 34590 (by decide +kernel)) (link
    (leaf 34590 34597 (by decide +kernel))
    (leaf 34597 34607 (by decide +kernel)))) (link (link
    (leaf 34607 34619 (by decide +kernel))
    (leaf 34619 34637 (by decide +kernel))) (link
    (leaf 34637 34707 (by decide +kernel))
    (leaf 34707 34711 (by decide +kernel))))) (link (link (link
    (leaf 34711 34720 (by decide +kernel))
    (leaf 34720 34730 (by decide +kernel))) (link
    (leaf 34730 34746 (by decide +kernel))
    (leaf 34746 34770 (by decide +kernel)))) (link (link
    (leaf 34770 34837 (by decide +kernel))
    (leaf 34837 34845 (by decide +kernel))) (link
    (leaf 34845 34856 (by decide +kernel))
    (leaf 34856 34868 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block11 : Segment 34868 35631 :=
  (link (link (link (link
    (leaf 34868 34884 (by decide +kernel)) (link
    (leaf 34884 34962 (by decide +kernel))
    (leaf 34962 34967 (by decide +kernel)))) (link (link
    (leaf 34967 34974 (by decide +kernel))
    (leaf 34974 34986 (by decide +kernel))) (link
    (leaf 34986 35001 (by decide +kernel))
    (leaf 35001 35023 (by decide +kernel))))) (link (link (link
    (leaf 35023 35095 (by decide +kernel))
    (leaf 35095 35101 (by decide +kernel))) (link
    (leaf 35101 35111 (by decide +kernel))
    (leaf 35111 35122 (by decide +kernel)))) (link (link
    (leaf 35122 35138 (by decide +kernel))
    (leaf 35138 35220 (by decide +kernel))) (link
    (leaf 35220 35226 (by decide +kernel))
    (leaf 35226 35235 (by decide +kernel)))))) (link (link (link
    (leaf 35235 35252 (by decide +kernel)) (link
    (leaf 35252 35275 (by decide +kernel))
    (leaf 35275 35352 (by decide +kernel)))) (link (link
    (leaf 35352 35357 (by decide +kernel))
    (leaf 35357 35367 (by decide +kernel))) (link
    (leaf 35367 35379 (by decide +kernel))
    (leaf 35379 35395 (by decide +kernel))))) (link (link (link
    (leaf 35395 35478 (by decide +kernel))
    (leaf 35478 35484 (by decide +kernel))) (link
    (leaf 35484 35494 (by decide +kernel))
    (leaf 35494 35510 (by decide +kernel)))) (link (link
    (leaf 35510 35532 (by decide +kernel))
    (leaf 35532 35610 (by decide +kernel))) (link
    (leaf 35610 35617 (by decide +kernel))
    (leaf 35617 35631 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block12 : Segment 35631 36689 :=
  (link (link (link (link
    (leaf 35631 35647 (by decide +kernel)) (link
    (leaf 35647 35686 (by decide +kernel))
    (leaf 35686 35743 (by decide +kernel)))) (link (link
    (leaf 35743 35754 (by decide +kernel))
    (leaf 35754 35773 (by decide +kernel))) (link
    (leaf 35773 35810 (by decide +kernel))
    (leaf 35810 35872 (by decide +kernel))))) (link (link (link
    (leaf 35872 35883 (by decide +kernel))
    (leaf 35883 35899 (by decide +kernel))) (link
    (leaf 35899 35921 (by decide +kernel))
    (leaf 35921 36000 (by decide +kernel)))) (link (link
    (leaf 36000 36014 (by decide +kernel))
    (leaf 36014 36038 (by decide +kernel))) (link
    (leaf 36038 36126 (by decide +kernel))
    (leaf 36126 36134 (by decide +kernel)))))) (link (link (link
    (leaf 36134 36147 (by decide +kernel)) (link
    (leaf 36147 36166 (by decide +kernel))
    (leaf 36166 36255 (by decide +kernel)))) (link (link
    (leaf 36255 36266 (by decide +kernel))
    (leaf 36266 36287 (by decide +kernel))) (link
    (leaf 36287 36381 (by decide +kernel))
    (leaf 36381 36393 (by decide +kernel))))) (link (link (link
    (leaf 36393 36411 (by decide +kernel))
    (leaf 36411 36441 (by decide +kernel))) (link
    (leaf 36441 36519 (by decide +kernel))
    (leaf 36519 36537 (by decide +kernel)))) (link (link
    (leaf 36537 36573 (by decide +kernel))
    (leaf 36573 36648 (by decide +kernel))) (link
    (leaf 36648 36664 (by decide +kernel))
    (leaf 36664 36689 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block13 : Segment 36689 38574 :=
  (link (link (link (link
    (leaf 36689 36777 (by decide +kernel)) (link
    (leaf 36777 36800 (by decide +kernel))
    (leaf 36800 36900 (by decide +kernel)))) (link (link
    (leaf 36900 36911 (by decide +kernel))
    (leaf 36911 36930 (by decide +kernel))) (link
    (leaf 36930 37028 (by decide +kernel))
    (leaf 37028 37043 (by decide +kernel))))) (link (link (link
    (leaf 37043 37074 (by decide +kernel))
    (leaf 37074 37165 (by decide +kernel))) (link
    (leaf 37165 37189 (by decide +kernel))
    (leaf 37189 37288 (by decide +kernel)))) (link (link
    (leaf 37288 37306 (by decide +kernel))
    (leaf 37306 37413 (by decide +kernel))) (link
    (leaf 37413 37427 (by decide +kernel))
    (leaf 37427 37454 (by decide +kernel)))))) (link (link (link
    (leaf 37454 37552 (by decide +kernel)) (link
    (leaf 37552 37586 (by decide +kernel))
    (leaf 37586 37681 (by decide +kernel)))) (link (link
    (leaf 37681 37705 (by decide +kernel))
    (leaf 37705 37808 (by decide +kernel))) (link
    (leaf 37808 37839 (by decide +kernel))
    (leaf 37839 37940 (by decide +kernel))))) (link (link (link
    (leaf 37940 37975 (by decide +kernel))
    (leaf 37975 38074 (by decide +kernel))) (link
    (leaf 38074 38189 (by decide +kernel))
    (leaf 38189 38207 (by decide +kernel)))) (link (link
    (leaf 38207 38319 (by decide +kernel))
    (leaf 38319 38350 (by decide +kernel))) (link
    (leaf 38350 38458 (by decide +kernel))
    (leaf 38458 38574 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block14 : Segment 38574 42580 :=
  (link (link (link (link
    (leaf 38574 38602 (by decide +kernel)) (link
    (leaf 38602 38717 (by decide +kernel))
    (leaf 38717 38836 (by decide +kernel)))) (link (link
    (leaf 38836 38874 (by decide +kernel))
    (leaf 38874 38984 (by decide +kernel))) (link
    (leaf 38984 39104 (by decide +kernel))
    (leaf 39104 39227 (by decide +kernel))))) (link (link (link
    (leaf 39227 39348 (by decide +kernel))
    (leaf 39348 39385 (by decide +kernel))) (link
    (leaf 39385 39506 (by decide +kernel))
    (leaf 39506 39629 (by decide +kernel)))) (link (link
    (leaf 39629 39752 (by decide +kernel))
    (leaf 39752 39880 (by decide +kernel))) (link
    (leaf 39880 40007 (by decide +kernel))
    (leaf 40007 40135 (by decide +kernel)))))) (link (link (link
    (leaf 40135 40265 (by decide +kernel)) (link
    (leaf 40265 40395 (by decide +kernel))
    (leaf 40395 40524 (by decide +kernel)))) (link (link
    (leaf 40524 40655 (by decide +kernel))
    (leaf 40655 40784 (by decide +kernel))) (link
    (leaf 40784 40919 (by decide +kernel))
    (leaf 40919 41061 (by decide +kernel))))) (link (link (link
    (leaf 41061 41285 (by decide +kernel))
    (leaf 41285 41417 (by decide +kernel))) (link
    (leaf 41417 41551 (by decide +kernel))
    (leaf 41551 41737 (by decide +kernel)))) (link (link
    (leaf 41737 41934 (by decide +kernel))
    (leaf 41934 42079 (by decide +kernel))) (link
    (leaf 42079 42324 (by decide +kernel))
    (leaf 42324 42580 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block15 : Segment 42580 49860 :=
  (link (link (link (link
    (leaf 42580 42841 (by decide +kernel)) (link
    (leaf 42841 43221 (by decide +kernel))
    (leaf 43221 43617 (by decide +kernel)))) (link (link
    (leaf 43617 44177 (by decide +kernel))
    (leaf 44177 44737 (by decide +kernel))) (link
    (leaf 44737 45297 (by decide +kernel))
    (leaf 45297 45857 (by decide +kernel))))) (link (link (link
    (leaf 45857 46417 (by decide +kernel))
    (leaf 46417 46977 (by decide +kernel))) (link
    (leaf 46977 47537 (by decide +kernel))
    (leaf 47537 48097 (by decide +kernel)))) (link (link
    (leaf 48097 48657 (by decide +kernel))
    (leaf 48657 49217 (by decide +kernel))) (link
    (leaf 49217 49676 (by decide +kernel))
    (leaf 49676 49679 (by decide +kernel)))))) (link (link (link
    (leaf 49679 49682 (by decide +kernel)) (link
    (leaf 49682 49686 (by decide +kernel))
    (leaf 49686 49691 (by decide +kernel)))) (link (link
    (leaf 49691 49697 (by decide +kernel))
    (leaf 49697 49706 (by decide +kernel))) (link
    (leaf 49706 49720 (by decide +kernel))
    (leaf 49720 49741 (by decide +kernel))))) (link (link (link
    (leaf 49741 49805 (by decide +kernel))
    (leaf 49805 49809 (by decide +kernel))) (link
    (leaf 49809 49813 (by decide +kernel))
    (leaf 49813 49818 (by decide +kernel)))) (link (link
    (leaf 49818 49824 (by decide +kernel))
    (leaf 49824 49832 (by decide +kernel))) (link
    (leaf 49832 49844 (by decide +kernel))
    (leaf 49844 49860 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16 : Segment 49860 50463 :=
  (link (link (link (link
    (leaf 49860 50057 (by decide +kernel)) (link
    (leaf 50057 50063 (by decide +kernel))
    (leaf 50063 50067 (by decide +kernel)))) (link (link
    (leaf 50067 50072 (by decide +kernel))
    (leaf 50072 50077 (by decide +kernel))) (link
    (leaf 50077 50085 (by decide +kernel))
    (leaf 50085 50095 (by decide +kernel))))) (link (link (link
    (leaf 50095 50111 (by decide +kernel))
    (leaf 50111 50136 (by decide +kernel))) (link
    (leaf 50136 50190 (by decide +kernel))
    (leaf 50190 50194 (by decide +kernel)))) (link (link
    (leaf 50194 50199 (by decide +kernel))
    (leaf 50199 50203 (by decide +kernel))) (link
    (leaf 50203 50209 (by decide +kernel))
    (leaf 50209 50218 (by decide +kernel)))))) (link (link (link
    (leaf 50218 50232 (by decide +kernel)) (link
    (leaf 50232 50250 (by decide +kernel))
    (leaf 50250 50315 (by decide +kernel)))) (link (link
    (leaf 50315 50320 (by decide +kernel))
    (leaf 50320 50324 (by decide +kernel))) (link
    (leaf 50324 50327 (by decide +kernel))
    (leaf 50327 50333 (by decide +kernel))))) (link (link (link
    (leaf 50333 50340 (by decide +kernel))
    (leaf 50340 50350 (by decide +kernel))) (link
    (leaf 50350 50363 (by decide +kernel))
    (leaf 50363 50379 (by decide +kernel)))) (link (link
    (leaf 50379 50447 (by decide +kernel))
    (leaf 50447 50451 (by decide +kernel))) (link
    (leaf 50451 50456 (by decide +kernel))
    (leaf 50456 50463 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block17 : Segment 50463 51095 :=
  (link (link (link (link
    (leaf 50463 50472 (by decide +kernel)) (link
    (leaf 50472 50486 (by decide +kernel))
    (leaf 50486 50504 (by decide +kernel)))) (link (link
    (leaf 50504 50575 (by decide +kernel))
    (leaf 50575 50580 (by decide +kernel))) (link
    (leaf 50580 50585 (by decide +kernel))
    (leaf 50585 50593 (by decide +kernel))))) (link (link (link
    (leaf 50593 50603 (by decide +kernel))
    (leaf 50603 50618 (by decide +kernel))) (link
    (leaf 50618 50639 (by decide +kernel))
    (leaf 50639 50705 (by decide +kernel)))) (link (link
    (leaf 50705 50708 (by decide +kernel))
    (leaf 50708 50715 (by decide +kernel))) (link
    (leaf 50715 50723 (by decide +kernel))
    (leaf 50723 50734 (by decide +kernel)))))) (link (link (link
    (leaf 50734 50750 (by decide +kernel)) (link
    (leaf 50750 50786 (by decide +kernel))
    (leaf 50786 50835 (by decide +kernel)))) (link (link
    (leaf 50835 50841 (by decide +kernel))
    (leaf 50841 50849 (by decide +kernel))) (link
    (leaf 50849 50860 (by decide +kernel))
    (leaf 50860 50876 (by decide +kernel))))) (link (link (link
    (leaf 50876 50900 (by decide +kernel))
    (leaf 50900 50965 (by decide +kernel))) (link
    (leaf 50965 50971 (by decide +kernel))
    (leaf 50971 50979 (by decide +kernel)))) (link (link
    (leaf 50979 50991 (by decide +kernel))
    (leaf 50991 51007 (by decide +kernel))) (link
    (leaf 51007 51088 (by decide +kernel))
    (leaf 51088 51095 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block18 : Segment 51095 51866 :=
  (link (link (link (link
    (leaf 51095 51104 (by decide +kernel)) (link
    (leaf 51104 51115 (by decide +kernel))
    (leaf 51115 51129 (by decide +kernel)))) (link (link
    (leaf 51129 51148 (by decide +kernel))
    (leaf 51148 51222 (by decide +kernel))) (link
    (leaf 51222 51228 (by decide +kernel))
    (leaf 51228 51237 (by decide +kernel))))) (link (link (link
    (leaf 51237 51251 (by decide +kernel))
    (leaf 51251 51269 (by decide +kernel))) (link
    (leaf 51269 51347 (by decide +kernel))
    (leaf 51347 51354 (by decide +kernel)))) (link (link
    (leaf 51354 51363 (by decide +kernel))
    (leaf 51363 51375 (by decide +kernel))) (link
    (leaf 51375 51393 (by decide +kernel))
    (leaf 51393 51475 (by decide +kernel)))))) (link (link (link
    (leaf 51475 51482 (by decide +kernel)) (link
    (leaf 51482 51491 (by decide +kernel))
    (leaf 51491 51504 (by decide +kernel)))) (link (link
    (leaf 51504 51520 (by decide +kernel))
    (leaf 51520 51562 (by decide +kernel))) (link
    (leaf 51562 51610 (by decide +kernel))
    (leaf 51610 51620 (by decide +kernel))))) (link (link (link
    (leaf 51620 51633 (by decide +kernel))
    (leaf 51633 51651 (by decide +kernel))) (link
    (leaf 51651 51734 (by decide +kernel))
    (leaf 51734 51742 (by decide +kernel)))) (link (link
    (leaf 51742 51754 (by decide +kernel))
    (leaf 51754 51768 (by decide +kernel))) (link
    (leaf 51768 51792 (by decide +kernel))
    (leaf 51792 51866 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block19 : Segment 51866 52901 :=
  (link (link (link (link
    (leaf 51866 51874 (by decide +kernel)) (link
    (leaf 51874 51887 (by decide +kernel))
    (leaf 51887 51905 (by decide +kernel)))) (link (link
    (leaf 51905 51991 (by decide +kernel))
    (leaf 51991 52000 (by decide +kernel))) (link
    (leaf 52000 52013 (by decide +kernel))
    (leaf 52013 52028 (by decide +kernel))))) (link (link (link
    (leaf 52028 52061 (by decide +kernel))
    (leaf 52061 52127 (by decide +kernel))) (link
    (leaf 52127 52140 (by decide +kernel))
    (leaf 52140 52156 (by decide +kernel)))) (link (link
    (leaf 52156 52191 (by decide +kernel))
    (leaf 52191 52256 (by decide +kernel))) (link
    (leaf 52256 52268 (by decide +kernel))
    (leaf 52268 52286 (by decide +kernel)))))) (link (link (link
    (leaf 52286 52322 (by decide +kernel)) (link
    (leaf 52322 52387 (by decide +kernel))
    (leaf 52387 52403 (by decide +kernel)))) (link (link
    (leaf 52403 52423 (by decide +kernel))
    (leaf 52423 52511 (by decide +kernel))) (link
    (leaf 52511 52524 (by decide +kernel))
    (leaf 52524 52542 (by decide +kernel))))) (link (link (link
    (leaf 52542 52636 (by decide +kernel))
    (leaf 52636 52646 (by decide +kernel))) (link
    (leaf 52646 52664 (by decide +kernel))
    (leaf 52664 52690 (by decide +kernel)))) (link (link
    (leaf 52690 52773 (by decide +kernel))
    (leaf 52773 52788 (by decide +kernel))) (link
    (leaf 52788 52812 (by decide +kernel))
    (leaf 52812 52901 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block20 : Segment 52901 54589 :=
  (link (link (link (link
    (leaf 52901 52917 (by decide +kernel)) (link
    (leaf 52917 52944 (by decide +kernel))
    (leaf 52944 53031 (by decide +kernel)))) (link (link
    (leaf 53031 53048 (by decide +kernel))
    (leaf 53048 53081 (by decide +kernel))) (link
    (leaf 53081 53163 (by decide +kernel))
    (leaf 53163 53184 (by decide +kernel))))) (link (link (link
    (leaf 53184 53282 (by decide +kernel))
    (leaf 53282 53298 (by decide +kernel))) (link
    (leaf 53298 53323 (by decide +kernel))
    (leaf 53323 53417 (by decide +kernel)))) (link (link
    (leaf 53417 53436 (by decide +kernel))
    (leaf 53436 53539 (by decide +kernel))) (link
    (leaf 53539 53556 (by decide +kernel))
    (leaf 53556 53583 (by decide +kernel)))))) (link (link (link
    (leaf 53583 53678 (by decide +kernel)) (link
    (leaf 53678 53703 (by decide +kernel))
    (leaf 53703 53803 (by decide +kernel)))) (link (link
    (leaf 53803 53822 (by decide +kernel))
    (leaf 53822 53930 (by decide +kernel))) (link
    (leaf 53930 53950 (by decide +kernel))
    (leaf 53950 54059 (by decide +kernel))))) (link (link (link
    (leaf 54059 54080 (by decide +kernel))
    (leaf 54080 54189 (by decide +kernel))) (link
    (leaf 54189 54210 (by decide +kernel))
    (leaf 54210 54319 (by decide +kernel)))) (link (link
    (leaf 54319 54346 (by decide +kernel))
    (leaf 54346 54453 (by decide +kernel))) (link
    (leaf 54453 54487 (by decide +kernel))
    (leaf 54487 54589 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block21 : Segment 54589 58184 :=
  (link (link (link (link
    (leaf 54589 54703 (by decide +kernel)) (link
    (leaf 54703 54728 (by decide +kernel))
    (leaf 54728 54840 (by decide +kernel)))) (link (link
    (leaf 54840 54958 (by decide +kernel))
    (leaf 54958 54983 (by decide +kernel))) (link
    (leaf 54983 55099 (by decide +kernel))
    (leaf 55099 55221 (by decide +kernel))))) (link (link (link
    (leaf 55221 55255 (by decide +kernel))
    (leaf 55255 55368 (by decide +kernel))) (link
    (leaf 55368 55488 (by decide +kernel))
    (leaf 55488 55611 (by decide +kernel)))) (link (link
    (leaf 55611 55735 (by decide +kernel))
    (leaf 55735 55768 (by decide +kernel))) (link
    (leaf 55768 55892 (by decide +kernel))
    (leaf 55892 56016 (by decide +kernel)))))) (link (link (link
    (leaf 56016 56140 (by decide +kernel)) (link
    (leaf 56140 56268 (by decide +kernel))
    (leaf 56268 56398 (by decide +kernel)))) (link (link
    (leaf 56398 56525 (by decide +kernel))
    (leaf 56525 56656 (by decide +kernel))) (link
    (leaf 56656 56787 (by decide +kernel))
    (leaf 56787 56912 (by decide +kernel))))) (link (link (link
    (leaf 56912 57044 (by decide +kernel))
    (leaf 57044 57180 (by decide +kernel))) (link
    (leaf 57180 57307 (by decide +kernel))
    (leaf 57307 57538 (by decide +kernel)))) (link (link
    (leaf 57538 57670 (by decide +kernel))
    (leaf 57670 57803 (by decide +kernel))) (link
    (leaf 57803 57941 (by decide +kernel))
    (leaf 57941 58184 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block22 : Segment 58184 65536 :=
  (link (link (link (link
    (leaf 58184 58323 (by decide +kernel))
    (leaf 58323 58574 (by decide +kernel))) (link
    (leaf 58574 58828 (by decide +kernel))
    (leaf 58828 59086 (by decide +kernel)))) (link (link
    (leaf 59086 59349 (by decide +kernel))
    (leaf 59349 59736 (by decide +kernel))) (link
    (leaf 59736 60296 (by decide +kernel))
    (leaf 60296 60856 (by decide +kernel))))) (link (link (link
    (leaf 60856 61416 (by decide +kernel))
    (leaf 61416 61976 (by decide +kernel))) (link
    (leaf 61976 62536 (by decide +kernel))
    (leaf 62536 63096 (by decide +kernel)))) (link (link
    (leaf 63096 63656 (by decide +kernel))
    (leaf 63656 64216 (by decide +kernel))) (link
    (leaf 64216 64776 (by decide +kernel)) (link
    (leaf 64776 65336 (by decide +kernel))
    (leaf 65336 65536 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : Segment 16384 65536 :=
  (link (link (link (link block0 block1) (link block2 (link block3 block4))) (link (link block5 (link block6 block7)) (link block8 (link block9 block10)))) (link (link (link block11 (link block12 block13)) (link block14 (link block15 block16))) (link (link block17 (link block18 block19)) (link block20 (link block21 block22)))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H1 := by
  intro b c d x y z w hl hu hbc hcd hdx hxy hyz hzw hbw hw hg
  exact DistinctMeans.sound 1 4 DistinctMeans.checked
    b c d x y z w hl hu (by omega) hbc hcd hdx hxy hyz hzw hbw hw hg
