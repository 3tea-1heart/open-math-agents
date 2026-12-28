import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H4
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386162
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387410
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387817
-- For 15 ≤ b < 57 and total width at most 118. Unlike the two higher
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
theorem block0 : Segment 245760 248883 :=
  (link (link (link (link
    (leaf 245760 246320 (by decide +kernel)) (link
    (leaf 246320 246880 (by decide +kernel))
    (leaf 246880 247440 (by decide +kernel)))) (link (link
    (leaf 247440 247832 (by decide +kernel))
    (leaf 247832 247846 (by decide +kernel))) (link
    (leaf 247846 247862 (by decide +kernel))
    (leaf 247862 247954 (by decide +kernel))))) (link (link (link
    (leaf 247954 247962 (by decide +kernel))
    (leaf 247962 247982 (by decide +kernel))) (link
    (leaf 247982 248008 (by decide +kernel))
    (leaf 248008 248089 (by decide +kernel)))) (link (link
    (leaf 248089 248104 (by decide +kernel))
    (leaf 248104 248121 (by decide +kernel))) (link
    (leaf 248121 248213 (by decide +kernel))
    (leaf 248213 248225 (by decide +kernel)))))) (link (link (link
    (leaf 248225 248244 (by decide +kernel)) (link
    (leaf 248244 248341 (by decide +kernel))
    (leaf 248341 248352 (by decide +kernel)))) (link (link
    (leaf 248352 248370 (by decide +kernel))
    (leaf 248370 248470 (by decide +kernel))) (link
    (leaf 248470 248483 (by decide +kernel))
    (leaf 248483 248504 (by decide +kernel))))) (link (link (link
    (leaf 248504 248601 (by decide +kernel))
    (leaf 248601 248615 (by decide +kernel))) (link
    (leaf 248615 248635 (by decide +kernel))
    (leaf 248635 248731 (by decide +kernel)))) (link (link
    (leaf 248731 248748 (by decide +kernel))
    (leaf 248748 248775 (by decide +kernel))) (link
    (leaf 248775 248866 (by decide +kernel))
    (leaf 248866 248883 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block1 : Segment 248883 251442 :=
  (link (link (link (link
    (leaf 248883 248927 (by decide +kernel)) (link
    (leaf 248927 249002 (by decide +kernel))
    (leaf 249002 249030 (by decide +kernel)))) (link (link
    (leaf 249030 249124 (by decide +kernel))
    (leaf 249124 249145 (by decide +kernel))) (link
    (leaf 249145 249249 (by decide +kernel))
    (leaf 249249 249271 (by decide +kernel))))) (link (link (link
    (leaf 249271 249376 (by decide +kernel))
    (leaf 249376 249394 (by decide +kernel))) (link
    (leaf 249394 249503 (by decide +kernel))
    (leaf 249503 249524 (by decide +kernel)))) (link (link
    (leaf 249524 249761 (by decide +kernel))
    (leaf 249761 249785 (by decide +kernel))) (link
    (leaf 249785 249895 (by decide +kernel))
    (leaf 249895 249921 (by decide +kernel)))))) (link (link (link
    (leaf 249921 250029 (by decide +kernel)) (link
    (leaf 250029 250076 (by decide +kernel))
    (leaf 250076 250173 (by decide +kernel)))) (link (link
    (leaf 250173 250287 (by decide +kernel))
    (leaf 250287 250408 (by decide +kernel))) (link
    (leaf 250408 250434 (by decide +kernel))
    (leaf 250434 250549 (by decide +kernel))))) (link (link (link
    (leaf 250549 250670 (by decide +kernel))
    (leaf 250670 250792 (by decide +kernel))) (link
    (leaf 250792 250821 (by decide +kernel))
    (leaf 250821 250940 (by decide +kernel)))) (link (link
    (leaf 250940 251062 (by decide +kernel))
    (leaf 251062 251188 (by decide +kernel))) (link
    (leaf 251188 251314 (by decide +kernel))
    (leaf 251314 251442 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block2 : Segment 251442 262172 :=
  (link (link (link (link
    (leaf 251442 251570 (by decide +kernel)) (link
    (leaf 251570 251697 (by decide +kernel))
    (leaf 251697 251828 (by decide +kernel)))) (link (link
    (leaf 251828 251960 (by decide +kernel))
    (leaf 251960 252093 (by decide +kernel))) (link
    (leaf 252093 252233 (by decide +kernel))
    (leaf 252233 252379 (by decide +kernel))))) (link (link (link
    (leaf 252379 252606 (by decide +kernel))
    (leaf 252606 252751 (by decide +kernel))) (link
    (leaf 252751 252992 (by decide +kernel))
    (leaf 252992 253189 (by decide +kernel)))) (link (link
    (leaf 253189 253395 (by decide +kernel))
    (leaf 253395 253642 (by decide +kernel))) (link
    (leaf 253642 253901 (by decide +kernel))
    (leaf 253901 254178 (by decide +kernel)))))) (link (link (link
    (leaf 254178 254542 (by decide +kernel)) (link
    (leaf 254542 254931 (by decide +kernel))
    (leaf 254931 255452 (by decide +kernel)))) (link (link
    (leaf 255452 256012 (by decide +kernel))
    (leaf 256012 256572 (by decide +kernel))) (link
    (leaf 256572 257132 (by decide +kernel))
    (leaf 257132 257692 (by decide +kernel))))) (link (link (link
    (leaf 257692 258252 (by decide +kernel))
    (leaf 258252 258812 (by decide +kernel))) (link
    (leaf 258812 259372 (by decide +kernel))
    (leaf 259372 259932 (by decide +kernel)))) (link (link
    (leaf 259932 260492 (by decide +kernel))
    (leaf 260492 261052 (by decide +kernel))) (link
    (leaf 261052 261612 (by decide +kernel))
    (leaf 261612 262172 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block3 : Segment 262172 265502 :=
  (link (link (link (link
    (leaf 262172 262732 (by decide +kernel)) (link
    (leaf 262732 263292 (by decide +kernel))
    (leaf 263292 263852 (by decide +kernel)))) (link (link
    (leaf 263852 264348 (by decide +kernel))
    (leaf 264348 264369 (by decide +kernel))) (link
    (leaf 264369 264467 (by decide +kernel))
    (leaf 264467 264474 (by decide +kernel))))) (link (link (link
    (leaf 264474 264490 (by decide +kernel))
    (leaf 264490 264505 (by decide +kernel))) (link
    (leaf 264505 264597 (by decide +kernel))
    (leaf 264597 264606 (by decide +kernel)))) (link (link
    (leaf 264606 264623 (by decide +kernel))
    (leaf 264623 264655 (by decide +kernel))) (link
    (leaf 264655 264734 (by decide +kernel))
    (leaf 264734 264754 (by decide +kernel)))))) (link (link (link
    (leaf 264754 264799 (by decide +kernel)) (link
    (leaf 264799 264865 (by decide +kernel))
    (leaf 264865 264883 (by decide +kernel)))) (link (link
    (leaf 264883 264983 (by decide +kernel))
    (leaf 264983 264994 (by decide +kernel))) (link
    (leaf 264994 265012 (by decide +kernel))
    (leaf 265012 265049 (by decide +kernel))))) (link (link (link
    (leaf 265049 265129 (by decide +kernel))
    (leaf 265129 265159 (by decide +kernel))) (link
    (leaf 265159 265246 (by decide +kernel))
    (leaf 265246 265262 (by decide +kernel)))) (link (link
    (leaf 265262 265285 (by decide +kernel))
    (leaf 265285 265377 (by decide +kernel))) (link
    (leaf 265377 265397 (by decide +kernel))
    (leaf 265397 265502 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block4 : Segment 265502 268338 :=
  (link (link (link (link
    (leaf 265502 265521 (by decide +kernel)) (link
    (leaf 265521 265628 (by decide +kernel))
    (leaf 265628 265645 (by decide +kernel)))) (link (link
    (leaf 265645 265678 (by decide +kernel))
    (leaf 265678 265770 (by decide +kernel))) (link
    (leaf 265770 265794 (by decide +kernel))
    (leaf 265794 265899 (by decide +kernel))))) (link (link (link
    (leaf 265899 265943 (by decide +kernel))
    (leaf 265943 266032 (by decide +kernel))) (link
    (leaf 266032 266065 (by decide +kernel))
    (leaf 266065 266163 (by decide +kernel)))) (link (link
    (leaf 266163 266404 (by decide +kernel))
    (leaf 266404 266429 (by decide +kernel))) (link
    (leaf 266429 266541 (by decide +kernel))
    (leaf 266541 266581 (by decide +kernel)))))) (link (link (link
    (leaf 266581 266689 (by decide +kernel)) (link
    (leaf 266689 266802 (by decide +kernel))
    (leaf 266802 266920 (by decide +kernel)))) (link (link
    (leaf 266920 266951 (by decide +kernel))
    (leaf 266951 267071 (by decide +kernel))) (link
    (leaf 267071 267189 (by decide +kernel))
    (leaf 267189 267311 (by decide +kernel))))) (link (link (link
    (leaf 267311 267357 (by decide +kernel))
    (leaf 267357 267478 (by decide +kernel))) (link
    (leaf 267478 267596 (by decide +kernel))
    (leaf 267596 267722 (by decide +kernel)))) (link (link
    (leaf 267722 267853 (by decide +kernel))
    (leaf 267853 267981 (by decide +kernel))) (link
    (leaf 267981 268111 (by decide +kernel))
    (leaf 268111 268338 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block5 : Segment 268338 280859 :=
  (link (link (link (link
    (leaf 268338 268470 (by decide +kernel)) (link
    (leaf 268470 268608 (by decide +kernel))
    (leaf 268608 268751 (by decide +kernel)))) (link (link
    (leaf 268751 268988 (by decide +kernel))
    (leaf 268988 269134 (by decide +kernel))) (link
    (leaf 269134 269379 (by decide +kernel))
    (leaf 269379 269631 (by decide +kernel))))) (link (link (link
    (leaf 269631 269886 (by decide +kernel))
    (leaf 269886 270143 (by decide +kernel))) (link
    (leaf 270143 270406 (by decide +kernel))
    (leaf 270406 270671 (by decide +kernel)))) (link (link
    (leaf 270671 271056 (by decide +kernel))
    (leaf 271056 271566 (by decide +kernel))) (link
    (leaf 271566 272126 (by decide +kernel))
    (leaf 272126 272686 (by decide +kernel)))))) (link (link (link
    (leaf 272686 273246 (by decide +kernel)) (link
    (leaf 273246 273806 (by decide +kernel))
    (leaf 273806 274366 (by decide +kernel)))) (link (link
    (leaf 274366 274926 (by decide +kernel))
    (leaf 274926 275486 (by decide +kernel))) (link
    (leaf 275486 276046 (by decide +kernel))
    (leaf 276046 276606 (by decide +kernel))))) (link (link (link
    (leaf 276606 277166 (by decide +kernel))
    (leaf 277166 277726 (by decide +kernel))) (link
    (leaf 277726 278286 (by decide +kernel))
    (leaf 278286 278846 (by decide +kernel)))) (link (link
    (leaf 278846 279406 (by decide +kernel))
    (leaf 279406 279966 (by decide +kernel))) (link
    (leaf 279966 280526 (by decide +kernel))
    (leaf 280526 280859 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block6 : Segment 280859 282669 :=
  (link (link (link (link
    (leaf 280859 280876 (by decide +kernel)) (link
    (leaf 280876 280901 (by decide +kernel))
    (leaf 280901 280989 (by decide +kernel)))) (link (link
    (leaf 280989 281016 (by decide +kernel))
    (leaf 281016 281113 (by decide +kernel))) (link
    (leaf 281113 281124 (by decide +kernel))
    (leaf 281124 281147 (by decide +kernel))))) (link (link (link
    (leaf 281147 281242 (by decide +kernel))
    (leaf 281242 281261 (by decide +kernel))) (link
    (leaf 281261 281294 (by decide +kernel))
    (leaf 281294 281381 (by decide +kernel)))) (link (link
    (leaf 281381 281409 (by decide +kernel))
    (leaf 281409 281504 (by decide +kernel))) (link
    (leaf 281504 281527 (by decide +kernel))
    (leaf 281527 281629 (by decide +kernel)))))) (link (link (link
    (leaf 281629 281645 (by decide +kernel)) (link
    (leaf 281645 281679 (by decide +kernel))
    (leaf 281679 281776 (by decide +kernel)))) (link (link
    (leaf 281776 281884 (by decide +kernel))
    (leaf 281884 281902 (by decide +kernel))) (link
    (leaf 281902 282012 (by decide +kernel))
    (leaf 282012 282032 (by decide +kernel))))) (link (link (link
    (leaf 282032 282143 (by decide +kernel))
    (leaf 282143 282166 (by decide +kernel))) (link
    (leaf 282166 282276 (by decide +kernel))
    (leaf 282276 282306 (by decide +kernel)))) (link (link
    (leaf 282306 282412 (by decide +kernel))
    (leaf 282412 282452 (by decide +kernel))) (link
    (leaf 282452 282561 (by decide +kernel))
    (leaf 282561 282669 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block7 : Segment 282669 289803 :=
  (link (link (link (link
    (leaf 282669 282788 (by decide +kernel)) (link
    (leaf 282788 282817 (by decide +kernel))
    (leaf 282817 283059 (by decide +kernel)))) (link (link
    (leaf 283059 283182 (by decide +kernel))
    (leaf 283182 283304 (by decide +kernel))) (link
    (leaf 283304 283431 (by decide +kernel))
    (leaf 283431 283467 (by decide +kernel))))) (link (link (link
    (leaf 283467 283591 (by decide +kernel))
    (leaf 283591 283718 (by decide +kernel))) (link
    (leaf 283718 283845 (by decide +kernel))
    (leaf 283845 283976 (by decide +kernel)))) (link (link
    (leaf 283976 284123 (by decide +kernel))
    (leaf 284123 284337 (by decide +kernel))) (link
    (leaf 284337 284472 (by decide +kernel))
    (leaf 284472 284609 (by decide +kernel)))))) (link (link (link
    (leaf 284609 284754 (by decide +kernel)) (link
    (leaf 284754 284987 (by decide +kernel))
    (leaf 284987 285129 (by decide +kernel)))) (link (link
    (leaf 285129 285374 (by decide +kernel))
    (leaf 285374 285626 (by decide +kernel))) (link
    (leaf 285626 285883 (by decide +kernel))
    (leaf 285883 286143 (by decide +kernel))))) (link (link (link
    (leaf 286143 286408 (by decide +kernel))
    (leaf 286408 286752 (by decide +kernel))) (link
    (leaf 286752 287072 (by decide +kernel))
    (leaf 287072 287563 (by decide +kernel)))) (link (link
    (leaf 287563 288123 (by decide +kernel))
    (leaf 288123 288683 (by decide +kernel))) (link
    (leaf 288683 289243 (by decide +kernel))
    (leaf 289243 289803 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block8 : Segment 289803 298145 :=
  (link (link (link (link
    (leaf 289803 290363 (by decide +kernel)) (link
    (leaf 290363 290923 (by decide +kernel))
    (leaf 290923 291483 (by decide +kernel)))) (link (link
    (leaf 291483 292043 (by decide +kernel))
    (leaf 292043 292603 (by decide +kernel))) (link
    (leaf 292603 293163 (by decide +kernel))
    (leaf 293163 293723 (by decide +kernel))))) (link (link (link
    (leaf 293723 294283 (by decide +kernel))
    (leaf 294283 294843 (by decide +kernel))) (link
    (leaf 294843 295403 (by decide +kernel))
    (leaf 295403 295963 (by decide +kernel)))) (link (link
    (leaf 295963 296523 (by decide +kernel))
    (leaf 296523 297083 (by decide +kernel))) (link
    (leaf 297083 297373 (by decide +kernel))
    (leaf 297373 297393 (by decide +kernel)))))) (link (link (link
    (leaf 297393 297493 (by decide +kernel)) (link
    (leaf 297493 297501 (by decide +kernel))
    (leaf 297501 297520 (by decide +kernel)))) (link (link
    (leaf 297520 297549 (by decide +kernel))
    (leaf 297549 297631 (by decide +kernel))) (link
    (leaf 297631 297653 (by decide +kernel))
    (leaf 297653 297752 (by decide +kernel))))) (link (link (link
    (leaf 297752 297762 (by decide +kernel))
    (leaf 297762 297785 (by decide +kernel))) (link
    (leaf 297785 297882 (by decide +kernel))
    (leaf 297882 297898 (by decide +kernel)))) (link (link
    (leaf 297898 297928 (by decide +kernel))
    (leaf 297928 298019 (by decide +kernel))) (link
    (leaf 298019 298045 (by decide +kernel))
    (leaf 298045 298145 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block9 : Segment 298145 300741 :=
  (link (link (link (link
    (leaf 298145 298167 (by decide +kernel)) (link
    (leaf 298167 298271 (by decide +kernel))
    (leaf 298271 298290 (by decide +kernel)))) (link (link
    (leaf 298290 298396 (by decide +kernel))
    (leaf 298396 298412 (by decide +kernel))) (link
    (leaf 298412 298446 (by decide +kernel))
    (leaf 298446 298538 (by decide +kernel))))) (link (link (link
    (leaf 298538 298563 (by decide +kernel))
    (leaf 298563 298666 (by decide +kernel))) (link
    (leaf 298666 298702 (by decide +kernel))
    (leaf 298702 298798 (by decide +kernel)))) (link (link
    (leaf 298798 298832 (by decide +kernel))
    (leaf 298832 298934 (by decide +kernel))) (link
    (leaf 298934 299047 (by decide +kernel))
    (leaf 299047 299073 (by decide +kernel)))))) (link (link (link
    (leaf 299073 299183 (by decide +kernel)) (link
    (leaf 299183 299302 (by decide +kernel))
    (leaf 299302 299326 (by decide +kernel)))) (link (link
    (leaf 299326 299440 (by decide +kernel))
    (leaf 299440 299690 (by decide +kernel))) (link
    (leaf 299690 299730 (by decide +kernel))
    (leaf 299730 299839 (by decide +kernel))))) (link (link (link
    (leaf 299839 299956 (by decide +kernel))
    (leaf 299956 300081 (by decide +kernel))) (link
    (leaf 300081 300204 (by decide +kernel))
    (leaf 300204 300331 (by decide +kernel)))) (link (link
    (leaf 300331 300362 (by decide +kernel))
    (leaf 300362 300486 (by decide +kernel))) (link
    (leaf 300486 300612 (by decide +kernel))
    (leaf 300612 300741 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block10 : Segment 300741 312864 :=
  (link (link (link (link
    (leaf 300741 300876 (by decide +kernel)) (link
    (leaf 300876 301105 (by decide +kernel))
    (leaf 301105 301236 (by decide +kernel)))) (link (link
    (leaf 301236 301371 (by decide +kernel))
    (leaf 301371 301505 (by decide +kernel))) (link
    (leaf 301505 301656 (by decide +kernel))
    (leaf 301656 301886 (by decide +kernel))))) (link (link (link
    (leaf 301886 302033 (by decide +kernel))
    (leaf 302033 302282 (by decide +kernel))) (link
    (leaf 302282 302539 (by decide +kernel))
    (leaf 302539 302800 (by decide +kernel)))) (link (link
    (leaf 302800 303171 (by decide +kernel))
    (leaf 303171 303452 (by decide +kernel))) (link
    (leaf 303452 303945 (by decide +kernel))
    (leaf 303945 304464 (by decide +kernel)))))) (link (link (link
    (leaf 304464 305024 (by decide +kernel)) (link
    (leaf 305024 305584 (by decide +kernel))
    (leaf 305584 306144 (by decide +kernel)))) (link (link
    (leaf 306144 306704 (by decide +kernel))
    (leaf 306704 307264 (by decide +kernel))) (link
    (leaf 307264 307824 (by decide +kernel))
    (leaf 307824 308384 (by decide +kernel))))) (link (link (link
    (leaf 308384 308944 (by decide +kernel))
    (leaf 308944 309504 (by decide +kernel))) (link
    (leaf 309504 310064 (by decide +kernel))
    (leaf 310064 310624 (by decide +kernel)))) (link (link
    (leaf 310624 311184 (by decide +kernel))
    (leaf 311184 311744 (by decide +kernel))) (link
    (leaf 311744 312304 (by decide +kernel))
    (leaf 312304 312864 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block11 : Segment 312864 316074 :=
  (link (link (link (link
    (leaf 312864 313424 (by decide +kernel)) (link
    (leaf 313424 313890 (by decide +kernel))
    (leaf 313890 313919 (by decide +kernel)))) (link (link
    (leaf 313919 314012 (by decide +kernel))
    (leaf 314012 314036 (by decide +kernel))) (link
    (leaf 314036 314138 (by decide +kernel))
    (leaf 314138 314154 (by decide +kernel))))) (link (link (link
    (leaf 314154 314191 (by decide +kernel))
    (leaf 314191 314285 (by decide +kernel))) (link
    (leaf 314285 314394 (by decide +kernel))
    (leaf 314394 314409 (by decide +kernel)))) (link (link
    (leaf 314409 314443 (by decide +kernel))
    (leaf 314443 314536 (by decide +kernel))) (link
    (leaf 314536 314578 (by decide +kernel))
    (leaf 314578 314674 (by decide +kernel)))))) (link (link (link
    (leaf 314674 314784 (by decide +kernel)) (link
    (leaf 314784 314812 (by decide +kernel))
    (leaf 314812 314919 (by decide +kernel)))) (link (link
    (leaf 314919 314951 (by decide +kernel))
    (leaf 314951 315062 (by decide +kernel))) (link
    (leaf 315062 315173 (by decide +kernel))
    (leaf 315173 315203 (by decide +kernel))))) (link (link (link
    (leaf 315203 315312 (by decide +kernel))
    (leaf 315312 315431 (by decide +kernel))) (link
    (leaf 315431 315475 (by decide +kernel))
    (leaf 315475 315582 (by decide +kernel)))) (link (link
    (leaf 315582 315699 (by decide +kernel))
    (leaf 315699 315823 (by decide +kernel))) (link
    (leaf 315823 315949 (by decide +kernel))
    (leaf 315949 316074 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block12 : Segment 316074 326930 :=
  (link (link (link (link
    (leaf 316074 316329 (by decide +kernel)) (link
    (leaf 316329 316458 (by decide +kernel))
    (leaf 316458 316586 (by decide +kernel)))) (link (link
    (leaf 316586 316720 (by decide +kernel))
    (leaf 316720 316851 (by decide +kernel))) (link
    (leaf 316851 316986 (by decide +kernel))
    (leaf 316986 317126 (by decide +kernel))))) (link (link (link
    (leaf 317126 317361 (by decide +kernel))
    (leaf 317361 317502 (by decide +kernel))) (link
    (leaf 317502 317708 (by decide +kernel))
    (leaf 317708 317891 (by decide +kernel)))) (link (link
    (leaf 317891 318142 (by decide +kernel))
    (leaf 318142 318399 (by decide +kernel))) (link
    (leaf 318399 318658 (by decide +kernel))
    (leaf 318658 318928 (by decide +kernel)))))) (link (link (link
    (leaf 318928 319303 (by decide +kernel)) (link
    (leaf 319303 319696 (by decide +kernel))
    (leaf 319696 320210 (by decide +kernel)))) (link (link
    (leaf 320210 320770 (by decide +kernel))
    (leaf 320770 321330 (by decide +kernel))) (link
    (leaf 321330 321890 (by decide +kernel))
    (leaf 321890 322450 (by decide +kernel))))) (link (link (link
    (leaf 322450 323010 (by decide +kernel))
    (leaf 323010 323570 (by decide +kernel))) (link
    (leaf 323570 324130 (by decide +kernel))
    (leaf 324130 324690 (by decide +kernel)))) (link (link
    (leaf 324690 325250 (by decide +kernel))
    (leaf 325250 325810 (by decide +kernel))) (link
    (leaf 325810 326370 (by decide +kernel))
    (leaf 326370 326930 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block13 : Segment 326930 331971 :=
  (link (link (link (link
    (leaf 326930 327490 (by decide +kernel)) (link
    (leaf 327490 328050 (by decide +kernel))
    (leaf 328050 328610 (by decide +kernel)))) (link (link
    (leaf 328610 329170 (by decide +kernel))
    (leaf 329170 329730 (by decide +kernel))) (link
    (leaf 329730 330290 (by decide +kernel))
    (leaf 330290 330401 (by decide +kernel))))) (link (link (link
    (leaf 330401 330427 (by decide +kernel))
    (leaf 330427 330525 (by decide +kernel))) (link
    (leaf 330525 330549 (by decide +kernel))
    (leaf 330549 330651 (by decide +kernel)))) (link (link
    (leaf 330651 330668 (by decide +kernel))
    (leaf 330668 330777 (by decide +kernel))) (link
    (leaf 330777 330790 (by decide +kernel))
    (leaf 330790 330821 (by decide +kernel)))))) (link (link (link
    (leaf 330821 330921 (by decide +kernel)) (link
    (leaf 330921 331035 (by decide +kernel))
    (leaf 331035 331050 (by decide +kernel)))) (link (link
    (leaf 331050 331088 (by decide +kernel))
    (leaf 331088 331182 (by decide +kernel))) (link
    (leaf 331182 331294 (by decide +kernel))
    (leaf 331294 331321 (by decide +kernel))))) (link (link (link
    (leaf 331321 331429 (by decide +kernel))
    (leaf 331429 331463 (by decide +kernel))) (link
    (leaf 331463 331564 (by decide +kernel))
    (leaf 331564 331601 (by decide +kernel)))) (link (link
    (leaf 331601 331708 (by decide +kernel))
    (leaf 331708 331821 (by decide +kernel))) (link
    (leaf 331821 331939 (by decide +kernel))
    (leaf 331939 331971 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block14 : Segment 331971 340942 :=
  (link (link (link (link
    (leaf 331971 332091 (by decide +kernel)) (link
    (leaf 332091 332212 (by decide +kernel))
    (leaf 332212 332334 (by decide +kernel)))) (link (link
    (leaf 332334 332460 (by decide +kernel))
    (leaf 332460 332589 (by decide +kernel))) (link
    (leaf 332589 332716 (by decide +kernel))
    (leaf 332716 332972 (by decide +kernel))))) (link (link (link
    (leaf 332972 333103 (by decide +kernel))
    (leaf 333103 333233 (by decide +kernel))) (link
    (leaf 333233 333368 (by decide +kernel))
    (leaf 333368 333500 (by decide +kernel)))) (link (link
    (leaf 333500 333651 (by decide +kernel))
    (leaf 333651 333880 (by decide +kernel))) (link
    (leaf 333880 334019 (by decide +kernel))
    (leaf 334019 334263 (by decide +kernel)))))) (link (link (link
    (leaf 334263 334416 (by decide +kernel)) (link
    (leaf 334416 334664 (by decide +kernel))
    (leaf 334664 334925 (by decide +kernel)))) (link (link
    (leaf 334925 335293 (by decide +kernel))
    (leaf 335293 335559 (by decide +kernel))) (link
    (leaf 335559 335950 (by decide +kernel))
    (leaf 335950 336462 (by decide +kernel))))) (link (link (link
    (leaf 336462 337022 (by decide +kernel))
    (leaf 337022 337582 (by decide +kernel))) (link
    (leaf 337582 338142 (by decide +kernel))
    (leaf 338142 338702 (by decide +kernel)))) (link (link
    (leaf 338702 339262 (by decide +kernel))
    (leaf 339262 339822 (by decide +kernel))) (link
    (leaf 339822 340382 (by decide +kernel))
    (leaf 340382 340942 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block15 : Segment 340942 348456 :=
  (link (link (link (link
    (leaf 340942 341502 (by decide +kernel)) (link
    (leaf 341502 342062 (by decide +kernel))
    (leaf 342062 342622 (by decide +kernel)))) (link (link
    (leaf 342622 343182 (by decide +kernel))
    (leaf 343182 343742 (by decide +kernel))) (link
    (leaf 343742 344302 (by decide +kernel))
    (leaf 344302 344862 (by decide +kernel))))) (link (link (link
    (leaf 344862 345422 (by decide +kernel))
    (leaf 345422 345982 (by decide +kernel))) (link
    (leaf 345982 346542 (by decide +kernel))
    (leaf 346542 346915 (by decide +kernel)))) (link (link
    (leaf 346915 346947 (by decide +kernel))
    (leaf 346947 347042 (by decide +kernel))) (link
    (leaf 347042 347080 (by decide +kernel))
    (leaf 347080 347173 (by decide +kernel)))))) (link (link (link
    (leaf 347173 347206 (by decide +kernel)) (link
    (leaf 347206 347303 (by decide +kernel))
    (leaf 347303 347419 (by decide +kernel)))) (link (link
    (leaf 347419 347438 (by decide +kernel))
    (leaf 347438 347550 (by decide +kernel))) (link
    (leaf 347550 347583 (by decide +kernel))
    (leaf 347583 347687 (by decide +kernel))))) (link (link (link
    (leaf 347687 347736 (by decide +kernel))
    (leaf 347736 347833 (by decide +kernel))) (link
    (leaf 347833 347949 (by decide +kernel))
    (leaf 347949 348066 (by decide +kernel)))) (link (link
    (leaf 348066 348099 (by decide +kernel))
    (leaf 348099 348214 (by decide +kernel))) (link
    (leaf 348214 348334 (by decide +kernel))
    (leaf 348334 348456 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16 : Segment 348456 358185 :=
  (link (link (link (link
    (leaf 348456 348580 (by decide +kernel)) (link
    (leaf 348580 348627 (by decide +kernel))
    (leaf 348627 348741 (by decide +kernel)))) (link (link
    (leaf 348741 348871 (by decide +kernel))
    (leaf 348871 349002 (by decide +kernel))) (link
    (leaf 349002 349211 (by decide +kernel))
    (leaf 349211 349355 (by decide +kernel))))) (link (link (link
    (leaf 349355 349616 (by decide +kernel))
    (leaf 349616 349752 (by decide +kernel))) (link
    (leaf 349752 349887 (by decide +kernel))
    (leaf 349887 350128 (by decide +kernel)))) (link (link
    (leaf 350128 350267 (by decide +kernel))
    (leaf 350267 350429 (by decide +kernel))) (link
    (leaf 350429 350658 (by decide +kernel))
    (leaf 350658 350911 (by decide +kernel)))))) (link (link (link
    (leaf 350911 351170 (by decide +kernel)) (link
    (leaf 351170 351435 (by decide +kernel))
    (leaf 351435 351809 (by decide +kernel)))) (link (link
    (leaf 351809 352192 (by decide +kernel))
    (leaf 352192 352585 (by decide +kernel))) (link
    (leaf 352585 353145 (by decide +kernel))
    (leaf 353145 353705 (by decide +kernel))))) (link (link (link
    (leaf 353705 354265 (by decide +kernel))
    (leaf 354265 354825 (by decide +kernel))) (link
    (leaf 354825 355385 (by decide +kernel))
    (leaf 355385 355945 (by decide +kernel)))) (link (link
    (leaf 355945 356505 (by decide +kernel))
    (leaf 356505 357065 (by decide +kernel))) (link
    (leaf 357065 357625 (by decide +kernel))
    (leaf 357625 358185 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block17 : Segment 358185 365135 :=
  (link (link (link (link
    (leaf 358185 358745 (by decide +kernel)) (link
    (leaf 358745 359305 (by decide +kernel))
    (leaf 359305 359865 (by decide +kernel)))) (link (link
    (leaf 359865 360425 (by decide +kernel))
    (leaf 360425 360985 (by decide +kernel))) (link
    (leaf 360985 361545 (by decide +kernel))
    (leaf 361545 362105 (by decide +kernel))))) (link (link (link
    (leaf 362105 362665 (by decide +kernel))
    (leaf 362665 363225 (by decide +kernel))) (link
    (leaf 363225 363434 (by decide +kernel))
    (leaf 363434 363547 (by decide +kernel)))) (link (link
    (leaf 363547 363560 (by decide +kernel))
    (leaf 363560 363674 (by decide +kernel))) (link
    (leaf 363674 363694 (by decide +kernel))
    (leaf 363694 363807 (by decide +kernel)))))) (link (link (link
    (leaf 363807 363836 (by decide +kernel)) (link
    (leaf 363836 363941 (by decide +kernel))
    (leaf 363941 363976 (by decide +kernel)))) (link (link
    (leaf 363976 364074 (by decide +kernel))
    (leaf 364074 364190 (by decide +kernel))) (link
    (leaf 364190 364228 (by decide +kernel))
    (leaf 364228 364334 (by decide +kernel))))) (link (link (link
    (leaf 364334 364450 (by decide +kernel))
    (leaf 364450 364486 (by decide +kernel))) (link
    (leaf 364486 364605 (by decide +kernel))
    (leaf 364605 364723 (by decide +kernel)))) (link (link
    (leaf 364723 364842 (by decide +kernel))
    (leaf 364842 364965 (by decide +kernel))) (link
    (leaf 364965 365095 (by decide +kernel))
    (leaf 365095 365135 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block18 : Segment 365135 376646 :=
  (link (link (link (link
    (leaf 365135 365267 (by decide +kernel)) (link
    (leaf 365267 365480 (by decide +kernel))
    (leaf 365480 365610 (by decide +kernel)))) (link (link
    (leaf 365610 365741 (by decide +kernel))
    (leaf 365741 365876 (by decide +kernel))) (link
    (leaf 365876 366009 (by decide +kernel))
    (leaf 366009 366280 (by decide +kernel))))) (link (link (link
    (leaf 366280 366515 (by decide +kernel))
    (leaf 366515 366657 (by decide +kernel))) (link
    (leaf 366657 366905 (by decide +kernel))
    (leaf 366905 367158 (by decide +kernel)))) (link (link
    (leaf 367158 367415 (by decide +kernel))
    (leaf 367415 367680 (by decide +kernel))) (link
    (leaf 367680 367949 (by decide +kernel))
    (leaf 367949 368330 (by decide +kernel)))))) (link (link (link
    (leaf 368330 368835 (by decide +kernel)) (link
    (leaf 368835 369366 (by decide +kernel))
    (leaf 369366 369926 (by decide +kernel)))) (link (link
    (leaf 369926 370486 (by decide +kernel))
    (leaf 370486 371046 (by decide +kernel))) (link
    (leaf 371046 371606 (by decide +kernel))
    (leaf 371606 372166 (by decide +kernel))))) (link (link (link
    (leaf 372166 372726 (by decide +kernel))
    (leaf 372726 373286 (by decide +kernel))) (link
    (leaf 373286 373846 (by decide +kernel))
    (leaf 373846 374406 (by decide +kernel)))) (link (link
    (leaf 374406 374966 (by decide +kernel))
    (leaf 374966 375526 (by decide +kernel))) (link
    (leaf 375526 376086 (by decide +kernel))
    (leaf 376086 376646 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block19 : Segment 376646 383290 :=
  (link (link (link (link
    (leaf 376646 377206 (by decide +kernel)) (link
    (leaf 377206 377766 (by decide +kernel))
    (leaf 377766 378326 (by decide +kernel)))) (link (link
    (leaf 378326 378886 (by decide +kernel))
    (leaf 378886 379446 (by decide +kernel))) (link
    (leaf 379446 379943 (by decide +kernel))
    (leaf 379943 380058 (by decide +kernel))))) (link (link (link
    (leaf 380058 380092 (by decide +kernel))
    (leaf 380092 380198 (by decide +kernel))) (link
    (leaf 380198 380302 (by decide +kernel))
    (leaf 380302 380344 (by decide +kernel)))) (link (link
    (leaf 380344 380459 (by decide +kernel))
    (leaf 380459 380577 (by decide +kernel))) (link
    (leaf 380577 380622 (by decide +kernel))
    (leaf 380622 380728 (by decide +kernel)))))) (link (link (link
    (leaf 380728 380853 (by decide +kernel)) (link
    (leaf 380853 380977 (by decide +kernel))
    (leaf 380977 381101 (by decide +kernel)))) (link (link
    (leaf 381101 381233 (by decide +kernel))
    (leaf 381233 381362 (by decide +kernel))) (link
    (leaf 381362 381492 (by decide +kernel))
    (leaf 381492 381629 (by decide +kernel))))) (link (link (link
    (leaf 381629 381764 (by decide +kernel))
    (leaf 381764 381989 (by decide +kernel))) (link
    (leaf 381989 382131 (by decide +kernel))
    (leaf 382131 382274 (by decide +kernel)))) (link (link
    (leaf 382274 382516 (by decide +kernel))
    (leaf 382516 382667 (by decide +kernel))) (link
    (leaf 382667 383036 (by decide +kernel))
    (leaf 383036 383290 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block20 : Segment 383290 396747 :=
  (link (link (link (link
    (leaf 383290 383550 (by decide +kernel)) (link
    (leaf 383550 383817 (by decide +kernel))
    (leaf 383817 384194 (by decide +kernel)))) (link (link
    (leaf 384194 384582 (by decide +kernel))
    (leaf 384582 385091 (by decide +kernel))) (link
    (leaf 385091 385651 (by decide +kernel))
    (leaf 385651 386211 (by decide +kernel))))) (link (link (link
    (leaf 386211 386771 (by decide +kernel))
    (leaf 386771 387331 (by decide +kernel))) (link
    (leaf 387331 387891 (by decide +kernel))
    (leaf 387891 388451 (by decide +kernel)))) (link (link
    (leaf 388451 389011 (by decide +kernel))
    (leaf 389011 389571 (by decide +kernel))) (link
    (leaf 389571 390131 (by decide +kernel))
    (leaf 390131 390691 (by decide +kernel)))))) (link (link (link
    (leaf 390691 391251 (by decide +kernel)) (link
    (leaf 391251 391811 (by decide +kernel))
    (leaf 391811 392371 (by decide +kernel)))) (link (link
    (leaf 392371 392931 (by decide +kernel))
    (leaf 392931 393491 (by decide +kernel))) (link
    (leaf 393491 394051 (by decide +kernel))
    (leaf 394051 394611 (by decide +kernel))))) (link (link (link
    (leaf 394611 395171 (by decide +kernel))
    (leaf 395171 395731 (by decide +kernel))) (link
    (leaf 395731 396291 (by decide +kernel))
    (leaf 396291 396459 (by decide +kernel)))) (link (link
    (leaf 396459 396574 (by decide +kernel))
    (leaf 396574 396600 (by decide +kernel))) (link
    (leaf 396600 396708 (by decide +kernel))
    (leaf 396708 396747 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block21 : Segment 396747 403593 :=
  (link (link (link (link
    (leaf 396747 396847 (by decide +kernel)) (link
    (leaf 396847 396965 (by decide +kernel))
    (leaf 396965 397009 (by decide +kernel)))) (link (link
    (leaf 397009 397111 (by decide +kernel))
    (leaf 397111 397229 (by decide +kernel))) (link
    (leaf 397229 397350 (by decide +kernel))
    (leaf 397350 397476 (by decide +kernel))))) (link (link (link
    (leaf 397476 397604 (by decide +kernel))
    (leaf 397604 397643 (by decide +kernel))) (link
    (leaf 397643 397771 (by decide +kernel))
    (leaf 397771 397889 (by decide +kernel)))) (link (link
    (leaf 397889 398021 (by decide +kernel))
    (leaf 398021 398153 (by decide +kernel))) (link
    (leaf 398153 398377 (by decide +kernel))
    (leaf 398377 398509 (by decide +kernel)))))) (link (link (link
    (leaf 398509 398646 (by decide +kernel)) (link
    (leaf 398646 398786 (by decide +kernel))
    (leaf 398786 399026 (by decide +kernel)))) (link (link
    (leaf 399026 399167 (by decide +kernel))
    (leaf 399167 399542 (by decide +kernel))) (link
    (leaf 399542 399796 (by decide +kernel))
    (leaf 399796 399955 (by decide +kernel))))) (link (link (link
    (leaf 399955 400312 (by decide +kernel))
    (leaf 400312 400579 (by decide +kernel))) (link
    (leaf 400579 400961 (by decide +kernel))
    (leaf 400961 401353 (by decide +kernel)))) (link (link
    (leaf 401353 401913 (by decide +kernel))
    (leaf 401913 402473 (by decide +kernel))) (link
    (leaf 402473 403033 (by decide +kernel))
    (leaf 403033 403593 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block22 : Segment 403593 414765 :=
  (link (link (link (link
    (leaf 403593 404153 (by decide +kernel)) (link
    (leaf 404153 404713 (by decide +kernel))
    (leaf 404713 405273 (by decide +kernel)))) (link (link
    (leaf 405273 405833 (by decide +kernel))
    (leaf 405833 406393 (by decide +kernel))) (link
    (leaf 406393 406953 (by decide +kernel))
    (leaf 406953 407513 (by decide +kernel))))) (link (link (link
    (leaf 407513 408073 (by decide +kernel))
    (leaf 408073 408633 (by decide +kernel))) (link
    (leaf 408633 409193 (by decide +kernel))
    (leaf 409193 409753 (by decide +kernel)))) (link (link
    (leaf 409753 410313 (by decide +kernel))
    (leaf 410313 410873 (by decide +kernel))) (link
    (leaf 410873 411433 (by decide +kernel))
    (leaf 411433 411993 (by decide +kernel)))))) (link (link (link
    (leaf 411993 412553 (by decide +kernel)) (link
    (leaf 412553 412988 (by decide +kernel))
    (leaf 412988 413098 (by decide +kernel)))) (link (link
    (leaf 413098 413220 (by decide +kernel))
    (leaf 413220 413267 (by decide +kernel))) (link
    (leaf 413267 413442 (by decide +kernel))
    (leaf 413442 413509 (by decide +kernel))))) (link (link (link
    (leaf 413509 413633 (by decide +kernel))
    (leaf 413633 413766 (by decide +kernel))) (link
    (leaf 413766 413900 (by decide +kernel))
    (leaf 413900 414116 (by decide +kernel)))) (link (link
    (leaf 414116 414256 (by decide +kernel))
    (leaf 414256 414390 (by decide +kernel))) (link
    (leaf 414390 414534 (by decide +kernel))
    (leaf 414534 414765 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block23 : Segment 414765 429238 :=
  (link (link (link (link
    (leaf 414765 414910 (by decide +kernel)) (link
    (leaf 414910 415151 (by decide +kernel))
    (leaf 415151 415311 (by decide +kernel)))) (link (link
    (leaf 415311 415558 (by decide +kernel))
    (leaf 415558 415820 (by decide +kernel))) (link
    (leaf 415820 416312 (by decide +kernel))
    (leaf 416312 416584 (by decide +kernel))))) (link (link (link
    (leaf 416584 416975 (by decide +kernel))
    (leaf 416975 417478 (by decide +kernel))) (link
    (leaf 417478 418038 (by decide +kernel))
    (leaf 418038 418598 (by decide +kernel)))) (link (link
    (leaf 418598 419158 (by decide +kernel))
    (leaf 419158 419718 (by decide +kernel))) (link
    (leaf 419718 420278 (by decide +kernel))
    (leaf 420278 420838 (by decide +kernel)))))) (link (link (link
    (leaf 420838 421398 (by decide +kernel)) (link
    (leaf 421398 421958 (by decide +kernel))
    (leaf 421958 422518 (by decide +kernel)))) (link (link
    (leaf 422518 423078 (by decide +kernel))
    (leaf 423078 423638 (by decide +kernel))) (link
    (leaf 423638 424198 (by decide +kernel))
    (leaf 424198 424758 (by decide +kernel))))) (link (link (link
    (leaf 424758 425318 (by decide +kernel))
    (leaf 425318 425878 (by decide +kernel))) (link
    (leaf 425878 426438 (by decide +kernel))
    (leaf 426438 426998 (by decide +kernel)))) (link (link
    (leaf 426998 427558 (by decide +kernel))
    (leaf 427558 428118 (by decide +kernel))) (link
    (leaf 428118 428678 (by decide +kernel))
    (leaf 428678 429238 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block24 : Segment 429238 438043 :=
  (link (link (link (link
    (leaf 429238 429499 (by decide +kernel)) (link
    (leaf 429499 429614 (by decide +kernel))
    (leaf 429614 429737 (by decide +kernel)))) (link (link
    (leaf 429737 429861 (by decide +kernel))
    (leaf 429861 429906 (by decide +kernel))) (link
    (leaf 429906 430114 (by decide +kernel))
    (leaf 430114 430160 (by decide +kernel))))) (link (link (link
    (leaf 430160 430372 (by decide +kernel))
    (leaf 430372 430502 (by decide +kernel))) (link
    (leaf 430502 430636 (by decide +kernel))
    (leaf 430636 430773 (by decide +kernel)))) (link (link
    (leaf 430773 430910 (by decide +kernel))
    (leaf 430910 431050 (by decide +kernel))) (link
    (leaf 431050 431283 (by decide +kernel))
    (leaf 431283 431429 (by decide +kernel)))))) (link (link (link
    (leaf 431429 431673 (by decide +kernel)) (link
    (leaf 431673 431925 (by decide +kernel))
    (leaf 431925 432179 (by decide +kernel)))) (link (link
    (leaf 432179 432441 (by decide +kernel))
    (leaf 432441 432833 (by decide +kernel))) (link
    (leaf 432833 433215 (by decide +kernel))
    (leaf 433215 433606 (by decide +kernel))))) (link (link (link
    (leaf 433606 434123 (by decide +kernel))
    (leaf 434123 434683 (by decide +kernel))) (link
    (leaf 434683 435243 (by decide +kernel))
    (leaf 435243 435803 (by decide +kernel)))) (link (link
    (leaf 435803 436363 (by decide +kernel))
    (leaf 436363 436923 (by decide +kernel))) (link
    (leaf 436923 437483 (by decide +kernel))
    (leaf 437483 438043 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block25 : Segment 438043 448830 :=
  (link (link (link (link
    (leaf 438043 438603 (by decide +kernel)) (link
    (leaf 438603 439163 (by decide +kernel))
    (leaf 439163 439723 (by decide +kernel)))) (link (link
    (leaf 439723 440283 (by decide +kernel))
    (leaf 440283 440843 (by decide +kernel))) (link
    (leaf 440843 441403 (by decide +kernel))
    (leaf 441403 441963 (by decide +kernel))))) (link (link (link
    (leaf 441963 442523 (by decide +kernel))
    (leaf 442523 443083 (by decide +kernel))) (link
    (leaf 443083 443643 (by decide +kernel))
    (leaf 443643 444203 (by decide +kernel)))) (link (link
    (leaf 444203 444763 (by decide +kernel))
    (leaf 444763 445323 (by decide +kernel))) (link
    (leaf 445323 445883 (by decide +kernel))
    (leaf 445883 446016 (by decide +kernel)))))) (link (link (link
    (leaf 446016 446142 (by decide +kernel)) (link
    (leaf 446142 446264 (by decide +kernel))
    (leaf 446264 446395 (by decide +kernel)))) (link (link
    (leaf 446395 446525 (by decide +kernel))
    (leaf 446525 446666 (by decide +kernel))) (link
    (leaf 446666 446885 (by decide +kernel))
    (leaf 446885 447025 (by decide +kernel))))) (link (link (link
    (leaf 447025 447174 (by decide +kernel))
    (leaf 447174 447409 (by decide +kernel))) (link
    (leaf 447409 447557 (by decide +kernel))
    (leaf 447557 447800 (by decide +kernel)))) (link (link
    (leaf 447800 448050 (by decide +kernel))
    (leaf 448050 448306 (by decide +kernel))) (link
    (leaf 448306 448565 (by decide +kernel))
    (leaf 448565 448830 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block26 : Segment 448830 463285 :=
  (link (link (link (link
    (leaf 448830 449209 (by decide +kernel)) (link
    (leaf 449209 449726 (by decide +kernel))
    (leaf 449726 450239 (by decide +kernel)))) (link (link
    (leaf 450239 450799 (by decide +kernel))
    (leaf 450799 451359 (by decide +kernel))) (link
    (leaf 451359 451919 (by decide +kernel))
    (leaf 451919 452479 (by decide +kernel))))) (link (link (link
    (leaf 452479 453039 (by decide +kernel))
    (leaf 453039 453599 (by decide +kernel))) (link
    (leaf 453599 454159 (by decide +kernel))
    (leaf 454159 454719 (by decide +kernel)))) (link (link
    (leaf 454719 455279 (by decide +kernel))
    (leaf 455279 455839 (by decide +kernel))) (link
    (leaf 455839 456399 (by decide +kernel))
    (leaf 456399 456959 (by decide +kernel)))))) (link (link (link
    (leaf 456959 457519 (by decide +kernel)) (link
    (leaf 457519 458079 (by decide +kernel))
    (leaf 458079 458639 (by decide +kernel)))) (link (link
    (leaf 458639 459199 (by decide +kernel))
    (leaf 459199 459759 (by decide +kernel))) (link
    (leaf 459759 460319 (by decide +kernel))
    (leaf 460319 460879 (by decide +kernel))))) (link (link (link
    (leaf 460879 461439 (by decide +kernel))
    (leaf 461439 461999 (by decide +kernel))) (link
    (leaf 461999 462559 (by decide +kernel))
    (leaf 462559 462662 (by decide +kernel)))) (link (link
    (leaf 462662 462797 (by decide +kernel))
    (leaf 462797 463013 (by decide +kernel))) (link
    (leaf 463013 463146 (by decide +kernel))
    (leaf 463146 463285 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block27 : Segment 463285 477057 :=
  (link (link (link (link
    (leaf 463285 463433 (by decide +kernel)) (link
    (leaf 463433 463667 (by decide +kernel))
    (leaf 463667 463823 (by decide +kernel)))) (link (link
    (leaf 463823 464062 (by decide +kernel))
    (leaf 464062 464305 (by decide +kernel))) (link
    (leaf 464305 464563 (by decide +kernel))
    (leaf 464563 464822 (by decide +kernel))))) (link (link (link
    (leaf 464822 465087 (by decide +kernel))
    (leaf 465087 465467 (by decide +kernel))) (link
    (leaf 465467 465857 (by decide +kernel))
    (leaf 465857 466417 (by decide +kernel)))) (link (link
    (leaf 466417 466977 (by decide +kernel))
    (leaf 466977 467537 (by decide +kernel))) (link
    (leaf 467537 468097 (by decide +kernel))
    (leaf 468097 468657 (by decide +kernel)))))) (link (link (link
    (leaf 468657 469217 (by decide +kernel)) (link
    (leaf 469217 469777 (by decide +kernel))
    (leaf 469777 470337 (by decide +kernel)))) (link (link
    (leaf 470337 470897 (by decide +kernel))
    (leaf 470897 471457 (by decide +kernel))) (link
    (leaf 471457 472017 (by decide +kernel))
    (leaf 472017 472577 (by decide +kernel))))) (link (link (link
    (leaf 472577 473137 (by decide +kernel))
    (leaf 473137 473697 (by decide +kernel))) (link
    (leaf 473697 474257 (by decide +kernel))
    (leaf 474257 474817 (by decide +kernel)))) (link (link
    (leaf 474817 475377 (by decide +kernel))
    (leaf 475377 475937 (by decide +kernel))) (link
    (leaf 475937 476497 (by decide +kernel))
    (leaf 476497 477057 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block28 : Segment 477057 490216 :=
  (link (link (link (link
    (leaf 477057 477617 (by decide +kernel)) (link
    (leaf 477617 478177 (by decide +kernel))
    (leaf 478177 478737 (by decide +kernel)))) (link (link
    (leaf 478737 479136 (by decide +kernel))
    (leaf 479136 479277 (by decide +kernel))) (link
    (leaf 479277 479417 (by decide +kernel))
    (leaf 479417 479658 (by decide +kernel))))) (link (link (link
    (leaf 479658 479804 (by decide +kernel))
    (leaf 479804 480054 (by decide +kernel))) (link
    (leaf 480054 480305 (by decide +kernel))
    (leaf 480305 480561 (by decide +kernel)))) (link (link
    (leaf 480561 480825 (by decide +kernel))
    (leaf 480825 481094 (by decide +kernel))) (link
    (leaf 481094 481470 (by decide +kernel))
    (leaf 481470 481862 (by decide +kernel)))))) (link (link (link
    (leaf 481862 482376 (by decide +kernel)) (link
    (leaf 482376 482936 (by decide +kernel))
    (leaf 482936 483496 (by decide +kernel)))) (link (link
    (leaf 483496 484056 (by decide +kernel))
    (leaf 484056 484616 (by decide +kernel))) (link
    (leaf 484616 485176 (by decide +kernel))
    (leaf 485176 485736 (by decide +kernel))))) (link (link (link
    (leaf 485736 486296 (by decide +kernel))
    (leaf 486296 486856 (by decide +kernel))) (link
    (leaf 486856 487416 (by decide +kernel))
    (leaf 487416 487976 (by decide +kernel)))) (link (link
    (leaf 487976 488536 (by decide +kernel))
    (leaf 488536 489096 (by decide +kernel))) (link
    (leaf 489096 489656 (by decide +kernel))
    (leaf 489656 490216 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block29 : Segment 490216 503113 :=
  (link (link (link (link
    (leaf 490216 490776 (by decide +kernel)) (link
    (leaf 490776 491336 (by decide +kernel))
    (leaf 491336 491896 (by decide +kernel)))) (link (link
    (leaf 491896 492456 (by decide +kernel))
    (leaf 492456 493016 (by decide +kernel))) (link
    (leaf 493016 493576 (by decide +kernel))
    (leaf 493576 494136 (by decide +kernel))))) (link (link (link
    (leaf 494136 494696 (by decide +kernel))
    (leaf 494696 495256 (by decide +kernel))) (link
    (leaf 495256 495653 (by decide +kernel))
    (leaf 495653 495791 (by decide +kernel)))) (link (link
    (leaf 495791 495927 (by decide +kernel))
    (leaf 495927 496167 (by decide +kernel))) (link
    (leaf 496167 496312 (by decide +kernel))
    (leaf 496312 496555 (by decide +kernel)))))) (link (link (link
    (leaf 496555 496714 (by decide +kernel)) (link
    (leaf 496714 496961 (by decide +kernel))
    (leaf 496961 497221 (by decide +kernel)))) (link (link
    (leaf 497221 497478 (by decide +kernel))
    (leaf 497478 497848 (by decide +kernel))) (link
    (leaf 497848 498232 (by decide +kernel))
    (leaf 498232 498633 (by decide +kernel))))) (link (link (link
    (leaf 498633 499193 (by decide +kernel))
    (leaf 499193 499753 (by decide +kernel))) (link
    (leaf 499753 500313 (by decide +kernel))
    (leaf 500313 500873 (by decide +kernel)))) (link (link
    (leaf 500873 501433 (by decide +kernel))
    (leaf 501433 501993 (by decide +kernel))) (link
    (leaf 501993 502553 (by decide +kernel))
    (leaf 502553 503113 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block30 : Segment 503113 517870 :=
  (link (link (link (link
    (leaf 503113 503673 (by decide +kernel)) (link
    (leaf 503673 504233 (by decide +kernel))
    (leaf 504233 504793 (by decide +kernel)))) (link (link
    (leaf 504793 505353 (by decide +kernel))
    (leaf 505353 505913 (by decide +kernel))) (link
    (leaf 505913 506473 (by decide +kernel))
    (leaf 506473 507033 (by decide +kernel))))) (link (link (link
    (leaf 507033 507593 (by decide +kernel))
    (leaf 507593 508153 (by decide +kernel))) (link
    (leaf 508153 508713 (by decide +kernel))
    (leaf 508713 509273 (by decide +kernel)))) (link (link
    (leaf 509273 509833 (by decide +kernel))
    (leaf 509833 510393 (by decide +kernel))) (link
    (leaf 510393 510953 (by decide +kernel))
    (leaf 510953 511513 (by decide +kernel)))))) (link (link (link
    (leaf 511513 512073 (by decide +kernel)) (link
    (leaf 512073 512308 (by decide +kernel))
    (leaf 512308 512562 (by decide +kernel)))) (link (link
    (leaf 512562 512820 (by decide +kernel))
    (leaf 512820 513078 (by decide +kernel))) (link
    (leaf 513078 513346 (by decide +kernel))
    (leaf 513346 513719 (by decide +kernel))))) (link (link (link
    (leaf 513719 514105 (by decide +kernel))
    (leaf 514105 514510 (by decide +kernel))) (link
    (leaf 514510 515070 (by decide +kernel))
    (leaf 515070 515630 (by decide +kernel)))) (link (link
    (leaf 515630 516190 (by decide +kernel))
    (leaf 516190 516750 (by decide +kernel))) (link
    (leaf 516750 517310 (by decide +kernel))
    (leaf 517310 517870 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block31 : Segment 517870 532511 :=
  (link (link (link (link
    (leaf 517870 518430 (by decide +kernel)) (link
    (leaf 518430 518990 (by decide +kernel))
    (leaf 518990 519550 (by decide +kernel)))) (link (link
    (leaf 519550 520110 (by decide +kernel))
    (leaf 520110 520670 (by decide +kernel))) (link
    (leaf 520670 521230 (by decide +kernel))
    (leaf 521230 521790 (by decide +kernel))))) (link (link (link
    (leaf 521790 522350 (by decide +kernel))
    (leaf 522350 522910 (by decide +kernel))) (link
    (leaf 522910 523470 (by decide +kernel))
    (leaf 523470 524030 (by decide +kernel)))) (link (link
    (leaf 524030 524590 (by decide +kernel))
    (leaf 524590 525150 (by decide +kernel))) (link
    (leaf 525150 525710 (by decide +kernel))
    (leaf 525710 526270 (by decide +kernel)))))) (link (link (link
    (leaf 526270 526830 (by decide +kernel)) (link
    (leaf 526830 527390 (by decide +kernel))
    (leaf 527390 527950 (by decide +kernel)))) (link (link
    (leaf 527950 528510 (by decide +kernel))
    (leaf 528510 528695 (by decide +kernel))) (link
    (leaf 528695 528945 (by decide +kernel))
    (leaf 528945 529202 (by decide +kernel))))) (link (link (link
    (leaf 529202 529460 (by decide +kernel))
    (leaf 529460 529725 (by decide +kernel))) (link
    (leaf 529725 530098 (by decide +kernel))
    (leaf 530098 530484 (by decide +kernel)))) (link (link
    (leaf 530484 530875 (by decide +kernel))
    (leaf 530875 531391 (by decide +kernel))) (link
    (leaf 531391 531951 (by decide +kernel))
    (leaf 531951 532511 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block32 : Segment 532511 547955 :=
  (link (link (link (link
    (leaf 532511 533071 (by decide +kernel)) (link
    (leaf 533071 533631 (by decide +kernel))
    (leaf 533631 534191 (by decide +kernel)))) (link (link
    (leaf 534191 534751 (by decide +kernel))
    (leaf 534751 535311 (by decide +kernel))) (link
    (leaf 535311 535871 (by decide +kernel))
    (leaf 535871 536431 (by decide +kernel))))) (link (link (link
    (leaf 536431 536991 (by decide +kernel))
    (leaf 536991 537551 (by decide +kernel))) (link
    (leaf 537551 538111 (by decide +kernel))
    (leaf 538111 538671 (by decide +kernel)))) (link (link
    (leaf 538671 539231 (by decide +kernel))
    (leaf 539231 539791 (by decide +kernel))) (link
    (leaf 539791 540351 (by decide +kernel))
    (leaf 540351 540911 (by decide +kernel)))))) (link (link (link
    (leaf 540911 541471 (by decide +kernel)) (link
    (leaf 541471 542031 (by decide +kernel))
    (leaf 542031 542591 (by decide +kernel)))) (link (link
    (leaf 542591 543151 (by decide +kernel))
    (leaf 543151 543711 (by decide +kernel))) (link
    (leaf 543711 544271 (by decide +kernel))
    (leaf 544271 544831 (by decide +kernel))))) (link (link (link
    (leaf 544831 545217 (by decide +kernel))
    (leaf 545217 545492 (by decide +kernel))) (link
    (leaf 545492 545838 (by decide +kernel))
    (leaf 545838 546107 (by decide +kernel)))) (link (link
    (leaf 546107 546488 (by decide +kernel))
    (leaf 546488 546885 (by decide +kernel))) (link
    (leaf 546885 547395 (by decide +kernel))
    (leaf 547395 547955 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block33 : Segment 547955 563648 :=
  (link (link (link (link
    (leaf 547955 548515 (by decide +kernel)) (link
    (leaf 548515 549075 (by decide +kernel))
    (leaf 549075 549635 (by decide +kernel)))) (link (link
    (leaf 549635 550195 (by decide +kernel))
    (leaf 550195 550755 (by decide +kernel))) (link
    (leaf 550755 551315 (by decide +kernel))
    (leaf 551315 551875 (by decide +kernel))))) (link (link (link
    (leaf 551875 552435 (by decide +kernel))
    (leaf 552435 552995 (by decide +kernel))) (link
    (leaf 552995 553555 (by decide +kernel))
    (leaf 553555 554115 (by decide +kernel)))) (link (link
    (leaf 554115 554675 (by decide +kernel))
    (leaf 554675 555235 (by decide +kernel))) (link
    (leaf 555235 555795 (by decide +kernel))
    (leaf 555795 556355 (by decide +kernel)))))) (link (link (link
    (leaf 556355 556915 (by decide +kernel)) (link
    (leaf 556915 557475 (by decide +kernel))
    (leaf 557475 558035 (by decide +kernel)))) (link (link
    (leaf 558035 558595 (by decide +kernel))
    (leaf 558595 559155 (by decide +kernel))) (link
    (leaf 559155 559715 (by decide +kernel))
    (leaf 559715 560275 (by decide +kernel))))) (link (link (link
    (leaf 560275 560835 (by decide +kernel))
    (leaf 560835 561395 (by decide +kernel))) (link
    (leaf 561395 561834 (by decide +kernel))
    (leaf 561834 562100 (by decide +kernel)))) (link (link
    (leaf 562100 562392 (by decide +kernel))
    (leaf 562392 562748 (by decide +kernel))) (link
    (leaf 562748 563145 (by decide +kernel))
    (leaf 563145 563648 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block34 : Segment 563648 579909 :=
  (link (link (link (link
    (leaf 563648 564208 (by decide +kernel)) (link
    (leaf 564208 564768 (by decide +kernel))
    (leaf 564768 565328 (by decide +kernel)))) (link (link
    (leaf 565328 565888 (by decide +kernel))
    (leaf 565888 566448 (by decide +kernel))) (link
    (leaf 566448 567008 (by decide +kernel))
    (leaf 567008 567568 (by decide +kernel))))) (link (link (link
    (leaf 567568 568128 (by decide +kernel))
    (leaf 568128 568688 (by decide +kernel))) (link
    (leaf 568688 569248 (by decide +kernel))
    (leaf 569248 569808 (by decide +kernel)))) (link (link
    (leaf 569808 570368 (by decide +kernel))
    (leaf 570368 570928 (by decide +kernel))) (link
    (leaf 570928 571488 (by decide +kernel))
    (leaf 571488 572048 (by decide +kernel)))))) (link (link (link
    (leaf 572048 572608 (by decide +kernel)) (link
    (leaf 572608 573168 (by decide +kernel))
    (leaf 573168 573728 (by decide +kernel)))) (link (link
    (leaf 573728 574288 (by decide +kernel))
    (leaf 574288 574848 (by decide +kernel))) (link
    (leaf 574848 575408 (by decide +kernel))
    (leaf 575408 575968 (by decide +kernel))))) (link (link (link
    (leaf 575968 576528 (by decide +kernel))
    (leaf 576528 577088 (by decide +kernel))) (link
    (leaf 577088 577648 (by decide +kernel))
    (leaf 577648 578208 (by decide +kernel)))) (link (link
    (leaf 578208 578495 (by decide +kernel))
    (leaf 578495 578884 (by decide +kernel))) (link
    (leaf 578884 579386 (by decide +kernel))
    (leaf 579386 579909 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block35 : Segment 579909 596027 :=
  (link (link (link (link
    (leaf 579909 580469 (by decide +kernel)) (link
    (leaf 580469 581029 (by decide +kernel))
    (leaf 581029 581589 (by decide +kernel)))) (link (link
    (leaf 581589 582149 (by decide +kernel))
    (leaf 582149 582709 (by decide +kernel))) (link
    (leaf 582709 583269 (by decide +kernel))
    (leaf 583269 583829 (by decide +kernel))))) (link (link (link
    (leaf 583829 584389 (by decide +kernel))
    (leaf 584389 584949 (by decide +kernel))) (link
    (leaf 584949 585509 (by decide +kernel))
    (leaf 585509 586069 (by decide +kernel)))) (link (link
    (leaf 586069 586629 (by decide +kernel))
    (leaf 586629 587189 (by decide +kernel))) (link
    (leaf 587189 587749 (by decide +kernel))
    (leaf 587749 588309 (by decide +kernel)))))) (link (link (link
    (leaf 588309 588869 (by decide +kernel)) (link
    (leaf 588869 589429 (by decide +kernel))
    (leaf 589429 589989 (by decide +kernel)))) (link (link
    (leaf 589989 590549 (by decide +kernel))
    (leaf 590549 591109 (by decide +kernel))) (link
    (leaf 591109 591669 (by decide +kernel))
    (leaf 591669 592229 (by decide +kernel))))) (link (link (link
    (leaf 592229 592789 (by decide +kernel))
    (leaf 592789 593349 (by decide +kernel))) (link
    (leaf 593349 593909 (by decide +kernel))
    (leaf 593909 594469 (by decide +kernel)))) (link (link
    (leaf 594469 594868 (by decide +kernel))
    (leaf 594868 595244 (by decide +kernel))) (link
    (leaf 595244 595578 (by decide +kernel))
    (leaf 595578 596027 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block36 : Segment 596027 612627 :=
  (link (link (link (link
    (leaf 596027 596587 (by decide +kernel)) (link
    (leaf 596587 597147 (by decide +kernel))
    (leaf 597147 597707 (by decide +kernel)))) (link (link
    (leaf 597707 598267 (by decide +kernel))
    (leaf 598267 598827 (by decide +kernel))) (link
    (leaf 598827 599387 (by decide +kernel))
    (leaf 599387 599947 (by decide +kernel))))) (link (link (link
    (leaf 599947 600507 (by decide +kernel))
    (leaf 600507 601067 (by decide +kernel))) (link
    (leaf 601067 601627 (by decide +kernel))
    (leaf 601627 602187 (by decide +kernel)))) (link (link
    (leaf 602187 602747 (by decide +kernel))
    (leaf 602747 603307 (by decide +kernel))) (link
    (leaf 603307 603867 (by decide +kernel))
    (leaf 603867 604427 (by decide +kernel)))))) (link (link (link
    (leaf 604427 604987 (by decide +kernel)) (link
    (leaf 604987 605547 (by decide +kernel))
    (leaf 605547 606107 (by decide +kernel)))) (link (link
    (leaf 606107 606667 (by decide +kernel))
    (leaf 606667 607227 (by decide +kernel))) (link
    (leaf 607227 607787 (by decide +kernel))
    (leaf 607787 608347 (by decide +kernel))))) (link (link (link
    (leaf 608347 608907 (by decide +kernel))
    (leaf 608907 609467 (by decide +kernel))) (link
    (leaf 609467 610027 (by decide +kernel))
    (leaf 610027 610587 (by decide +kernel)))) (link (link
    (leaf 610587 611147 (by decide +kernel))
    (leaf 611147 611633 (by decide +kernel))) (link
    (leaf 611633 612067 (by decide +kernel))
    (leaf 612067 612627 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block37 : Segment 612627 629218 :=
  (link (link (link (link
    (leaf 612627 613187 (by decide +kernel)) (link
    (leaf 613187 613747 (by decide +kernel))
    (leaf 613747 614307 (by decide +kernel)))) (link (link
    (leaf 614307 614867 (by decide +kernel))
    (leaf 614867 615427 (by decide +kernel))) (link
    (leaf 615427 615987 (by decide +kernel))
    (leaf 615987 616547 (by decide +kernel))))) (link (link (link
    (leaf 616547 617107 (by decide +kernel))
    (leaf 617107 617667 (by decide +kernel))) (link
    (leaf 617667 618227 (by decide +kernel))
    (leaf 618227 618787 (by decide +kernel)))) (link (link
    (leaf 618787 619347 (by decide +kernel))
    (leaf 619347 619907 (by decide +kernel))) (link
    (leaf 619907 620467 (by decide +kernel))
    (leaf 620467 621027 (by decide +kernel)))))) (link (link (link
    (leaf 621027 621587 (by decide +kernel)) (link
    (leaf 621587 622147 (by decide +kernel))
    (leaf 622147 622707 (by decide +kernel)))) (link (link
    (leaf 622707 623267 (by decide +kernel))
    (leaf 623267 623827 (by decide +kernel))) (link
    (leaf 623827 624387 (by decide +kernel))
    (leaf 624387 624947 (by decide +kernel))))) (link (link (link
    (leaf 624947 625507 (by decide +kernel))
    (leaf 625507 626067 (by decide +kernel))) (link
    (leaf 626067 626627 (by decide +kernel))
    (leaf 626627 627187 (by decide +kernel)))) (link (link
    (leaf 627187 627747 (by decide +kernel))
    (leaf 627747 628143 (by decide +kernel))) (link
    (leaf 628143 628658 (by decide +kernel))
    (leaf 628658 629218 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block38 : Segment 629218 645914 :=
  (link (link (link (link
    (leaf 629218 629778 (by decide +kernel)) (link
    (leaf 629778 630338 (by decide +kernel))
    (leaf 630338 630898 (by decide +kernel)))) (link (link
    (leaf 630898 631458 (by decide +kernel))
    (leaf 631458 632018 (by decide +kernel))) (link
    (leaf 632018 632578 (by decide +kernel))
    (leaf 632578 633138 (by decide +kernel))))) (link (link (link
    (leaf 633138 633698 (by decide +kernel))
    (leaf 633698 634258 (by decide +kernel))) (link
    (leaf 634258 634818 (by decide +kernel))
    (leaf 634818 635378 (by decide +kernel)))) (link (link
    (leaf 635378 635938 (by decide +kernel))
    (leaf 635938 636498 (by decide +kernel))) (link
    (leaf 636498 637058 (by decide +kernel))
    (leaf 637058 637618 (by decide +kernel)))))) (link (link (link
    (leaf 637618 638178 (by decide +kernel)) (link
    (leaf 638178 638738 (by decide +kernel))
    (leaf 638738 639298 (by decide +kernel)))) (link (link
    (leaf 639298 639858 (by decide +kernel))
    (leaf 639858 640418 (by decide +kernel))) (link
    (leaf 640418 640978 (by decide +kernel))
    (leaf 640978 641538 (by decide +kernel))))) (link (link (link
    (leaf 641538 642098 (by decide +kernel))
    (leaf 642098 642658 (by decide +kernel))) (link
    (leaf 642658 643218 (by decide +kernel))
    (leaf 643218 643778 (by decide +kernel)))) (link (link
    (leaf 643778 644338 (by decide +kernel))
    (leaf 644338 644794 (by decide +kernel))) (link
    (leaf 644794 645354 (by decide +kernel))
    (leaf 645354 645914 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block39 : Segment 645914 662685 :=
  (link (link (link (link
    (leaf 645914 646474 (by decide +kernel)) (link
    (leaf 646474 647034 (by decide +kernel))
    (leaf 647034 647594 (by decide +kernel)))) (link (link
    (leaf 647594 648154 (by decide +kernel))
    (leaf 648154 648714 (by decide +kernel))) (link
    (leaf 648714 649274 (by decide +kernel))
    (leaf 649274 649834 (by decide +kernel))))) (link (link (link
    (leaf 649834 650394 (by decide +kernel))
    (leaf 650394 650954 (by decide +kernel))) (link
    (leaf 650954 651514 (by decide +kernel))
    (leaf 651514 652074 (by decide +kernel)))) (link (link
    (leaf 652074 652634 (by decide +kernel))
    (leaf 652634 653194 (by decide +kernel))) (link
    (leaf 653194 653754 (by decide +kernel))
    (leaf 653754 654314 (by decide +kernel)))))) (link (link (link
    (leaf 654314 654874 (by decide +kernel)) (link
    (leaf 654874 655434 (by decide +kernel))
    (leaf 655434 655994 (by decide +kernel)))) (link (link
    (leaf 655994 656554 (by decide +kernel))
    (leaf 656554 657114 (by decide +kernel))) (link
    (leaf 657114 657674 (by decide +kernel))
    (leaf 657674 658234 (by decide +kernel))))) (link (link (link
    (leaf 658234 658794 (by decide +kernel))
    (leaf 658794 659354 (by decide +kernel))) (link
    (leaf 659354 659914 (by decide +kernel))
    (leaf 659914 660474 (by decide +kernel)))) (link (link
    (leaf 660474 661034 (by decide +kernel))
    (leaf 661034 661565 (by decide +kernel))) (link
    (leaf 661565 662125 (by decide +kernel))
    (leaf 662125 662685 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block40 : Segment 662685 679485 :=
  (link (link (link (link
    (leaf 662685 663245 (by decide +kernel)) (link
    (leaf 663245 663805 (by decide +kernel))
    (leaf 663805 664365 (by decide +kernel)))) (link (link
    (leaf 664365 664925 (by decide +kernel))
    (leaf 664925 665485 (by decide +kernel))) (link
    (leaf 665485 666045 (by decide +kernel))
    (leaf 666045 666605 (by decide +kernel))))) (link (link (link
    (leaf 666605 667165 (by decide +kernel))
    (leaf 667165 667725 (by decide +kernel))) (link
    (leaf 667725 668285 (by decide +kernel))
    (leaf 668285 668845 (by decide +kernel)))) (link (link
    (leaf 668845 669405 (by decide +kernel))
    (leaf 669405 669965 (by decide +kernel))) (link
    (leaf 669965 670525 (by decide +kernel))
    (leaf 670525 671085 (by decide +kernel)))))) (link (link (link
    (leaf 671085 671645 (by decide +kernel)) (link
    (leaf 671645 672205 (by decide +kernel))
    (leaf 672205 672765 (by decide +kernel)))) (link (link
    (leaf 672765 673325 (by decide +kernel))
    (leaf 673325 673885 (by decide +kernel))) (link
    (leaf 673885 674445 (by decide +kernel))
    (leaf 674445 675005 (by decide +kernel))))) (link (link (link
    (leaf 675005 675565 (by decide +kernel))
    (leaf 675565 676125 (by decide +kernel))) (link
    (leaf 676125 676685 (by decide +kernel))
    (leaf 676685 677245 (by decide +kernel)))) (link (link
    (leaf 677245 677805 (by decide +kernel))
    (leaf 677805 678365 (by decide +kernel))) (link
    (leaf 678365 678925 (by decide +kernel))
    (leaf 678925 679485 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block41 : Segment 679485 696285 :=
  (link (link (link (link
    (leaf 679485 680045 (by decide +kernel)) (link
    (leaf 680045 680605 (by decide +kernel))
    (leaf 680605 681165 (by decide +kernel)))) (link (link
    (leaf 681165 681725 (by decide +kernel))
    (leaf 681725 682285 (by decide +kernel))) (link
    (leaf 682285 682845 (by decide +kernel))
    (leaf 682845 683405 (by decide +kernel))))) (link (link (link
    (leaf 683405 683965 (by decide +kernel))
    (leaf 683965 684525 (by decide +kernel))) (link
    (leaf 684525 685085 (by decide +kernel))
    (leaf 685085 685645 (by decide +kernel)))) (link (link
    (leaf 685645 686205 (by decide +kernel))
    (leaf 686205 686765 (by decide +kernel))) (link
    (leaf 686765 687325 (by decide +kernel))
    (leaf 687325 687885 (by decide +kernel)))))) (link (link (link
    (leaf 687885 688445 (by decide +kernel)) (link
    (leaf 688445 689005 (by decide +kernel))
    (leaf 689005 689565 (by decide +kernel)))) (link (link
    (leaf 689565 690125 (by decide +kernel))
    (leaf 690125 690685 (by decide +kernel))) (link
    (leaf 690685 691245 (by decide +kernel))
    (leaf 691245 691805 (by decide +kernel))))) (link (link (link
    (leaf 691805 692365 (by decide +kernel))
    (leaf 692365 692925 (by decide +kernel))) (link
    (leaf 692925 693485 (by decide +kernel))
    (leaf 693485 694045 (by decide +kernel)))) (link (link
    (leaf 694045 694605 (by decide +kernel))
    (leaf 694605 695165 (by decide +kernel))) (link
    (leaf 695165 695725 (by decide +kernel))
    (leaf 695725 696285 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block42 : Segment 696285 713085 :=
  (link (link (link (link
    (leaf 696285 696845 (by decide +kernel)) (link
    (leaf 696845 697405 (by decide +kernel))
    (leaf 697405 697965 (by decide +kernel)))) (link (link
    (leaf 697965 698525 (by decide +kernel))
    (leaf 698525 699085 (by decide +kernel))) (link
    (leaf 699085 699645 (by decide +kernel))
    (leaf 699645 700205 (by decide +kernel))))) (link (link (link
    (leaf 700205 700765 (by decide +kernel))
    (leaf 700765 701325 (by decide +kernel))) (link
    (leaf 701325 701885 (by decide +kernel))
    (leaf 701885 702445 (by decide +kernel)))) (link (link
    (leaf 702445 703005 (by decide +kernel))
    (leaf 703005 703565 (by decide +kernel))) (link
    (leaf 703565 704125 (by decide +kernel))
    (leaf 704125 704685 (by decide +kernel)))))) (link (link (link
    (leaf 704685 705245 (by decide +kernel)) (link
    (leaf 705245 705805 (by decide +kernel))
    (leaf 705805 706365 (by decide +kernel)))) (link (link
    (leaf 706365 706925 (by decide +kernel))
    (leaf 706925 707485 (by decide +kernel))) (link
    (leaf 707485 708045 (by decide +kernel))
    (leaf 708045 708605 (by decide +kernel))))) (link (link (link
    (leaf 708605 709165 (by decide +kernel))
    (leaf 709165 709725 (by decide +kernel))) (link
    (leaf 709725 710285 (by decide +kernel))
    (leaf 710285 710845 (by decide +kernel)))) (link (link
    (leaf 710845 711405 (by decide +kernel))
    (leaf 711405 711965 (by decide +kernel))) (link
    (leaf 711965 712525 (by decide +kernel))
    (leaf 712525 713085 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block43 : Segment 713085 729885 :=
  (link (link (link (link
    (leaf 713085 713645 (by decide +kernel)) (link
    (leaf 713645 714205 (by decide +kernel))
    (leaf 714205 714765 (by decide +kernel)))) (link (link
    (leaf 714765 715325 (by decide +kernel))
    (leaf 715325 715885 (by decide +kernel))) (link
    (leaf 715885 716445 (by decide +kernel))
    (leaf 716445 717005 (by decide +kernel))))) (link (link (link
    (leaf 717005 717565 (by decide +kernel))
    (leaf 717565 718125 (by decide +kernel))) (link
    (leaf 718125 718685 (by decide +kernel))
    (leaf 718685 719245 (by decide +kernel)))) (link (link
    (leaf 719245 719805 (by decide +kernel))
    (leaf 719805 720365 (by decide +kernel))) (link
    (leaf 720365 720925 (by decide +kernel))
    (leaf 720925 721485 (by decide +kernel)))))) (link (link (link
    (leaf 721485 722045 (by decide +kernel)) (link
    (leaf 722045 722605 (by decide +kernel))
    (leaf 722605 723165 (by decide +kernel)))) (link (link
    (leaf 723165 723725 (by decide +kernel))
    (leaf 723725 724285 (by decide +kernel))) (link
    (leaf 724285 724845 (by decide +kernel))
    (leaf 724845 725405 (by decide +kernel))))) (link (link (link
    (leaf 725405 725965 (by decide +kernel))
    (leaf 725965 726525 (by decide +kernel))) (link
    (leaf 726525 727085 (by decide +kernel))
    (leaf 727085 727645 (by decide +kernel)))) (link (link
    (leaf 727645 728205 (by decide +kernel))
    (leaf 728205 728765 (by decide +kernel))) (link
    (leaf 728765 729325 (by decide +kernel))
    (leaf 729325 729885 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block44 : Segment 729885 746685 :=
  (link (link (link (link
    (leaf 729885 730445 (by decide +kernel)) (link
    (leaf 730445 731005 (by decide +kernel))
    (leaf 731005 731565 (by decide +kernel)))) (link (link
    (leaf 731565 732125 (by decide +kernel))
    (leaf 732125 732685 (by decide +kernel))) (link
    (leaf 732685 733245 (by decide +kernel))
    (leaf 733245 733805 (by decide +kernel))))) (link (link (link
    (leaf 733805 734365 (by decide +kernel))
    (leaf 734365 734925 (by decide +kernel))) (link
    (leaf 734925 735485 (by decide +kernel))
    (leaf 735485 736045 (by decide +kernel)))) (link (link
    (leaf 736045 736605 (by decide +kernel))
    (leaf 736605 737165 (by decide +kernel))) (link
    (leaf 737165 737725 (by decide +kernel))
    (leaf 737725 738285 (by decide +kernel)))))) (link (link (link
    (leaf 738285 738845 (by decide +kernel)) (link
    (leaf 738845 739405 (by decide +kernel))
    (leaf 739405 739965 (by decide +kernel)))) (link (link
    (leaf 739965 740525 (by decide +kernel))
    (leaf 740525 741085 (by decide +kernel))) (link
    (leaf 741085 741645 (by decide +kernel))
    (leaf 741645 742205 (by decide +kernel))))) (link (link (link
    (leaf 742205 742765 (by decide +kernel))
    (leaf 742765 743325 (by decide +kernel))) (link
    (leaf 743325 743885 (by decide +kernel))
    (leaf 743885 744445 (by decide +kernel)))) (link (link
    (leaf 744445 745005 (by decide +kernel))
    (leaf 745005 745565 (by decide +kernel))) (link
    (leaf 745565 746125 (by decide +kernel))
    (leaf 746125 746685 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block45 : Segment 746685 763485 :=
  (link (link (link (link
    (leaf 746685 747245 (by decide +kernel)) (link
    (leaf 747245 747805 (by decide +kernel))
    (leaf 747805 748365 (by decide +kernel)))) (link (link
    (leaf 748365 748925 (by decide +kernel))
    (leaf 748925 749485 (by decide +kernel))) (link
    (leaf 749485 750045 (by decide +kernel))
    (leaf 750045 750605 (by decide +kernel))))) (link (link (link
    (leaf 750605 751165 (by decide +kernel))
    (leaf 751165 751725 (by decide +kernel))) (link
    (leaf 751725 752285 (by decide +kernel))
    (leaf 752285 752845 (by decide +kernel)))) (link (link
    (leaf 752845 753405 (by decide +kernel))
    (leaf 753405 753965 (by decide +kernel))) (link
    (leaf 753965 754525 (by decide +kernel))
    (leaf 754525 755085 (by decide +kernel)))))) (link (link (link
    (leaf 755085 755645 (by decide +kernel)) (link
    (leaf 755645 756205 (by decide +kernel))
    (leaf 756205 756765 (by decide +kernel)))) (link (link
    (leaf 756765 757325 (by decide +kernel))
    (leaf 757325 757885 (by decide +kernel))) (link
    (leaf 757885 758445 (by decide +kernel))
    (leaf 758445 759005 (by decide +kernel))))) (link (link (link
    (leaf 759005 759565 (by decide +kernel))
    (leaf 759565 760125 (by decide +kernel))) (link
    (leaf 760125 760685 (by decide +kernel))
    (leaf 760685 761245 (by decide +kernel)))) (link (link
    (leaf 761245 761805 (by decide +kernel))
    (leaf 761805 762365 (by decide +kernel))) (link
    (leaf 762365 762925 (by decide +kernel))
    (leaf 762925 763485 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block46 : Segment 763485 780285 :=
  (link (link (link (link
    (leaf 763485 764045 (by decide +kernel)) (link
    (leaf 764045 764605 (by decide +kernel))
    (leaf 764605 765165 (by decide +kernel)))) (link (link
    (leaf 765165 765725 (by decide +kernel))
    (leaf 765725 766285 (by decide +kernel))) (link
    (leaf 766285 766845 (by decide +kernel))
    (leaf 766845 767405 (by decide +kernel))))) (link (link (link
    (leaf 767405 767965 (by decide +kernel))
    (leaf 767965 768525 (by decide +kernel))) (link
    (leaf 768525 769085 (by decide +kernel))
    (leaf 769085 769645 (by decide +kernel)))) (link (link
    (leaf 769645 770205 (by decide +kernel))
    (leaf 770205 770765 (by decide +kernel))) (link
    (leaf 770765 771325 (by decide +kernel))
    (leaf 771325 771885 (by decide +kernel)))))) (link (link (link
    (leaf 771885 772445 (by decide +kernel)) (link
    (leaf 772445 773005 (by decide +kernel))
    (leaf 773005 773565 (by decide +kernel)))) (link (link
    (leaf 773565 774125 (by decide +kernel))
    (leaf 774125 774685 (by decide +kernel))) (link
    (leaf 774685 775245 (by decide +kernel))
    (leaf 775245 775805 (by decide +kernel))))) (link (link (link
    (leaf 775805 776365 (by decide +kernel))
    (leaf 776365 776925 (by decide +kernel))) (link
    (leaf 776925 777485 (by decide +kernel))
    (leaf 777485 778045 (by decide +kernel)))) (link (link
    (leaf 778045 778605 (by decide +kernel))
    (leaf 778605 779165 (by decide +kernel))) (link
    (leaf 779165 779725 (by decide +kernel))
    (leaf 779725 780285 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block47 : Segment 780285 797085 :=
  (link (link (link (link
    (leaf 780285 780845 (by decide +kernel)) (link
    (leaf 780845 781405 (by decide +kernel))
    (leaf 781405 781965 (by decide +kernel)))) (link (link
    (leaf 781965 782525 (by decide +kernel))
    (leaf 782525 783085 (by decide +kernel))) (link
    (leaf 783085 783645 (by decide +kernel))
    (leaf 783645 784205 (by decide +kernel))))) (link (link (link
    (leaf 784205 784765 (by decide +kernel))
    (leaf 784765 785325 (by decide +kernel))) (link
    (leaf 785325 785885 (by decide +kernel))
    (leaf 785885 786445 (by decide +kernel)))) (link (link
    (leaf 786445 787005 (by decide +kernel))
    (leaf 787005 787565 (by decide +kernel))) (link
    (leaf 787565 788125 (by decide +kernel))
    (leaf 788125 788685 (by decide +kernel)))))) (link (link (link
    (leaf 788685 789245 (by decide +kernel)) (link
    (leaf 789245 789805 (by decide +kernel))
    (leaf 789805 790365 (by decide +kernel)))) (link (link
    (leaf 790365 790925 (by decide +kernel))
    (leaf 790925 791485 (by decide +kernel))) (link
    (leaf 791485 792045 (by decide +kernel))
    (leaf 792045 792605 (by decide +kernel))))) (link (link (link
    (leaf 792605 793165 (by decide +kernel))
    (leaf 793165 793725 (by decide +kernel))) (link
    (leaf 793725 794285 (by decide +kernel))
    (leaf 794285 794845 (by decide +kernel)))) (link (link
    (leaf 794845 795405 (by decide +kernel))
    (leaf 795405 795965 (by decide +kernel))) (link
    (leaf 795965 796525 (by decide +kernel))
    (leaf 796525 797085 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block48 : Segment 797085 813885 :=
  (link (link (link (link
    (leaf 797085 797645 (by decide +kernel)) (link
    (leaf 797645 798205 (by decide +kernel))
    (leaf 798205 798765 (by decide +kernel)))) (link (link
    (leaf 798765 799325 (by decide +kernel))
    (leaf 799325 799885 (by decide +kernel))) (link
    (leaf 799885 800445 (by decide +kernel))
    (leaf 800445 801005 (by decide +kernel))))) (link (link (link
    (leaf 801005 801565 (by decide +kernel))
    (leaf 801565 802125 (by decide +kernel))) (link
    (leaf 802125 802685 (by decide +kernel))
    (leaf 802685 803245 (by decide +kernel)))) (link (link
    (leaf 803245 803805 (by decide +kernel))
    (leaf 803805 804365 (by decide +kernel))) (link
    (leaf 804365 804925 (by decide +kernel))
    (leaf 804925 805485 (by decide +kernel)))))) (link (link (link
    (leaf 805485 806045 (by decide +kernel)) (link
    (leaf 806045 806605 (by decide +kernel))
    (leaf 806605 807165 (by decide +kernel)))) (link (link
    (leaf 807165 807725 (by decide +kernel))
    (leaf 807725 808285 (by decide +kernel))) (link
    (leaf 808285 808845 (by decide +kernel))
    (leaf 808845 809405 (by decide +kernel))))) (link (link (link
    (leaf 809405 809965 (by decide +kernel))
    (leaf 809965 810525 (by decide +kernel))) (link
    (leaf 810525 811085 (by decide +kernel))
    (leaf 811085 811645 (by decide +kernel)))) (link (link
    (leaf 811645 812205 (by decide +kernel))
    (leaf 812205 812765 (by decide +kernel))) (link
    (leaf 812765 813325 (by decide +kernel))
    (leaf 813325 813885 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block49 : Segment 813885 830685 :=
  (link (link (link (link
    (leaf 813885 814445 (by decide +kernel)) (link
    (leaf 814445 815005 (by decide +kernel))
    (leaf 815005 815565 (by decide +kernel)))) (link (link
    (leaf 815565 816125 (by decide +kernel))
    (leaf 816125 816685 (by decide +kernel))) (link
    (leaf 816685 817245 (by decide +kernel))
    (leaf 817245 817805 (by decide +kernel))))) (link (link (link
    (leaf 817805 818365 (by decide +kernel))
    (leaf 818365 818925 (by decide +kernel))) (link
    (leaf 818925 819485 (by decide +kernel))
    (leaf 819485 820045 (by decide +kernel)))) (link (link
    (leaf 820045 820605 (by decide +kernel))
    (leaf 820605 821165 (by decide +kernel))) (link
    (leaf 821165 821725 (by decide +kernel))
    (leaf 821725 822285 (by decide +kernel)))))) (link (link (link
    (leaf 822285 822845 (by decide +kernel)) (link
    (leaf 822845 823405 (by decide +kernel))
    (leaf 823405 823965 (by decide +kernel)))) (link (link
    (leaf 823965 824525 (by decide +kernel))
    (leaf 824525 825085 (by decide +kernel))) (link
    (leaf 825085 825645 (by decide +kernel))
    (leaf 825645 826205 (by decide +kernel))))) (link (link (link
    (leaf 826205 826765 (by decide +kernel))
    (leaf 826765 827325 (by decide +kernel))) (link
    (leaf 827325 827885 (by decide +kernel))
    (leaf 827885 828445 (by decide +kernel)))) (link (link
    (leaf 828445 829005 (by decide +kernel))
    (leaf 829005 829565 (by decide +kernel))) (link
    (leaf 829565 830125 (by decide +kernel))
    (leaf 830125 830685 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block50 : Segment 830685 847485 :=
  (link (link (link (link
    (leaf 830685 831245 (by decide +kernel)) (link
    (leaf 831245 831805 (by decide +kernel))
    (leaf 831805 832365 (by decide +kernel)))) (link (link
    (leaf 832365 832925 (by decide +kernel))
    (leaf 832925 833485 (by decide +kernel))) (link
    (leaf 833485 834045 (by decide +kernel))
    (leaf 834045 834605 (by decide +kernel))))) (link (link (link
    (leaf 834605 835165 (by decide +kernel))
    (leaf 835165 835725 (by decide +kernel))) (link
    (leaf 835725 836285 (by decide +kernel))
    (leaf 836285 836845 (by decide +kernel)))) (link (link
    (leaf 836845 837405 (by decide +kernel))
    (leaf 837405 837965 (by decide +kernel))) (link
    (leaf 837965 838525 (by decide +kernel))
    (leaf 838525 839085 (by decide +kernel)))))) (link (link (link
    (leaf 839085 839645 (by decide +kernel)) (link
    (leaf 839645 840205 (by decide +kernel))
    (leaf 840205 840765 (by decide +kernel)))) (link (link
    (leaf 840765 841325 (by decide +kernel))
    (leaf 841325 841885 (by decide +kernel))) (link
    (leaf 841885 842445 (by decide +kernel))
    (leaf 842445 843005 (by decide +kernel))))) (link (link (link
    (leaf 843005 843565 (by decide +kernel))
    (leaf 843565 844125 (by decide +kernel))) (link
    (leaf 844125 844685 (by decide +kernel))
    (leaf 844685 845245 (by decide +kernel)))) (link (link
    (leaf 845245 845805 (by decide +kernel))
    (leaf 845805 846365 (by decide +kernel))) (link
    (leaf 846365 846925 (by decide +kernel))
    (leaf 846925 847485 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block51 : Segment 847485 864285 :=
  (link (link (link (link
    (leaf 847485 848045 (by decide +kernel)) (link
    (leaf 848045 848605 (by decide +kernel))
    (leaf 848605 849165 (by decide +kernel)))) (link (link
    (leaf 849165 849725 (by decide +kernel))
    (leaf 849725 850285 (by decide +kernel))) (link
    (leaf 850285 850845 (by decide +kernel))
    (leaf 850845 851405 (by decide +kernel))))) (link (link (link
    (leaf 851405 851965 (by decide +kernel))
    (leaf 851965 852525 (by decide +kernel))) (link
    (leaf 852525 853085 (by decide +kernel))
    (leaf 853085 853645 (by decide +kernel)))) (link (link
    (leaf 853645 854205 (by decide +kernel))
    (leaf 854205 854765 (by decide +kernel))) (link
    (leaf 854765 855325 (by decide +kernel))
    (leaf 855325 855885 (by decide +kernel)))))) (link (link (link
    (leaf 855885 856445 (by decide +kernel)) (link
    (leaf 856445 857005 (by decide +kernel))
    (leaf 857005 857565 (by decide +kernel)))) (link (link
    (leaf 857565 858125 (by decide +kernel))
    (leaf 858125 858685 (by decide +kernel))) (link
    (leaf 858685 859245 (by decide +kernel))
    (leaf 859245 859805 (by decide +kernel))))) (link (link (link
    (leaf 859805 860365 (by decide +kernel))
    (leaf 860365 860925 (by decide +kernel))) (link
    (leaf 860925 861485 (by decide +kernel))
    (leaf 861485 862045 (by decide +kernel)))) (link (link
    (leaf 862045 862605 (by decide +kernel))
    (leaf 862605 863165 (by decide +kernel))) (link
    (leaf 863165 863725 (by decide +kernel))
    (leaf 863725 864285 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block52 : Segment 864285 881085 :=
  (link (link (link (link
    (leaf 864285 864845 (by decide +kernel)) (link
    (leaf 864845 865405 (by decide +kernel))
    (leaf 865405 865965 (by decide +kernel)))) (link (link
    (leaf 865965 866525 (by decide +kernel))
    (leaf 866525 867085 (by decide +kernel))) (link
    (leaf 867085 867645 (by decide +kernel))
    (leaf 867645 868205 (by decide +kernel))))) (link (link (link
    (leaf 868205 868765 (by decide +kernel))
    (leaf 868765 869325 (by decide +kernel))) (link
    (leaf 869325 869885 (by decide +kernel))
    (leaf 869885 870445 (by decide +kernel)))) (link (link
    (leaf 870445 871005 (by decide +kernel))
    (leaf 871005 871565 (by decide +kernel))) (link
    (leaf 871565 872125 (by decide +kernel))
    (leaf 872125 872685 (by decide +kernel)))))) (link (link (link
    (leaf 872685 873245 (by decide +kernel)) (link
    (leaf 873245 873805 (by decide +kernel))
    (leaf 873805 874365 (by decide +kernel)))) (link (link
    (leaf 874365 874925 (by decide +kernel))
    (leaf 874925 875485 (by decide +kernel))) (link
    (leaf 875485 876045 (by decide +kernel))
    (leaf 876045 876605 (by decide +kernel))))) (link (link (link
    (leaf 876605 877165 (by decide +kernel))
    (leaf 877165 877725 (by decide +kernel))) (link
    (leaf 877725 878285 (by decide +kernel))
    (leaf 878285 878845 (by decide +kernel)))) (link (link
    (leaf 878845 879405 (by decide +kernel))
    (leaf 879405 879965 (by decide +kernel))) (link
    (leaf 879965 880525 (by decide +kernel))
    (leaf 880525 881085 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block53 : Segment 881085 897885 :=
  (link (link (link (link
    (leaf 881085 881645 (by decide +kernel)) (link
    (leaf 881645 882205 (by decide +kernel))
    (leaf 882205 882765 (by decide +kernel)))) (link (link
    (leaf 882765 883325 (by decide +kernel))
    (leaf 883325 883885 (by decide +kernel))) (link
    (leaf 883885 884445 (by decide +kernel))
    (leaf 884445 885005 (by decide +kernel))))) (link (link (link
    (leaf 885005 885565 (by decide +kernel))
    (leaf 885565 886125 (by decide +kernel))) (link
    (leaf 886125 886685 (by decide +kernel))
    (leaf 886685 887245 (by decide +kernel)))) (link (link
    (leaf 887245 887805 (by decide +kernel))
    (leaf 887805 888365 (by decide +kernel))) (link
    (leaf 888365 888925 (by decide +kernel))
    (leaf 888925 889485 (by decide +kernel)))))) (link (link (link
    (leaf 889485 890045 (by decide +kernel)) (link
    (leaf 890045 890605 (by decide +kernel))
    (leaf 890605 891165 (by decide +kernel)))) (link (link
    (leaf 891165 891725 (by decide +kernel))
    (leaf 891725 892285 (by decide +kernel))) (link
    (leaf 892285 892845 (by decide +kernel))
    (leaf 892845 893405 (by decide +kernel))))) (link (link (link
    (leaf 893405 893965 (by decide +kernel))
    (leaf 893965 894525 (by decide +kernel))) (link
    (leaf 894525 895085 (by decide +kernel))
    (leaf 895085 895645 (by decide +kernel)))) (link (link
    (leaf 895645 896205 (by decide +kernel))
    (leaf 896205 896765 (by decide +kernel))) (link
    (leaf 896765 897325 (by decide +kernel))
    (leaf 897325 897885 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block54 : Segment 897885 901120 :=
  (link (link
    (leaf 897885 898445 (by decide +kernel)) (link
    (leaf 898445 899005 (by decide +kernel))
    (leaf 899005 899565 (by decide +kernel)))) (link
    (leaf 899565 900125 (by decide +kernel)) (link
    (leaf 900125 900685 (by decide +kernel))
    (leaf 900685 901120 (by decide +kernel)))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : Segment 245760 901120 :=
  (link (link (link (link (link block0 (link block1 block2)) (link block3 (link block4 block5))) (link (link block6 (link block7 block8)) (link (link block9 block10) (link block11 block12)))) (link (link (link block13 (link block14 block15)) (link (link block16 block17) (link block18 block19))) (link (link block20 (link block21 block22)) (link (link block23 block24) (link block25 block26))))) (link (link (link (link block27 (link block28 block29)) (link (link block30 block31) (link block32 block33))) (link (link block34 (link block35 block36)) (link (link block37 block38) (link block39 block40)))) (link (link (link block41 (link block42 block43)) (link (link block44 block45) (link block46 block47))) (link (link block48 (link block49 block50)) (link (link block51 block52) (link block53 block54))))))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem extra : Segment (55*16384) (57*16384) := by
  exact (link (link (link (link (link (link (leaf 901120 901632 (by decide +kernel))
  (leaf 901632 902144 (by decide +kernel)))
  (link (leaf 902144 902656 (by decide +kernel))
  (leaf 902656 903168 (by decide +kernel))))
  (link (link (leaf 903168 903680 (by decide +kernel))
  (leaf 903680 904192 (by decide +kernel)))
  (link (leaf 904192 904704 (by decide +kernel))
  (leaf 904704 905216 (by decide +kernel)))))
  (link (link (link (leaf 905216 905728 (by decide +kernel))
  (leaf 905728 906240 (by decide +kernel)))
  (link (leaf 906240 906752 (by decide +kernel))
  (leaf 906752 907264 (by decide +kernel))))
  (link (link (leaf 907264 907776 (by decide +kernel))
  (leaf 907776 908288 (by decide +kernel)))
  (link (leaf 908288 908800 (by decide +kernel))
  (leaf 908800 909312 (by decide +kernel))))))
  (link (link (link (link (leaf 909312 909824 (by decide +kernel))
  (leaf 909824 910336 (by decide +kernel)))
  (link (leaf 910336 910848 (by decide +kernel))
  (leaf 910848 911360 (by decide +kernel))))
  (link (link (leaf 911360 911872 (by decide +kernel))
  (leaf 911872 912384 (by decide +kernel)))
  (link (leaf 912384 912896 (by decide +kernel))
  (leaf 912896 913408 (by decide +kernel)))))
  (link (link (link (leaf 913408 913920 (by decide +kernel))
  (leaf 913920 914432 (by decide +kernel)))
  (link (leaf 914432 914944 (by decide +kernel))
  (leaf 914944 915456 (by decide +kernel))))
  (link (link (leaf 915456 915968 (by decide +kernel))
  (leaf 915968 916480 (by decide +kernel)))
  (link (leaf 916480 916992 (by decide +kernel))
  (leaf 916992 917504 (by decide +kernel)))))))
  (link (link (link (link (link (leaf 917504 918016 (by decide +kernel))
  (leaf 918016 918528 (by decide +kernel)))
  (link (leaf 918528 919040 (by decide +kernel))
  (leaf 919040 919552 (by decide +kernel))))
  (link (link (leaf 919552 920064 (by decide +kernel))
  (leaf 920064 920576 (by decide +kernel)))
  (link (leaf 920576 921088 (by decide +kernel))
  (leaf 921088 921600 (by decide +kernel)))))
  (link (link (link (leaf 921600 922112 (by decide +kernel))
  (leaf 922112 922624 (by decide +kernel)))
  (link (leaf 922624 923136 (by decide +kernel))
  (leaf 923136 923648 (by decide +kernel))))
  (link (link (leaf 923648 924160 (by decide +kernel))
  (leaf 924160 924672 (by decide +kernel)))
  (link (leaf 924672 925184 (by decide +kernel))
  (leaf 925184 925696 (by decide +kernel))))))
  (link (link (link (link (leaf 925696 926208 (by decide +kernel))
  (leaf 926208 926720 (by decide +kernel)))
  (link (leaf 926720 927232 (by decide +kernel))
  (leaf 927232 927744 (by decide +kernel))))
  (link (link (leaf 927744 928256 (by decide +kernel))
  (leaf 928256 928768 (by decide +kernel)))
  (link (leaf 928768 929280 (by decide +kernel))
  (leaf 929280 929792 (by decide +kernel)))))
  (link (link (link (leaf 929792 930304 (by decide +kernel))
  (leaf 930304 930816 (by decide +kernel)))
  (link (leaf 930816 931328 (by decide +kernel))
  (leaf 931328 931840 (by decide +kernel))))
  (link (link (leaf 931840 932352 (by decide +kernel))
  (leaf 932352 932864 (by decide +kernel)))
  (link (leaf 932864 933376 (by decide +kernel))
  (leaf 933376 933888 (by decide +kernel))))))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H4 := by
  intro b c d x y z w hl hu hbc hcd hdx hxy hyz hzw hbw hw hg
  exact DistinctMeans.sound 15 57 (DistinctMeans.link DistinctMeans.checked DistinctMeans.extra)
    b c d x y z w hl hu (by omega) hbc hcd hdx hxy hyz hzw hbw hw hg
