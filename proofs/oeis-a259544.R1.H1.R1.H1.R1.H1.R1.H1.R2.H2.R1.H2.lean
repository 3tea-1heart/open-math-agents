import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386162
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387410
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387817
-- For 4 ≤ b < 8 and total width at most 118. Unlike the two higher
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
theorem block0 : Segment 65536 66704 :=
  (link (link (link (link
    (leaf 65536 66096 (by decide +kernel)) (link
    (leaf 66096 66191 (by decide +kernel))
    (leaf 66191 66195 (by decide +kernel)))) (link (link
    (leaf 66195 66199 (by decide +kernel))
    (leaf 66199 66205 (by decide +kernel))) (link
    (leaf 66205 66214 (by decide +kernel))
    (leaf 66214 66228 (by decide +kernel))))) (link (link (link
    (leaf 66228 66248 (by decide +kernel))
    (leaf 66248 66311 (by decide +kernel))) (link
    (leaf 66311 66319 (by decide +kernel))
    (leaf 66319 66321 (by decide +kernel)))) (link (link
    (leaf 66321 66325 (by decide +kernel))
    (leaf 66325 66328 (by decide +kernel))) (link
    (leaf 66328 66332 (by decide +kernel))
    (leaf 66332 66338 (by decide +kernel)))))) (link (link (link
    (leaf 66338 66345 (by decide +kernel)) (link
    (leaf 66345 66354 (by decide +kernel))
    (leaf 66354 66367 (by decide +kernel)))) (link (link
    (leaf 66367 66383 (by decide +kernel))
    (leaf 66383 66444 (by decide +kernel))) (link
    (leaf 66444 66447 (by decide +kernel))
    (leaf 66447 66450 (by decide +kernel))))) (link (link (link
    (leaf 66450 66453 (by decide +kernel))
    (leaf 66453 66458 (by decide +kernel))) (link
    (leaf 66458 66464 (by decide +kernel))
    (leaf 66464 66473 (by decide +kernel)))) (link (link
    (leaf 66473 66487 (by decide +kernel))
    (leaf 66487 66505 (by decide +kernel))) (link
    (leaf 66505 66699 (by decide +kernel))
    (leaf 66699 66704 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block1 : Segment 66704 67152 :=
  (link (link (link (link
    (leaf 66704 66708 (by decide +kernel)) (link
    (leaf 66708 66713 (by decide +kernel))
    (leaf 66713 66719 (by decide +kernel)))) (link (link
    (leaf 66719 66727 (by decide +kernel))
    (leaf 66727 66739 (by decide +kernel))) (link
    (leaf 66739 66756 (by decide +kernel))
    (leaf 66756 66828 (by decide +kernel))))) (link (link (link
    (leaf 66828 66831 (by decide +kernel))
    (leaf 66831 66837 (by decide +kernel))) (link
    (leaf 66837 66840 (by decide +kernel))
    (leaf 66840 66846 (by decide +kernel)))) (link (link
    (leaf 66846 66852 (by decide +kernel))
    (leaf 66852 66861 (by decide +kernel))) (link
    (leaf 66861 66873 (by decide +kernel))
    (leaf 66873 66890 (by decide +kernel)))))) (link (link (link
    (leaf 66890 66957 (by decide +kernel)) (link
    (leaf 66957 66963 (by decide +kernel))
    (leaf 66963 66968 (by decide +kernel)))) (link (link
    (leaf 66968 66976 (by decide +kernel))
    (leaf 66976 66986 (by decide +kernel))) (link
    (leaf 66986 67004 (by decide +kernel))
    (leaf 67004 67035 (by decide +kernel))))) (link (link (link
    (leaf 67035 67090 (by decide +kernel))
    (leaf 67090 67094 (by decide +kernel))) (link
    (leaf 67094 67099 (by decide +kernel))
    (leaf 67099 67103 (by decide +kernel)))) (link (link
    (leaf 67103 67110 (by decide +kernel))
    (leaf 67110 67120 (by decide +kernel))) (link
    (leaf 67120 67133 (by decide +kernel))
    (leaf 67133 67152 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block2 : Segment 67152 67865 :=
  (link (link (link (link
    (leaf 67152 67218 (by decide +kernel)) (link
    (leaf 67218 67221 (by decide +kernel))
    (leaf 67221 67228 (by decide +kernel)))) (link (link
    (leaf 67228 67237 (by decide +kernel))
    (leaf 67237 67249 (by decide +kernel))) (link
    (leaf 67249 67267 (by decide +kernel))
    (leaf 67267 67347 (by decide +kernel))))) (link (link (link
    (leaf 67347 67353 (by decide +kernel))
    (leaf 67353 67360 (by decide +kernel))) (link
    (leaf 67360 67370 (by decide +kernel))
    (leaf 67370 67383 (by decide +kernel)))) (link (link
    (leaf 67383 67400 (by decide +kernel))
    (leaf 67400 67473 (by decide +kernel))) (link
    (leaf 67473 67479 (by decide +kernel))
    (leaf 67479 67485 (by decide +kernel)))))) (link (link (link
    (leaf 67485 67495 (by decide +kernel)) (link
    (leaf 67495 67509 (by decide +kernel))
    (leaf 67509 67528 (by decide +kernel)))) (link (link
    (leaf 67528 67603 (by decide +kernel))
    (leaf 67603 67608 (by decide +kernel))) (link
    (leaf 67608 67614 (by decide +kernel))
    (leaf 67614 67622 (by decide +kernel))))) (link (link (link
    (leaf 67622 67636 (by decide +kernel))
    (leaf 67636 67653 (by decide +kernel))) (link
    (leaf 67653 67732 (by decide +kernel))
    (leaf 67732 67740 (by decide +kernel)))) (link (link
    (leaf 67740 67751 (by decide +kernel))
    (leaf 67751 67768 (by decide +kernel))) (link
    (leaf 67768 67793 (by decide +kernel))
    (leaf 67793 67865 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block3 : Segment 67865 68672 :=
  (link (link (link (link
    (leaf 67865 67870 (by decide +kernel)) (link
    (leaf 67870 67880 (by decide +kernel))
    (leaf 67880 67892 (by decide +kernel)))) (link (link
    (leaf 67892 67908 (by decide +kernel))
    (leaf 67908 67988 (by decide +kernel))) (link
    (leaf 67988 67995 (by decide +kernel))
    (leaf 67995 68001 (by decide +kernel))))) (link (link (link
    (leaf 68001 68015 (by decide +kernel))
    (leaf 68015 68032 (by decide +kernel))) (link
    (leaf 68032 68117 (by decide +kernel))
    (leaf 68117 68126 (by decide +kernel)))) (link (link
    (leaf 68126 68139 (by decide +kernel))
    (leaf 68139 68155 (by decide +kernel))) (link
    (leaf 68155 68185 (by decide +kernel))
    (leaf 68185 68252 (by decide +kernel)))))) (link (link (link
    (leaf 68252 68261 (by decide +kernel)) (link
    (leaf 68261 68277 (by decide +kernel))
    (leaf 68277 68298 (by decide +kernel)))) (link (link
    (leaf 68298 68379 (by decide +kernel))
    (leaf 68379 68388 (by decide +kernel))) (link
    (leaf 68388 68400 (by decide +kernel))
    (leaf 68400 68416 (by decide +kernel))))) (link (link (link
    (leaf 68416 68483 (by decide +kernel))
    (leaf 68483 68512 (by decide +kernel))) (link
    (leaf 68512 68527 (by decide +kernel))
    (leaf 68527 68549 (by decide +kernel)))) (link (link
    (leaf 68549 68634 (by decide +kernel))
    (leaf 68634 68642 (by decide +kernel))) (link
    (leaf 68642 68655 (by decide +kernel))
    (leaf 68655 68672 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block4 : Segment 68672 69963 :=
  (link (link (link (link
    (leaf 68672 68762 (by decide +kernel)) (link
    (leaf 68762 68770 (by decide +kernel))
    (leaf 68770 68784 (by decide +kernel)))) (link (link
    (leaf 68784 68805 (by decide +kernel))
    (leaf 68805 68895 (by decide +kernel))) (link
    (leaf 68895 68908 (by decide +kernel))
    (leaf 68908 68927 (by decide +kernel))))) (link (link (link
    (leaf 68927 69020 (by decide +kernel))
    (leaf 69020 69031 (by decide +kernel))) (link
    (leaf 69031 69049 (by decide +kernel))
    (leaf 69049 69082 (by decide +kernel)))) (link (link
    (leaf 69082 69157 (by decide +kernel))
    (leaf 69157 69171 (by decide +kernel))) (link
    (leaf 69171 69193 (by decide +kernel))
    (leaf 69193 69284 (by decide +kernel)))))) (link (link (link
    (leaf 69284 69300 (by decide +kernel)) (link
    (leaf 69300 69333 (by decide +kernel))
    (leaf 69333 69416 (by decide +kernel)))) (link (link
    (leaf 69416 69431 (by decide +kernel))
    (leaf 69431 69457 (by decide +kernel))) (link
    (leaf 69457 69544 (by decide +kernel))
    (leaf 69544 69563 (by decide +kernel))))) (link (link (link
    (leaf 69563 69665 (by decide +kernel))
    (leaf 69665 69680 (by decide +kernel))) (link
    (leaf 69680 69707 (by decide +kernel))
    (leaf 69707 69801 (by decide +kernel)))) (link (link
    (leaf 69801 69819 (by decide +kernel))
    (leaf 69819 69924 (by decide +kernel))) (link
    (leaf 69924 69938 (by decide +kernel))
    (leaf 69938 69963 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block5 : Segment 69963 72632 :=
  (link (link (link (link
    (leaf 69963 70061 (by decide +kernel)) (link
    (leaf 70061 70090 (by decide +kernel))
    (leaf 70090 70189 (by decide +kernel)))) (link (link
    (leaf 70189 70210 (by decide +kernel))
    (leaf 70210 70315 (by decide +kernel))) (link
    (leaf 70315 70336 (by decide +kernel))
    (leaf 70336 70445 (by decide +kernel))))) (link (link (link
    (leaf 70445 70470 (by decide +kernel))
    (leaf 70470 70577 (by decide +kernel))) (link
    (leaf 70577 70609 (by decide +kernel))
    (leaf 70609 70709 (by decide +kernel)))) (link (link
    (leaf 70709 70747 (by decide +kernel))
    (leaf 70747 70848 (by decide +kernel))) (link
    (leaf 70848 70962 (by decide +kernel))
    (leaf 70962 70989 (by decide +kernel)))))) (link (link (link
    (leaf 70989 71097 (by decide +kernel)) (link
    (leaf 71097 71215 (by decide +kernel))
    (leaf 71215 71246 (by decide +kernel)))) (link (link
    (leaf 71246 71358 (by decide +kernel))
    (leaf 71358 71478 (by decide +kernel))) (link
    (leaf 71478 71511 (by decide +kernel))
    (leaf 71511 71629 (by decide +kernel))))) (link (link (link
    (leaf 71629 71747 (by decide +kernel))
    (leaf 71747 71869 (by decide +kernel))) (link
    (leaf 71869 71995 (by decide +kernel))
    (leaf 71995 72123 (by decide +kernel)))) (link (link
    (leaf 72123 72249 (by decide +kernel))
    (leaf 72249 72374 (by decide +kernel))) (link
    (leaf 72374 72504 (by decide +kernel))
    (leaf 72504 72632 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block6 : Segment 72632 82286 :=
  (link (link (link (link
    (leaf 72632 72761 (by decide +kernel)) (link
    (leaf 72761 72890 (by decide +kernel))
    (leaf 72890 73020 (by decide +kernel)))) (link (link
    (leaf 73020 73149 (by decide +kernel))
    (leaf 73149 73281 (by decide +kernel))) (link
    (leaf 73281 73408 (by decide +kernel))
    (leaf 73408 73540 (by decide +kernel))))) (link (link (link
    (leaf 73540 73673 (by decide +kernel))
    (leaf 73673 73805 (by decide +kernel))) (link
    (leaf 73805 73945 (by decide +kernel))
    (leaf 73945 74182 (by decide +kernel)))) (link (link
    (leaf 74182 74317 (by decide +kernel))
    (leaf 74317 74462 (by decide +kernel))) (link
    (leaf 74462 74703 (by decide +kernel))
    (leaf 74703 74955 (by decide +kernel)))))) (link (link (link
    (leaf 74955 75108 (by decide +kernel)) (link
    (leaf 75108 75470 (by decide +kernel))
    (leaf 75470 75735 (by decide +kernel)))) (link (link
    (leaf 75735 76126 (by decide +kernel))
    (leaf 76126 76686 (by decide +kernel))) (link
    (leaf 76686 77246 (by decide +kernel))
    (leaf 77246 77806 (by decide +kernel))))) (link (link (link
    (leaf 77806 78366 (by decide +kernel))
    (leaf 78366 78926 (by decide +kernel))) (link
    (leaf 78926 79486 (by decide +kernel))
    (leaf 79486 80046 (by decide +kernel)))) (link (link
    (leaf 80046 80606 (by decide +kernel))
    (leaf 80606 81166 (by decide +kernel))) (link
    (leaf 81166 81726 (by decide +kernel))
    (leaf 81726 82286 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block7 : Segment 82286 83343 :=
  (link (link (link (link
    (leaf 82286 82703 (by decide +kernel)) (link
    (leaf 82703 82706 (by decide +kernel))
    (leaf 82706 82709 (by decide +kernel)))) (link (link
    (leaf 82709 82714 (by decide +kernel))
    (leaf 82714 82721 (by decide +kernel))) (link
    (leaf 82721 82731 (by decide +kernel))
    (leaf 82731 82747 (by decide +kernel))))) (link (link (link
    (leaf 82747 82768 (by decide +kernel))
    (leaf 82768 82834 (by decide +kernel))) (link
    (leaf 82834 82838 (by decide +kernel))
    (leaf 82838 82845 (by decide +kernel)))) (link (link
    (leaf 82845 82854 (by decide +kernel))
    (leaf 82854 82868 (by decide +kernel))) (link
    (leaf 82868 82889 (by decide +kernel))
    (leaf 82889 82956 (by decide +kernel)))))) (link (link (link
    (leaf 82956 82961 (by decide +kernel)) (link
    (leaf 82961 82965 (by decide +kernel))
    (leaf 82965 82969 (by decide +kernel)))) (link (link
    (leaf 82969 82976 (by decide +kernel))
    (leaf 82976 82985 (by decide +kernel))) (link
    (leaf 82985 83000 (by decide +kernel))
    (leaf 83000 83020 (by decide +kernel))))) (link (link (link
    (leaf 83020 83087 (by decide +kernel))
    (leaf 83087 83092 (by decide +kernel))) (link
    (leaf 83092 83097 (by decide +kernel))
    (leaf 83097 83104 (by decide +kernel)))) (link (link
    (leaf 83104 83113 (by decide +kernel))
    (leaf 83113 83128 (by decide +kernel))) (link
    (leaf 83128 83148 (by decide +kernel))
    (leaf 83148 83343 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block8 : Segment 83343 83988 :=
  (link (link (link (link
    (leaf 83343 83349 (by decide +kernel)) (link
    (leaf 83349 83354 (by decide +kernel))
    (leaf 83354 83362 (by decide +kernel)))) (link (link
    (leaf 83362 83373 (by decide +kernel))
    (leaf 83373 83390 (by decide +kernel))) (link
    (leaf 83390 83470 (by decide +kernel))
    (leaf 83470 83476 (by decide +kernel))))) (link (link (link
    (leaf 83476 83481 (by decide +kernel))
    (leaf 83481 83486 (by decide +kernel))) (link
    (leaf 83486 83496 (by decide +kernel))
    (leaf 83496 83511 (by decide +kernel)))) (link (link
    (leaf 83511 83531 (by decide +kernel))
    (leaf 83531 83601 (by decide +kernel))) (link
    (leaf 83601 83609 (by decide +kernel))
    (leaf 83609 83617 (by decide +kernel)))))) (link (link (link
    (leaf 83617 83632 (by decide +kernel)) (link
    (leaf 83632 83652 (by decide +kernel))
    (leaf 83652 83729 (by decide +kernel)))) (link (link
    (leaf 83729 83734 (by decide +kernel))
    (leaf 83734 83741 (by decide +kernel))) (link
    (leaf 83741 83748 (by decide +kernel))
    (leaf 83748 83763 (by decide +kernel))))) (link (link (link
    (leaf 83763 83783 (by decide +kernel))
    (leaf 83783 83857 (by decide +kernel))) (link
    (leaf 83857 83862 (by decide +kernel))
    (leaf 83862 83868 (by decide +kernel)))) (link (link
    (leaf 83868 83876 (by decide +kernel))
    (leaf 83876 83889 (by decide +kernel))) (link
    (leaf 83889 83907 (by decide +kernel))
    (leaf 83907 83988 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block9 : Segment 83988 84818 :=
  (link (link (link (link
    (leaf 83988 83994 (by decide +kernel)) (link
    (leaf 83994 84004 (by decide +kernel))
    (leaf 84004 84019 (by decide +kernel)))) (link (link
    (leaf 84019 84041 (by decide +kernel))
    (leaf 84041 84117 (by decide +kernel))) (link
    (leaf 84117 84123 (by decide +kernel))
    (leaf 84123 84133 (by decide +kernel))))) (link (link (link
    (leaf 84133 84147 (by decide +kernel))
    (leaf 84147 84167 (by decide +kernel))) (link
    (leaf 84167 84248 (by decide +kernel))
    (leaf 84248 84254 (by decide +kernel)))) (link (link
    (leaf 84254 84266 (by decide +kernel))
    (leaf 84266 84283 (by decide +kernel))) (link
    (leaf 84283 84317 (by decide +kernel))
    (leaf 84317 84380 (by decide +kernel)))))) (link (link (link
    (leaf 84380 84392 (by decide +kernel)) (link
    (leaf 84392 84410 (by decide +kernel))
    (leaf 84410 84446 (by decide +kernel)))) (link (link
    (leaf 84446 84507 (by decide +kernel))
    (leaf 84507 84513 (by decide +kernel))) (link
    (leaf 84513 84527 (by decide +kernel))
    (leaf 84527 84548 (by decide +kernel))))) (link (link (link
    (leaf 84548 84632 (by decide +kernel))
    (leaf 84632 84640 (by decide +kernel))) (link
    (leaf 84640 84654 (by decide +kernel))
    (leaf 84654 84673 (by decide +kernel)))) (link (link
    (leaf 84673 84760 (by decide +kernel))
    (leaf 84760 84772 (by decide +kernel))) (link
    (leaf 84772 84789 (by decide +kernel))
    (leaf 84789 84818 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block10 : Segment 84818 86201 :=
  (link (link (link (link
    (leaf 84818 84894 (by decide +kernel)) (link
    (leaf 84894 84906 (by decide +kernel))
    (leaf 84906 84924 (by decide +kernel)))) (link (link
    (leaf 84924 85017 (by decide +kernel))
    (leaf 85017 85028 (by decide +kernel))) (link
    (leaf 85028 85042 (by decide +kernel))
    (leaf 85042 85063 (by decide +kernel))))) (link (link (link
    (leaf 85063 85151 (by decide +kernel))
    (leaf 85151 85168 (by decide +kernel))) (link
    (leaf 85168 85196 (by decide +kernel))
    (leaf 85196 85283 (by decide +kernel)))) (link (link
    (leaf 85283 85298 (by decide +kernel))
    (leaf 85298 85323 (by decide +kernel))) (link
    (leaf 85323 85411 (by decide +kernel))
    (leaf 85411 85426 (by decide +kernel)))))) (link (link (link
    (leaf 85426 85451 (by decide +kernel)) (link
    (leaf 85451 85542 (by decide +kernel))
    (leaf 85542 85562 (by decide +kernel)))) (link (link
    (leaf 85562 85662 (by decide +kernel))
    (leaf 85662 85674 (by decide +kernel))) (link
    (leaf 85674 85696 (by decide +kernel))
    (leaf 85696 85794 (by decide +kernel))))) (link (link (link
    (leaf 85794 85813 (by decide +kernel))
    (leaf 85813 85848 (by decide +kernel))) (link
    (leaf 85848 85936 (by decide +kernel))
    (leaf 85936 85967 (by decide +kernel)))) (link (link
    (leaf 85967 86058 (by decide +kernel))
    (leaf 86058 86081 (by decide +kernel))) (link
    (leaf 86081 86181 (by decide +kernel))
    (leaf 86181 86201 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block11 : Segment 86201 89162 :=
  (link (link (link (link
    (leaf 86201 86307 (by decide +kernel)) (link
    (leaf 86307 86330 (by decide +kernel))
    (leaf 86330 86438 (by decide +kernel)))) (link (link
    (leaf 86438 86458 (by decide +kernel))
    (leaf 86458 86567 (by decide +kernel))) (link
    (leaf 86567 86589 (by decide +kernel))
    (leaf 86589 86697 (by decide +kernel))))) (link (link (link
    (leaf 86697 86724 (by decide +kernel))
    (leaf 86724 86833 (by decide +kernel))) (link
    (leaf 86833 86871 (by decide +kernel))
    (leaf 86871 86972 (by decide +kernel)))) (link (link
    (leaf 86972 87087 (by decide +kernel))
    (leaf 87087 87124 (by decide +kernel))) (link
    (leaf 87124 87230 (by decide +kernel))
    (leaf 87230 87347 (by decide +kernel)))))) (link (link (link
    (leaf 87347 87386 (by decide +kernel)) (link
    (leaf 87386 87500 (by decide +kernel))
    (leaf 87500 87616 (by decide +kernel)))) (link (link
    (leaf 87616 87736 (by decide +kernel))
    (leaf 87736 87861 (by decide +kernel))) (link
    (leaf 87861 87987 (by decide +kernel))
    (leaf 87987 88099 (by decide +kernel))))) (link (link (link
    (leaf 88099 88153 (by decide +kernel))
    (leaf 88153 88289 (by decide +kernel))) (link
    (leaf 88289 88500 (by decide +kernel))
    (leaf 88500 88631 (by decide +kernel)))) (link (link
    (leaf 88631 88764 (by decide +kernel))
    (leaf 88764 88896 (by decide +kernel))) (link
    (leaf 88896 89030 (by decide +kernel))
    (leaf 89030 89162 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block12 : Segment 89162 99228 :=
  (link (link (link (link
    (leaf 89162 89299 (by decide +kernel)) (link
    (leaf 89299 89533 (by decide +kernel))
    (leaf 89533 89668 (by decide +kernel)))) (link (link
    (leaf 89668 89800 (by decide +kernel))
    (leaf 89800 89937 (by decide +kernel))) (link
    (leaf 89937 90179 (by decide +kernel))
    (leaf 90179 90315 (by decide +kernel))))) (link (link (link
    (leaf 90315 90475 (by decide +kernel))
    (leaf 90475 90702 (by decide +kernel))) (link
    (leaf 90702 90953 (by decide +kernel))
    (leaf 90953 91181 (by decide +kernel)))) (link (link
    (leaf 91181 91467 (by decide +kernel))
    (leaf 91467 91730 (by decide +kernel))) (link
    (leaf 91730 92114 (by decide +kernel))
    (leaf 92114 92628 (by decide +kernel)))))) (link (link (link
    (leaf 92628 93188 (by decide +kernel)) (link
    (leaf 93188 93748 (by decide +kernel))
    (leaf 93748 94308 (by decide +kernel)))) (link (link
    (leaf 94308 94868 (by decide +kernel))
    (leaf 94868 95428 (by decide +kernel))) (link
    (leaf 95428 95988 (by decide +kernel))
    (leaf 95988 96548 (by decide +kernel))))) (link (link (link
    (leaf 96548 97108 (by decide +kernel))
    (leaf 97108 97668 (by decide +kernel))) (link
    (leaf 97668 98228 (by decide +kernel))
    (leaf 98228 98788 (by decide +kernel)))) (link (link
    (leaf 98788 99216 (by decide +kernel))
    (leaf 99216 99219 (by decide +kernel))) (link
    (leaf 99219 99222 (by decide +kernel))
    (leaf 99222 99228 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block13 : Segment 99228 99738 :=
  (link (link (link (link
    (leaf 99228 99236 (by decide +kernel)) (link
    (leaf 99236 99248 (by decide +kernel))
    (leaf 99248 99266 (by decide +kernel)))) (link (link
    (leaf 99266 99337 (by decide +kernel))
    (leaf 99337 99345 (by decide +kernel))) (link
    (leaf 99345 99349 (by decide +kernel))
    (leaf 99349 99352 (by decide +kernel))))) (link (link (link
    (leaf 99352 99358 (by decide +kernel))
    (leaf 99358 99365 (by decide +kernel))) (link
    (leaf 99365 99375 (by decide +kernel))
    (leaf 99375 99390 (by decide +kernel)))) (link (link
    (leaf 99390 99422 (by decide +kernel))
    (leaf 99422 99472 (by decide +kernel))) (link
    (leaf 99472 99478 (by decide +kernel))
    (leaf 99478 99482 (by decide +kernel)))))) (link (link (link
    (leaf 99482 99489 (by decide +kernel)) (link
    (leaf 99489 99498 (by decide +kernel))
    (leaf 99498 99511 (by decide +kernel)))) (link (link
    (leaf 99511 99526 (by decide +kernel))
    (leaf 99526 99597 (by decide +kernel))) (link
    (leaf 99597 99603 (by decide +kernel))
    (leaf 99603 99607 (by decide +kernel))))) (link (link (link
    (leaf 99607 99613 (by decide +kernel))
    (leaf 99613 99621 (by decide +kernel))) (link
    (leaf 99621 99630 (by decide +kernel))
    (leaf 99630 99643 (by decide +kernel)))) (link (link
    (leaf 99643 99661 (by decide +kernel))
    (leaf 99661 99727 (by decide +kernel))) (link
    (leaf 99727 99733 (by decide +kernel))
    (leaf 99733 99738 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block14 : Segment 99738 100509 :=
  (link (link (link (link
    (leaf 99738 99747 (by decide +kernel)) (link
    (leaf 99747 99759 (by decide +kernel))
    (leaf 99759 99777 (by decide +kernel)))) (link (link
    (leaf 99777 99982 (by decide +kernel))
    (leaf 99982 99986 (by decide +kernel))) (link
    (leaf 99986 99993 (by decide +kernel))
    (leaf 99993 100000 (by decide +kernel))))) (link (link (link
    (leaf 100000 100012 (by decide +kernel))
    (leaf 100012 100029 (by decide +kernel))) (link
    (leaf 100029 100113 (by decide +kernel))
    (leaf 100113 100117 (by decide +kernel)))) (link (link
    (leaf 100117 100123 (by decide +kernel))
    (leaf 100123 100130 (by decide +kernel))) (link
    (leaf 100130 100140 (by decide +kernel))
    (leaf 100140 100152 (by decide +kernel)))))) (link (link (link
    (leaf 100152 100170 (by decide +kernel)) (link
    (leaf 100170 100242 (by decide +kernel))
    (leaf 100242 100247 (by decide +kernel)))) (link (link
    (leaf 100247 100255 (by decide +kernel))
    (leaf 100255 100264 (by decide +kernel))) (link
    (leaf 100264 100279 (by decide +kernel))
    (leaf 100279 100299 (by decide +kernel))))) (link (link (link
    (leaf 100299 100373 (by decide +kernel))
    (leaf 100373 100380 (by decide +kernel))) (link
    (leaf 100380 100387 (by decide +kernel))
    (leaf 100387 100398 (by decide +kernel)))) (link (link
    (leaf 100398 100411 (by decide +kernel))
    (leaf 100411 100432 (by decide +kernel))) (link
    (leaf 100432 100501 (by decide +kernel))
    (leaf 100501 100509 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block15 : Segment 100509 101283 :=
  (link (link (link (link
    (leaf 100509 100518 (by decide +kernel)) (link
    (leaf 100518 100533 (by decide +kernel))
    (leaf 100533 100554 (by decide +kernel)))) (link (link
    (leaf 100554 100630 (by decide +kernel))
    (leaf 100630 100635 (by decide +kernel))) (link
    (leaf 100635 100642 (by decide +kernel))
    (leaf 100642 100650 (by decide +kernel))))) (link (link (link
    (leaf 100650 100659 (by decide +kernel))
    (leaf 100659 100671 (by decide +kernel))) (link
    (leaf 100671 100691 (by decide +kernel))
    (leaf 100691 100760 (by decide +kernel)))) (link (link
    (leaf 100760 100767 (by decide +kernel))
    (leaf 100767 100779 (by decide +kernel))) (link
    (leaf 100779 100796 (by decide +kernel))
    (leaf 100796 100835 (by decide +kernel)))))) (link (link (link
    (leaf 100835 100893 (by decide +kernel)) (link
    (leaf 100893 100902 (by decide +kernel))
    (leaf 100902 100913 (by decide +kernel)))) (link (link
    (leaf 100913 100931 (by decide +kernel))
    (leaf 100931 101014 (by decide +kernel))) (link
    (leaf 101014 101022 (by decide +kernel))
    (leaf 101022 101032 (by decide +kernel))))) (link (link (link
    (leaf 101032 101048 (by decide +kernel))
    (leaf 101048 101073 (by decide +kernel))) (link
    (leaf 101073 101150 (by decide +kernel))
    (leaf 101150 101159 (by decide +kernel)))) (link (link
    (leaf 101159 101171 (by decide +kernel))
    (leaf 101171 101189 (by decide +kernel))) (link
    (leaf 101189 101273 (by decide +kernel))
    (leaf 101273 101283 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16 : Segment 101283 102447 :=
  (link (link (link (link
    (leaf 101283 101297 (by decide +kernel)) (link
    (leaf 101297 101319 (by decide +kernel))
    (leaf 101319 101403 (by decide +kernel)))) (link (link
    (leaf 101403 101411 (by decide +kernel))
    (leaf 101411 101422 (by decide +kernel))) (link
    (leaf 101422 101439 (by decide +kernel))
    (leaf 101439 101530 (by decide +kernel))))) (link (link (link
    (leaf 101530 101541 (by decide +kernel))
    (leaf 101541 101556 (by decide +kernel))) (link
    (leaf 101556 101580 (by decide +kernel))
    (leaf 101580 101663 (by decide +kernel)))) (link (link
    (leaf 101663 101676 (by decide +kernel))
    (leaf 101676 101691 (by decide +kernel))) (link
    (leaf 101691 101720 (by decide +kernel))
    (leaf 101720 101798 (by decide +kernel)))))) (link (link (link
    (leaf 101798 101813 (by decide +kernel)) (link
    (leaf 101813 101841 (by decide +kernel))
    (leaf 101841 101925 (by decide +kernel)))) (link (link
    (leaf 101925 101939 (by decide +kernel))
    (leaf 101939 101958 (by decide +kernel))) (link
    (leaf 101958 102049 (by decide +kernel))
    (leaf 102049 102064 (by decide +kernel))))) (link (link (link
    (leaf 102064 102088 (by decide +kernel))
    (leaf 102088 102179 (by decide +kernel))) (link
    (leaf 102179 102195 (by decide +kernel))
    (leaf 102195 102218 (by decide +kernel)))) (link (link
    (leaf 102218 102311 (by decide +kernel))
    (leaf 102311 102328 (by decide +kernel))) (link
    (leaf 102328 102369 (by decide +kernel))
    (leaf 102369 102447 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block17 : Segment 102447 104501 :=
  (link (link (link (link
    (leaf 102447 102466 (by decide +kernel)) (link
    (leaf 102466 102564 (by decide +kernel))
    (leaf 102564 102581 (by decide +kernel)))) (link (link
    (leaf 102581 102614 (by decide +kernel))
    (leaf 102614 102703 (by decide +kernel))) (link
    (leaf 102703 102725 (by decide +kernel))
    (leaf 102725 102826 (by decide +kernel))))) (link (link (link
    (leaf 102826 102846 (by decide +kernel))
    (leaf 102846 102951 (by decide +kernel))) (link
    (leaf 102951 102968 (by decide +kernel))
    (leaf 102968 102999 (by decide +kernel)))) (link (link
    (leaf 102999 103094 (by decide +kernel))
    (leaf 103094 103134 (by decide +kernel))) (link
    (leaf 103134 103223 (by decide +kernel))
    (leaf 103223 103260 (by decide +kernel)))))) (link (link (link
    (leaf 103260 103353 (by decide +kernel)) (link
    (leaf 103353 103467 (by decide +kernel))
    (leaf 103467 103488 (by decide +kernel)))) (link (link
    (leaf 103488 103597 (by decide +kernel))
    (leaf 103597 103625 (by decide +kernel))) (link
    (leaf 103625 103732 (by decide +kernel))
    (leaf 103732 103757 (by decide +kernel))))) (link (link (link
    (leaf 103757 103865 (by decide +kernel))
    (leaf 103865 103982 (by decide +kernel))) (link
    (leaf 103982 104007 (by decide +kernel))
    (leaf 104007 104119 (by decide +kernel)))) (link (link
    (leaf 104119 104239 (by decide +kernel))
    (leaf 104239 104262 (by decide +kernel))) (link
    (leaf 104262 104380 (by decide +kernel))
    (leaf 104380 104501 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block18 : Segment 104501 110696 :=
  (link (link (link (link
    (leaf 104501 104531 (by decide +kernel)) (link
    (leaf 104531 104649 (by decide +kernel))
    (leaf 104649 104770 (by decide +kernel)))) (link (link
    (leaf 104770 104894 (by decide +kernel))
    (leaf 104894 105020 (by decide +kernel))) (link
    (leaf 105020 105144 (by decide +kernel))
    (leaf 105144 105272 (by decide +kernel))))) (link (link (link
    (leaf 105272 105304 (by decide +kernel))
    (leaf 105304 105432 (by decide +kernel))) (link
    (leaf 105432 105557 (by decide +kernel))
    (leaf 105557 105685 (by decide +kernel)))) (link (link
    (leaf 105685 105819 (by decide +kernel))
    (leaf 105819 106045 (by decide +kernel))) (link
    (leaf 106045 106174 (by decide +kernel))
    (leaf 106174 106306 (by decide +kernel)))))) (link (link (link
    (leaf 106306 106438 (by decide +kernel)) (link
    (leaf 106438 106570 (by decide +kernel))
    (leaf 106570 106708 (by decide +kernel)))) (link (link
    (leaf 106708 106948 (by decide +kernel))
    (leaf 106948 107085 (by decide +kernel))) (link
    (leaf 107085 107230 (by decide +kernel))
    (leaf 107230 107473 (by decide +kernel))))) (link (link (link
    (leaf 107473 107724 (by decide +kernel))
    (leaf 107724 107981 (by decide +kernel))) (link
    (leaf 107981 108240 (by decide +kernel))
    (leaf 108240 108513 (by decide +kernel)))) (link (link
    (leaf 108513 109016 (by decide +kernel))
    (leaf 109016 109576 (by decide +kernel))) (link
    (leaf 109576 110136 (by decide +kernel))
    (leaf 110136 110696 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block19 : Segment 110696 116138 :=
  (link (link (link (link
    (leaf 110696 111256 (by decide +kernel)) (link
    (leaf 111256 111816 (by decide +kernel))
    (leaf 111816 112376 (by decide +kernel)))) (link (link
    (leaf 112376 112936 (by decide +kernel))
    (leaf 112936 113496 (by decide +kernel))) (link
    (leaf 113496 114056 (by decide +kernel))
    (leaf 114056 114616 (by decide +kernel))))) (link (link (link
    (leaf 114616 115176 (by decide +kernel))
    (leaf 115176 115731 (by decide +kernel))) (link
    (leaf 115731 115735 (by decide +kernel))
    (leaf 115735 115740 (by decide +kernel)))) (link (link
    (leaf 115740 115750 (by decide +kernel))
    (leaf 115750 115766 (by decide +kernel))) (link
    (leaf 115766 115789 (by decide +kernel))
    (leaf 115789 115859 (by decide +kernel)))))) (link (link (link
    (leaf 115859 115864 (by decide +kernel)) (link
    (leaf 115864 115869 (by decide +kernel))
    (leaf 115869 115879 (by decide +kernel)))) (link (link
    (leaf 115879 115893 (by decide +kernel))
    (leaf 115893 115913 (by decide +kernel))) (link
    (leaf 115913 115983 (by decide +kernel))
    (leaf 115983 115987 (by decide +kernel))))) (link (link (link
    (leaf 115987 115993 (by decide +kernel))
    (leaf 115993 115999 (by decide +kernel))) (link
    (leaf 115999 116010 (by decide +kernel))
    (leaf 116010 116027 (by decide +kernel)))) (link (link
    (leaf 116027 116055 (by decide +kernel))
    (leaf 116055 116119 (by decide +kernel))) (link
    (leaf 116119 116126 (by decide +kernel))
    (leaf 116126 116138 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block20 : Segment 116138 117019 :=
  (link (link (link (link
    (leaf 116138 116157 (by decide +kernel)) (link
    (leaf 116157 116237 (by decide +kernel))
    (leaf 116237 116242 (by decide +kernel)))) (link (link
    (leaf 116242 116247 (by decide +kernel))
    (leaf 116247 116254 (by decide +kernel))) (link
    (leaf 116254 116263 (by decide +kernel))
    (leaf 116263 116277 (by decide +kernel))))) (link (link (link
    (leaf 116277 116298 (by decide +kernel))
    (leaf 116298 116370 (by decide +kernel))) (link
    (leaf 116370 116377 (by decide +kernel))
    (leaf 116377 116385 (by decide +kernel)))) (link (link
    (leaf 116385 116397 (by decide +kernel))
    (leaf 116397 116416 (by decide +kernel))) (link
    (leaf 116416 116624 (by decide +kernel))
    (leaf 116624 116629 (by decide +kernel)))))) (link (link (link
    (leaf 116629 116637 (by decide +kernel)) (link
    (leaf 116637 116647 (by decide +kernel))
    (leaf 116647 116662 (by decide +kernel)))) (link (link
    (leaf 116662 116685 (by decide +kernel))
    (leaf 116685 116757 (by decide +kernel))) (link
    (leaf 116757 116764 (by decide +kernel))
    (leaf 116764 116772 (by decide +kernel))))) (link (link (link
    (leaf 116772 116786 (by decide +kernel))
    (leaf 116786 116808 (by decide +kernel))) (link
    (leaf 116808 116885 (by decide +kernel))
    (leaf 116885 116894 (by decide +kernel)))) (link (link
    (leaf 116894 116905 (by decide +kernel))
    (leaf 116905 116926 (by decide +kernel))) (link
    (leaf 116926 117013 (by decide +kernel))
    (leaf 117013 117019 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block21 : Segment 117019 117986 :=
  (link (link (link (link
    (leaf 117019 117027 (by decide +kernel)) (link
    (leaf 117027 117041 (by decide +kernel))
    (leaf 117041 117063 (by decide +kernel)))) (link (link
    (leaf 117063 117143 (by decide +kernel))
    (leaf 117143 117150 (by decide +kernel))) (link
    (leaf 117150 117163 (by decide +kernel))
    (leaf 117163 117182 (by decide +kernel))))) (link (link (link
    (leaf 117182 117269 (by decide +kernel))
    (leaf 117269 117277 (by decide +kernel))) (link
    (leaf 117277 117289 (by decide +kernel))
    (leaf 117289 117308 (by decide +kernel)))) (link (link
    (leaf 117308 117398 (by decide +kernel))
    (leaf 117398 117405 (by decide +kernel))) (link
    (leaf 117405 117415 (by decide +kernel))
    (leaf 117415 117428 (by decide +kernel)))))) (link (link (link
    (leaf 117428 117449 (by decide +kernel)) (link
    (leaf 117449 117532 (by decide +kernel))
    (leaf 117532 117543 (by decide +kernel)))) (link (link
    (leaf 117543 117558 (by decide +kernel))
    (leaf 117558 117590 (by decide +kernel))) (link
    (leaf 117590 117664 (by decide +kernel))
    (leaf 117664 117680 (by decide +kernel))))) (link (link (link
    (leaf 117680 117706 (by decide +kernel))
    (leaf 117706 117792 (by decide +kernel))) (link
    (leaf 117792 117804 (by decide +kernel))
    (leaf 117804 117823 (by decide +kernel)))) (link (link
    (leaf 117823 117915 (by decide +kernel))
    (leaf 117915 117926 (by decide +kernel))) (link
    (leaf 117926 117944 (by decide +kernel))
    (leaf 117944 117986 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block22 : Segment 117986 119856 :=
  (link (link (link (link
    (leaf 117986 118057 (by decide +kernel)) (link
    (leaf 118057 118079 (by decide +kernel))
    (leaf 118079 118174 (by decide +kernel)))) (link (link
    (leaf 118174 118187 (by decide +kernel))
    (leaf 118187 118209 (by decide +kernel))) (link
    (leaf 118209 118304 (by decide +kernel))
    (leaf 118304 118317 (by decide +kernel))))) (link (link (link
    (leaf 118317 118340 (by decide +kernel))
    (leaf 118340 118439 (by decide +kernel))) (link
    (leaf 118439 118461 (by decide +kernel))
    (leaf 118461 118561 (by decide +kernel)))) (link (link
    (leaf 118561 118578 (by decide +kernel))
    (leaf 118578 118607 (by decide +kernel))) (link
    (leaf 118607 118699 (by decide +kernel))
    (leaf 118699 118721 (by decide +kernel)))))) (link (link (link
    (leaf 118721 118822 (by decide +kernel)) (link
    (leaf 118822 118849 (by decide +kernel))
    (leaf 118849 118951 (by decide +kernel)))) (link (link
    (leaf 118951 118974 (by decide +kernel))
    (leaf 118974 119079 (by decide +kernel))) (link
    (leaf 119079 119103 (by decide +kernel))
    (leaf 119103 119211 (by decide +kernel))))) (link (link (link
    (leaf 119211 119246 (by decide +kernel))
    (leaf 119246 119350 (by decide +kernel))) (link
    (leaf 119350 119388 (by decide +kernel))
    (leaf 119388 119484 (by decide +kernel)))) (link (link
    (leaf 119484 119598 (by decide +kernel))
    (leaf 119598 119637 (by decide +kernel))) (link
    (leaf 119637 119741 (by decide +kernel))
    (leaf 119741 119856 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block23 : Segment 119856 124763 :=
  (link (link (link (link
    (leaf 119856 119892 (by decide +kernel)) (link
    (leaf 119892 120005 (by decide +kernel))
    (leaf 120005 120124 (by decide +kernel)))) (link (link
    (leaf 120124 120243 (by decide +kernel))
    (leaf 120243 120291 (by decide +kernel))) (link
    (leaf 120291 120405 (by decide +kernel))
    (leaf 120405 120523 (by decide +kernel))))) (link (link (link
    (leaf 120523 120645 (by decide +kernel))
    (leaf 120645 120771 (by decide +kernel))) (link
    (leaf 120771 120899 (by decide +kernel))
    (leaf 120899 121025 (by decide +kernel)))) (link (link
    (leaf 121025 121158 (by decide +kernel))
    (leaf 121158 121289 (by decide +kernel))) (link
    (leaf 121289 121422 (by decide +kernel))
    (leaf 121422 121572 (by decide +kernel)))))) (link (link (link
    (leaf 121572 121788 (by decide +kernel)) (link
    (leaf 121788 121922 (by decide +kernel))
    (leaf 121922 122058 (by decide +kernel)))) (link (link
    (leaf 122058 122201 (by decide +kernel))
    (leaf 122201 122434 (by decide +kernel))) (link
    (leaf 122434 122571 (by decide +kernel))
    (leaf 122571 122816 (by decide +kernel))))) (link (link (link
    (leaf 122816 122954 (by decide +kernel))
    (leaf 122954 123203 (by decide +kernel))) (link
    (leaf 123203 123343 (by decide +kernel))
    (leaf 123343 123595 (by decide +kernel)))) (link (link
    (leaf 123595 123851 (by decide +kernel))
    (leaf 123851 124110 (by decide +kernel))) (link
    (leaf 124110 124378 (by decide +kernel))
    (leaf 124378 124763 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block24 : Segment 124763 131072 :=
  (link (link (link
    (leaf 124763 125281 (by decide +kernel)) (link
    (leaf 125281 125841 (by decide +kernel))
    (leaf 125841 126401 (by decide +kernel)))) (link
    (leaf 126401 126961 (by decide +kernel)) (link
    (leaf 126961 127521 (by decide +kernel))
    (leaf 127521 128081 (by decide +kernel))))) (link (link
    (leaf 128081 128641 (by decide +kernel)) (link
    (leaf 128641 129201 (by decide +kernel))
    (leaf 129201 129761 (by decide +kernel)))) (link
    (leaf 129761 130321 (by decide +kernel)) (link
    (leaf 130321 130881 (by decide +kernel))
    (leaf 130881 131072 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : Segment 65536 131072 :=
  (link (link (link (link block0 (link block1 block2)) (link block3 (link block4 block5))) (link (link block6 (link block7 block8)) (link block9 (link block10 block11)))) (link (link (link block12 (link block13 block14)) (link block15 (link block16 block17))) (link (link block18 (link block19 block20)) (link (link block21 block22) (link block23 block24)))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H2 := by
  intro b c d x y z w hl hu hbc hcd hdx hxy hyz hzw hbw hw hg
  exact DistinctMeans.sound 4 8 DistinctMeans.checked
    b c d x y z w hl hu (by omega) hbc hcd hdx hxy hyz hzw hbw hw hg
