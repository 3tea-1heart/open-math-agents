import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H2.R1.H3
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386162
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387410
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387817
-- For 8 ≤ b < 15 and total width at most 118. Unlike the two higher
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
theorem block0 : Segment 131072 132761 :=
  (link (link (link (link
    (leaf 131072 131632 (by decide +kernel)) (link
    (leaf 131632 132192 (by decide +kernel))
    (leaf 132192 132238 (by decide +kernel)))) (link (link
    (leaf 132238 132247 (by decide +kernel))
    (leaf 132247 132251 (by decide +kernel))) (link
    (leaf 132251 132259 (by decide +kernel))
    (leaf 132259 132271 (by decide +kernel))))) (link (link (link
    (leaf 132271 132289 (by decide +kernel))
    (leaf 132289 132363 (by decide +kernel))) (link
    (leaf 132363 132375 (by decide +kernel))
    (leaf 132375 132380 (by decide +kernel)))) (link (link
    (leaf 132380 132387 (by decide +kernel))
    (leaf 132387 132399 (by decide +kernel))) (link
    (leaf 132399 132417 (by decide +kernel))
    (leaf 132417 132492 (by decide +kernel)))))) (link (link (link
    (leaf 132492 132498 (by decide +kernel)) (link
    (leaf 132498 132504 (by decide +kernel))
    (leaf 132504 132510 (by decide +kernel)))) (link (link
    (leaf 132510 132520 (by decide +kernel))
    (leaf 132520 132535 (by decide +kernel))) (link
    (leaf 132535 132559 (by decide +kernel))
    (leaf 132559 132623 (by decide +kernel))))) (link (link (link
    (leaf 132623 132629 (by decide +kernel))
    (leaf 132629 132635 (by decide +kernel))) (link
    (leaf 132635 132642 (by decide +kernel))
    (leaf 132642 132652 (by decide +kernel)))) (link (link
    (leaf 132652 132665 (by decide +kernel))
    (leaf 132665 132683 (by decide +kernel))) (link
    (leaf 132683 132755 (by decide +kernel))
    (leaf 132755 132761 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block1 : Segment 132761 133656 :=
  (link (link (link (link
    (leaf 132761 132770 (by decide +kernel)) (link
    (leaf 132770 132784 (by decide +kernel))
    (leaf 132784 132806 (by decide +kernel)))) (link (link
    (leaf 132806 132881 (by decide +kernel))
    (leaf 132881 132887 (by decide +kernel))) (link
    (leaf 132887 132893 (by decide +kernel))
    (leaf 132893 132900 (by decide +kernel))))) (link (link (link
    (leaf 132900 132911 (by decide +kernel))
    (leaf 132911 132926 (by decide +kernel))) (link
    (leaf 132926 132977 (by decide +kernel))
    (leaf 132977 133013 (by decide +kernel)))) (link (link
    (leaf 133013 133021 (by decide +kernel))
    (leaf 133021 133031 (by decide +kernel))) (link
    (leaf 133031 133046 (by decide +kernel))
    (leaf 133046 133070 (by decide +kernel)))))) (link (link (link
    (leaf 133070 133269 (by decide +kernel)) (link
    (leaf 133269 133276 (by decide +kernel))
    (leaf 133276 133285 (by decide +kernel)))) (link (link
    (leaf 133285 133301 (by decide +kernel))
    (leaf 133301 133326 (by decide +kernel))) (link
    (leaf 133326 133400 (by decide +kernel))
    (leaf 133400 133408 (by decide +kernel))))) (link (link (link
    (leaf 133408 133417 (by decide +kernel))
    (leaf 133417 133432 (by decide +kernel))) (link
    (leaf 133432 133454 (by decide +kernel))
    (leaf 133454 133528 (by decide +kernel)))) (link (link
    (leaf 133528 133538 (by decide +kernel))
    (leaf 133538 133552 (by decide +kernel))) (link
    (leaf 133552 133579 (by decide +kernel))
    (leaf 133579 133656 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block2 : Segment 133656 134696 :=
  (link (link (link (link
    (leaf 133656 133662 (by decide +kernel)) (link
    (leaf 133662 133673 (by decide +kernel))
    (leaf 133673 133686 (by decide +kernel)))) (link (link
    (leaf 133686 133712 (by decide +kernel))
    (leaf 133712 133786 (by decide +kernel))) (link
    (leaf 133786 133796 (by decide +kernel))
    (leaf 133796 133810 (by decide +kernel))))) (link (link (link
    (leaf 133810 133834 (by decide +kernel))
    (leaf 133834 133916 (by decide +kernel))) (link
    (leaf 133916 133927 (by decide +kernel))
    (leaf 133927 133942 (by decide +kernel)))) (link (link
    (leaf 133942 133971 (by decide +kernel))
    (leaf 133971 134045 (by decide +kernel))) (link
    (leaf 134045 134056 (by decide +kernel))
    (leaf 134056 134073 (by decide +kernel)))))) (link (link (link
    (leaf 134073 134169 (by decide +kernel)) (link
    (leaf 134169 134178 (by decide +kernel))
    (leaf 134178 134189 (by decide +kernel)))) (link (link
    (leaf 134189 134203 (by decide +kernel))
    (leaf 134203 134230 (by decide +kernel))) (link
    (leaf 134230 134308 (by decide +kernel))
    (leaf 134308 134326 (by decide +kernel))))) (link (link (link
    (leaf 134326 134364 (by decide +kernel))
    (leaf 134364 134437 (by decide +kernel))) (link
    (leaf 134437 134451 (by decide +kernel))
    (leaf 134451 134475 (by decide +kernel)))) (link (link
    (leaf 134475 134562 (by decide +kernel))
    (leaf 134562 134578 (by decide +kernel))) (link
    (leaf 134578 134607 (by decide +kernel))
    (leaf 134607 134696 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block3 : Segment 134696 136648 :=
  (link (link (link (link
    (leaf 134696 134715 (by decide +kernel)) (link
    (leaf 134715 134814 (by decide +kernel))
    (leaf 134814 134828 (by decide +kernel)))) (link (link
    (leaf 134828 134850 (by decide +kernel))
    (leaf 134850 134946 (by decide +kernel))) (link
    (leaf 134946 134962 (by decide +kernel))
    (leaf 134962 134985 (by decide +kernel))))) (link (link (link
    (leaf 134985 135082 (by decide +kernel))
    (leaf 135082 135107 (by decide +kernel))) (link
    (leaf 135107 135206 (by decide +kernel))
    (leaf 135206 135221 (by decide +kernel)))) (link (link
    (leaf 135221 135253 (by decide +kernel))
    (leaf 135253 135346 (by decide +kernel))) (link
    (leaf 135346 135377 (by decide +kernel))
    (leaf 135377 135475 (by decide +kernel)))))) (link (link (link
    (leaf 135475 135509 (by decide +kernel)) (link
    (leaf 135509 135604 (by decide +kernel))
    (leaf 135604 135650 (by decide +kernel)))) (link (link
    (leaf 135650 135735 (by decide +kernel))
    (leaf 135735 135781 (by decide +kernel))) (link
    (leaf 135781 135872 (by decide +kernel))
    (leaf 135872 135984 (by decide +kernel))))) (link (link (link
    (leaf 135984 136014 (by decide +kernel))
    (leaf 136014 136120 (by decide +kernel))) (link
    (leaf 136120 136235 (by decide +kernel))
    (leaf 136235 136271 (by decide +kernel)))) (link (link
    (leaf 136271 136380 (by decide +kernel))
    (leaf 136380 136497 (by decide +kernel))) (link
    (leaf 136497 136536 (by decide +kernel))
    (leaf 136536 136648 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block4 : Segment 136648 143082 :=
  (link (link (link (link
    (leaf 136648 136765 (by decide +kernel)) (link
    (leaf 136765 136886 (by decide +kernel))
    (leaf 136886 137010 (by decide +kernel)))) (link (link
    (leaf 137010 137136 (by decide +kernel))
    (leaf 137136 137175 (by decide +kernel))) (link
    (leaf 137175 137298 (by decide +kernel))
    (leaf 137298 137429 (by decide +kernel))))) (link (link (link
    (leaf 137429 137553 (by decide +kernel))
    (leaf 137553 137686 (by decide +kernel))) (link
    (leaf 137686 137851 (by decide +kernel))
    (leaf 137851 138041 (by decide +kernel)))) (link (link
    (leaf 138041 138173 (by decide +kernel))
    (leaf 138173 138306 (by decide +kernel))) (link
    (leaf 138306 138438 (by decide +kernel))
    (leaf 138438 138576 (by decide +kernel)))))) (link (link (link
    (leaf 138576 138813 (by decide +kernel)) (link
    (leaf 138813 138946 (by decide +kernel))
    (leaf 138946 139084 (by decide +kernel)))) (link (link
    (leaf 139084 139329 (by decide +kernel))
    (leaf 139329 139466 (by decide +kernel))) (link
    (leaf 139466 139716 (by decide +kernel))
    (leaf 139716 139857 (by decide +kernel))))) (link (link (link
    (leaf 139857 140111 (by decide +kernel))
    (leaf 140111 140367 (by decide +kernel))) (link
    (leaf 140367 140630 (by decide +kernel))
    (leaf 140630 141009 (by decide +kernel)))) (link (link
    (leaf 141009 141402 (by decide +kernel))
    (leaf 141402 141962 (by decide +kernel))) (link
    (leaf 141962 142522 (by decide +kernel))
    (leaf 142522 143082 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block5 : Segment 143082 149169 :=
  (link (link (link (link
    (leaf 143082 143642 (by decide +kernel)) (link
    (leaf 143642 144202 (by decide +kernel))
    (leaf 144202 144762 (by decide +kernel)))) (link (link
    (leaf 144762 145322 (by decide +kernel))
    (leaf 145322 145882 (by decide +kernel))) (link
    (leaf 145882 146442 (by decide +kernel))
    (leaf 146442 147002 (by decide +kernel))))) (link (link (link
    (leaf 147002 147562 (by decide +kernel))
    (leaf 147562 148122 (by decide +kernel))) (link
    (leaf 148122 148682 (by decide +kernel))
    (leaf 148682 148751 (by decide +kernel)))) (link (link
    (leaf 148751 148760 (by decide +kernel))
    (leaf 148760 148766 (by decide +kernel))) (link
    (leaf 148766 148776 (by decide +kernel))
    (leaf 148776 148792 (by decide +kernel)))))) (link (link (link
    (leaf 148792 148817 (by decide +kernel)) (link
    (leaf 148817 148881 (by decide +kernel))
    (leaf 148881 148893 (by decide +kernel)))) (link (link
    (leaf 148893 148901 (by decide +kernel))
    (leaf 148901 148916 (by decide +kernel))) (link
    (leaf 148916 148939 (by decide +kernel))
    (leaf 148939 149011 (by decide +kernel))))) (link (link (link
    (leaf 149011 149018 (by decide +kernel))
    (leaf 149018 149026 (by decide +kernel))) (link
    (leaf 149026 149038 (by decide +kernel))
    (leaf 149038 149058 (by decide +kernel)))) (link (link
    (leaf 149058 149136 (by decide +kernel))
    (leaf 149136 149147 (by decide +kernel))) (link
    (leaf 149147 149156 (by decide +kernel))
    (leaf 149156 149169 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block6 : Segment 149169 150172 :=
  (link (link (link (link
    (leaf 149169 149190 (by decide +kernel)) (link
    (leaf 149190 149265 (by decide +kernel))
    (leaf 149265 149272 (by decide +kernel)))) (link (link
    (leaf 149272 149279 (by decide +kernel))
    (leaf 149279 149290 (by decide +kernel))) (link
    (leaf 149290 149308 (by decide +kernel))
    (leaf 149308 149393 (by decide +kernel))))) (link (link (link
    (leaf 149393 149401 (by decide +kernel))
    (leaf 149401 149410 (by decide +kernel))) (link
    (leaf 149410 149423 (by decide +kernel))
    (leaf 149423 149442 (by decide +kernel)))) (link (link
    (leaf 149442 149523 (by decide +kernel))
    (leaf 149523 149530 (by decide +kernel))) (link
    (leaf 149530 149538 (by decide +kernel))
    (leaf 149538 149550 (by decide +kernel)))))) (link (link (link
    (leaf 149550 149570 (by decide +kernel)) (link
    (leaf 149570 149653 (by decide +kernel))
    (leaf 149653 149663 (by decide +kernel)))) (link (link
    (leaf 149663 149675 (by decide +kernel))
    (leaf 149675 149693 (by decide +kernel))) (link
    (leaf 149693 149908 (by decide +kernel))
    (leaf 149908 149915 (by decide +kernel))))) (link (link (link
    (leaf 149915 149928 (by decide +kernel))
    (leaf 149928 149945 (by decide +kernel))) (link
    (leaf 149945 149982 (by decide +kernel))
    (leaf 149982 150043 (by decide +kernel)))) (link (link
    (leaf 150043 150054 (by decide +kernel))
    (leaf 150054 150070 (by decide +kernel))) (link
    (leaf 150070 150098 (by decide +kernel))
    (leaf 150098 150172 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block7 : Segment 150172 151365 :=
  (link (link (link (link
    (leaf 150172 150184 (by decide +kernel)) (link
    (leaf 150184 150201 (by decide +kernel))
    (leaf 150201 150235 (by decide +kernel)))) (link (link
    (leaf 150235 150304 (by decide +kernel))
    (leaf 150304 150318 (by decide +kernel))) (link
    (leaf 150318 150339 (by decide +kernel))
    (leaf 150339 150427 (by decide +kernel))))) (link (link (link
    (leaf 150427 150438 (by decide +kernel))
    (leaf 150438 150455 (by decide +kernel))) (link
    (leaf 150455 150497 (by decide +kernel))
    (leaf 150497 150562 (by decide +kernel)))) (link (link
    (leaf 150562 150577 (by decide +kernel))
    (leaf 150577 150600 (by decide +kernel))) (link
    (leaf 150600 150687 (by decide +kernel))
    (leaf 150687 150701 (by decide +kernel)))))) (link (link (link
    (leaf 150701 150723 (by decide +kernel)) (link
    (leaf 150723 150815 (by decide +kernel))
    (leaf 150815 150829 (by decide +kernel)))) (link (link
    (leaf 150829 150850 (by decide +kernel))
    (leaf 150850 150943 (by decide +kernel))) (link
    (leaf 150943 150955 (by decide +kernel))
    (leaf 150955 150974 (by decide +kernel))))) (link (link (link
    (leaf 150974 151070 (by decide +kernel))
    (leaf 151070 151085 (by decide +kernel))) (link
    (leaf 151085 151106 (by decide +kernel))
    (leaf 151106 151203 (by decide +kernel)))) (link (link
    (leaf 151203 151221 (by decide +kernel))
    (leaf 151221 151255 (by decide +kernel))) (link
    (leaf 151255 151341 (by decide +kernel))
    (leaf 151341 151365 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block8 : Segment 151365 153936 :=
  (link (link (link (link
    (leaf 151365 151463 (by decide +kernel)) (link
    (leaf 151463 151485 (by decide +kernel))
    (leaf 151485 151588 (by decide +kernel)))) (link (link
    (leaf 151588 151610 (by decide +kernel))
    (leaf 151610 151716 (by decide +kernel))) (link
    (leaf 151716 151736 (by decide +kernel))
    (leaf 151736 151844 (by decide +kernel))))) (link (link (link
    (leaf 151844 151866 (by decide +kernel))
    (leaf 151866 151974 (by decide +kernel))) (link
    (leaf 151974 151998 (by decide +kernel))
    (leaf 151998 152106 (by decide +kernel)))) (link (link
    (leaf 152106 152129 (by decide +kernel))
    (leaf 152129 152240 (by decide +kernel))) (link
    (leaf 152240 152273 (by decide +kernel))
    (leaf 152273 152380 (by decide +kernel)))))) (link (link (link
    (leaf 152380 152494 (by decide +kernel)) (link
    (leaf 152494 152528 (by decide +kernel))
    (leaf 152528 152637 (by decide +kernel)))) (link (link
    (leaf 152637 152752 (by decide +kernel))
    (leaf 152752 152796 (by decide +kernel))) (link
    (leaf 152796 152901 (by decide +kernel))
    (leaf 152901 153021 (by decide +kernel))))) (link (link (link
    (leaf 153021 153140 (by decide +kernel))
    (leaf 153140 153264 (by decide +kernel))) (link
    (leaf 153264 153315 (by decide +kernel))
    (leaf 153315 153431 (by decide +kernel)))) (link (link
    (leaf 153431 153554 (by decide +kernel))
    (leaf 153554 153677 (by decide +kernel))) (link
    (leaf 153677 153804 (by decide +kernel))
    (leaf 153804 153936 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block9 : Segment 153936 164372 :=
  (link (link (link (link
    (leaf 153936 154066 (by decide +kernel)) (link
    (leaf 154066 154200 (by decide +kernel))
    (leaf 154200 154424 (by decide +kernel)))) (link (link
    (leaf 154424 154557 (by decide +kernel))
    (leaf 154557 154692 (by decide +kernel))) (link
    (leaf 154692 154825 (by decide +kernel))
    (leaf 154825 154968 (by decide +kernel))))) (link (link (link
    (leaf 154968 155201 (by decide +kernel))
    (leaf 155201 155337 (by decide +kernel))) (link
    (leaf 155337 155486 (by decide +kernel))
    (leaf 155486 155718 (by decide +kernel)))) (link (link
    (leaf 155718 155865 (by decide +kernel))
    (leaf 155865 156109 (by decide +kernel))) (link
    (leaf 156109 156362 (by decide +kernel))
    (leaf 156362 156619 (by decide +kernel)))))) (link (link (link
    (leaf 156619 156881 (by decide +kernel)) (link
    (leaf 156881 157262 (by decide +kernel))
    (leaf 157262 157652 (by decide +kernel)))) (link (link
    (leaf 157652 158212 (by decide +kernel))
    (leaf 158212 158772 (by decide +kernel))) (link
    (leaf 158772 159332 (by decide +kernel))
    (leaf 159332 159892 (by decide +kernel))))) (link (link (link
    (leaf 159892 160452 (by decide +kernel))
    (leaf 160452 161012 (by decide +kernel))) (link
    (leaf 161012 161572 (by decide +kernel))
    (leaf 161572 162132 (by decide +kernel)))) (link (link
    (leaf 162132 162692 (by decide +kernel))
    (leaf 162692 163252 (by decide +kernel))) (link
    (leaf 163252 163812 (by decide +kernel))
    (leaf 163812 164372 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block10 : Segment 164372 165924 :=
  (link (link (link (link
    (leaf 164372 164932 (by decide +kernel)) (link
    (leaf 164932 165266 (by decide +kernel))
    (leaf 165266 165278 (by decide +kernel)))) (link (link
    (leaf 165278 165288 (by decide +kernel))
    (leaf 165288 165309 (by decide +kernel))) (link
    (leaf 165309 165389 (by decide +kernel))
    (leaf 165389 165393 (by decide +kernel))))) (link (link (link
    (leaf 165393 165405 (by decide +kernel))
    (leaf 165405 165412 (by decide +kernel))) (link
    (leaf 165412 165423 (by decide +kernel))
    (leaf 165423 165439 (by decide +kernel)))) (link (link
    (leaf 165439 165518 (by decide +kernel))
    (leaf 165518 165525 (by decide +kernel))) (link
    (leaf 165525 165532 (by decide +kernel))
    (leaf 165532 165541 (by decide +kernel)))))) (link (link (link
    (leaf 165541 165557 (by decide +kernel)) (link
    (leaf 165557 165584 (by decide +kernel))
    (leaf 165584 165653 (by decide +kernel)))) (link (link
    (leaf 165653 165663 (by decide +kernel))
    (leaf 165663 165673 (by decide +kernel))) (link
    (leaf 165673 165688 (by decide +kernel))
    (leaf 165688 165713 (by decide +kernel))))) (link (link (link
    (leaf 165713 165781 (by decide +kernel))
    (leaf 165781 165788 (by decide +kernel))) (link
    (leaf 165788 165799 (by decide +kernel))
    (leaf 165799 165815 (by decide +kernel)))) (link (link
    (leaf 165815 165841 (by decide +kernel))
    (leaf 165841 165909 (by decide +kernel))) (link
    (leaf 165909 165916 (by decide +kernel))
    (leaf 165916 165924 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block11 : Segment 165924 166976 :=
  (link (link (link (link
    (leaf 165924 165935 (by decide +kernel)) (link
    (leaf 165935 165953 (by decide +kernel))
    (leaf 165953 166037 (by decide +kernel)))) (link (link
    (leaf 166037 166046 (by decide +kernel))
    (leaf 166046 166059 (by decide +kernel))) (link
    (leaf 166059 166082 (by decide +kernel))
    (leaf 166082 166165 (by decide +kernel))))) (link (link (link
    (leaf 166165 166171 (by decide +kernel))
    (leaf 166171 166179 (by decide +kernel))) (link
    (leaf 166179 166191 (by decide +kernel))
    (leaf 166191 166208 (by decide +kernel)))) (link (link
    (leaf 166208 166294 (by decide +kernel))
    (leaf 166294 166302 (by decide +kernel))) (link
    (leaf 166302 166312 (by decide +kernel))
    (leaf 166312 166331 (by decide +kernel)))))) (link (link (link
    (leaf 166331 166550 (by decide +kernel)) (link
    (leaf 166550 166556 (by decide +kernel))
    (leaf 166556 166568 (by decide +kernel)))) (link (link
    (leaf 166568 166586 (by decide +kernel))
    (leaf 166586 166680 (by decide +kernel))) (link
    (leaf 166680 166687 (by decide +kernel))
    (leaf 166687 166699 (by decide +kernel))))) (link (link (link
    (leaf 166699 166716 (by decide +kernel))
    (leaf 166716 166808 (by decide +kernel))) (link
    (leaf 166808 166818 (by decide +kernel))
    (leaf 166818 166836 (by decide +kernel)))) (link (link
    (leaf 166836 166877 (by decide +kernel))
    (leaf 166877 166945 (by decide +kernel))) (link
    (leaf 166945 166958 (by decide +kernel))
    (leaf 166958 166976 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block12 : Segment 166976 168619 :=
  (link (link (link (link
    (leaf 166976 167067 (by decide +kernel)) (link
    (leaf 167067 167076 (by decide +kernel))
    (leaf 167076 167094 (by decide +kernel)))) (link (link
    (leaf 167094 167195 (by decide +kernel))
    (leaf 167195 167208 (by decide +kernel))) (link
    (leaf 167208 167226 (by decide +kernel))
    (leaf 167226 167324 (by decide +kernel))))) (link (link (link
    (leaf 167324 167336 (by decide +kernel))
    (leaf 167336 167356 (by decide +kernel))) (link
    (leaf 167356 167457 (by decide +kernel))
    (leaf 167457 167469 (by decide +kernel)))) (link (link
    (leaf 167469 167489 (by decide +kernel))
    (leaf 167489 167586 (by decide +kernel))) (link
    (leaf 167586 167606 (by decide +kernel))
    (leaf 167606 167712 (by decide +kernel)))))) (link (link (link
    (leaf 167712 167725 (by decide +kernel)) (link
    (leaf 167725 167743 (by decide +kernel))
    (leaf 167743 167842 (by decide +kernel)))) (link (link
    (leaf 167842 167859 (by decide +kernel))
    (leaf 167859 167899 (by decide +kernel))) (link
    (leaf 167899 167987 (by decide +kernel))
    (leaf 167987 168021 (by decide +kernel))))) (link (link (link
    (leaf 168021 168115 (by decide +kernel))
    (leaf 168115 168152 (by decide +kernel))) (link
    (leaf 168152 168243 (by decide +kernel))
    (leaf 168243 168272 (by decide +kernel)))) (link (link
    (leaf 168272 168375 (by decide +kernel))
    (leaf 168375 168488 (by decide +kernel))) (link
    (leaf 168488 168509 (by decide +kernel))
    (leaf 168509 168619 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block13 : Segment 168619 172872 :=
  (link (link (link (link
    (leaf 168619 168653 (by decide +kernel)) (link
    (leaf 168653 168762 (by decide +kernel))
    (leaf 168762 168876 (by decide +kernel)))) (link (link
    (leaf 168876 168909 (by decide +kernel))
    (leaf 168909 169016 (by decide +kernel))) (link
    (leaf 169016 169132 (by decide +kernel))
    (leaf 169132 169177 (by decide +kernel))))) (link (link (link
    (leaf 169177 169282 (by decide +kernel))
    (leaf 169282 169401 (by decide +kernel))) (link
    (leaf 169401 169523 (by decide +kernel))
    (leaf 169523 169648 (by decide +kernel)))) (link (link
    (leaf 169648 169695 (by decide +kernel))
    (leaf 169695 169805 (by decide +kernel))) (link
    (leaf 169805 169936 (by decide +kernel))
    (leaf 169936 170060 (by decide +kernel)))))) (link (link (link
    (leaf 170060 170191 (by decide +kernel)) (link
    (leaf 170191 170420 (by decide +kernel))
    (leaf 170420 170552 (by decide +kernel)))) (link (link
    (leaf 170552 170683 (by decide +kernel))
    (leaf 170683 170819 (by decide +kernel))) (link
    (leaf 170819 170955 (by decide +kernel))
    (leaf 170955 171180 (by decide +kernel))))) (link (link (link
    (leaf 171180 171331 (by decide +kernel))
    (leaf 171331 171475 (by decide +kernel))) (link
    (leaf 171475 171715 (by decide +kernel))
    (leaf 171715 171862 (by decide +kernel)))) (link (link
    (leaf 171862 172107 (by decide +kernel))
    (leaf 172107 172359 (by decide +kernel))) (link
    (leaf 172359 172614 (by decide +kernel))
    (leaf 172614 172872 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block14 : Segment 172872 182076 :=
  (link (link (link (link
    (leaf 172872 173132 (by decide +kernel)) (link
    (leaf 173132 173408 (by decide +kernel))
    (leaf 173408 173903 (by decide +kernel)))) (link (link
    (leaf 173903 174424 (by decide +kernel))
    (leaf 174424 174984 (by decide +kernel))) (link
    (leaf 174984 175544 (by decide +kernel))
    (leaf 175544 176104 (by decide +kernel))))) (link (link (link
    (leaf 176104 176664 (by decide +kernel))
    (leaf 176664 177224 (by decide +kernel))) (link
    (leaf 177224 177784 (by decide +kernel))
    (leaf 177784 178344 (by decide +kernel)))) (link (link
    (leaf 178344 178904 (by decide +kernel))
    (leaf 178904 179464 (by decide +kernel))) (link
    (leaf 179464 180024 (by decide +kernel))
    (leaf 180024 180584 (by decide +kernel)))))) (link (link (link
    (leaf 180584 181144 (by decide +kernel)) (link
    (leaf 181144 181704 (by decide +kernel))
    (leaf 181704 181778 (by decide +kernel)))) (link (link
    (leaf 181778 181789 (by decide +kernel))
    (leaf 181789 181797 (by decide +kernel))) (link
    (leaf 181797 181813 (by decide +kernel))
    (leaf 181813 181840 (by decide +kernel))))) (link (link (link
    (leaf 181840 181915 (by decide +kernel))
    (leaf 181915 181926 (by decide +kernel))) (link
    (leaf 181926 181946 (by decide +kernel))
    (leaf 181946 182031 (by decide +kernel)))) (link (link
    (leaf 182031 182037 (by decide +kernel))
    (leaf 182037 182046 (by decide +kernel))) (link
    (leaf 182046 182057 (by decide +kernel))
    (leaf 182057 182076 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block15 : Segment 182076 183241 :=
  (link (link (link (link
    (leaf 182076 182161 (by decide +kernel)) (link
    (leaf 182161 182171 (by decide +kernel))
    (leaf 182171 182183 (by decide +kernel)))) (link (link
    (leaf 182183 182199 (by decide +kernel))
    (leaf 182199 182237 (by decide +kernel))) (link
    (leaf 182237 182300 (by decide +kernel))
    (leaf 182300 182312 (by decide +kernel))))) (link (link (link
    (leaf 182312 182332 (by decide +kernel))
    (leaf 182332 182419 (by decide +kernel))) (link
    (leaf 182419 182429 (by decide +kernel))
    (leaf 182429 182441 (by decide +kernel)))) (link (link
    (leaf 182441 182461 (by decide +kernel))
    (leaf 182461 182548 (by decide +kernel))) (link
    (leaf 182548 182556 (by decide +kernel))
    (leaf 182556 182568 (by decide +kernel)))))) (link (link (link
    (leaf 182568 182587 (by decide +kernel)) (link
    (leaf 182587 182679 (by decide +kernel))
    (leaf 182679 182691 (by decide +kernel)))) (link (link
    (leaf 182691 182709 (by decide +kernel))
    (leaf 182709 182805 (by decide +kernel))) (link
    (leaf 182805 182812 (by decide +kernel))
    (leaf 182812 182825 (by decide +kernel))))) (link (link (link
    (leaf 182825 182844 (by decide +kernel))
    (leaf 182844 182936 (by decide +kernel))) (link
    (leaf 182936 182947 (by decide +kernel))
    (leaf 182947 182963 (by decide +kernel)))) (link (link
    (leaf 182963 182995 (by decide +kernel))
    (leaf 182995 183199 (by decide +kernel))) (link
    (leaf 183199 183215 (by decide +kernel))
    (leaf 183215 183241 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block16 : Segment 183241 185132 :=
  (link (link (link (link
    (leaf 183241 183327 (by decide +kernel)) (link
    (leaf 183327 183341 (by decide +kernel))
    (leaf 183341 183364 (by decide +kernel)))) (link (link
    (leaf 183364 183456 (by decide +kernel))
    (leaf 183456 183476 (by decide +kernel))) (link
    (leaf 183476 183579 (by decide +kernel))
    (leaf 183579 183591 (by decide +kernel))))) (link (link (link
    (leaf 183591 183611 (by decide +kernel))
    (leaf 183611 183711 (by decide +kernel))) (link
    (leaf 183711 183727 (by decide +kernel))
    (leaf 183727 183755 (by decide +kernel)))) (link (link
    (leaf 183755 183848 (by decide +kernel))
    (leaf 183848 183873 (by decide +kernel))) (link
    (leaf 183873 183972 (by decide +kernel))
    (leaf 183972 183993 (by decide +kernel)))))) (link (link (link
    (leaf 183993 184099 (by decide +kernel)) (link
    (leaf 184099 184117 (by decide +kernel))
    (leaf 184117 184225 (by decide +kernel)))) (link (link
    (leaf 184225 184247 (by decide +kernel))
    (leaf 184247 184355 (by decide +kernel))) (link
    (leaf 184355 184376 (by decide +kernel))
    (leaf 184376 184485 (by decide +kernel))))) (link (link (link
    (leaf 184485 184507 (by decide +kernel))
    (leaf 184507 184615 (by decide +kernel))) (link
    (leaf 184615 184647 (by decide +kernel))
    (leaf 184647 184754 (by decide +kernel)))) (link (link
    (leaf 184754 184869 (by decide +kernel))
    (leaf 184869 184896 (by decide +kernel))) (link
    (leaf 184896 185011 (by decide +kernel))
    (leaf 185011 185132 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block17 : Segment 185132 191672 :=
  (link (link (link (link
    (leaf 185132 185171 (by decide +kernel)) (link
    (leaf 185171 185281 (by decide +kernel))
    (leaf 185281 185403 (by decide +kernel)))) (link (link
    (leaf 185403 185525 (by decide +kernel))
    (leaf 185525 185647 (by decide +kernel))) (link
    (leaf 185647 185773 (by decide +kernel))
    (leaf 185773 185901 (by decide +kernel))))) (link (link (link
    (leaf 185901 185935 (by decide +kernel))
    (leaf 185935 186060 (by decide +kernel))) (link
    (leaf 186060 186198 (by decide +kernel))
    (leaf 186198 186362 (by decide +kernel)))) (link (link
    (leaf 186362 186549 (by decide +kernel))
    (leaf 186549 186684 (by decide +kernel))) (link
    (leaf 186684 186819 (by decide +kernel))
    (leaf 186819 186963 (by decide +kernel)))))) (link (link (link
    (leaf 186963 187195 (by decide +kernel)) (link
    (leaf 187195 187340 (by decide +kernel))
    (leaf 187340 187582 (by decide +kernel)))) (link (link
    (leaf 187582 187732 (by decide +kernel))
    (leaf 187732 187972 (by decide +kernel))) (link
    (leaf 187972 188223 (by decide +kernel))
    (leaf 188223 188372 (by decide +kernel))))) (link (link (link
    (leaf 188372 188627 (by decide +kernel))
    (leaf 188627 188896 (by decide +kernel))) (link
    (leaf 188896 189257 (by decide +kernel))
    (leaf 189257 189528 (by decide +kernel)))) (link (link
    (leaf 189528 190030 (by decide +kernel))
    (leaf 190030 190552 (by decide +kernel))) (link
    (leaf 190552 191112 (by decide +kernel))
    (leaf 191112 191672 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block18 : Segment 191672 198733 :=
  (link (link (link (link
    (leaf 191672 192232 (by decide +kernel)) (link
    (leaf 192232 192792 (by decide +kernel))
    (leaf 192792 193352 (by decide +kernel)))) (link (link
    (leaf 193352 193912 (by decide +kernel))
    (leaf 193912 194472 (by decide +kernel))) (link
    (leaf 194472 195032 (by decide +kernel))
    (leaf 195032 195592 (by decide +kernel))))) (link (link (link
    (leaf 195592 196152 (by decide +kernel))
    (leaf 196152 196712 (by decide +kernel))) (link
    (leaf 196712 197272 (by decide +kernel))
    (leaf 197272 197832 (by decide +kernel)))) (link (link
    (leaf 197832 198291 (by decide +kernel))
    (leaf 198291 198302 (by decide +kernel))) (link
    (leaf 198302 198311 (by decide +kernel))
    (leaf 198311 198328 (by decide +kernel)))))) (link (link (link
    (leaf 198328 198415 (by decide +kernel)) (link
    (leaf 198415 198420 (by decide +kernel))
    (leaf 198420 198432 (by decide +kernel)))) (link (link
    (leaf 198432 198441 (by decide +kernel))
    (leaf 198441 198456 (by decide +kernel))) (link
    (leaf 198456 198482 (by decide +kernel))
    (leaf 198482 198550 (by decide +kernel))))) (link (link (link
    (leaf 198550 198560 (by decide +kernel))
    (leaf 198560 198572 (by decide +kernel))) (link
    (leaf 198572 198591 (by decide +kernel))
    (leaf 198591 198674 (by decide +kernel)))) (link (link
    (leaf 198674 198681 (by decide +kernel))
    (leaf 198681 198694 (by decide +kernel))) (link
    (leaf 198694 198706 (by decide +kernel))
    (leaf 198706 198733 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block19 : Segment 198733 199859 :=
  (link (link (link (link
    (leaf 198733 198809 (by decide +kernel)) (link
    (leaf 198809 198819 (by decide +kernel))
    (leaf 198819 198833 (by decide +kernel)))) (link (link
    (leaf 198833 198859 (by decide +kernel))
    (leaf 198859 198935 (by decide +kernel))) (link
    (leaf 198935 198944 (by decide +kernel))
    (leaf 198944 198956 (by decide +kernel))))) (link (link (link
    (leaf 198956 198968 (by decide +kernel))
    (leaf 198968 198989 (by decide +kernel))) (link
    (leaf 198989 199065 (by decide +kernel))
    (leaf 199065 199075 (by decide +kernel)))) (link (link
    (leaf 199075 199090 (by decide +kernel))
    (leaf 199090 199117 (by decide +kernel))) (link
    (leaf 199117 199194 (by decide +kernel))
    (leaf 199194 199205 (by decide +kernel)))))) (link (link (link
    (leaf 199205 199219 (by decide +kernel)) (link
    (leaf 199219 199242 (by decide +kernel))
    (leaf 199242 199324 (by decide +kernel)))) (link (link
    (leaf 199324 199336 (by decide +kernel))
    (leaf 199336 199355 (by decide +kernel))) (link
    (leaf 199355 199447 (by decide +kernel))
    (leaf 199447 199455 (by decide +kernel))))) (link (link (link
    (leaf 199455 199469 (by decide +kernel))
    (leaf 199469 199486 (by decide +kernel))) (link
    (leaf 199486 199578 (by decide +kernel))
    (leaf 199578 199588 (by decide +kernel)))) (link (link
    (leaf 199588 199603 (by decide +kernel))
    (leaf 199603 199636 (by decide +kernel))) (link
    (leaf 199636 199842 (by decide +kernel))
    (leaf 199842 199859 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block20 : Segment 199859 201565 :=
  (link (link (link (link
    (leaf 199859 199890 (by decide +kernel)) (link
    (leaf 199890 199972 (by decide +kernel))
    (leaf 199972 199989 (by decide +kernel)))) (link (link
    (leaf 199989 200017 (by decide +kernel))
    (leaf 200017 200099 (by decide +kernel))) (link
    (leaf 200099 200116 (by decide +kernel))
    (leaf 200116 200153 (by decide +kernel))))) (link (link (link
    (leaf 200153 200234 (by decide +kernel))
    (leaf 200234 200253 (by decide +kernel))) (link
    (leaf 200253 200352 (by decide +kernel))
    (leaf 200352 200368 (by decide +kernel)))) (link (link
    (leaf 200368 200397 (by decide +kernel))
    (leaf 200397 200487 (by decide +kernel))) (link
    (leaf 200487 200505 (by decide +kernel))
    (leaf 200505 200609 (by decide +kernel)))))) (link (link (link
    (leaf 200609 200627 (by decide +kernel)) (link
    (leaf 200627 200665 (by decide +kernel))
    (leaf 200665 200753 (by decide +kernel)))) (link (link
    (leaf 200753 200783 (by decide +kernel))
    (leaf 200783 200879 (by decide +kernel))) (link
    (leaf 200879 200909 (by decide +kernel))
    (leaf 200909 201010 (by decide +kernel))))) (link (link (link
    (leaf 201010 201041 (by decide +kernel))
    (leaf 201041 201142 (by decide +kernel))) (link
    (leaf 201142 201255 (by decide +kernel))
    (leaf 201255 201273 (by decide +kernel)))) (link (link
    (leaf 201273 201384 (by decide +kernel))
    (leaf 201384 201408 (by decide +kernel))) (link
    (leaf 201408 201523 (by decide +kernel))
    (leaf 201523 201565 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block21 : Segment 201565 206176 :=
  (link (link (link (link
    (leaf 201565 201663 (by decide +kernel)) (link
    (leaf 201663 201779 (by decide +kernel))
    (leaf 201779 201823 (by decide +kernel)))) (link (link
    (leaf 201823 201927 (by decide +kernel))
    (leaf 201927 202042 (by decide +kernel))) (link
    (leaf 202042 202160 (by decide +kernel))
    (leaf 202160 202247 (by decide +kernel))))) (link (link (link
    (leaf 202247 202315 (by decide +kernel))
    (leaf 202315 202433 (by decide +kernel))) (link
    (leaf 202433 202557 (by decide +kernel))
    (leaf 202557 202680 (by decide +kernel)))) (link (link
    (leaf 202680 202807 (by decide +kernel))
    (leaf 202807 202932 (by decide +kernel))) (link
    (leaf 202932 203061 (by decide +kernel))
    (leaf 203061 203191 (by decide +kernel)))))) (link (link (link
    (leaf 203191 203321 (by decide +kernel)) (link
    (leaf 203321 203452 (by decide +kernel))
    (leaf 203452 203583 (by decide +kernel)))) (link (link
    (leaf 203583 203718 (by decide +kernel))
    (leaf 203718 203856 (by decide +kernel))) (link
    (leaf 203856 204092 (by decide +kernel))
    (leaf 204092 204230 (by decide +kernel))))) (link (link (link
    (leaf 204230 204380 (by decide +kernel))
    (leaf 204380 204615 (by decide +kernel))) (link
    (leaf 204615 204865 (by decide +kernel))
    (leaf 204865 205014 (by decide +kernel)))) (link (link
    (leaf 205014 205265 (by decide +kernel))
    (leaf 205265 205520 (by decide +kernel))) (link
    (leaf 205520 205852 (by decide +kernel))
    (leaf 205852 206176 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block22 : Segment 206176 215315 :=
  (link (link (link (link
    (leaf 206176 206678 (by decide +kernel)) (link
    (leaf 206678 207238 (by decide +kernel))
    (leaf 207238 207798 (by decide +kernel)))) (link (link
    (leaf 207798 208358 (by decide +kernel))
    (leaf 208358 208918 (by decide +kernel))) (link
    (leaf 208918 209478 (by decide +kernel))
    (leaf 209478 210038 (by decide +kernel))))) (link (link (link
    (leaf 210038 210598 (by decide +kernel))
    (leaf 210598 211158 (by decide +kernel))) (link
    (leaf 211158 211718 (by decide +kernel))
    (leaf 211718 212278 (by decide +kernel)))) (link (link
    (leaf 212278 212838 (by decide +kernel))
    (leaf 212838 213398 (by decide +kernel))) (link
    (leaf 213398 213958 (by decide +kernel))
    (leaf 213958 214518 (by decide +kernel)))))) (link (link (link
    (leaf 214518 214807 (by decide +kernel)) (link
    (leaf 214807 214823 (by decide +kernel))
    (leaf 214823 214844 (by decide +kernel)))) (link (link
    (leaf 214844 214930 (by decide +kernel))
    (leaf 214930 214937 (by decide +kernel))) (link
    (leaf 214937 214954 (by decide +kernel))
    (leaf 214954 214974 (by decide +kernel))))) (link (link (link
    (leaf 214974 215060 (by decide +kernel))
    (leaf 215060 215067 (by decide +kernel))) (link
    (leaf 215067 215079 (by decide +kernel))
    (leaf 215079 215095 (by decide +kernel)))) (link (link
    (leaf 215095 215186 (by decide +kernel))
    (leaf 215186 215201 (by decide +kernel))) (link
    (leaf 215201 215219 (by decide +kernel))
    (leaf 215219 215315 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block23 : Segment 215315 216747 :=
  (link (link (link (link
    (leaf 215315 215324 (by decide +kernel)) (link
    (leaf 215324 215335 (by decide +kernel))
    (leaf 215335 215353 (by decide +kernel)))) (link (link
    (leaf 215353 215446 (by decide +kernel))
    (leaf 215446 215458 (by decide +kernel))) (link
    (leaf 215458 215475 (by decide +kernel))
    (leaf 215475 215515 (by decide +kernel))))) (link (link (link
    (leaf 215515 215584 (by decide +kernel))
    (leaf 215584 215601 (by decide +kernel))) (link
    (leaf 215601 215635 (by decide +kernel))
    (leaf 215635 215712 (by decide +kernel)))) (link (link
    (leaf 215712 215728 (by decide +kernel))
    (leaf 215728 215757 (by decide +kernel))) (link
    (leaf 215757 215837 (by decide +kernel))
    (leaf 215837 215850 (by decide +kernel)))))) (link (link (link
    (leaf 215850 215875 (by decide +kernel)) (link
    (leaf 215875 215970 (by decide +kernel))
    (leaf 215970 215991 (by decide +kernel)))) (link (link
    (leaf 215991 216091 (by decide +kernel))
    (leaf 216091 216103 (by decide +kernel))) (link
    (leaf 216103 216121 (by decide +kernel))
    (leaf 216121 216220 (by decide +kernel))))) (link (link (link
    (leaf 216220 216234 (by decide +kernel))
    (leaf 216234 216260 (by decide +kernel))) (link
    (leaf 216260 216482 (by decide +kernel))
    (leaf 216482 216501 (by decide +kernel)))) (link (link
    (leaf 216501 216606 (by decide +kernel))
    (leaf 216606 216621 (by decide +kernel))) (link
    (leaf 216621 216649 (by decide +kernel))
    (leaf 216649 216747 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block24 : Segment 216747 219989 :=
  (link (link (link (link
    (leaf 216747 216785 (by decide +kernel)) (link
    (leaf 216785 216878 (by decide +kernel))
    (leaf 216878 216911 (by decide +kernel)))) (link (link
    (leaf 216911 217008 (by decide +kernel))
    (leaf 217008 217121 (by decide +kernel))) (link
    (leaf 217121 217146 (by decide +kernel))
    (leaf 217146 217257 (by decide +kernel))))) (link (link (link
    (leaf 217257 217287 (by decide +kernel))
    (leaf 217287 217394 (by decide +kernel))) (link
    (leaf 217394 217510 (by decide +kernel))
    (leaf 217510 217545 (by decide +kernel)))) (link (link
    (leaf 217545 217655 (by decide +kernel))
    (leaf 217655 217771 (by decide +kernel))) (link
    (leaf 217771 217808 (by decide +kernel))
    (leaf 217808 217925 (by decide +kernel)))))) (link (link (link
    (leaf 217925 218041 (by decide +kernel)) (link
    (leaf 218041 218160 (by decide +kernel))
    (leaf 218160 218284 (by decide +kernel)))) (link (link
    (leaf 218284 218411 (by decide +kernel))
    (leaf 218411 218457 (by decide +kernel))) (link
    (leaf 218457 218580 (by decide +kernel))
    (leaf 218580 218744 (by decide +kernel))))) (link (link (link
    (leaf 218744 218927 (by decide +kernel))
    (leaf 218927 219059 (by decide +kernel))) (link
    (leaf 219059 219194 (by decide +kernel))
    (leaf 219194 219328 (by decide +kernel)))) (link (link
    (leaf 219328 219469 (by decide +kernel))
    (leaf 219469 219704 (by decide +kernel))) (link
    (leaf 219704 219839 (by decide +kernel))
    (leaf 219839 219989 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block25 : Segment 219989 231465 :=
  (link (link (link (link
    (leaf 219989 220227 (by decide +kernel)) (link
    (leaf 220227 220476 (by decide +kernel))
    (leaf 220476 220629 (by decide +kernel)))) (link (link
    (leaf 220629 220875 (by decide +kernel))
    (leaf 220875 221133 (by decide +kernel))) (link
    (leaf 221133 221397 (by decide +kernel))
    (leaf 221397 221767 (by decide +kernel))))) (link (link (link
    (leaf 221767 222040 (by decide +kernel))
    (leaf 222040 222539 (by decide +kernel))) (link
    (leaf 222539 223068 (by decide +kernel))
    (leaf 223068 223628 (by decide +kernel)))) (link (link
    (leaf 223628 224188 (by decide +kernel))
    (leaf 224188 224748 (by decide +kernel))) (link
    (leaf 224748 225308 (by decide +kernel))
    (leaf 225308 225868 (by decide +kernel)))))) (link (link (link
    (leaf 225868 226428 (by decide +kernel)) (link
    (leaf 226428 226988 (by decide +kernel))
    (leaf 226988 227548 (by decide +kernel)))) (link (link
    (leaf 227548 228108 (by decide +kernel))
    (leaf 228108 228668 (by decide +kernel))) (link
    (leaf 228668 229228 (by decide +kernel))
    (leaf 229228 229788 (by decide +kernel))))) (link (link (link
    (leaf 229788 230348 (by decide +kernel))
    (leaf 230348 230908 (by decide +kernel))) (link
    (leaf 230908 231318 (by decide +kernel))
    (leaf 231318 231331 (by decide +kernel)))) (link (link
    (leaf 231331 231345 (by decide +kernel))
    (leaf 231345 231375 (by decide +kernel))) (link
    (leaf 231375 231448 (by decide +kernel))
    (leaf 231448 231465 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block26 : Segment 231465 232617 :=
  (link (link (link (link
    (leaf 231465 231480 (by decide +kernel)) (link
    (leaf 231480 231570 (by decide +kernel))
    (leaf 231570 231578 (by decide +kernel)))) (link (link
    (leaf 231578 231591 (by decide +kernel))
    (leaf 231591 231609 (by decide +kernel))) (link
    (leaf 231609 231700 (by decide +kernel))
    (leaf 231700 231707 (by decide +kernel))))) (link (link (link
    (leaf 231707 231722 (by decide +kernel))
    (leaf 231722 231736 (by decide +kernel))) (link
    (leaf 231736 231828 (by decide +kernel))
    (leaf 231828 231842 (by decide +kernel)))) (link (link
    (leaf 231842 231861 (by decide +kernel))
    (leaf 231861 231957 (by decide +kernel))) (link
    (leaf 231957 231966 (by decide +kernel))
    (leaf 231966 231979 (by decide +kernel)))))) (link (link (link
    (leaf 231979 231998 (by decide +kernel)) (link
    (leaf 231998 232088 (by decide +kernel))
    (leaf 232088 232097 (by decide +kernel)))) (link (link
    (leaf 232097 232114 (by decide +kernel))
    (leaf 232114 232141 (by decide +kernel))) (link
    (leaf 232141 232225 (by decide +kernel))
    (leaf 232225 232241 (by decide +kernel))))) (link (link (link
    (leaf 232241 232270 (by decide +kernel))
    (leaf 232270 232353 (by decide +kernel))) (link
    (leaf 232353 232370 (by decide +kernel))
    (leaf 232370 232412 (by decide +kernel)))) (link (link
    (leaf 232412 232484 (by decide +kernel))
    (leaf 232484 232500 (by decide +kernel))) (link
    (leaf 232500 232530 (by decide +kernel))
    (leaf 232530 232617 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block27 : Segment 232617 234961 :=
  (link (link (link (link
    (leaf 232617 232645 (by decide +kernel)) (link
    (leaf 232645 232737 (by decide +kernel))
    (leaf 232737 232754 (by decide +kernel)))) (link (link
    (leaf 232754 232782 (by decide +kernel))
    (leaf 232782 232871 (by decide +kernel))) (link
    (leaf 232871 232896 (by decide +kernel))
    (leaf 232896 233124 (by decide +kernel))))) (link (link (link
    (leaf 233124 233147 (by decide +kernel))
    (leaf 233147 233253 (by decide +kernel))) (link
    (leaf 233253 233271 (by decide +kernel))
    (leaf 233271 233377 (by decide +kernel)))) (link (link
    (leaf 233377 233401 (by decide +kernel))
    (leaf 233401 233511 (by decide +kernel))) (link
    (leaf 233511 233533 (by decide +kernel))
    (leaf 233533 233640 (by decide +kernel)))))) (link (link (link
    (leaf 233640 233670 (by decide +kernel)) (link
    (leaf 233670 233778 (by decide +kernel))
    (leaf 233778 233892 (by decide +kernel)))) (link (link
    (leaf 233892 233917 (by decide +kernel))
    (leaf 233917 234031 (by decide +kernel))) (link
    (leaf 234031 234064 (by decide +kernel))
    (leaf 234064 234177 (by decide +kernel))))) (link (link (link
    (leaf 234177 234291 (by decide +kernel))
    (leaf 234291 234409 (by decide +kernel))) (link
    (leaf 234409 234439 (by decide +kernel))
    (leaf 234439 234556 (by decide +kernel)))) (link (link
    (leaf 234556 234676 (by decide +kernel))
    (leaf 234676 234799 (by decide +kernel))) (link
    (leaf 234799 234833 (by decide +kernel))
    (leaf 234833 234961 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block28 : Segment 234961 245091 :=
  (link (link (link (link
    (leaf 234961 235080 (by decide +kernel)) (link
    (leaf 235080 235209 (by decide +kernel))
    (leaf 235209 235338 (by decide +kernel)))) (link (link
    (leaf 235338 235469 (by decide +kernel))
    (leaf 235469 235604 (by decide +kernel))) (link
    (leaf 235604 235830 (by decide +kernel))
    (leaf 235830 235962 (by decide +kernel))))) (link (link (link
    (leaf 235962 236102 (by decide +kernel))
    (leaf 236102 236251 (by decide +kernel))) (link
    (leaf 236251 236479 (by decide +kernel))
    (leaf 236479 236623 (by decide +kernel)))) (link (link
    (leaf 236623 236867 (by decide +kernel))
    (leaf 236867 237118 (by decide +kernel))) (link
    (leaf 237118 237275 (by decide +kernel))
    (leaf 237275 237527 (by decide +kernel)))))) (link (link (link
    (leaf 237527 237891 (by decide +kernel)) (link
    (leaf 237891 238155 (by decide +kernel))
    (leaf 238155 238538 (by decide +kernel)))) (link (link
    (leaf 238538 238931 (by decide +kernel))
    (leaf 238931 239491 (by decide +kernel))) (link
    (leaf 239491 240051 (by decide +kernel))
    (leaf 240051 240611 (by decide +kernel))))) (link (link (link
    (leaf 240611 241171 (by decide +kernel))
    (leaf 241171 241731 (by decide +kernel))) (link
    (leaf 241731 242291 (by decide +kernel))
    (leaf 242291 242851 (by decide +kernel)))) (link (link
    (leaf 242851 243411 (by decide +kernel))
    (leaf 243411 243971 (by decide +kernel))) (link
    (leaf 243971 244531 (by decide +kernel))
    (leaf 244531 245091 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem block29 : Segment 245091 245760 :=
  (link
    (leaf 245091 245651 (by decide +kernel))
    (leaf 245651 245760 (by decide +kernel)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked : Segment 131072 245760 :=
  (link (link (link (link block0 (link block1 block2)) (link (link block3 block4) (link block5 block6))) (link (link (link block7 block8) (link block9 block10)) (link (link block11 block12) (link block13 block14)))) (link (link (link block15 (link block16 block17)) (link (link block18 block19) (link block20 block21))) (link (link (link block22 block23) (link block24 block25)) (link (link block26 block27) (link block28 block29)))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2_H2_R1.H3 := by
  intro b c d x y z w hl hu hbc hcd hdx hxy hyz hzw hbw hw hg
  exact DistinctMeans.sound 8 15 DistinctMeans.checked
    b c d x y z w hl hu (by omega) hbc hcd hdx hxy hyz hzw hbw hw hg
