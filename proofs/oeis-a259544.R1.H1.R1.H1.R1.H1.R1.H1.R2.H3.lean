import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H3: hypothesis H3 of reduction oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/387410
-- Adapted from my H1 and H4 proofs, using @science-prince's reduction and the
-- integral scaling idea from Javier Múgica's medias.c linked by OEIS.
-- Include the endpoints first. A collision-free extension has bitwise OR
-- equal to addition on the five masks of old and new means. At each
-- four-point prefix retain the possible next elements, then filter the
-- remaining tail at five and six points. No possible completion is lost.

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

def accepted (w b c d x y z : Nat) : Bool :=
  [[0,5,6,27,47,101,111,119],
   [0,3,15,64,96,106,112,120],
   [0,6,49,96,97,109,112,120],
   [0,3,13,19,39,51,115,120],
   [0,3,15,68,96,110,116,120],
   [0,1,10,41,95,97,115,121],
   [0,2,6,26,54,107,119,122],
   [0,4,10,24,52,108,111,123],
   [0,2,9,78,92,93,119,123]].contains [0,b,c,d,x,y,z,w]

noncomputable def pool (sd : Masks) (h n : Nat) :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun i a => let j := Nat.sub h (Nat.add i 1)
                Bool.rec a (j :: a) (passes sd j)) n

noncomputable def search (w b c : Nat) : Bool :=
  let sb := add (add (add init 0) w) b
  let sc := add sb c
  Bool.rec true (eachTail (pool sc (w-b) (w-b-c-1)) fun d t =>
    let sd := add sc d
    eachTail (eligible sd t) fun x l =>
      let sx := add sd x
      eachTail (eligible sx l) fun y m =>
        let sy := add sx y
        eachTail m fun z _ => Bool.rec true (accepted w b c d x y z)
          (passes sy z)) (passes sb c)

noncomputable def run (i : Nat) : Bool :=
  let w := 119 + i / 8192
  let b := i / 128 % 64
  let c := i % 128
  Bool.rec true (search w b c) (Nat.blt 0 b && Nat.blt b c && Nat.blt (c+4+b) w)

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

theorem transport {r : List Nat} (h : Good l) (hr : r.Perm l) : Good r := by
  intro u w hu hw pu pw su sw e
  obtain ⟨a, au, ha⟩ := List.exists_perm_sublist hu hr
  obtain ⟨b, bw, hb⟩ := List.exists_perm_sublist hw hr
  apply au.symm.trans
  refine (h a b ha hb ?_ ?_ ?_ ?_ ?_).trans bw
  · rwa [au.length_eq]
  · rwa [bw.length_eq]
  · rwa [au.length_eq]
  · rwa [bw.length_eq]
  · rwa [au.length_eq, bw.length_eq, au.sum_eq, bw.sum_eq]

theorem nextStep {test rest : Bool}
    (e : Bool.rec (motive := fun _ => Bool) true rest test = true) (h : test = true) :
    rest = true := by rwa [h] at e

theorem getSearch (checked : Segment 0 40960) {w b c : Nat} (hw : 119 ≤ w)
    (hw' : w ≤ 123) (hb : 0 < b) (hbc : b < c) (hc : c+4+b < w) :
    search w b c = true := by
  let i := (w-119)*8192 + b*128 + c
  have hw1 : 119 + i / 8192 = w := by unfold i; omega
  have hb1 : i / 128 % 64 = b := by
    have hh : i / 128 = b + 64*(w-119) := by unfold i; omega
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hc1 : i % 128 = c := by unfold i; omega
  have e := checked i (by omega) (by unfold i; omega)
  unfold run at e
  simp only [hw1,hb1,hc1] at e
  apply nextStep e
  simp only [Bool.and_eq_true, Nat.blt_eq]
  exact ⟨⟨hb,hbc⟩,hc⟩

set_option maxHeartbeats 1400000 in
theorem sound (cert : Segment 0 40960) : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H3 := by
  intro b c d x y z w hb hbc hcd hdx hxy hyz hzw hbw _ _ hw hw' hg
  have full : Good [0,w,b,c,d,x,y,z] := by
    refine transport (l := [0,b,c,d,x,y,z,w]) ?_ ?_
    · intro u v hu hv pu pv su sv e
      exact (hg u v hu hv pu pv su sv e) ▸ List.Perm.refl _
    · exact (List.perm_middle (a := w) (l₁ := [b,c,d,x,y,z]) (l₂ := [])).symm.cons 0
  have ha := advance initial (v := 0) (by simp)
  have he := advance ha (v := w) (by simp; omega)
  have hB := advance he (v := b) (by simp; omega)
  have hC := advance hB (v := c) (by simp; omega)
  have hD := advance hC (v := d) (by simp; omega)
  have hX := advance hD (v := x) (by simp; omega)
  have hY := advance hX (v := y) (by simp; omega)
  have ec := getSearch cert (c := c) hw hw' hb hbc (by omega)
  unfold search at ec
  have ec' := nextStep ec (keep hB (v := c) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons x).cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
  have hp := subpool (v := d) (h := w-b) (n := w-b-c-1) (by omega) (by omega)
    (keep hC (v := d) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    (subpool (v := x) (by omega) (by omega)
      (keep hC (v := x) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons_cons x).cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
      (subpool (v := y) (by omega) (by omega)
        (keep hC (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons_cons y).cons x).cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
        (subpool (v := z) (by omega) (by omega)
          (keep hC (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons z).cons y).cons x).cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0))) (List.nil_sublist _))))
  obtain ⟨t,ht,ed⟩ := peel ec' hp
  have hp' := filtered (s := add (add (add (add (add init 0) w) b) c) d) ht (by
    intro i hi
    simp at hi
    rcases hi with hi | hi | hi <;> subst i
    · exact (fit hD (v := x) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    · exact (fit hD (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons_cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    · exact (fit hD (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0))))
  obtain ⟨l,hl,ex⟩ := peel ed hp'
  have hq := filtered (s := add (add (add (add (add (add init 0) w) b) c) d) x) hl (by
    intro i hi
    simp at hi
    rcases hi with hi | hi <;> subst i
    · exact (fit hX (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons_cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    · exact (fit hX (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0))))
  obtain ⟨m,hm,ey⟩ := peel ex hq
  obtain ⟨_,_,ez⟩ := peel ey hm
  have r := nextStep ez (keep hY (v := z) (by simp; omega) full)
  unfold accepted at r
  rw [List.contains_iff_mem] at r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at r
  exact r

-- Encode the width offset and the two smallest positive entries in
-- consecutive fields of 3, 6 and 7 bits. Short intervals limit peak memory.

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b0 : Segment 0 262 :=
  (link (link (link (link
    (leaf 0 132 (by decide +kernel)) (link
    (leaf 132 133 (by decide +kernel))
    (leaf 133 134 (by decide +kernel)))) (link
    (leaf 134 135 (by decide +kernel)) (link
    (leaf 135 136 (by decide +kernel))
    (leaf 136 137 (by decide +kernel))))) (link (link
    (leaf 137 138 (by decide +kernel)) (link
    (leaf 138 140 (by decide +kernel))
    (leaf 140 141 (by decide +kernel)))) (link
    (leaf 141 143 (by decide +kernel)) (link
    (leaf 143 145 (by decide +kernel))
    (leaf 145 146 (by decide +kernel)))))) (link (link (link
    (leaf 146 148 (by decide +kernel)) (link
    (leaf 148 150 (by decide +kernel))
    (leaf 150 152 (by decide +kernel)))) (link
    (leaf 152 155 (by decide +kernel)) (link
    (leaf 155 158 (by decide +kernel))
    (leaf 158 163 (by decide +kernel))))) (link (link
    (leaf 163 168 (by decide +kernel)) (link
    (leaf 168 178 (by decide +kernel))
    (leaf 178 191 (by decide +kernel)))) (link
    (leaf 191 215 (by decide +kernel)) (link
    (leaf 215 260 (by decide +kernel))
    (leaf 260 262 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b1 : Segment 262 391 :=
  (link (link (link (link
    (leaf 262 263 (by decide +kernel)) (link
    (leaf 263 264 (by decide +kernel))
    (leaf 264 265 (by decide +kernel)))) (link
    (leaf 265 266 (by decide +kernel)) (link
    (leaf 266 267 (by decide +kernel))
    (leaf 267 269 (by decide +kernel))))) (link (link
    (leaf 269 271 (by decide +kernel)) (link
    (leaf 271 272 (by decide +kernel))
    (leaf 272 274 (by decide +kernel)))) (link
    (leaf 274 275 (by decide +kernel)) (link
    (leaf 275 277 (by decide +kernel))
    (leaf 277 279 (by decide +kernel)))))) (link (link (link
    (leaf 279 281 (by decide +kernel)) (link
    (leaf 281 283 (by decide +kernel))
    (leaf 283 286 (by decide +kernel)))) (link
    (leaf 286 289 (by decide +kernel)) (link
    (leaf 289 293 (by decide +kernel))
    (leaf 293 299 (by decide +kernel))))) (link (link
    (leaf 299 307 (by decide +kernel)) (link
    (leaf 307 317 (by decide +kernel))
    (leaf 317 330 (by decide +kernel)))) (link
    (leaf 330 388 (by decide +kernel)) (link
    (leaf 388 389 (by decide +kernel))
    (leaf 389 391 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b2 : Segment 391 524 :=
  (link (link (link (link
    (leaf 391 392 (by decide +kernel)) (link
    (leaf 392 393 (by decide +kernel))
    (leaf 393 394 (by decide +kernel)))) (link
    (leaf 394 396 (by decide +kernel)) (link
    (leaf 396 397 (by decide +kernel))
    (leaf 397 399 (by decide +kernel))))) (link (link
    (leaf 399 400 (by decide +kernel)) (link
    (leaf 400 402 (by decide +kernel))
    (leaf 402 405 (by decide +kernel)))) (link
    (leaf 405 408 (by decide +kernel)) (link
    (leaf 408 411 (by decide +kernel))
    (leaf 411 414 (by decide +kernel)))))) (link (link (link
    (leaf 414 418 (by decide +kernel)) (link
    (leaf 418 423 (by decide +kernel))
    (leaf 423 429 (by decide +kernel)))) (link
    (leaf 429 439 (by decide +kernel)) (link
    (leaf 439 454 (by decide +kernel))
    (leaf 454 517 (by decide +kernel))))) (link (link
    (leaf 517 518 (by decide +kernel)) (link
    (leaf 518 519 (by decide +kernel))
    (leaf 519 521 (by decide +kernel)))) (link
    (leaf 521 522 (by decide +kernel)) (link
    (leaf 522 523 (by decide +kernel))
    (leaf 523 524 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b3 : Segment 524 673 :=
  (link (link (link (link
    (leaf 524 525 (by decide +kernel)) (link
    (leaf 525 527 (by decide +kernel))
    (leaf 527 529 (by decide +kernel)))) (link
    (leaf 529 531 (by decide +kernel)) (link
    (leaf 531 533 (by decide +kernel))
    (leaf 533 536 (by decide +kernel))))) (link (link
    (leaf 536 539 (by decide +kernel)) (link
    (leaf 539 543 (by decide +kernel))
    (leaf 543 548 (by decide +kernel)))) (link
    (leaf 548 556 (by decide +kernel)) (link
    (leaf 556 568 (by decide +kernel))
    (leaf 568 586 (by decide +kernel)))))) (link (link (link
    (leaf 586 646 (by decide +kernel)) (link
    (leaf 646 647 (by decide +kernel))
    (leaf 647 649 (by decide +kernel)))) (link
    (leaf 649 651 (by decide +kernel)) (link
    (leaf 651 653 (by decide +kernel))
    (leaf 653 655 (by decide +kernel))))) (link (link
    (leaf 655 656 (by decide +kernel)) (link
    (leaf 656 659 (by decide +kernel))
    (leaf 659 662 (by decide +kernel)))) (link
    (leaf 662 665 (by decide +kernel)) (link
    (leaf 665 668 (by decide +kernel))
    (leaf 668 673 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b4 : Segment 673 908 :=
  (link (link (link (link
    (leaf 673 679 (by decide +kernel)) (link
    (leaf 679 686 (by decide +kernel))
    (leaf 686 699 (by decide +kernel)))) (link
    (leaf 699 725 (by decide +kernel)) (link
    (leaf 725 775 (by decide +kernel))
    (leaf 775 777 (by decide +kernel))))) (link (link
    (leaf 777 778 (by decide +kernel)) (link
    (leaf 778 781 (by decide +kernel))
    (leaf 781 783 (by decide +kernel)))) (link
    (leaf 783 784 (by decide +kernel)) (link
    (leaf 784 786 (by decide +kernel))
    (leaf 786 787 (by decide +kernel)))))) (link (link (link
    (leaf 787 789 (by decide +kernel)) (link
    (leaf 789 792 (by decide +kernel))
    (leaf 792 795 (by decide +kernel)))) (link
    (leaf 795 799 (by decide +kernel)) (link
    (leaf 799 804 (by decide +kernel))
    (leaf 804 810 (by decide +kernel))))) (link (link
    (leaf 810 819 (by decide +kernel)) (link
    (leaf 819 832 (by decide +kernel))
    (leaf 832 855 (by decide +kernel)))) (link
    (leaf 855 905 (by decide +kernel)) (link
    (leaf 905 907 (by decide +kernel))
    (leaf 907 908 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b5 : Segment 908 1167 :=
  (link (link (link (link
    (leaf 908 911 (by decide +kernel)) (link
    (leaf 911 914 (by decide +kernel))
    (leaf 914 917 (by decide +kernel)))) (link
    (leaf 917 920 (by decide +kernel)) (link
    (leaf 920 925 (by decide +kernel))
    (leaf 925 932 (by decide +kernel))))) (link (link
    (leaf 932 942 (by decide +kernel)) (link
    (leaf 942 962 (by decide +kernel))
    (leaf 962 1034 (by decide +kernel)))) (link
    (leaf 1034 1036 (by decide +kernel)) (link
    (leaf 1036 1037 (by decide +kernel))
    (leaf 1037 1039 (by decide +kernel)))))) (link (link (link
    (leaf 1039 1042 (by decide +kernel)) (link
    (leaf 1042 1044 (by decide +kernel))
    (leaf 1044 1046 (by decide +kernel)))) (link
    (leaf 1046 1049 (by decide +kernel)) (link
    (leaf 1049 1053 (by decide +kernel))
    (leaf 1053 1058 (by decide +kernel))))) (link (link
    (leaf 1058 1064 (by decide +kernel)) (link
    (leaf 1064 1073 (by decide +kernel))
    (leaf 1073 1091 (by decide +kernel)))) (link
    (leaf 1091 1162 (by decide +kernel)) (link
    (leaf 1162 1164 (by decide +kernel))
    (leaf 1164 1167 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b6 : Segment 1167 1461 :=
  (link (link (link (link
    (leaf 1167 1171 (by decide +kernel)) (link
    (leaf 1171 1174 (by decide +kernel))
    (leaf 1174 1177 (by decide +kernel)))) (link
    (leaf 1177 1180 (by decide +kernel)) (link
    (leaf 1180 1185 (by decide +kernel))
    (leaf 1185 1192 (by decide +kernel))))) (link (link
    (leaf 1192 1203 (by decide +kernel)) (link
    (leaf 1203 1227 (by decide +kernel))
    (leaf 1227 1292 (by decide +kernel)))) (link
    (leaf 1292 1295 (by decide +kernel)) (link
    (leaf 1295 1298 (by decide +kernel))
    (leaf 1298 1303 (by decide +kernel)))))) (link (link (link
    (leaf 1303 1307 (by decide +kernel)) (link
    (leaf 1307 1313 (by decide +kernel))
    (leaf 1313 1322 (by decide +kernel)))) (link
    (leaf 1322 1340 (by decide +kernel)) (link
    (leaf 1340 1421 (by decide +kernel))
    (leaf 1421 1424 (by decide +kernel))))) (link (link
    (leaf 1424 1427 (by decide +kernel)) (link
    (leaf 1427 1431 (by decide +kernel))
    (leaf 1431 1435 (by decide +kernel)))) (link
    (leaf 1435 1441 (by decide +kernel)) (link
    (leaf 1441 1448 (by decide +kernel))
    (leaf 1448 1461 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b7 : Segment 1461 1946 :=
  (link (link (link (link
    (leaf 1461 1549 (by decide +kernel)) (link
    (leaf 1549 1551 (by decide +kernel))
    (leaf 1551 1554 (by decide +kernel)))) (link
    (leaf 1554 1557 (by decide +kernel)) (link
    (leaf 1557 1561 (by decide +kernel))
    (leaf 1561 1566 (by decide +kernel))))) (link (link
    (leaf 1566 1572 (by decide +kernel)) (link
    (leaf 1572 1581 (by decide +kernel))
    (leaf 1581 1599 (by decide +kernel)))) (link
    (leaf 1599 1679 (by decide +kernel)) (link
    (leaf 1679 1684 (by decide +kernel))
    (leaf 1684 1691 (by decide +kernel)))))) (link (link (link
    (leaf 1691 1700 (by decide +kernel)) (link
    (leaf 1700 1721 (by decide +kernel))
    (leaf 1721 1808 (by decide +kernel)))) (link
    (leaf 1808 1811 (by decide +kernel)) (link
    (leaf 1811 1815 (by decide +kernel))
    (leaf 1815 1819 (by decide +kernel))))) (link (link
    (leaf 1819 1826 (by decide +kernel)) (link
    (leaf 1826 1835 (by decide +kernel))
    (leaf 1835 1851 (by decide +kernel)))) (link
    (leaf 1851 1936 (by decide +kernel)) (link
    (leaf 1936 1941 (by decide +kernel))
    (leaf 1941 1946 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b8 : Segment 1946 2840 :=
  (link (link (link (link
    (leaf 1946 1953 (by decide +kernel)) (link
    (leaf 1953 1962 (by decide +kernel))
    (leaf 1962 1986 (by decide +kernel)))) (link
    (leaf 1986 2069 (by decide +kernel)) (link
    (leaf 2069 2076 (by decide +kernel))
    (leaf 2076 2087 (by decide +kernel))))) (link (link
    (leaf 2087 2116 (by decide +kernel)) (link
    (leaf 2116 2198 (by decide +kernel))
    (leaf 2198 2206 (by decide +kernel)))) (link
    (leaf 2206 2219 (by decide +kernel)) (link
    (leaf 2219 2323 (by decide +kernel))
    (leaf 2323 2328 (by decide +kernel)))))) (link (link (link
    (leaf 2328 2334 (by decide +kernel)) (link
    (leaf 2334 2344 (by decide +kernel))
    (leaf 2344 2364 (by decide +kernel)))) (link
    (leaf 2364 2456 (by decide +kernel)) (link
    (leaf 2456 2468 (by decide +kernel))
    (leaf 2468 2581 (by decide +kernel))))) (link (link
    (leaf 2581 2588 (by decide +kernel)) (link
    (leaf 2588 2597 (by decide +kernel))
    (leaf 2597 2621 (by decide +kernel)))) (link
    (leaf 2621 2716 (by decide +kernel)) (link
    (leaf 2716 2728 (by decide +kernel))
    (leaf 2728 2840 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b9 : Segment 2840 7457 :=
  (link (link (link (link
    (leaf 2840 2854 (by decide +kernel)) (link
    (leaf 2854 2969 (by decide +kernel))
    (leaf 2969 2981 (by decide +kernel)))) (link
    (leaf 2981 3097 (by decide +kernel)) (link
    (leaf 3097 3108 (by decide +kernel))
    (leaf 3108 3143 (by decide +kernel))))) (link (link
    (leaf 3143 3254 (by decide +kernel)) (link
    (leaf 3254 3365 (by decide +kernel))
    (leaf 3365 3484 (by decide +kernel)))) (link
    (leaf 3484 3507 (by decide +kernel)) (link
    (leaf 3507 3635 (by decide +kernel))
    (leaf 3635 3764 (by decide +kernel)))))) (link (link (link
    (leaf 3764 3900 (by decide +kernel)) (link
    (leaf 3900 4142 (by decide +kernel))
    (leaf 4142 4397 (by decide +kernel)))) (link
    (leaf 4397 4737 (by decide +kernel)) (link
    (leaf 4737 5077 (by decide +kernel))
    (leaf 5077 5417 (by decide +kernel))))) (link (link
    (leaf 5417 5757 (by decide +kernel)) (link
    (leaf 5757 6097 (by decide +kernel))
    (leaf 6097 6437 (by decide +kernel)))) (link
    (leaf 6437 6777 (by decide +kernel)) (link
    (leaf 6777 7117 (by decide +kernel))
    (leaf 7117 7457 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b10 : Segment 7457 8360 :=
  (link (link (link (link
    (leaf 7457 7797 (by decide +kernel)) (link
    (leaf 7797 8137 (by decide +kernel))
    (leaf 8137 8324 (by decide +kernel)))) (link
    (leaf 8324 8325 (by decide +kernel)) (link
    (leaf 8325 8326 (by decide +kernel))
    (leaf 8326 8327 (by decide +kernel))))) (link (link
    (leaf 8327 8328 (by decide +kernel)) (link
    (leaf 8328 8329 (by decide +kernel))
    (leaf 8329 8330 (by decide +kernel)))) (link
    (leaf 8330 8331 (by decide +kernel)) (link
    (leaf 8331 8333 (by decide +kernel))
    (leaf 8333 8334 (by decide +kernel)))))) (link (link (link
    (leaf 8334 8336 (by decide +kernel)) (link
    (leaf 8336 8337 (by decide +kernel))
    (leaf 8337 8339 (by decide +kernel)))) (link
    (leaf 8339 8340 (by decide +kernel)) (link
    (leaf 8340 8342 (by decide +kernel))
    (leaf 8342 8343 (by decide +kernel))))) (link (link
    (leaf 8343 8345 (by decide +kernel)) (link
    (leaf 8345 8347 (by decide +kernel))
    (leaf 8347 8349 (by decide +kernel)))) (link
    (leaf 8349 8352 (by decide +kernel)) (link
    (leaf 8352 8355 (by decide +kernel))
    (leaf 8355 8360 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b11 : Segment 8360 8477 :=
  (link (link (link (link
    (leaf 8360 8364 (by decide +kernel)) (link
    (leaf 8364 8373 (by decide +kernel))
    (leaf 8373 8385 (by decide +kernel)))) (link
    (leaf 8385 8401 (by decide +kernel)) (link
    (leaf 8401 8451 (by decide +kernel))
    (leaf 8451 8453 (by decide +kernel))))) (link (link
    (leaf 8453 8454 (by decide +kernel)) (link
    (leaf 8454 8455 (by decide +kernel))
    (leaf 8455 8456 (by decide +kernel)))) (link
    (leaf 8456 8457 (by decide +kernel)) (link
    (leaf 8457 8458 (by decide +kernel))
    (leaf 8458 8459 (by decide +kernel)))))) (link (link (link
    (leaf 8459 8460 (by decide +kernel)) (link
    (leaf 8460 8461 (by decide +kernel))
    (leaf 8461 8462 (by decide +kernel)))) (link
    (leaf 8462 8463 (by decide +kernel)) (link
    (leaf 8463 8464 (by decide +kernel))
    (leaf 8464 8466 (by decide +kernel))))) (link (link
    (leaf 8466 8468 (by decide +kernel)) (link
    (leaf 8468 8469 (by decide +kernel))
    (leaf 8469 8471 (by decide +kernel)))) (link
    (leaf 8471 8472 (by decide +kernel)) (link
    (leaf 8472 8474 (by decide +kernel))
    (leaf 8474 8477 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b12 : Segment 8477 8626 :=
  (link (link (link (link
    (leaf 8477 8480 (by decide +kernel)) (link
    (leaf 8480 8484 (by decide +kernel))
    (leaf 8484 8488 (by decide +kernel)))) (link
    (leaf 8488 8493 (by decide +kernel)) (link
    (leaf 8493 8502 (by decide +kernel))
    (leaf 8502 8517 (by decide +kernel))))) (link (link
    (leaf 8517 8580 (by decide +kernel)) (link
    (leaf 8580 8581 (by decide +kernel))
    (leaf 8581 8583 (by decide +kernel)))) (link
    (leaf 8583 8584 (by decide +kernel)) (link
    (leaf 8584 8585 (by decide +kernel))
    (leaf 8585 8587 (by decide +kernel)))))) (link (link (link
    (leaf 8587 8588 (by decide +kernel)) (link
    (leaf 8588 8590 (by decide +kernel))
    (leaf 8590 8591 (by decide +kernel)))) (link
    (leaf 8591 8593 (by decide +kernel)) (link
    (leaf 8593 8596 (by decide +kernel))
    (leaf 8596 8599 (by decide +kernel))))) (link (link
    (leaf 8599 8601 (by decide +kernel)) (link
    (leaf 8601 8605 (by decide +kernel))
    (leaf 8605 8608 (by decide +kernel)))) (link
    (leaf 8608 8612 (by decide +kernel)) (link
    (leaf 8612 8617 (by decide +kernel))
    (leaf 8617 8626 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b13 : Segment 8626 8839 :=
  (link (link (link (link
    (leaf 8626 8641 (by decide +kernel)) (link
    (leaf 8641 8667 (by decide +kernel))
    (leaf 8667 8710 (by decide +kernel)))) (link
    (leaf 8710 8711 (by decide +kernel)) (link
    (leaf 8711 8713 (by decide +kernel))
    (leaf 8713 8714 (by decide +kernel))))) (link (link
    (leaf 8714 8715 (by decide +kernel)) (link
    (leaf 8715 8716 (by decide +kernel))
    (leaf 8716 8718 (by decide +kernel)))) (link
    (leaf 8718 8720 (by decide +kernel)) (link
    (leaf 8720 8721 (by decide +kernel))
    (leaf 8721 8723 (by decide +kernel)))))) (link (link (link
    (leaf 8723 8725 (by decide +kernel)) (link
    (leaf 8725 8727 (by decide +kernel))
    (leaf 8727 8729 (by decide +kernel)))) (link
    (leaf 8729 8732 (by decide +kernel)) (link
    (leaf 8732 8736 (by decide +kernel))
    (leaf 8736 8740 (by decide +kernel))))) (link (link
    (leaf 8740 8745 (by decide +kernel)) (link
    (leaf 8745 8751 (by decide +kernel))
    (leaf 8751 8763 (by decide +kernel)))) (link
    (leaf 8763 8784 (by decide +kernel)) (link
    (leaf 8784 8838 (by decide +kernel))
    (leaf 8838 8839 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b14 : Segment 8839 8971 :=
  (link (link (link (link
    (leaf 8839 8840 (by decide +kernel)) (link
    (leaf 8840 8841 (by decide +kernel))
    (leaf 8841 8843 (by decide +kernel)))) (link
    (leaf 8843 8844 (by decide +kernel)) (link
    (leaf 8844 8845 (by decide +kernel))
    (leaf 8845 8847 (by decide +kernel))))) (link (link
    (leaf 8847 8849 (by decide +kernel)) (link
    (leaf 8849 8850 (by decide +kernel))
    (leaf 8850 8852 (by decide +kernel)))) (link
    (leaf 8852 8853 (by decide +kernel)) (link
    (leaf 8853 8855 (by decide +kernel))
    (leaf 8855 8857 (by decide +kernel)))))) (link (link (link
    (leaf 8857 8859 (by decide +kernel)) (link
    (leaf 8859 8862 (by decide +kernel))
    (leaf 8862 8865 (by decide +kernel)))) (link
    (leaf 8865 8870 (by decide +kernel)) (link
    (leaf 8870 8876 (by decide +kernel))
    (leaf 8876 8886 (by decide +kernel))))) (link (link
    (leaf 8886 8901 (by decide +kernel)) (link
    (leaf 8901 8967 (by decide +kernel))
    (leaf 8967 8968 (by decide +kernel)))) (link
    (leaf 8968 8969 (by decide +kernel)) (link
    (leaf 8969 8970 (by decide +kernel))
    (leaf 8970 8971 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b15 : Segment 8971 9129 :=
  (link (link (link (link
    (leaf 8971 8974 (by decide +kernel)) (link
    (leaf 8974 8975 (by decide +kernel))
    (leaf 8975 8977 (by decide +kernel)))) (link
    (leaf 8977 8978 (by decide +kernel)) (link
    (leaf 8978 8980 (by decide +kernel))
    (leaf 8980 8983 (by decide +kernel))))) (link (link
    (leaf 8983 8986 (by decide +kernel)) (link
    (leaf 8986 8990 (by decide +kernel))
    (leaf 8990 8995 (by decide +kernel)))) (link
    (leaf 8995 9001 (by decide +kernel)) (link
    (leaf 9001 9010 (by decide +kernel))
    (leaf 9010 9027 (by decide +kernel)))))) (link (link (link
    (leaf 9027 9096 (by decide +kernel)) (link
    (leaf 9096 9098 (by decide +kernel))
    (leaf 9098 9099 (by decide +kernel)))) (link
    (leaf 9099 9101 (by decide +kernel)) (link
    (leaf 9101 9104 (by decide +kernel))
    (leaf 9104 9105 (by decide +kernel))))) (link (link
    (leaf 9105 9108 (by decide +kernel)) (link
    (leaf 9108 9111 (by decide +kernel))
    (leaf 9111 9114 (by decide +kernel)))) (link
    (leaf 9114 9118 (by decide +kernel)) (link
    (leaf 9118 9123 (by decide +kernel))
    (leaf 9123 9129 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b16 : Segment 9129 9367 :=
  (link (link (link (link
    (leaf 9129 9139 (by decide +kernel)) (link
    (leaf 9139 9158 (by decide +kernel))
    (leaf 9158 9225 (by decide +kernel)))) (link
    (leaf 9225 9226 (by decide +kernel)) (link
    (leaf 9226 9228 (by decide +kernel))
    (leaf 9228 9230 (by decide +kernel))))) (link (link
    (leaf 9230 9231 (by decide +kernel)) (link
    (leaf 9231 9233 (by decide +kernel))
    (leaf 9233 9234 (by decide +kernel)))) (link
    (leaf 9234 9236 (by decide +kernel)) (link
    (leaf 9236 9238 (by decide +kernel))
    (leaf 9238 9240 (by decide +kernel)))))) (link (link (link
    (leaf 9240 9243 (by decide +kernel)) (link
    (leaf 9243 9246 (by decide +kernel))
    (leaf 9246 9250 (by decide +kernel)))) (link
    (leaf 9250 9256 (by decide +kernel)) (link
    (leaf 9256 9264 (by decide +kernel))
    (leaf 9264 9279 (by decide +kernel))))) (link (link
    (leaf 9279 9354 (by decide +kernel)) (link
    (leaf 9354 9355 (by decide +kernel))
    (leaf 9355 9358 (by decide +kernel)))) (link
    (leaf 9358 9360 (by decide +kernel)) (link
    (leaf 9360 9364 (by decide +kernel))
    (leaf 9364 9367 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b17 : Segment 9367 9639 :=
  (link (link (link (link
    (leaf 9367 9370 (by decide +kernel)) (link
    (leaf 9370 9375 (by decide +kernel))
    (leaf 9375 9382 (by decide +kernel)))) (link
    (leaf 9382 9391 (by decide +kernel)) (link
    (leaf 9391 9412 (by decide +kernel))
    (leaf 9412 9484 (by decide +kernel))))) (link (link
    (leaf 9484 9486 (by decide +kernel)) (link
    (leaf 9486 9488 (by decide +kernel))
    (leaf 9488 9490 (by decide +kernel)))) (link
    (leaf 9490 9494 (by decide +kernel)) (link
    (leaf 9494 9497 (by decide +kernel))
    (leaf 9497 9501 (by decide +kernel)))))) (link (link (link
    (leaf 9501 9505 (by decide +kernel)) (link
    (leaf 9505 9512 (by decide +kernel))
    (leaf 9512 9521 (by decide +kernel)))) (link
    (leaf 9521 9545 (by decide +kernel)) (link
    (leaf 9545 9613 (by decide +kernel))
    (leaf 9613 9615 (by decide +kernel))))) (link (link
    (leaf 9615 9617 (by decide +kernel)) (link
    (leaf 9617 9620 (by decide +kernel))
    (leaf 9620 9624 (by decide +kernel)))) (link
    (leaf 9624 9627 (by decide +kernel)) (link
    (leaf 9627 9632 (by decide +kernel))
    (leaf 9632 9639 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b18 : Segment 9639 10030 :=
  (link (link (link (link
    (leaf 9639 9649 (by decide +kernel)) (link
    (leaf 9649 9675 (by decide +kernel))
    (leaf 9675 9742 (by decide +kernel)))) (link
    (leaf 9742 9745 (by decide +kernel)) (link
    (leaf 9745 9748 (by decide +kernel))
    (leaf 9748 9751 (by decide +kernel))))) (link (link
    (leaf 9751 9757 (by decide +kernel)) (link
    (leaf 9757 9763 (by decide +kernel))
    (leaf 9763 9772 (by decide +kernel)))) (link
    (leaf 9772 9797 (by decide +kernel)) (link
    (leaf 9797 9872 (by decide +kernel))
    (leaf 9872 9875 (by decide +kernel)))))) (link (link (link
    (leaf 9875 9879 (by decide +kernel)) (link
    (leaf 9879 9884 (by decide +kernel))
    (leaf 9884 9890 (by decide +kernel)))) (link
    (leaf 9890 9899 (by decide +kernel)) (link
    (leaf 9899 9920 (by decide +kernel))
    (leaf 9920 10000 (by decide +kernel))))) (link (link
    (leaf 10000 10002 (by decide +kernel)) (link
    (leaf 10002 10005 (by decide +kernel))
    (leaf 10005 10008 (by decide +kernel)))) (link
    (leaf 10008 10013 (by decide +kernel)) (link
    (leaf 10013 10020 (by decide +kernel))
    (leaf 10020 10030 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b19 : Segment 10030 10674 :=
  (link (link (link (link
    (leaf 10030 10068 (by decide +kernel)) (link
    (leaf 10068 10131 (by decide +kernel))
    (leaf 10131 10135 (by decide +kernel)))) (link
    (leaf 10135 10139 (by decide +kernel)) (link
    (leaf 10139 10147 (by decide +kernel))
    (leaf 10147 10157 (by decide +kernel))))) (link (link
    (leaf 10157 10193 (by decide +kernel)) (link
    (leaf 10193 10260 (by decide +kernel))
    (leaf 10260 10265 (by decide +kernel)))) (link
    (leaf 10265 10271 (by decide +kernel)) (link
    (leaf 10271 10280 (by decide +kernel))
    (leaf 10280 10296 (by decide +kernel)))))) (link (link (link
    (leaf 10296 10388 (by decide +kernel)) (link
    (leaf 10388 10392 (by decide +kernel))
    (leaf 10392 10398 (by decide +kernel)))) (link
    (leaf 10398 10409 (by decide +kernel)) (link
    (leaf 10409 10437 (by decide +kernel))
    (leaf 10437 10519 (by decide +kernel))))) (link (link
    (leaf 10519 10526 (by decide +kernel)) (link
    (leaf 10526 10538 (by decide +kernel))
    (leaf 10538 10644 (by decide +kernel)))) (link
    (leaf 10644 10650 (by decide +kernel)) (link
    (leaf 10650 10658 (by decide +kernel))
    (leaf 10658 10674 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b20 : Segment 10674 12461 :=
  (link (link (link (link
    (leaf 10674 10775 (by decide +kernel)) (link
    (leaf 10775 10781 (by decide +kernel))
    (leaf 10781 10788 (by decide +kernel)))) (link
    (leaf 10788 10806 (by decide +kernel)) (link
    (leaf 10806 10906 (by decide +kernel))
    (leaf 10906 10918 (by decide +kernel))))) (link (link
    (leaf 10918 11031 (by decide +kernel)) (link
    (leaf 11031 11040 (by decide +kernel))
    (leaf 11040 11058 (by decide +kernel)))) (link
    (leaf 11058 11165 (by decide +kernel)) (link
    (leaf 11165 11178 (by decide +kernel))
    (leaf 11178 11290 (by decide +kernel)))))) (link (link (link
    (leaf 11290 11300 (by decide +kernel)) (link
    (leaf 11300 11330 (by decide +kernel))
    (leaf 11330 11429 (by decide +kernel)))) (link
    (leaf 11429 11547 (by decide +kernel)) (link
    (leaf 11547 11562 (by decide +kernel))
    (leaf 11562 11681 (by decide +kernel))))) (link (link
    (leaf 11681 11807 (by decide +kernel)) (link
    (leaf 11807 11834 (by decide +kernel))
    (leaf 11834 11957 (by decide +kernel)))) (link
    (leaf 11957 12088 (by decide +kernel)) (link
    (leaf 12088 12322 (by decide +kernel))
    (leaf 12322 12461 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b21 : Segment 12461 16527 :=
  (link (link (link (link
    (leaf 12461 12717 (by decide +kernel)) (link
    (leaf 12717 13057 (by decide +kernel))
    (leaf 13057 13397 (by decide +kernel)))) (link
    (leaf 13397 13737 (by decide +kernel)) (link
    (leaf 13737 14077 (by decide +kernel))
    (leaf 14077 14417 (by decide +kernel))))) (link (link
    (leaf 14417 14757 (by decide +kernel)) (link
    (leaf 14757 15097 (by decide +kernel))
    (leaf 15097 15437 (by decide +kernel)))) (link
    (leaf 15437 15777 (by decide +kernel)) (link
    (leaf 15777 16117 (by decide +kernel))
    (leaf 16117 16457 (by decide +kernel)))))) (link (link (link
    (leaf 16457 16516 (by decide +kernel)) (link
    (leaf 16516 16517 (by decide +kernel))
    (leaf 16517 16518 (by decide +kernel)))) (link
    (leaf 16518 16519 (by decide +kernel)) (link
    (leaf 16519 16520 (by decide +kernel))
    (leaf 16520 16521 (by decide +kernel))))) (link (link
    (leaf 16521 16522 (by decide +kernel)) (link
    (leaf 16522 16523 (by decide +kernel))
    (leaf 16523 16524 (by decide +kernel)))) (link
    (leaf 16524 16525 (by decide +kernel)) (link
    (leaf 16525 16526 (by decide +kernel))
    (leaf 16526 16527 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b22 : Segment 16527 16650 :=
  (link (link (link (link
    (leaf 16527 16528 (by decide +kernel)) (link
    (leaf 16528 16529 (by decide +kernel))
    (leaf 16529 16530 (by decide +kernel)))) (link
    (leaf 16530 16531 (by decide +kernel)) (link
    (leaf 16531 16533 (by decide +kernel))
    (leaf 16533 16534 (by decide +kernel))))) (link (link
    (leaf 16534 16536 (by decide +kernel)) (link
    (leaf 16536 16538 (by decide +kernel))
    (leaf 16538 16540 (by decide +kernel)))) (link
    (leaf 16540 16543 (by decide +kernel)) (link
    (leaf 16543 16546 (by decide +kernel))
    (leaf 16546 16549 (by decide +kernel)))))) (link (link (link
    (leaf 16549 16553 (by decide +kernel)) (link
    (leaf 16553 16558 (by decide +kernel))
    (leaf 16558 16567 (by decide +kernel)))) (link
    (leaf 16567 16578 (by decide +kernel)) (link
    (leaf 16578 16593 (by decide +kernel))
    (leaf 16593 16643 (by decide +kernel))))) (link (link
    (leaf 16643 16645 (by decide +kernel)) (link
    (leaf 16645 16646 (by decide +kernel))
    (leaf 16646 16647 (by decide +kernel)))) (link
    (leaf 16647 16648 (by decide +kernel)) (link
    (leaf 16648 16649 (by decide +kernel))
    (leaf 16649 16650 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b23 : Segment 16650 16779 :=
  (link (link (link (link
    (leaf 16650 16651 (by decide +kernel)) (link
    (leaf 16651 16652 (by decide +kernel))
    (leaf 16652 16653 (by decide +kernel)))) (link
    (leaf 16653 16654 (by decide +kernel)) (link
    (leaf 16654 16655 (by decide +kernel))
    (leaf 16655 16657 (by decide +kernel))))) (link (link
    (leaf 16657 16659 (by decide +kernel)) (link
    (leaf 16659 16661 (by decide +kernel))
    (leaf 16661 16663 (by decide +kernel)))) (link
    (leaf 16663 16665 (by decide +kernel)) (link
    (leaf 16665 16668 (by decide +kernel))
    (leaf 16668 16671 (by decide +kernel)))))) (link (link (link
    (leaf 16671 16675 (by decide +kernel)) (link
    (leaf 16675 16680 (by decide +kernel))
    (leaf 16680 16687 (by decide +kernel)))) (link
    (leaf 16687 16698 (by decide +kernel)) (link
    (leaf 16698 16710 (by decide +kernel))
    (leaf 16710 16739 (by decide +kernel))))) (link (link
    (leaf 16739 16773 (by decide +kernel)) (link
    (leaf 16773 16775 (by decide +kernel))
    (leaf 16775 16776 (by decide +kernel)))) (link
    (leaf 16776 16777 (by decide +kernel)) (link
    (leaf 16777 16778 (by decide +kernel))
    (leaf 16778 16779 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b24 : Segment 16779 16908 :=
  (link (link (link (link
    (leaf 16779 16781 (by decide +kernel)) (link
    (leaf 16781 16782 (by decide +kernel))
    (leaf 16782 16784 (by decide +kernel)))) (link
    (leaf 16784 16785 (by decide +kernel)) (link
    (leaf 16785 16787 (by decide +kernel))
    (leaf 16787 16788 (by decide +kernel))))) (link (link
    (leaf 16788 16790 (by decide +kernel)) (link
    (leaf 16790 16792 (by decide +kernel))
    (leaf 16792 16794 (by decide +kernel)))) (link
    (leaf 16794 16796 (by decide +kernel)) (link
    (leaf 16796 16799 (by decide +kernel))
    (leaf 16799 16802 (by decide +kernel)))))) (link (link (link
    (leaf 16802 16806 (by decide +kernel)) (link
    (leaf 16806 16812 (by decide +kernel))
    (leaf 16812 16821 (by decide +kernel)))) (link
    (leaf 16821 16833 (by decide +kernel)) (link
    (leaf 16833 16852 (by decide +kernel))
    (leaf 16852 16901 (by decide +kernel))))) (link (link
    (leaf 16901 16902 (by decide +kernel)) (link
    (leaf 16902 16903 (by decide +kernel))
    (leaf 16903 16905 (by decide +kernel)))) (link
    (leaf 16905 16906 (by decide +kernel)) (link
    (leaf 16906 16907 (by decide +kernel))
    (leaf 16907 16908 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b25 : Segment 16908 17037 :=
  (link (link (link (link
    (leaf 16908 16909 (by decide +kernel)) (link
    (leaf 16909 16910 (by decide +kernel))
    (leaf 16910 16911 (by decide +kernel)))) (link
    (leaf 16911 16912 (by decide +kernel)) (link
    (leaf 16912 16913 (by decide +kernel))
    (leaf 16913 16915 (by decide +kernel))))) (link (link
    (leaf 16915 16917 (by decide +kernel)) (link
    (leaf 16917 16919 (by decide +kernel))
    (leaf 16919 16921 (by decide +kernel)))) (link
    (leaf 16921 16923 (by decide +kernel)) (link
    (leaf 16923 16926 (by decide +kernel))
    (leaf 16926 16929 (by decide +kernel)))))) (link (link (link
    (leaf 16929 16933 (by decide +kernel)) (link
    (leaf 16933 16937 (by decide +kernel))
    (leaf 16937 16942 (by decide +kernel)))) (link
    (leaf 16942 16951 (by decide +kernel)) (link
    (leaf 16951 16963 (by decide +kernel))
    (leaf 16963 16980 (by decide +kernel))))) (link (link
    (leaf 16980 17030 (by decide +kernel)) (link
    (leaf 17030 17031 (by decide +kernel))
    (leaf 17031 17032 (by decide +kernel)))) (link
    (leaf 17032 17033 (by decide +kernel)) (link
    (leaf 17033 17035 (by decide +kernel))
    (leaf 17035 17037 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b26 : Segment 17037 17180 :=
  (link (link (link (link
    (leaf 17037 17038 (by decide +kernel)) (link
    (leaf 17038 17040 (by decide +kernel))
    (leaf 17040 17041 (by decide +kernel)))) (link
    (leaf 17041 17044 (by decide +kernel)) (link
    (leaf 17044 17047 (by decide +kernel))
    (leaf 17047 17050 (by decide +kernel))))) (link (link
    (leaf 17050 17054 (by decide +kernel)) (link
    (leaf 17054 17059 (by decide +kernel))
    (leaf 17059 17066 (by decide +kernel)))) (link
    (leaf 17066 17079 (by decide +kernel)) (link
    (leaf 17079 17105 (by decide +kernel))
    (leaf 17105 17159 (by decide +kernel)))))) (link (link (link
    (leaf 17159 17160 (by decide +kernel)) (link
    (leaf 17160 17161 (by decide +kernel))
    (leaf 17161 17162 (by decide +kernel)))) (link
    (leaf 17162 17163 (by decide +kernel)) (link
    (leaf 17163 17166 (by decide +kernel))
    (leaf 17166 17168 (by decide +kernel))))) (link (link
    (leaf 17168 17169 (by decide +kernel)) (link
    (leaf 17169 17171 (by decide +kernel))
    (leaf 17171 17173 (by decide +kernel)))) (link
    (leaf 17173 17175 (by decide +kernel)) (link
    (leaf 17175 17177 (by decide +kernel))
    (leaf 17177 17180 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b27 : Segment 17180 17417 :=
  (link (link (link (link
    (leaf 17180 17183 (by decide +kernel)) (link
    (leaf 17183 17187 (by decide +kernel))
    (leaf 17187 17192 (by decide +kernel)))) (link
    (leaf 17192 17198 (by decide +kernel)) (link
    (leaf 17198 17207 (by decide +kernel))
    (leaf 17207 17219 (by decide +kernel))))) (link (link
    (leaf 17219 17243 (by decide +kernel)) (link
    (leaf 17243 17289 (by decide +kernel))
    (leaf 17289 17290 (by decide +kernel)))) (link
    (leaf 17290 17292 (by decide +kernel)) (link
    (leaf 17292 17293 (by decide +kernel))
    (leaf 17293 17296 (by decide +kernel)))))) (link (link (link
    (leaf 17296 17298 (by decide +kernel)) (link
    (leaf 17298 17299 (by decide +kernel))
    (leaf 17299 17301 (by decide +kernel)))) (link
    (leaf 17301 17303 (by decide +kernel)) (link
    (leaf 17303 17305 (by decide +kernel))
    (leaf 17305 17308 (by decide +kernel))))) (link (link
    (leaf 17308 17312 (by decide +kernel)) (link
    (leaf 17312 17317 (by decide +kernel))
    (leaf 17317 17324 (by decide +kernel)))) (link
    (leaf 17324 17334 (by decide +kernel)) (link
    (leaf 17334 17355 (by decide +kernel))
    (leaf 17355 17417 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b28 : Segment 17417 17595 :=
  (link (link (link (link
    (leaf 17417 17419 (by decide +kernel)) (link
    (leaf 17419 17421 (by decide +kernel))
    (leaf 17421 17422 (by decide +kernel)))) (link
    (leaf 17422 17425 (by decide +kernel)) (link
    (leaf 17425 17427 (by decide +kernel))
    (leaf 17427 17430 (by decide +kernel))))) (link (link
    (leaf 17430 17433 (by decide +kernel)) (link
    (leaf 17433 17437 (by decide +kernel))
    (leaf 17437 17443 (by decide +kernel)))) (link
    (leaf 17443 17451 (by decide +kernel)) (link
    (leaf 17451 17465 (by decide +kernel))
    (leaf 17465 17493 (by decide +kernel)))))) (link (link (link
    (leaf 17493 17547 (by decide +kernel)) (link
    (leaf 17547 17549 (by decide +kernel))
    (leaf 17549 17550 (by decide +kernel)))) (link
    (leaf 17550 17552 (by decide +kernel)) (link
    (leaf 17552 17555 (by decide +kernel))
    (leaf 17555 17558 (by decide +kernel))))) (link (link
    (leaf 17558 17561 (by decide +kernel)) (link
    (leaf 17561 17564 (by decide +kernel))
    (leaf 17564 17568 (by decide +kernel)))) (link
    (leaf 17568 17574 (by decide +kernel)) (link
    (leaf 17574 17582 (by decide +kernel))
    (leaf 17582 17595 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b29 : Segment 17595 17937 :=
  (link (link (link (link
    (leaf 17595 17634 (by decide +kernel)) (link
    (leaf 17634 17677 (by decide +kernel))
    (leaf 17677 17679 (by decide +kernel)))) (link
    (leaf 17679 17680 (by decide +kernel)) (link
    (leaf 17680 17682 (by decide +kernel))
    (leaf 17682 17683 (by decide +kernel))))) (link (link
    (leaf 17683 17686 (by decide +kernel)) (link
    (leaf 17686 17689 (by decide +kernel))
    (leaf 17689 17693 (by decide +kernel)))) (link
    (leaf 17693 17697 (by decide +kernel)) (link
    (leaf 17697 17703 (by decide +kernel))
    (leaf 17703 17710 (by decide +kernel)))))) (link (link (link
    (leaf 17710 17722 (by decide +kernel)) (link
    (leaf 17722 17747 (by decide +kernel))
    (leaf 17747 17806 (by decide +kernel)))) (link
    (leaf 17806 17809 (by decide +kernel)) (link
    (leaf 17809 17812 (by decide +kernel))
    (leaf 17812 17818 (by decide +kernel))))) (link (link
    (leaf 17818 17824 (by decide +kernel)) (link
    (leaf 17824 17833 (by decide +kernel))
    (leaf 17833 17850 (by decide +kernel)))) (link
    (leaf 17850 17933 (by decide +kernel)) (link
    (leaf 17933 17935 (by decide +kernel))
    (leaf 17935 17937 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b30 : Segment 17937 18324 :=
  (link (link (link (link
    (leaf 17937 17939 (by decide +kernel)) (link
    (leaf 17939 17942 (by decide +kernel))
    (leaf 17942 17946 (by decide +kernel)))) (link
    (leaf 17946 17951 (by decide +kernel)) (link
    (leaf 17951 17957 (by decide +kernel))
    (leaf 17957 17965 (by decide +kernel))))) (link (link
    (leaf 17965 17979 (by decide +kernel)) (link
    (leaf 17979 18062 (by decide +kernel))
    (leaf 18062 18064 (by decide +kernel)))) (link
    (leaf 18064 18067 (by decide +kernel)) (link
    (leaf 18067 18070 (by decide +kernel))
    (leaf 18070 18073 (by decide +kernel)))))) (link (link (link
    (leaf 18073 18079 (by decide +kernel)) (link
    (leaf 18079 18085 (by decide +kernel))
    (leaf 18085 18095 (by decide +kernel)))) (link
    (leaf 18095 18119 (by decide +kernel)) (link
    (leaf 18119 18193 (by decide +kernel))
    (leaf 18193 18197 (by decide +kernel))))) (link (link
    (leaf 18197 18202 (by decide +kernel)) (link
    (leaf 18202 18210 (by decide +kernel))
    (leaf 18210 18218 (by decide +kernel)))) (link
    (leaf 18218 18240 (by decide +kernel)) (link
    (leaf 18240 18321 (by decide +kernel))
    (leaf 18321 18324 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b31 : Segment 18324 18967 :=
  (link (link (link (link
    (leaf 18324 18329 (by decide +kernel)) (link
    (leaf 18329 18336 (by decide +kernel))
    (leaf 18336 18344 (by decide +kernel)))) (link
    (leaf 18344 18359 (by decide +kernel)) (link
    (leaf 18359 18450 (by decide +kernel))
    (leaf 18450 18453 (by decide +kernel))))) (link (link
    (leaf 18453 18457 (by decide +kernel)) (link
    (leaf 18457 18463 (by decide +kernel))
    (leaf 18463 18471 (by decide +kernel)))) (link
    (leaf 18471 18483 (by decide +kernel)) (link
    (leaf 18483 18578 (by decide +kernel))
    (leaf 18578 18584 (by decide +kernel)))))) (link (link (link
    (leaf 18584 18592 (by decide +kernel)) (link
    (leaf 18592 18610 (by decide +kernel))
    (leaf 18610 18708 (by decide +kernel)))) (link
    (leaf 18708 18713 (by decide +kernel)) (link
    (leaf 18713 18719 (by decide +kernel))
    (leaf 18719 18729 (by decide +kernel))))) (link (link
    (leaf 18729 18745 (by decide +kernel)) (link
    (leaf 18745 18838 (by decide +kernel))
    (leaf 18838 18844 (by decide +kernel)))) (link
    (leaf 18844 18852 (by decide +kernel)) (link
    (leaf 18852 18868 (by decide +kernel))
    (leaf 18868 18967 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b32 : Segment 18967 20910 :=
  (link (link (link (link
    (leaf 18967 18976 (by decide +kernel)) (link
    (leaf 18976 18997 (by decide +kernel))
    (leaf 18997 19098 (by decide +kernel)))) (link
    (leaf 19098 19107 (by decide +kernel)) (link
    (leaf 19107 19127 (by decide +kernel))
    (leaf 19127 19227 (by decide +kernel))))) (link (link
    (leaf 19227 19234 (by decide +kernel)) (link
    (leaf 19234 19249 (by decide +kernel))
    (leaf 19249 19354 (by decide +kernel)))) (link
    (leaf 19354 19375 (by decide +kernel)) (link
    (leaf 19375 19486 (by decide +kernel))
    (leaf 19486 19499 (by decide +kernel)))))) (link (link (link
    (leaf 19499 19612 (by decide +kernel)) (link
    (leaf 19612 19626 (by decide +kernel))
    (leaf 19626 19741 (by decide +kernel)))) (link
    (leaf 19741 19769 (by decide +kernel)) (link
    (leaf 19769 19880 (by decide +kernel))
    (leaf 19880 19999 (by decide +kernel))))) (link (link
    (leaf 19999 20020 (by decide +kernel)) (link
    (leaf 20020 20152 (by decide +kernel))
    (leaf 20152 20277 (by decide +kernel)))) (link
    (leaf 20277 20424 (by decide +kernel)) (link
    (leaf 20424 20655 (by decide +kernel))
    (leaf 20655 20910 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b33 : Segment 20910 24768 :=
  (link (link (link (link
    (leaf 20910 21250 (by decide +kernel)) (link
    (leaf 21250 21590 (by decide +kernel))
    (leaf 21590 21930 (by decide +kernel)))) (link
    (leaf 21930 22270 (by decide +kernel)) (link
    (leaf 22270 22610 (by decide +kernel))
    (leaf 22610 22950 (by decide +kernel))))) (link (link
    (leaf 22950 23290 (by decide +kernel)) (link
    (leaf 23290 23630 (by decide +kernel))
    (leaf 23630 23970 (by decide +kernel)))) (link
    (leaf 23970 24310 (by decide +kernel)) (link
    (leaf 24310 24650 (by decide +kernel))
    (leaf 24650 24709 (by decide +kernel)))))) (link (link (link
    (leaf 24709 24711 (by decide +kernel)) (link
    (leaf 24711 24713 (by decide +kernel))
    (leaf 24713 24716 (by decide +kernel)))) (link
    (leaf 24716 24719 (by decide +kernel)) (link
    (leaf 24719 24722 (by decide +kernel))
    (leaf 24722 24726 (by decide +kernel))))) (link (link
    (leaf 24726 24729 (by decide +kernel)) (link
    (leaf 24729 24733 (by decide +kernel))
    (leaf 24733 24738 (by decide +kernel)))) (link
    (leaf 24738 24744 (by decide +kernel)) (link
    (leaf 24744 24754 (by decide +kernel))
    (leaf 24754 24768 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b34 : Segment 24768 24976 :=
  (link (link (link (link
    (leaf 24768 24789 (by decide +kernel)) (link
    (leaf 24789 24836 (by decide +kernel))
    (leaf 24836 24839 (by decide +kernel)))) (link
    (leaf 24839 24841 (by decide +kernel)) (link
    (leaf 24841 24843 (by decide +kernel))
    (leaf 24843 24845 (by decide +kernel))))) (link (link
    (leaf 24845 24847 (by decide +kernel)) (link
    (leaf 24847 24849 (by decide +kernel))
    (leaf 24849 24851 (by decide +kernel)))) (link
    (leaf 24851 24854 (by decide +kernel)) (link
    (leaf 24854 24857 (by decide +kernel))
    (leaf 24857 24860 (by decide +kernel)))))) (link (link (link
    (leaf 24860 24864 (by decide +kernel)) (link
    (leaf 24864 24868 (by decide +kernel))
    (leaf 24868 24873 (by decide +kernel)))) (link
    (leaf 24873 24879 (by decide +kernel)) (link
    (leaf 24879 24889 (by decide +kernel))
    (leaf 24889 24905 (by decide +kernel))))) (link (link
    (leaf 24905 24965 (by decide +kernel)) (link
    (leaf 24965 24968 (by decide +kernel))
    (leaf 24968 24970 (by decide +kernel)))) (link
    (leaf 24970 24972 (by decide +kernel)) (link
    (leaf 24972 24974 (by decide +kernel))
    (leaf 24974 24976 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b35 : Segment 24976 25228 :=
  (link (link (link (link
    (leaf 24976 24979 (by decide +kernel)) (link
    (leaf 24979 24982 (by decide +kernel))
    (leaf 24982 24985 (by decide +kernel)))) (link
    (leaf 24985 24988 (by decide +kernel)) (link
    (leaf 24988 24992 (by decide +kernel))
    (leaf 24992 24996 (by decide +kernel))))) (link (link
    (leaf 24996 25002 (by decide +kernel)) (link
    (leaf 25002 25010 (by decide +kernel))
    (leaf 25010 25023 (by decide +kernel)))) (link
    (leaf 25023 25038 (by decide +kernel)) (link
    (leaf 25038 25094 (by decide +kernel))
    (leaf 25094 25096 (by decide +kernel)))))) (link (link (link
    (leaf 25096 25100 (by decide +kernel)) (link
    (leaf 25100 25103 (by decide +kernel))
    (leaf 25103 25106 (by decide +kernel)))) (link
    (leaf 25106 25110 (by decide +kernel)) (link
    (leaf 25110 25114 (by decide +kernel))
    (leaf 25114 25119 (by decide +kernel))))) (link (link
    (leaf 25119 25125 (by decide +kernel)) (link
    (leaf 25125 25134 (by decide +kernel))
    (leaf 25134 25148 (by decide +kernel)))) (link
    (leaf 25148 25223 (by decide +kernel)) (link
    (leaf 25223 25225 (by decide +kernel))
    (leaf 25225 25228 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b36 : Segment 25228 25434 :=
  (link (link (link (link
    (leaf 25228 25230 (by decide +kernel)) (link
    (leaf 25230 25232 (by decide +kernel))
    (leaf 25232 25235 (by decide +kernel)))) (link
    (leaf 25235 25238 (by decide +kernel)) (link
    (leaf 25238 25241 (by decide +kernel))
    (leaf 25241 25245 (by decide +kernel))))) (link (link
    (leaf 25245 25250 (by decide +kernel)) (link
    (leaf 25250 25256 (by decide +kernel))
    (leaf 25256 25264 (by decide +kernel)))) (link
    (leaf 25264 25279 (by decide +kernel)) (link
    (leaf 25279 25300 (by decide +kernel))
    (leaf 25300 25353 (by decide +kernel)))))) (link (link (link
    (leaf 25353 25355 (by decide +kernel)) (link
    (leaf 25355 25358 (by decide +kernel))
    (leaf 25358 25360 (by decide +kernel)))) (link
    (leaf 25360 25363 (by decide +kernel)) (link
    (leaf 25363 25366 (by decide +kernel))
    (leaf 25366 25370 (by decide +kernel))))) (link (link
    (leaf 25370 25374 (by decide +kernel)) (link
    (leaf 25374 25379 (by decide +kernel))
    (leaf 25379 25385 (by decide +kernel)))) (link
    (leaf 25385 25392 (by decide +kernel)) (link
    (leaf 25392 25405 (by decide +kernel))
    (leaf 25405 25434 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b37 : Segment 25434 25758 :=
  (link (link (link (link
    (leaf 25434 25483 (by decide +kernel)) (link
    (leaf 25483 25486 (by decide +kernel))
    (leaf 25486 25491 (by decide +kernel)))) (link
    (leaf 25491 25496 (by decide +kernel)) (link
    (leaf 25496 25502 (by decide +kernel))
    (leaf 25502 25509 (by decide +kernel))))) (link (link
    (leaf 25509 25520 (by decide +kernel)) (link
    (leaf 25520 25541 (by decide +kernel))
    (leaf 25541 25610 (by decide +kernel)))) (link
    (leaf 25610 25613 (by decide +kernel)) (link
    (leaf 25613 25616 (by decide +kernel))
    (leaf 25616 25620 (by decide +kernel)))))) (link (link (link
    (leaf 25620 25623 (by decide +kernel)) (link
    (leaf 25623 25627 (by decide +kernel))
    (leaf 25627 25632 (by decide +kernel)))) (link
    (leaf 25632 25638 (by decide +kernel)) (link
    (leaf 25638 25646 (by decide +kernel))
    (leaf 25646 25659 (by decide +kernel))))) (link (link
    (leaf 25659 25698 (by decide +kernel)) (link
    (leaf 25698 25741 (by decide +kernel))
    (leaf 25741 25744 (by decide +kernel)))) (link
    (leaf 25744 25749 (by decide +kernel)) (link
    (leaf 25749 25753 (by decide +kernel))
    (leaf 25753 25758 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b38 : Segment 25758 26154 :=
  (link (link (link (link
    (leaf 25758 25764 (by decide +kernel)) (link
    (leaf 25764 25772 (by decide +kernel))
    (leaf 25772 25786 (by decide +kernel)))) (link
    (leaf 25786 25814 (by decide +kernel)) (link
    (leaf 25814 25870 (by decide +kernel))
    (leaf 25870 25874 (by decide +kernel))))) (link (link
    (leaf 25874 25880 (by decide +kernel)) (link
    (leaf 25880 25887 (by decide +kernel))
    (leaf 25887 25896 (by decide +kernel)))) (link
    (leaf 25896 25913 (by decide +kernel)) (link
    (leaf 25913 25997 (by decide +kernel))
    (leaf 25997 26000 (by decide +kernel)))))) (link (link (link
    (leaf 26000 26003 (by decide +kernel)) (link
    (leaf 26003 26008 (by decide +kernel))
    (leaf 26008 26013 (by decide +kernel)))) (link
    (leaf 26013 26019 (by decide +kernel)) (link
    (leaf 26019 26028 (by decide +kernel))
    (leaf 26028 26043 (by decide +kernel))))) (link (link
    (leaf 26043 26126 (by decide +kernel)) (link
    (leaf 26126 26130 (by decide +kernel))
    (leaf 26130 26134 (by decide +kernel)))) (link
    (leaf 26134 26140 (by decide +kernel)) (link
    (leaf 26140 26146 (by decide +kernel))
    (leaf 26146 26154 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b39 : Segment 26154 26786 :=
  (link (link (link (link
    (leaf 26154 26167 (by decide +kernel)) (link
    (leaf 26167 26255 (by decide +kernel))
    (leaf 26255 26261 (by decide +kernel)))) (link
    (leaf 26261 26269 (by decide +kernel)) (link
    (leaf 26269 26278 (by decide +kernel))
    (leaf 26278 26297 (by decide +kernel))))) (link (link
    (leaf 26297 26385 (by decide +kernel)) (link
    (leaf 26385 26389 (by decide +kernel))
    (leaf 26389 26393 (by decide +kernel)))) (link
    (leaf 26393 26400 (by decide +kernel)) (link
    (leaf 26400 26408 (by decide +kernel))
    (leaf 26408 26422 (by decide +kernel)))))) (link (link (link
    (leaf 26422 26514 (by decide +kernel)) (link
    (leaf 26514 26519 (by decide +kernel))
    (leaf 26519 26525 (by decide +kernel)))) (link
    (leaf 26525 26534 (by decide +kernel)) (link
    (leaf 26534 26547 (by decide +kernel))
    (leaf 26547 26642 (by decide +kernel))))) (link (link
    (leaf 26642 26649 (by decide +kernel)) (link
    (leaf 26649 26660 (by decide +kernel))
    (leaf 26660 26681 (by decide +kernel)))) (link
    (leaf 26681 26773 (by decide +kernel)) (link
    (leaf 26773 26779 (by decide +kernel))
    (leaf 26779 26786 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b40 : Segment 26786 27963 :=
  (link (link (link (link
    (leaf 26786 26799 (by decide +kernel)) (link
    (leaf 26799 26832 (by decide +kernel))
    (leaf 26832 26904 (by decide +kernel)))) (link
    (leaf 26904 26911 (by decide +kernel)) (link
    (leaf 26911 26922 (by decide +kernel))
    (leaf 26922 26946 (by decide +kernel))))) (link (link
    (leaf 26946 27035 (by decide +kernel)) (link
    (leaf 27035 27050 (by decide +kernel))
    (leaf 27050 27158 (by decide +kernel)))) (link
    (leaf 27158 27166 (by decide +kernel)) (link
    (leaf 27166 27176 (by decide +kernel))
    (leaf 27176 27210 (by decide +kernel)))))) (link (link (link
    (leaf 27210 27294 (by decide +kernel)) (link
    (leaf 27294 27306 (by decide +kernel))
    (leaf 27306 27416 (by decide +kernel)))) (link
    (leaf 27416 27431 (by decide +kernel)) (link
    (leaf 27431 27547 (by decide +kernel))
    (leaf 27547 27558 (by decide +kernel))))) (link (link
    (leaf 27558 27602 (by decide +kernel)) (link
    (leaf 27602 27684 (by decide +kernel))
    (leaf 27684 27714 (by decide +kernel)))) (link
    (leaf 27714 27821 (by decide +kernel)) (link
    (leaf 27821 27938 (by decide +kernel))
    (leaf 27938 27963 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b41 : Segment 27963 32910 :=
  (link (link (link (link
    (leaf 27963 28074 (by decide +kernel)) (link
    (leaf 28074 28198 (by decide +kernel))
    (leaf 28198 28326 (by decide +kernel)))) (link
    (leaf 28326 28452 (by decide +kernel)) (link
    (leaf 28452 28583 (by decide +kernel))
    (leaf 28583 28723 (by decide +kernel))))) (link (link
    (leaf 28723 28969 (by decide +kernel)) (link
    (leaf 28969 29232 (by decide +kernel))
    (leaf 29232 29572 (by decide +kernel)))) (link
    (leaf 29572 29912 (by decide +kernel)) (link
    (leaf 29912 30252 (by decide +kernel))
    (leaf 30252 30592 (by decide +kernel)))))) (link (link (link
    (leaf 30592 30932 (by decide +kernel)) (link
    (leaf 30932 31272 (by decide +kernel))
    (leaf 31272 31612 (by decide +kernel)))) (link
    (leaf 31612 31952 (by decide +kernel)) (link
    (leaf 31952 32292 (by decide +kernel))
    (leaf 32292 32632 (by decide +kernel))))) (link (link
    (leaf 32632 32900 (by decide +kernel)) (link
    (leaf 32900 32902 (by decide +kernel))
    (leaf 32902 32904 (by decide +kernel)))) (link
    (leaf 32904 32906 (by decide +kernel)) (link
    (leaf 32906 32908 (by decide +kernel))
    (leaf 32908 32910 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b42 : Segment 32910 33047 :=
  (link (link (link (link
    (leaf 32910 32912 (by decide +kernel)) (link
    (leaf 32912 32914 (by decide +kernel))
    (leaf 32914 32916 (by decide +kernel)))) (link
    (leaf 32916 32919 (by decide +kernel)) (link
    (leaf 32919 32922 (by decide +kernel))
    (leaf 32922 32925 (by decide +kernel))))) (link (link
    (leaf 32925 32928 (by decide +kernel)) (link
    (leaf 32928 32932 (by decide +kernel))
    (leaf 32932 32937 (by decide +kernel)))) (link
    (leaf 32937 32943 (by decide +kernel)) (link
    (leaf 32943 32953 (by decide +kernel))
    (leaf 32953 32965 (by decide +kernel)))))) (link (link (link
    (leaf 32965 32982 (by decide +kernel)) (link
    (leaf 32982 33028 (by decide +kernel))
    (leaf 33028 33030 (by decide +kernel)))) (link
    (leaf 33030 33032 (by decide +kernel)) (link
    (leaf 33032 33033 (by decide +kernel))
    (leaf 33033 33035 (by decide +kernel))))) (link (link
    (leaf 33035 33037 (by decide +kernel)) (link
    (leaf 33037 33039 (by decide +kernel))
    (leaf 33039 33041 (by decide +kernel)))) (link
    (leaf 33041 33043 (by decide +kernel)) (link
    (leaf 33043 33045 (by decide +kernel))
    (leaf 33045 33047 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b43 : Segment 33047 33204 :=
  (link (link (link (link
    (leaf 33047 33050 (by decide +kernel)) (link
    (leaf 33050 33053 (by decide +kernel))
    (leaf 33053 33056 (by decide +kernel)))) (link
    (leaf 33056 33059 (by decide +kernel)) (link
    (leaf 33059 33063 (by decide +kernel))
    (leaf 33063 33068 (by decide +kernel))))) (link (link
    (leaf 33068 33075 (by decide +kernel)) (link
    (leaf 33075 33084 (by decide +kernel))
    (leaf 33084 33093 (by decide +kernel)))) (link
    (leaf 33093 33107 (by decide +kernel)) (link
    (leaf 33107 33157 (by decide +kernel))
    (leaf 33157 33160 (by decide +kernel)))))) (link (link (link
    (leaf 33160 33162 (by decide +kernel)) (link
    (leaf 33162 33164 (by decide +kernel))
    (leaf 33164 33166 (by decide +kernel)))) (link
    (leaf 33166 33169 (by decide +kernel)) (link
    (leaf 33169 33172 (by decide +kernel))
    (leaf 33172 33175 (by decide +kernel))))) (link (link
    (leaf 33175 33178 (by decide +kernel)) (link
    (leaf 33178 33181 (by decide +kernel))
    (leaf 33181 33185 (by decide +kernel)))) (link
    (leaf 33185 33190 (by decide +kernel)) (link
    (leaf 33190 33196 (by decide +kernel))
    (leaf 33196 33204 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b44 : Segment 33204 33426 :=
  (link (link (link (link
    (leaf 33204 33215 (by decide +kernel)) (link
    (leaf 33215 33235 (by decide +kernel))
    (leaf 33235 33287 (by decide +kernel)))) (link
    (leaf 33287 33290 (by decide +kernel)) (link
    (leaf 33290 33291 (by decide +kernel))
    (leaf 33291 33293 (by decide +kernel))))) (link (link
    (leaf 33293 33295 (by decide +kernel)) (link
    (leaf 33295 33297 (by decide +kernel))
    (leaf 33297 33300 (by decide +kernel)))) (link
    (leaf 33300 33303 (by decide +kernel)) (link
    (leaf 33303 33306 (by decide +kernel))
    (leaf 33306 33309 (by decide +kernel)))))) (link (link (link
    (leaf 33309 33313 (by decide +kernel)) (link
    (leaf 33313 33317 (by decide +kernel))
    (leaf 33317 33322 (by decide +kernel)))) (link
    (leaf 33322 33329 (by decide +kernel)) (link
    (leaf 33329 33339 (by decide +kernel))
    (leaf 33339 33351 (by decide +kernel))))) (link (link
    (leaf 33351 33369 (by decide +kernel)) (link
    (leaf 33369 33416 (by decide +kernel))
    (leaf 33416 33418 (by decide +kernel)))) (link
    (leaf 33418 33421 (by decide +kernel)) (link
    (leaf 33421 33423 (by decide +kernel))
    (leaf 33423 33426 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b45 : Segment 33426 33676 :=
  (link (link (link (link
    (leaf 33426 33429 (by decide +kernel)) (link
    (leaf 33429 33432 (by decide +kernel))
    (leaf 33432 33436 (by decide +kernel)))) (link
    (leaf 33436 33440 (by decide +kernel)) (link
    (leaf 33440 33445 (by decide +kernel))
    (leaf 33445 33451 (by decide +kernel))))) (link (link
    (leaf 33451 33460 (by decide +kernel)) (link
    (leaf 33460 33474 (by decide +kernel))
    (leaf 33474 33502 (by decide +kernel)))) (link
    (leaf 33502 33545 (by decide +kernel)) (link
    (leaf 33545 33547 (by decide +kernel))
    (leaf 33547 33550 (by decide +kernel)))))) (link (link (link
    (leaf 33550 33553 (by decide +kernel)) (link
    (leaf 33553 33556 (by decide +kernel))
    (leaf 33556 33559 (by decide +kernel)))) (link
    (leaf 33559 33563 (by decide +kernel)) (link
    (leaf 33563 33568 (by decide +kernel))
    (leaf 33568 33573 (by decide +kernel))))) (link (link
    (leaf 33573 33578 (by decide +kernel)) (link
    (leaf 33578 33587 (by decide +kernel))
    (leaf 33587 33600 (by decide +kernel)))) (link
    (leaf 33600 33622 (by decide +kernel)) (link
    (leaf 33622 33674 (by decide +kernel))
    (leaf 33674 33676 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b46 : Segment 33676 33932 :=
  (link (link (link (link
    (leaf 33676 33678 (by decide +kernel)) (link
    (leaf 33678 33681 (by decide +kernel))
    (leaf 33681 33684 (by decide +kernel)))) (link
    (leaf 33684 33687 (by decide +kernel)) (link
    (leaf 33687 33691 (by decide +kernel))
    (leaf 33691 33696 (by decide +kernel))))) (link (link
    (leaf 33696 33702 (by decide +kernel)) (link
    (leaf 33702 33709 (by decide +kernel))
    (leaf 33709 33720 (by decide +kernel)))) (link
    (leaf 33720 33739 (by decide +kernel)) (link
    (leaf 33739 33802 (by decide +kernel))
    (leaf 33802 33804 (by decide +kernel)))))) (link (link (link
    (leaf 33804 33806 (by decide +kernel)) (link
    (leaf 33806 33808 (by decide +kernel))
    (leaf 33808 33812 (by decide +kernel)))) (link
    (leaf 33812 33815 (by decide +kernel)) (link
    (leaf 33815 33819 (by decide +kernel))
    (leaf 33819 33823 (by decide +kernel))))) (link (link
    (leaf 33823 33828 (by decide +kernel)) (link
    (leaf 33828 33834 (by decide +kernel))
    (leaf 33834 33843 (by decide +kernel)))) (link
    (leaf 33843 33857 (by decide +kernel)) (link
    (leaf 33857 33881 (by decide +kernel))
    (leaf 33881 33932 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b47 : Segment 33932 34208 :=
  (link (link (link (link
    (leaf 33932 33935 (by decide +kernel)) (link
    (leaf 33935 33940 (by decide +kernel))
    (leaf 33940 33944 (by decide +kernel)))) (link
    (leaf 33944 33949 (by decide +kernel)) (link
    (leaf 33949 33955 (by decide +kernel))
    (leaf 33955 33962 (by decide +kernel))))) (link (link
    (leaf 33962 33974 (by decide +kernel)) (link
    (leaf 33974 34002 (by decide +kernel))
    (leaf 34002 34061 (by decide +kernel)))) (link
    (leaf 34061 34064 (by decide +kernel)) (link
    (leaf 34064 34067 (by decide +kernel))
    (leaf 34067 34071 (by decide +kernel)))))) (link (link (link
    (leaf 34071 34075 (by decide +kernel)) (link
    (leaf 34075 34079 (by decide +kernel))
    (leaf 34079 34085 (by decide +kernel)))) (link
    (leaf 34085 34091 (by decide +kernel)) (link
    (leaf 34091 34101 (by decide +kernel))
    (leaf 34101 34118 (by decide +kernel))))) (link (link
    (leaf 34118 34189 (by decide +kernel)) (link
    (leaf 34189 34192 (by decide +kernel))
    (leaf 34192 34195 (by decide +kernel)))) (link
    (leaf 34195 34198 (by decide +kernel)) (link
    (leaf 34198 34203 (by decide +kernel))
    (leaf 34203 34208 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b48 : Segment 34208 34602 :=
  (link (link (link (link
    (leaf 34208 34215 (by decide +kernel)) (link
    (leaf 34215 34223 (by decide +kernel))
    (leaf 34223 34240 (by decide +kernel)))) (link
    (leaf 34240 34318 (by decide +kernel)) (link
    (leaf 34318 34321 (by decide +kernel))
    (leaf 34321 34324 (by decide +kernel))))) (link (link
    (leaf 34324 34328 (by decide +kernel)) (link
    (leaf 34328 34334 (by decide +kernel))
    (leaf 34334 34340 (by decide +kernel)))) (link
    (leaf 34340 34348 (by decide +kernel)) (link
    (leaf 34348 34361 (by decide +kernel))
    (leaf 34361 34396 (by decide +kernel)))))) (link (link (link
    (leaf 34396 34449 (by decide +kernel)) (link
    (leaf 34449 34453 (by decide +kernel))
    (leaf 34453 34458 (by decide +kernel)))) (link
    (leaf 34458 34464 (by decide +kernel)) (link
    (leaf 34464 34471 (by decide +kernel))
    (leaf 34471 34481 (by decide +kernel))))) (link (link
    (leaf 34481 34504 (by decide +kernel)) (link
    (leaf 34504 34578 (by decide +kernel))
    (leaf 34578 34582 (by decide +kernel)))) (link
    (leaf 34582 34587 (by decide +kernel)) (link
    (leaf 34587 34594 (by decide +kernel))
    (leaf 34594 34602 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b49 : Segment 34602 35235 :=
  (link (link (link (link
    (leaf 34602 34614 (by decide +kernel)) (link
    (leaf 34614 34643 (by decide +kernel))
    (leaf 34643 34708 (by decide +kernel)))) (link
    (leaf 34708 34714 (by decide +kernel)) (link
    (leaf 34714 34722 (by decide +kernel))
    (leaf 34722 34733 (by decide +kernel))))) (link (link
    (leaf 34733 34764 (by decide +kernel)) (link
    (leaf 34764 34837 (by decide +kernel))
    (leaf 34837 34842 (by decide +kernel)))) (link
    (leaf 34842 34848 (by decide +kernel)) (link
    (leaf 34848 34857 (by decide +kernel))
    (leaf 34857 34870 (by decide +kernel)))))) (link (link (link
    (leaf 34870 34963 (by decide +kernel)) (link
    (leaf 34963 34968 (by decide +kernel))
    (leaf 34968 34974 (by decide +kernel)))) (link
    (leaf 34974 34984 (by decide +kernel)) (link
    (leaf 34984 34999 (by decide +kernel))
    (leaf 34999 35093 (by decide +kernel))))) (link (link
    (leaf 35093 35099 (by decide +kernel)) (link
    (leaf 35099 35107 (by decide +kernel))
    (leaf 35107 35121 (by decide +kernel)))) (link
    (leaf 35121 35221 (by decide +kernel)) (link
    (leaf 35221 35227 (by decide +kernel))
    (leaf 35227 35235 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b50 : Segment 35235 36519 :=
  (link (link (link (link
    (leaf 35235 35248 (by decide +kernel)) (link
    (leaf 35248 35350 (by decide +kernel))
    (leaf 35350 35357 (by decide +kernel)))) (link
    (leaf 35357 35365 (by decide +kernel)) (link
    (leaf 35365 35380 (by decide +kernel))
    (leaf 35380 35480 (by decide +kernel))))) (link (link
    (leaf 35480 35490 (by decide +kernel)) (link
    (leaf 35490 35508 (by decide +kernel))
    (leaf 35508 35611 (by decide +kernel)))) (link
    (leaf 35611 35619 (by decide +kernel)) (link
    (leaf 35619 35633 (by decide +kernel))
    (leaf 35633 35739 (by decide +kernel)))))) (link (link (link
    (leaf 35739 35750 (by decide +kernel)) (link
    (leaf 35750 35775 (by decide +kernel))
    (leaf 35775 35874 (by decide +kernel)))) (link
    (leaf 35874 35896 (by decide +kernel)) (link
    (leaf 35896 36002 (by decide +kernel))
    (leaf 36002 36022 (by decide +kernel))))) (link (link
    (leaf 36022 36130 (by decide +kernel)) (link
    (leaf 36130 36148 (by decide +kernel))
    (leaf 36148 36261 (by decide +kernel)))) (link
    (leaf 36261 36383 (by decide +kernel)) (link
    (leaf 36383 36401 (by decide +kernel))
    (leaf 36401 36519 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b51 : Segment 36519 40960 :=
  (link (link (link (link
    (leaf 36519 36643 (by decide +kernel))
    (leaf 36643 36770 (by decide +kernel))) (link
    (leaf 36770 36900 (by decide +kernel))
    (leaf 36900 37033 (by decide +kernel)))) (link (link
    (leaf 37033 37178 (by decide +kernel))
    (leaf 37178 37434 (by decide +kernel))) (link
    (leaf 37434 37774 (by decide +kernel))
    (leaf 37774 38114 (by decide +kernel))))) (link (link (link
    (leaf 38114 38454 (by decide +kernel))
    (leaf 38454 38794 (by decide +kernel))) (link
    (leaf 38794 39134 (by decide +kernel))
    (leaf 39134 39474 (by decide +kernel)))) (link (link
    (leaf 39474 39814 (by decide +kernel))
    (leaf 39814 40154 (by decide +kernel))) (link
    (leaf 40154 40494 (by decide +kernel)) (link
    (leaf 40494 40834 (by decide +kernel))
    (leaf 40834 40960 (by decide +kernel)))))))

set_option maxHeartbeats 0 in
theorem checked : Segment 0 40960 :=
  (link (link (link (link (link b0 (link b1 b2)) (link b3 (link b4 b5))) (link (link b6 (link b7 b8)) (link (link b9 b10) (link b11 b12)))) (link (link (link b13 (link b14 b15)) (link b16 (link b17 b18))) (link (link b19 (link b20 b21)) (link (link b22 b23) (link b24 b25))))) (link (link (link (link b26 (link b27 b28)) (link b29 (link b30 b31))) (link (link b32 (link b33 b34)) (link (link b35 b36) (link b37 b38)))) (link (link (link b39 (link b40 b41)) (link b42 (link b43 b44))) (link (link b45 (link b46 b47)) (link (link b48 b49) (link b50 b51))))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H3 := by
  exact DistinctMeans.sound DistinctMeans.checked

