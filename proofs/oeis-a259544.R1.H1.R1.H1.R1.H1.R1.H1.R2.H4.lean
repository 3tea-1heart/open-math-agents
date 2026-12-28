import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H4: hypothesis H4 of reduction oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2
-- Credit: @Falcury
-- Source: https://oeis.org/A259544
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/386837
-- Adapted from my H1 proof, using @science-prince's reduction and the
-- integral scaling idea from Javier Múgica's medias.c linked by OEIS.
-- Include the endpoints first. A collision-free extension has bitwise OR
-- equal to addition on the five masks of old and new means. At each
-- five-point prefix retain the possible next elements, then filter the
-- remaining tail again at six points. No possible triple is lost.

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
  ⟨Nat.lor (Nat.lor (Nat.lor (Nat.lor s.t (pairs s v)) (triples s v)) (fours s v)) (singles v),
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
    (fun x _ rest => Bool.rec rest (x :: rest) (passes s x)) l

noncomputable def eachTail (l : List Nat) (f : Nat → List Nat → Bool) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun x xs rest => Bool.rec false rest (f x xs)) l

def accepted (w b c d x y z : Nat) : Bool :=
  [[0,6,10,45,48,107,112,124],
   [0,1,11,42,58,102,120,124],
   [0,1,63,90,100,108,120,124],
   [0,3,19,81,92,118,120,124],
   [0,2,12,32,80,96,101,125],
   [0,5,12,29,45,93,111,125],
   [0,6,11,35,45,105,113,125],
   [0,8,15,47,83,99,113,125],
   [0,8,26,36,56,111,116,125],
   [0,2,18,32,60,116,119,125],
   [0,3,65,93,107,119,120,125],
   [0,2,6,24,41,92,101,126],
   [0,3,15,22,76,82,106,126],
   [0,6,22,42,43,115,118,126],
   [0,2,9,79,94,112,122,126]].contains [0,b,c,d,x,y,z,w]

noncomputable def pool (sd : Masks) (h n : Nat) :=
  Nat.rec (motive := fun _ => List Nat) []
    (fun i a => let j := Nat.sub h (Nat.add i 1)
                Bool.rec a (j :: a) (passes sd j)) n

noncomputable def search (w b c : Nat) : Bool :=
  let sb := add (add (add init 0) w) b
  let sc := add sb c
  Bool.rec true (every (c+1) (w-b-3) fun d =>
    let sd := add sc d
    Bool.rec true (
      let L := pool sd (w-b) (w-b-d-1)
      eachTail L fun x l =>
        let sx := add sd x
        eachTail (eligible sx l) fun y m =>
          let sy := add sx y
          eachTail m fun z _ => Bool.rec true (accepted w b c d x y z)
            (passes sy z)) (passes sc d)) (passes sb c)

noncomputable def run (i : Nat) : Bool :=
  let w := 124 + i / 8192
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

theorem filtered {u : List Nat} (hu : u.Sublist l) (e : ∀ i ∈ u, passes s i = true) :
    u.Sublist (eligible s l) := by
  induction hu with
  | slnil => exact List.nil_sublist _
  | @cons u r a _ ih =>
    change u.Sublist (Bool.rec (motive := fun _ => List Nat) (eligible s r)
      (a :: eligible s r) (passes s a))
    cases passes s a
    · exact ih e
    · exact (ih e).cons a
  | @cons_cons u r a _ ih =>
    change (a :: u).Sublist (Bool.rec (motive := fun _ => List Nat) (eligible s r)
      (a :: eligible s r) (passes s a))
    rw [e a (by simp)]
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

theorem getSearch (checked : Segment 0 24576) {w b c : Nat} (hw : 124 ≤ w)
    (hw' : w ≤ 126) (hb : 0 < b) (hbc : b < c) (hc : c+4+b < w) :
    search w b c = true := by
  let i := (w-124)*8192 + b*128 + c
  have hw1 : 124 + i / 8192 = w := by unfold i; omega
  have hb1 : i / 128 % 64 = b := by
    have hh : i / 128 = b + 64*(w-124) := by unfold i; omega
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have hc1 : i % 128 = c := by unfold i; omega
  have e := checked i (by omega) (by unfold i; omega)
  unfold run at e
  simp only [hw1,hb1,hc1] at e
  apply nextStep e
  simp only [Bool.and_eq_true, Nat.blt_eq]
  exact ⟨⟨hb,hbc⟩,hc⟩

set_option maxHeartbeats 1400000 in
theorem sound (cert : Segment 0 24576) : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H4 := by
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
  have ed := nextStep (each ec' d (by omega) (by omega)) (keep hC (v := d) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
  have hp := subpool (v := x) (h := w-b) (n := w-b-d-1) (by omega) (by omega)
    (keep hD (v := x) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    (subpool (v := y) (by omega) (by omega)
      (keep hD (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons_cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
      (subpool (v := z) (by omega) (by omega)
        (keep hD (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons z).cons y).cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0))) (List.nil_sublist _)))
  obtain ⟨l,hl,ex⟩ := peel ed hp
  have hq := filtered (s := add (add (add (add (add (add init 0) w) b) c) d) x) hl (by
    intro i hi
    simp at hi
    rcases hi with hi | hi <;> subst i
    · exact (keep hX (v := y) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons z).cons_cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0)))
    · exact (keep hX (v := z) (by simp; omega) (restrict full (((((((((List.Sublist.refl ([] : List Nat)).cons_cons z).cons y).cons_cons x).cons_cons d).cons_cons c).cons_cons b).cons_cons w).cons_cons 0))))
  obtain ⟨m,hm,ey⟩ := peel ex hq
  obtain ⟨_,_,ez⟩ := peel ey hm
  have r := nextStep ez (keep hY (v := z) (by simp; omega) full)
  unfold accepted at r
  rw [List.contains_iff_mem] at r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at r
  exact r

-- Encode the width offset and the two smallest positive entries in
-- consecutive fields of 2, 6 and 7 bits. Short intervals limit peak memory.

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b0 : Segment 0 142 :=
  (link (link (link
    (leaf 0 132 (by decide +kernel))
    (leaf 132 133 (by decide +kernel))) (link
    (leaf 133 134 (by decide +kernel)) (link
    (leaf 134 135 (by decide +kernel))
    (leaf 135 136 (by decide +kernel))))) (link (link
    (leaf 136 137 (by decide +kernel)) (link
    (leaf 137 138 (by decide +kernel))
    (leaf 138 139 (by decide +kernel)))) (link
    (leaf 139 140 (by decide +kernel)) (link
    (leaf 140 141 (by decide +kernel))
    (leaf 141 142 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b1 : Segment 142 153 :=
  (link (link (link
    (leaf 142 143 (by decide +kernel))
    (leaf 143 144 (by decide +kernel))) (link
    (leaf 144 145 (by decide +kernel)) (link
    (leaf 145 146 (by decide +kernel))
    (leaf 146 147 (by decide +kernel))))) (link (link
    (leaf 147 148 (by decide +kernel)) (link
    (leaf 148 149 (by decide +kernel))
    (leaf 149 150 (by decide +kernel)))) (link
    (leaf 150 151 (by decide +kernel)) (link
    (leaf 151 152 (by decide +kernel))
    (leaf 152 153 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b2 : Segment 153 181 :=
  (link (link (link
    (leaf 153 154 (by decide +kernel))
    (leaf 154 156 (by decide +kernel))) (link
    (leaf 156 158 (by decide +kernel)) (link
    (leaf 158 160 (by decide +kernel))
    (leaf 160 162 (by decide +kernel))))) (link (link
    (leaf 162 164 (by decide +kernel)) (link
    (leaf 164 166 (by decide +kernel))
    (leaf 166 169 (by decide +kernel)))) (link
    (leaf 169 172 (by decide +kernel)) (link
    (leaf 172 176 (by decide +kernel))
    (leaf 176 181 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b3 : Segment 181 266 :=
  (link (link (link
    (leaf 181 188 (by decide +kernel))
    (leaf 188 196 (by decide +kernel))) (link
    (leaf 196 206 (by decide +kernel)) (link
    (leaf 206 221 (by decide +kernel))
    (leaf 221 259 (by decide +kernel))))) (link (link
    (leaf 259 261 (by decide +kernel)) (link
    (leaf 261 262 (by decide +kernel))
    (leaf 262 263 (by decide +kernel)))) (link
    (leaf 263 264 (by decide +kernel)) (link
    (leaf 264 265 (by decide +kernel))
    (leaf 265 266 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b4 : Segment 266 280 :=
  (link (link (link
    (leaf 266 267 (by decide +kernel))
    (leaf 267 268 (by decide +kernel))) (link
    (leaf 268 269 (by decide +kernel)) (link
    (leaf 269 270 (by decide +kernel))
    (leaf 270 271 (by decide +kernel))))) (link (link
    (leaf 271 272 (by decide +kernel)) (link
    (leaf 272 273 (by decide +kernel))
    (leaf 273 275 (by decide +kernel)))) (link
    (leaf 275 276 (by decide +kernel)) (link
    (leaf 276 278 (by decide +kernel))
    (leaf 278 280 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b5 : Segment 280 336 :=
  (link (link (link
    (leaf 280 282 (by decide +kernel))
    (leaf 282 284 (by decide +kernel))) (link
    (leaf 284 286 (by decide +kernel)) (link
    (leaf 286 288 (by decide +kernel))
    (leaf 288 291 (by decide +kernel))))) (link (link
    (leaf 291 294 (by decide +kernel)) (link
    (leaf 294 299 (by decide +kernel))
    (leaf 299 304 (by decide +kernel)))) (link
    (leaf 304 311 (by decide +kernel)) (link
    (leaf 311 322 (by decide +kernel))
    (leaf 322 336 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b6 : Segment 336 399 :=
  (link (link (link
    (leaf 336 388 (by decide +kernel))
    (leaf 388 389 (by decide +kernel))) (link
    (leaf 389 391 (by decide +kernel)) (link
    (leaf 391 392 (by decide +kernel))
    (leaf 392 393 (by decide +kernel))))) (link (link
    (leaf 393 394 (by decide +kernel)) (link
    (leaf 394 395 (by decide +kernel))
    (leaf 395 396 (by decide +kernel)))) (link
    (leaf 396 397 (by decide +kernel)) (link
    (leaf 397 398 (by decide +kernel))
    (leaf 398 399 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b7 : Segment 399 412 :=
  (link (link (link
    (leaf 399 400 (by decide +kernel))
    (leaf 400 401 (by decide +kernel))) (link
    (leaf 401 402 (by decide +kernel)) (link
    (leaf 402 403 (by decide +kernel))
    (leaf 403 404 (by decide +kernel))))) (link (link
    (leaf 404 406 (by decide +kernel)) (link
    (leaf 406 407 (by decide +kernel))
    (leaf 407 408 (by decide +kernel)))) (link
    (leaf 408 409 (by decide +kernel)) (link
    (leaf 409 411 (by decide +kernel))
    (leaf 411 412 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b8 : Segment 412 460 :=
  (link (link (link
    (leaf 412 414 (by decide +kernel))
    (leaf 414 415 (by decide +kernel))) (link
    (leaf 415 417 (by decide +kernel)) (link
    (leaf 417 419 (by decide +kernel))
    (leaf 419 422 (by decide +kernel))))) (link (link
    (leaf 422 425 (by decide +kernel)) (link
    (leaf 425 429 (by decide +kernel))
    (leaf 429 434 (by decide +kernel)))) (link
    (leaf 434 441 (by decide +kernel)) (link
    (leaf 441 450 (by decide +kernel))
    (leaf 450 460 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b9 : Segment 460 527 :=
  (link (link (link
    (leaf 460 478 (by decide +kernel))
    (leaf 478 517 (by decide +kernel))) (link
    (leaf 517 518 (by decide +kernel)) (link
    (leaf 518 519 (by decide +kernel))
    (leaf 519 521 (by decide +kernel))))) (link (link
    (leaf 521 522 (by decide +kernel)) (link
    (leaf 522 523 (by decide +kernel))
    (leaf 523 524 (by decide +kernel)))) (link
    (leaf 524 525 (by decide +kernel)) (link
    (leaf 525 526 (by decide +kernel))
    (leaf 526 527 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b10 : Segment 527 539 :=
  (link (link (link
    (leaf 527 528 (by decide +kernel))
    (leaf 528 529 (by decide +kernel))) (link
    (leaf 529 530 (by decide +kernel)) (link
    (leaf 530 531 (by decide +kernel))
    (leaf 531 532 (by decide +kernel))))) (link (link
    (leaf 532 533 (by decide +kernel)) (link
    (leaf 533 534 (by decide +kernel))
    (leaf 534 535 (by decide +kernel)))) (link
    (leaf 535 536 (by decide +kernel)) (link
    (leaf 536 537 (by decide +kernel))
    (leaf 537 539 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b11 : Segment 539 584 :=
  (link (link (link
    (leaf 539 540 (by decide +kernel))
    (leaf 540 542 (by decide +kernel))) (link
    (leaf 542 544 (by decide +kernel)) (link
    (leaf 544 546 (by decide +kernel))
    (leaf 546 549 (by decide +kernel))))) (link (link
    (leaf 549 552 (by decide +kernel)) (link
    (leaf 552 556 (by decide +kernel))
    (leaf 556 560 (by decide +kernel)))) (link
    (leaf 560 566 (by decide +kernel)) (link
    (leaf 566 573 (by decide +kernel))
    (leaf 573 584 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b12 : Segment 584 659 :=
  (link (link (link
    (leaf 584 601 (by decide +kernel))
    (leaf 601 647 (by decide +kernel))) (link
    (leaf 647 648 (by decide +kernel)) (link
    (leaf 648 649 (by decide +kernel))
    (leaf 649 651 (by decide +kernel))))) (link (link
    (leaf 651 652 (by decide +kernel)) (link
    (leaf 652 653 (by decide +kernel))
    (leaf 653 654 (by decide +kernel)))) (link
    (leaf 654 656 (by decide +kernel)) (link
    (leaf 656 657 (by decide +kernel))
    (leaf 657 659 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b13 : Segment 659 727 :=
  (link (link (link
    (leaf 659 661 (by decide +kernel))
    (leaf 661 663 (by decide +kernel))) (link
    (leaf 663 666 (by decide +kernel)) (link
    (leaf 666 669 (by decide +kernel))
    (leaf 669 672 (by decide +kernel))))) (link (link
    (leaf 672 676 (by decide +kernel)) (link
    (leaf 676 680 (by decide +kernel))
    (leaf 680 686 (by decide +kernel)))) (link
    (leaf 686 694 (by decide +kernel)) (link
    (leaf 694 707 (by decide +kernel))
    (leaf 707 727 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b14 : Segment 727 786 :=
  (link (link (link
    (leaf 727 775 (by decide +kernel))
    (leaf 775 776 (by decide +kernel))) (link
    (leaf 776 777 (by decide +kernel)) (link
    (leaf 777 778 (by decide +kernel))
    (leaf 778 779 (by decide +kernel))))) (link (link
    (leaf 779 781 (by decide +kernel)) (link
    (leaf 781 782 (by decide +kernel))
    (leaf 782 783 (by decide +kernel)))) (link
    (leaf 783 784 (by decide +kernel)) (link
    (leaf 784 785 (by decide +kernel))
    (leaf 785 786 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b15 : Segment 786 807 :=
  (link (link (link
    (leaf 786 787 (by decide +kernel))
    (leaf 787 788 (by decide +kernel))) (link
    (leaf 788 790 (by decide +kernel)) (link
    (leaf 790 792 (by decide +kernel))
    (leaf 792 793 (by decide +kernel))))) (link (link
    (leaf 793 795 (by decide +kernel)) (link
    (leaf 795 797 (by decide +kernel))
    (leaf 797 799 (by decide +kernel)))) (link
    (leaf 799 801 (by decide +kernel)) (link
    (leaf 801 804 (by decide +kernel))
    (leaf 804 807 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b16 : Segment 807 909 :=
  (link (link (link
    (leaf 807 811 (by decide +kernel))
    (leaf 811 816 (by decide +kernel))) (link
    (leaf 816 822 (by decide +kernel)) (link
    (leaf 822 832 (by decide +kernel))
    (leaf 832 847 (by decide +kernel))))) (link (link
    (leaf 847 904 (by decide +kernel)) (link
    (leaf 904 905 (by decide +kernel))
    (leaf 905 906 (by decide +kernel)))) (link
    (leaf 906 907 (by decide +kernel)) (link
    (leaf 907 908 (by decide +kernel))
    (leaf 908 909 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b17 : Segment 909 926 :=
  (link (link (link
    (leaf 909 911 (by decide +kernel))
    (leaf 911 912 (by decide +kernel))) (link
    (leaf 912 913 (by decide +kernel)) (link
    (leaf 913 914 (by decide +kernel))
    (leaf 914 915 (by decide +kernel))))) (link (link
    (leaf 915 917 (by decide +kernel)) (link
    (leaf 917 918 (by decide +kernel))
    (leaf 918 920 (by decide +kernel)))) (link
    (leaf 920 922 (by decide +kernel)) (link
    (leaf 922 924 (by decide +kernel))
    (leaf 924 926 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b18 : Segment 926 1036 :=
  (link (link (link
    (leaf 926 928 (by decide +kernel))
    (leaf 928 931 (by decide +kernel))) (link
    (leaf 931 935 (by decide +kernel)) (link
    (leaf 935 939 (by decide +kernel))
    (leaf 939 944 (by decide +kernel))))) (link (link
    (leaf 944 953 (by decide +kernel)) (link
    (leaf 953 965 (by decide +kernel))
    (leaf 965 985 (by decide +kernel)))) (link
    (leaf 985 1034 (by decide +kernel)) (link
    (leaf 1034 1035 (by decide +kernel))
    (leaf 1035 1036 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b19 : Segment 1036 1066 :=
  (link (link (link
    (leaf 1036 1037 (by decide +kernel))
    (leaf 1037 1038 (by decide +kernel))) (link
    (leaf 1038 1041 (by decide +kernel)) (link
    (leaf 1041 1043 (by decide +kernel))
    (leaf 1043 1045 (by decide +kernel))))) (link (link
    (leaf 1045 1047 (by decide +kernel)) (link
    (leaf 1047 1050 (by decide +kernel))
    (leaf 1050 1053 (by decide +kernel)))) (link
    (leaf 1053 1057 (by decide +kernel)) (link
    (leaf 1057 1061 (by decide +kernel))
    (leaf 1061 1066 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b20 : Segment 1066 1172 :=
  (link (link (link
    (leaf 1066 1074 (by decide +kernel))
    (leaf 1074 1085 (by decide +kernel))) (link
    (leaf 1085 1111 (by decide +kernel)) (link
    (leaf 1111 1162 (by decide +kernel))
    (leaf 1162 1163 (by decide +kernel))))) (link (link
    (leaf 1163 1164 (by decide +kernel)) (link
    (leaf 1164 1165 (by decide +kernel))
    (leaf 1165 1166 (by decide +kernel)))) (link
    (leaf 1166 1168 (by decide +kernel)) (link
    (leaf 1168 1169 (by decide +kernel))
    (leaf 1169 1172 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b21 : Segment 1172 1221 :=
  (link (link (link
    (leaf 1172 1174 (by decide +kernel))
    (leaf 1174 1176 (by decide +kernel))) (link
    (leaf 1176 1178 (by decide +kernel)) (link
    (leaf 1178 1180 (by decide +kernel))
    (leaf 1180 1183 (by decide +kernel))))) (link (link
    (leaf 1183 1186 (by decide +kernel)) (link
    (leaf 1186 1189 (by decide +kernel))
    (leaf 1189 1194 (by decide +kernel)))) (link
    (leaf 1194 1199 (by decide +kernel)) (link
    (leaf 1199 1208 (by decide +kernel))
    (leaf 1208 1221 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b22 : Segment 1221 1305 :=
  (link (link (link
    (leaf 1221 1253 (by decide +kernel))
    (leaf 1253 1292 (by decide +kernel))) (link
    (leaf 1292 1293 (by decide +kernel)) (link
    (leaf 1293 1294 (by decide +kernel))
    (leaf 1294 1295 (by decide +kernel))))) (link (link
    (leaf 1295 1296 (by decide +kernel)) (link
    (leaf 1296 1298 (by decide +kernel))
    (leaf 1298 1299 (by decide +kernel)))) (link
    (leaf 1299 1301 (by decide +kernel)) (link
    (leaf 1301 1303 (by decide +kernel))
    (leaf 1303 1305 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b23 : Segment 1305 1424 :=
  (link (link (link
    (leaf 1305 1307 (by decide +kernel))
    (leaf 1307 1309 (by decide +kernel))) (link
    (leaf 1309 1312 (by decide +kernel)) (link
    (leaf 1312 1316 (by decide +kernel))
    (leaf 1316 1320 (by decide +kernel))))) (link (link
    (leaf 1320 1325 (by decide +kernel)) (link
    (leaf 1325 1331 (by decide +kernel))
    (leaf 1331 1344 (by decide +kernel)))) (link
    (leaf 1344 1379 (by decide +kernel)) (link
    (leaf 1379 1422 (by decide +kernel))
    (leaf 1422 1424 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b24 : Segment 1424 1550 :=
  (link (link (link
    (leaf 1424 1426 (by decide +kernel))
    (leaf 1426 1428 (by decide +kernel))) (link
    (leaf 1428 1432 (by decide +kernel)) (link
    (leaf 1432 1435 (by decide +kernel))
    (leaf 1435 1439 (by decide +kernel))))) (link (link
    (leaf 1439 1443 (by decide +kernel)) (link
    (leaf 1443 1449 (by decide +kernel))
    (leaf 1449 1460 (by decide +kernel)))) (link
    (leaf 1460 1477 (by decide +kernel)) (link
    (leaf 1477 1549 (by decide +kernel))
    (leaf 1549 1550 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b25 : Segment 1550 1581 :=
  (link (link (link
    (leaf 1550 1552 (by decide +kernel))
    (leaf 1552 1554 (by decide +kernel))) (link
    (leaf 1554 1555 (by decide +kernel)) (link
    (leaf 1555 1557 (by decide +kernel))
    (leaf 1557 1559 (by decide +kernel))))) (link (link
    (leaf 1559 1563 (by decide +kernel)) (link
    (leaf 1563 1566 (by decide +kernel))
    (leaf 1566 1569 (by decide +kernel)))) (link
    (leaf 1569 1572 (by decide +kernel)) (link
    (leaf 1572 1576 (by decide +kernel))
    (leaf 1576 1581 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b26 : Segment 1581 1697 :=
  (link (link (link
    (leaf 1581 1589 (by decide +kernel))
    (leaf 1589 1602 (by decide +kernel))) (link
    (leaf 1602 1678 (by decide +kernel)) (link
    (leaf 1678 1680 (by decide +kernel))
    (leaf 1680 1682 (by decide +kernel))))) (link (link
    (leaf 1682 1684 (by decide +kernel)) (link
    (leaf 1684 1686 (by decide +kernel))
    (leaf 1686 1688 (by decide +kernel)))) (link
    (leaf 1688 1691 (by decide +kernel)) (link
    (leaf 1691 1694 (by decide +kernel))
    (leaf 1694 1697 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b27 : Segment 1697 1833 :=
  (link (link (link
    (leaf 1697 1701 (by decide +kernel))
    (leaf 1701 1706 (by decide +kernel))) (link
    (leaf 1706 1714 (by decide +kernel)) (link
    (leaf 1714 1727 (by decide +kernel))
    (leaf 1727 1807 (by decide +kernel))))) (link (link
    (leaf 1807 1810 (by decide +kernel)) (link
    (leaf 1810 1813 (by decide +kernel))
    (leaf 1813 1816 (by decide +kernel)))) (link
    (leaf 1816 1821 (by decide +kernel)) (link
    (leaf 1821 1826 (by decide +kernel))
    (leaf 1826 1833 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b28 : Segment 1833 1981 :=
  (link (link (link
    (leaf 1833 1845 (by decide +kernel))
    (leaf 1845 1872 (by decide +kernel))) (link
    (leaf 1872 1938 (by decide +kernel)) (link
    (leaf 1938 1940 (by decide +kernel))
    (leaf 1940 1943 (by decide +kernel))))) (link (link
    (leaf 1943 1946 (by decide +kernel)) (link
    (leaf 1946 1951 (by decide +kernel))
    (leaf 1951 1955 (by decide +kernel)))) (link
    (leaf 1955 1960 (by decide +kernel)) (link
    (leaf 1960 1968 (by decide +kernel))
    (leaf 1968 1981 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b29 : Segment 1981 2135 :=
  (link (link (link
    (leaf 1981 2065 (by decide +kernel))
    (leaf 2065 2067 (by decide +kernel))) (link
    (leaf 2067 2069 (by decide +kernel)) (link
    (leaf 2069 2071 (by decide +kernel))
    (leaf 2071 2074 (by decide +kernel))))) (link (link
    (leaf 2074 2077 (by decide +kernel)) (link
    (leaf 2077 2082 (by decide +kernel))
    (leaf 2082 2087 (by decide +kernel)))) (link
    (leaf 2087 2093 (by decide +kernel)) (link
    (leaf 2093 2103 (by decide +kernel))
    (leaf 2103 2135 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b30 : Segment 2135 2341 :=
  (link (link (link
    (leaf 2135 2197 (by decide +kernel))
    (leaf 2197 2201 (by decide +kernel))) (link
    (leaf 2201 2206 (by decide +kernel)) (link
    (leaf 2206 2213 (by decide +kernel))
    (leaf 2213 2225 (by decide +kernel))))) (link (link
    (leaf 2225 2249 (by decide +kernel)) (link
    (leaf 2249 2325 (by decide +kernel))
    (leaf 2325 2328 (by decide +kernel)))) (link
    (leaf 2328 2331 (by decide +kernel)) (link
    (leaf 2331 2335 (by decide +kernel))
    (leaf 2335 2341 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b31 : Segment 2341 2590 :=
  (link (link (link
    (leaf 2341 2349 (by decide +kernel))
    (leaf 2349 2361 (by decide +kernel))) (link
    (leaf 2361 2452 (by decide +kernel)) (link
    (leaf 2452 2456 (by decide +kernel))
    (leaf 2456 2460 (by decide +kernel))))) (link (link
    (leaf 2460 2465 (by decide +kernel)) (link
    (leaf 2465 2472 (by decide +kernel))
    (leaf 2472 2482 (by decide +kernel)))) (link
    (leaf 2482 2504 (by decide +kernel)) (link
    (leaf 2504 2584 (by decide +kernel))
    (leaf 2584 2590 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b32 : Segment 2590 2855 :=
  (link (link (link
    (leaf 2590 2597 (by decide +kernel))
    (leaf 2597 2612 (by decide +kernel))) (link
    (leaf 2612 2710 (by decide +kernel)) (link
    (leaf 2710 2714 (by decide +kernel))
    (leaf 2714 2719 (by decide +kernel))))) (link (link
    (leaf 2719 2725 (by decide +kernel)) (link
    (leaf 2725 2737 (by decide +kernel))
    (leaf 2737 2764 (by decide +kernel)))) (link
    (leaf 2764 2843 (by decide +kernel)) (link
    (leaf 2843 2848 (by decide +kernel))
    (leaf 2848 2855 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b33 : Segment 2855 3242 :=
  (link (link (link
    (leaf 2855 2868 (by decide +kernel))
    (leaf 2868 2969 (by decide +kernel))) (link
    (leaf 2969 2976 (by decide +kernel)) (link
    (leaf 2976 2989 (by decide +kernel))
    (leaf 2989 3097 (by decide +kernel))))) (link (link
    (leaf 3097 3102 (by decide +kernel)) (link
    (leaf 3102 3108 (by decide +kernel))
    (leaf 3108 3118 (by decide +kernel)))) (link
    (leaf 3118 3148 (by decide +kernel)) (link
    (leaf 3148 3232 (by decide +kernel))
    (leaf 3232 3242 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b34 : Segment 3242 3876 :=
  (link (link (link
    (leaf 3242 3263 (by decide +kernel))
    (leaf 3263 3361 (by decide +kernel))) (link
    (leaf 3361 3377 (by decide +kernel)) (link
    (leaf 3377 3486 (by decide +kernel))
    (leaf 3486 3496 (by decide +kernel))))) (link (link
    (leaf 3496 3514 (by decide +kernel)) (link
    (leaf 3514 3617 (by decide +kernel))
    (leaf 3617 3629 (by decide +kernel)))) (link
    (leaf 3629 3743 (by decide +kernel)) (link
    (leaf 3743 3761 (by decide +kernel))
    (leaf 3761 3876 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b35 : Segment 3876 5390 :=
  (link (link (link
    (leaf 3876 3893 (by decide +kernel))
    (leaf 3893 4006 (by decide +kernel))) (link
    (leaf 4006 4028 (by decide +kernel)) (link
    (leaf 4028 4144 (by decide +kernel))
    (leaf 4144 4267 (by decide +kernel))))) (link (link
    (leaf 4267 4392 (by decide +kernel)) (link
    (leaf 4392 4521 (by decide +kernel))
    (leaf 4521 4656 (by decide +kernel)))) (link
    (leaf 4656 4797 (by decide +kernel)) (link
    (leaf 4797 5050 (by decide +kernel))
    (leaf 5050 5390 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b36 : Segment 5390 8326 :=
  (link (link (link
    (leaf 5390 5730 (by decide +kernel))
    (leaf 5730 6070 (by decide +kernel))) (link
    (leaf 6070 6410 (by decide +kernel)) (link
    (leaf 6410 6750 (by decide +kernel))
    (leaf 6750 7090 (by decide +kernel))))) (link (link
    (leaf 7090 7430 (by decide +kernel)) (link
    (leaf 7430 7770 (by decide +kernel))
    (leaf 7770 8110 (by decide +kernel)))) (link
    (leaf 8110 8324 (by decide +kernel)) (link
    (leaf 8324 8325 (by decide +kernel))
    (leaf 8325 8326 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b37 : Segment 8326 8337 :=
  (link (link (link
    (leaf 8326 8327 (by decide +kernel))
    (leaf 8327 8328 (by decide +kernel))) (link
    (leaf 8328 8329 (by decide +kernel)) (link
    (leaf 8329 8330 (by decide +kernel))
    (leaf 8330 8331 (by decide +kernel))))) (link (link
    (leaf 8331 8332 (by decide +kernel)) (link
    (leaf 8332 8333 (by decide +kernel))
    (leaf 8333 8334 (by decide +kernel)))) (link
    (leaf 8334 8335 (by decide +kernel)) (link
    (leaf 8335 8336 (by decide +kernel))
    (leaf 8336 8337 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b38 : Segment 8337 8356 :=
  (link (link (link
    (leaf 8337 8338 (by decide +kernel))
    (leaf 8338 8340 (by decide +kernel))) (link
    (leaf 8340 8341 (by decide +kernel)) (link
    (leaf 8341 8343 (by decide +kernel))
    (leaf 8343 8344 (by decide +kernel))))) (link (link
    (leaf 8344 8345 (by decide +kernel)) (link
    (leaf 8345 8347 (by decide +kernel))
    (leaf 8347 8349 (by decide +kernel)))) (link
    (leaf 8349 8351 (by decide +kernel)) (link
    (leaf 8351 8353 (by decide +kernel))
    (leaf 8353 8356 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b39 : Segment 8356 8455 :=
  (link (link (link
    (leaf 8356 8359 (by decide +kernel))
    (leaf 8359 8363 (by decide +kernel))) (link
    (leaf 8363 8367 (by decide +kernel)) (link
    (leaf 8367 8373 (by decide +kernel))
    (leaf 8373 8380 (by decide +kernel))))) (link (link
    (leaf 8380 8390 (by decide +kernel)) (link
    (leaf 8390 8405 (by decide +kernel))
    (leaf 8405 8451 (by decide +kernel)))) (link
    (leaf 8451 8452 (by decide +kernel)) (link
    (leaf 8452 8454 (by decide +kernel))
    (leaf 8454 8455 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b40 : Segment 8455 8466 :=
  (link (link (link
    (leaf 8455 8456 (by decide +kernel))
    (leaf 8456 8457 (by decide +kernel))) (link
    (leaf 8457 8458 (by decide +kernel)) (link
    (leaf 8458 8459 (by decide +kernel))
    (leaf 8459 8460 (by decide +kernel))))) (link (link
    (leaf 8460 8461 (by decide +kernel)) (link
    (leaf 8461 8462 (by decide +kernel))
    (leaf 8462 8463 (by decide +kernel)))) (link
    (leaf 8463 8464 (by decide +kernel)) (link
    (leaf 8464 8465 (by decide +kernel))
    (leaf 8465 8466 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b41 : Segment 8466 8478 :=
  (link (link (link
    (leaf 8466 8467 (by decide +kernel))
    (leaf 8467 8468 (by decide +kernel))) (link
    (leaf 8468 8469 (by decide +kernel)) (link
    (leaf 8469 8470 (by decide +kernel))
    (leaf 8470 8471 (by decide +kernel))))) (link (link
    (leaf 8471 8472 (by decide +kernel)) (link
    (leaf 8472 8473 (by decide +kernel))
    (leaf 8473 8474 (by decide +kernel)))) (link
    (leaf 8474 8475 (by decide +kernel)) (link
    (leaf 8475 8476 (by decide +kernel))
    (leaf 8476 8478 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b42 : Segment 8478 8509 :=
  (link (link (link
    (leaf 8478 8479 (by decide +kernel))
    (leaf 8479 8481 (by decide +kernel))) (link
    (leaf 8481 8483 (by decide +kernel)) (link
    (leaf 8483 8485 (by decide +kernel))
    (leaf 8485 8487 (by decide +kernel))))) (link (link
    (leaf 8487 8489 (by decide +kernel)) (link
    (leaf 8489 8491 (by decide +kernel))
    (leaf 8491 8494 (by decide +kernel)))) (link
    (leaf 8494 8498 (by decide +kernel)) (link
    (leaf 8498 8503 (by decide +kernel))
    (leaf 8503 8509 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b43 : Segment 8509 8588 :=
  (link (link (link
    (leaf 8509 8514 (by decide +kernel))
    (leaf 8514 8521 (by decide +kernel))) (link
    (leaf 8521 8531 (by decide +kernel)) (link
    (leaf 8531 8580 (by decide +kernel))
    (leaf 8580 8581 (by decide +kernel))))) (link (link
    (leaf 8581 8582 (by decide +kernel)) (link
    (leaf 8582 8584 (by decide +kernel))
    (leaf 8584 8585 (by decide +kernel)))) (link
    (leaf 8585 8586 (by decide +kernel)) (link
    (leaf 8586 8587 (by decide +kernel))
    (leaf 8587 8588 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b44 : Segment 8588 8599 :=
  (link (link (link
    (leaf 8588 8589 (by decide +kernel))
    (leaf 8589 8590 (by decide +kernel))) (link
    (leaf 8590 8591 (by decide +kernel)) (link
    (leaf 8591 8592 (by decide +kernel))
    (leaf 8592 8593 (by decide +kernel))))) (link (link
    (leaf 8593 8594 (by decide +kernel)) (link
    (leaf 8594 8595 (by decide +kernel))
    (leaf 8595 8596 (by decide +kernel)))) (link
    (leaf 8596 8597 (by decide +kernel)) (link
    (leaf 8597 8598 (by decide +kernel))
    (leaf 8598 8599 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b45 : Segment 8599 8618 :=
  (link (link (link
    (leaf 8599 8600 (by decide +kernel))
    (leaf 8600 8601 (by decide +kernel))) (link
    (leaf 8601 8602 (by decide +kernel)) (link
    (leaf 8602 8603 (by decide +kernel))
    (leaf 8603 8605 (by decide +kernel))))) (link (link
    (leaf 8605 8606 (by decide +kernel)) (link
    (leaf 8606 8608 (by decide +kernel))
    (leaf 8608 8610 (by decide +kernel)))) (link
    (leaf 8610 8612 (by decide +kernel)) (link
    (leaf 8612 8615 (by decide +kernel))
    (leaf 8615 8618 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b46 : Segment 8618 8714 :=
  (link (link (link
    (leaf 8618 8621 (by decide +kernel))
    (leaf 8621 8626 (by decide +kernel))) (link
    (leaf 8626 8632 (by decide +kernel)) (link
    (leaf 8632 8639 (by decide +kernel))
    (leaf 8639 8649 (by decide +kernel))))) (link (link
    (leaf 8649 8662 (by decide +kernel)) (link
    (leaf 8662 8709 (by decide +kernel))
    (leaf 8709 8710 (by decide +kernel)))) (link
    (leaf 8710 8711 (by decide +kernel)) (link
    (leaf 8711 8713 (by decide +kernel))
    (leaf 8713 8714 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b47 : Segment 8714 8727 :=
  (link (link (link
    (leaf 8714 8715 (by decide +kernel))
    (leaf 8715 8716 (by decide +kernel))) (link
    (leaf 8716 8717 (by decide +kernel)) (link
    (leaf 8717 8718 (by decide +kernel))
    (leaf 8718 8719 (by decide +kernel))))) (link (link
    (leaf 8719 8720 (by decide +kernel)) (link
    (leaf 8720 8721 (by decide +kernel))
    (leaf 8721 8722 (by decide +kernel)))) (link
    (leaf 8722 8724 (by decide +kernel)) (link
    (leaf 8724 8725 (by decide +kernel))
    (leaf 8725 8727 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b48 : Segment 8727 8763 :=
  (link (link (link
    (leaf 8727 8729 (by decide +kernel))
    (leaf 8729 8730 (by decide +kernel))) (link
    (leaf 8730 8732 (by decide +kernel)) (link
    (leaf 8732 8734 (by decide +kernel))
    (leaf 8734 8736 (by decide +kernel))))) (link (link
    (leaf 8736 8739 (by decide +kernel)) (link
    (leaf 8739 8742 (by decide +kernel))
    (leaf 8742 8745 (by decide +kernel)))) (link
    (leaf 8745 8750 (by decide +kernel)) (link
    (leaf 8750 8755 (by decide +kernel))
    (leaf 8755 8763 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b49 : Segment 8763 8847 :=
  (link (link (link
    (leaf 8763 8772 (by decide +kernel))
    (leaf 8772 8785 (by decide +kernel))) (link
    (leaf 8785 8838 (by decide +kernel)) (link
    (leaf 8838 8839 (by decide +kernel))
    (leaf 8839 8840 (by decide +kernel))))) (link (link
    (leaf 8840 8841 (by decide +kernel)) (link
    (leaf 8841 8842 (by decide +kernel))
    (leaf 8842 8844 (by decide +kernel)))) (link
    (leaf 8844 8845 (by decide +kernel)) (link
    (leaf 8845 8846 (by decide +kernel))
    (leaf 8846 8847 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b50 : Segment 8847 8859 :=
  (link (link (link
    (leaf 8847 8848 (by decide +kernel))
    (leaf 8848 8849 (by decide +kernel))) (link
    (leaf 8849 8850 (by decide +kernel)) (link
    (leaf 8850 8851 (by decide +kernel))
    (leaf 8851 8852 (by decide +kernel))))) (link (link
    (leaf 8852 8853 (by decide +kernel)) (link
    (leaf 8853 8854 (by decide +kernel))
    (leaf 8854 8855 (by decide +kernel)))) (link
    (leaf 8855 8856 (by decide +kernel)) (link
    (leaf 8856 8857 (by decide +kernel))
    (leaf 8857 8859 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b51 : Segment 8859 8892 :=
  (link (link (link
    (leaf 8859 8860 (by decide +kernel))
    (leaf 8860 8861 (by decide +kernel))) (link
    (leaf 8861 8863 (by decide +kernel)) (link
    (leaf 8863 8865 (by decide +kernel))
    (leaf 8865 8867 (by decide +kernel))))) (link (link
    (leaf 8867 8869 (by decide +kernel)) (link
    (leaf 8869 8872 (by decide +kernel))
    (leaf 8872 8875 (by decide +kernel)))) (link
    (leaf 8875 8879 (by decide +kernel)) (link
    (leaf 8879 8885 (by decide +kernel))
    (leaf 8885 8892 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b52 : Segment 8892 8976 :=
  (link (link (link
    (leaf 8892 8901 (by decide +kernel))
    (leaf 8901 8914 (by decide +kernel))) (link
    (leaf 8914 8967 (by decide +kernel)) (link
    (leaf 8967 8968 (by decide +kernel))
    (leaf 8968 8969 (by decide +kernel))))) (link (link
    (leaf 8969 8970 (by decide +kernel)) (link
    (leaf 8970 8971 (by decide +kernel))
    (leaf 8971 8972 (by decide +kernel)))) (link
    (leaf 8972 8974 (by decide +kernel)) (link
    (leaf 8974 8975 (by decide +kernel))
    (leaf 8975 8976 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b53 : Segment 8976 8991 :=
  (link (link (link
    (leaf 8976 8977 (by decide +kernel))
    (leaf 8977 8978 (by decide +kernel))) (link
    (leaf 8978 8979 (by decide +kernel)) (link
    (leaf 8979 8980 (by decide +kernel))
    (leaf 8980 8981 (by decide +kernel))))) (link (link
    (leaf 8981 8983 (by decide +kernel)) (link
    (leaf 8983 8984 (by decide +kernel))
    (leaf 8984 8985 (by decide +kernel)))) (link
    (leaf 8985 8987 (by decide +kernel)) (link
    (leaf 8987 8989 (by decide +kernel))
    (leaf 8989 8991 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b54 : Segment 8991 9096 :=
  (link (link (link
    (leaf 8991 8993 (by decide +kernel))
    (leaf 8993 8996 (by decide +kernel))) (link
    (leaf 8996 8999 (by decide +kernel)) (link
    (leaf 8999 9002 (by decide +kernel))
    (leaf 9002 9005 (by decide +kernel))))) (link (link
    (leaf 9005 9010 (by decide +kernel)) (link
    (leaf 9010 9016 (by decide +kernel))
    (leaf 9016 9023 (by decide +kernel)))) (link
    (leaf 9023 9031 (by decide +kernel)) (link
    (leaf 9031 9044 (by decide +kernel))
    (leaf 9044 9096 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b55 : Segment 9096 9114 :=
  (link (link (link
    (leaf 9096 9097 (by decide +kernel))
    (leaf 9097 9098 (by decide +kernel))) (link
    (leaf 9098 9099 (by decide +kernel)) (link
    (leaf 9099 9100 (by decide +kernel))
    (leaf 9100 9103 (by decide +kernel))))) (link (link
    (leaf 9103 9105 (by decide +kernel)) (link
    (leaf 9105 9106 (by decide +kernel))
    (leaf 9106 9108 (by decide +kernel)))) (link
    (leaf 9108 9110 (by decide +kernel)) (link
    (leaf 9110 9112 (by decide +kernel))
    (leaf 9112 9114 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b56 : Segment 9114 9228 :=
  (link (link (link
    (leaf 9114 9117 (by decide +kernel))
    (leaf 9117 9120 (by decide +kernel))) (link
    (leaf 9120 9124 (by decide +kernel)) (link
    (leaf 9124 9129 (by decide +kernel))
    (leaf 9129 9136 (by decide +kernel))))) (link (link
    (leaf 9136 9145 (by decide +kernel)) (link
    (leaf 9145 9159 (by decide +kernel))
    (leaf 9159 9225 (by decide +kernel)))) (link
    (leaf 9225 9226 (by decide +kernel)) (link
    (leaf 9226 9227 (by decide +kernel))
    (leaf 9227 9228 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b57 : Segment 9228 9241 :=
  (link (link (link
    (leaf 9228 9229 (by decide +kernel))
    (leaf 9229 9230 (by decide +kernel))) (link
    (leaf 9230 9231 (by decide +kernel)) (link
    (leaf 9231 9233 (by decide +kernel))
    (leaf 9233 9234 (by decide +kernel))))) (link (link
    (leaf 9234 9235 (by decide +kernel)) (link
    (leaf 9235 9236 (by decide +kernel))
    (leaf 9236 9237 (by decide +kernel)))) (link
    (leaf 9237 9238 (by decide +kernel)) (link
    (leaf 9238 9240 (by decide +kernel))
    (leaf 9240 9241 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b58 : Segment 9241 9288 :=
  (link (link (link
    (leaf 9241 9243 (by decide +kernel))
    (leaf 9243 9245 (by decide +kernel))) (link
    (leaf 9245 9247 (by decide +kernel)) (link
    (leaf 9247 9250 (by decide +kernel))
    (leaf 9250 9253 (by decide +kernel))))) (link (link
    (leaf 9253 9256 (by decide +kernel)) (link
    (leaf 9256 9260 (by decide +kernel))
    (leaf 9260 9264 (by decide +kernel)))) (link
    (leaf 9264 9270 (by decide +kernel)) (link
    (leaf 9270 9278 (by decide +kernel))
    (leaf 9278 9288 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b59 : Segment 9288 9367 :=
  (link (link (link
    (leaf 9288 9307 (by decide +kernel))
    (leaf 9307 9355 (by decide +kernel))) (link
    (leaf 9355 9356 (by decide +kernel)) (link
    (leaf 9356 9357 (by decide +kernel))
    (leaf 9357 9358 (by decide +kernel))))) (link (link
    (leaf 9358 9359 (by decide +kernel)) (link
    (leaf 9359 9360 (by decide +kernel))
    (leaf 9360 9361 (by decide +kernel)))) (link
    (leaf 9361 9363 (by decide +kernel)) (link
    (leaf 9363 9365 (by decide +kernel))
    (leaf 9365 9367 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b60 : Segment 9367 9424 :=
  (link (link (link
    (leaf 9367 9368 (by decide +kernel))
    (leaf 9368 9370 (by decide +kernel))) (link
    (leaf 9370 9372 (by decide +kernel)) (link
    (leaf 9372 9375 (by decide +kernel))
    (leaf 9375 9378 (by decide +kernel))))) (link (link
    (leaf 9378 9382 (by decide +kernel)) (link
    (leaf 9382 9386 (by decide +kernel))
    (leaf 9386 9391 (by decide +kernel)))) (link
    (leaf 9391 9397 (by decide +kernel)) (link
    (leaf 9397 9407 (by decide +kernel))
    (leaf 9407 9424 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b61 : Segment 9424 9502 :=
  (link (link (link
    (leaf 9424 9483 (by decide +kernel))
    (leaf 9483 9484 (by decide +kernel))) (link
    (leaf 9484 9486 (by decide +kernel)) (link
    (leaf 9486 9487 (by decide +kernel))
    (leaf 9487 9488 (by decide +kernel))))) (link (link
    (leaf 9488 9490 (by decide +kernel)) (link
    (leaf 9490 9493 (by decide +kernel))
    (leaf 9493 9495 (by decide +kernel)))) (link
    (leaf 9495 9497 (by decide +kernel)) (link
    (leaf 9497 9499 (by decide +kernel))
    (leaf 9499 9502 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b62 : Segment 9502 9616 :=
  (link (link (link
    (leaf 9502 9505 (by decide +kernel))
    (leaf 9505 9510 (by decide +kernel))) (link
    (leaf 9510 9515 (by decide +kernel)) (link
    (leaf 9515 9522 (by decide +kernel))
    (leaf 9522 9531 (by decide +kernel))))) (link (link
    (leaf 9531 9545 (by decide +kernel)) (link
    (leaf 9545 9612 (by decide +kernel))
    (leaf 9612 9613 (by decide +kernel)))) (link
    (leaf 9613 9614 (by decide +kernel)) (link
    (leaf 9614 9615 (by decide +kernel))
    (leaf 9615 9616 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b63 : Segment 9616 9653 :=
  (link (link (link
    (leaf 9616 9618 (by decide +kernel))
    (leaf 9618 9620 (by decide +kernel))) (link
    (leaf 9620 9623 (by decide +kernel)) (link
    (leaf 9623 9625 (by decide +kernel))
    (leaf 9625 9627 (by decide +kernel))))) (link (link
    (leaf 9627 9630 (by decide +kernel)) (link
    (leaf 9630 9633 (by decide +kernel))
    (leaf 9633 9636 (by decide +kernel)))) (link
    (leaf 9636 9641 (by decide +kernel)) (link
    (leaf 9641 9646 (by decide +kernel))
    (leaf 9646 9653 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b64 : Segment 9653 9756 :=
  (link (link (link
    (leaf 9653 9664 (by decide +kernel))
    (leaf 9664 9691 (by decide +kernel))) (link
    (leaf 9691 9742 (by decide +kernel)) (link
    (leaf 9742 9743 (by decide +kernel))
    (leaf 9743 9745 (by decide +kernel))))) (link (link
    (leaf 9745 9746 (by decide +kernel)) (link
    (leaf 9746 9748 (by decide +kernel))
    (leaf 9748 9749 (by decide +kernel)))) (link
    (leaf 9749 9751 (by decide +kernel)) (link
    (leaf 9751 9754 (by decide +kernel))
    (leaf 9754 9756 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b65 : Segment 9756 9876 :=
  (link (link (link
    (leaf 9756 9758 (by decide +kernel))
    (leaf 9758 9761 (by decide +kernel))) (link
    (leaf 9761 9764 (by decide +kernel)) (link
    (leaf 9764 9768 (by decide +kernel))
    (leaf 9768 9773 (by decide +kernel))))) (link (link
    (leaf 9773 9779 (by decide +kernel)) (link
    (leaf 9779 9789 (by decide +kernel))
    (leaf 9789 9805 (by decide +kernel)))) (link
    (leaf 9805 9871 (by decide +kernel)) (link
    (leaf 9871 9873 (by decide +kernel))
    (leaf 9873 9876 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b66 : Segment 9876 10004 :=
  (link (link (link
    (leaf 9876 9879 (by decide +kernel))
    (leaf 9879 9883 (by decide +kernel))) (link
    (leaf 9883 9887 (by decide +kernel)) (link
    (leaf 9887 9892 (by decide +kernel))
    (leaf 9892 9899 (by decide +kernel))))) (link (link
    (leaf 9899 9909 (by decide +kernel)) (link
    (leaf 9909 9928 (by decide +kernel))
    (leaf 9928 9999 (by decide +kernel)))) (link
    (leaf 9999 10000 (by decide +kernel)) (link
    (leaf 10000 10002 (by decide +kernel))
    (leaf 10002 10004 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b67 : Segment 10004 10129 :=
  (link (link (link
    (leaf 10004 10006 (by decide +kernel))
    (leaf 10006 10008 (by decide +kernel))) (link
    (leaf 10008 10010 (by decide +kernel)) (link
    (leaf 10010 10014 (by decide +kernel))
    (leaf 10014 10017 (by decide +kernel))))) (link (link
    (leaf 10017 10021 (by decide +kernel)) (link
    (leaf 10021 10026 (by decide +kernel))
    (leaf 10026 10032 (by decide +kernel)))) (link
    (leaf 10032 10040 (by decide +kernel)) (link
    (leaf 10040 10054 (by decide +kernel))
    (leaf 10054 10129 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b68 : Segment 10129 10257 :=
  (link (link (link
    (leaf 10129 10131 (by decide +kernel))
    (leaf 10131 10133 (by decide +kernel))) (link
    (leaf 10133 10135 (by decide +kernel)) (link
    (leaf 10135 10137 (by decide +kernel))
    (leaf 10137 10140 (by decide +kernel))))) (link (link
    (leaf 10140 10145 (by decide +kernel)) (link
    (leaf 10145 10149 (by decide +kernel))
    (leaf 10149 10154 (by decide +kernel)))) (link
    (leaf 10154 10161 (by decide +kernel)) (link
    (leaf 10161 10173 (by decide +kernel))
    (leaf 10173 10257 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b69 : Segment 10257 10394 :=
  (link (link (link
    (leaf 10257 10260 (by decide +kernel))
    (leaf 10260 10263 (by decide +kernel))) (link
    (leaf 10263 10266 (by decide +kernel)) (link
    (leaf 10266 10270 (by decide +kernel))
    (leaf 10270 10277 (by decide +kernel))))) (link (link
    (leaf 10277 10284 (by decide +kernel)) (link
    (leaf 10284 10296 (by decide +kernel))
    (leaf 10296 10326 (by decide +kernel)))) (link
    (leaf 10326 10388 (by decide +kernel)) (link
    (leaf 10388 10391 (by decide +kernel))
    (leaf 10391 10394 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b70 : Segment 10394 10530 :=
  (link (link (link
    (leaf 10394 10398 (by decide +kernel))
    (leaf 10398 10403 (by decide +kernel))) (link
    (leaf 10403 10408 (by decide +kernel)) (link
    (leaf 10408 10416 (by decide +kernel))
    (leaf 10416 10428 (by decide +kernel))))) (link (link
    (leaf 10428 10515 (by decide +kernel)) (link
    (leaf 10515 10517 (by decide +kernel))
    (leaf 10517 10520 (by decide +kernel)))) (link
    (leaf 10520 10523 (by decide +kernel)) (link
    (leaf 10523 10526 (by decide +kernel))
    (leaf 10526 10530 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b71 : Segment 10530 10778 :=
  (link (link (link
    (leaf 10530 10537 (by decide +kernel))
    (leaf 10537 10544 (by decide +kernel))) (link
    (leaf 10544 10555 (by decide +kernel)) (link
    (leaf 10555 10644 (by decide +kernel))
    (leaf 10644 10648 (by decide +kernel))))) (link (link
    (leaf 10648 10653 (by decide +kernel)) (link
    (leaf 10653 10659 (by decide +kernel))
    (leaf 10659 10670 (by decide +kernel)))) (link
    (leaf 10670 10690 (by decide +kernel)) (link
    (leaf 10690 10775 (by decide +kernel))
    (leaf 10775 10778 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b72 : Segment 10778 10945 :=
  (link (link (link
    (leaf 10778 10782 (by decide +kernel))
    (leaf 10782 10786 (by decide +kernel))) (link
    (leaf 10786 10791 (by decide +kernel)) (link
    (leaf 10791 10800 (by decide +kernel))
    (leaf 10800 10812 (by decide +kernel))))) (link (link
    (leaf 10812 10903 (by decide +kernel)) (link
    (leaf 10903 10907 (by decide +kernel))
    (leaf 10907 10912 (by decide +kernel)))) (link
    (leaf 10912 10918 (by decide +kernel)) (link
    (leaf 10918 10928 (by decide +kernel))
    (leaf 10928 10945 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b73 : Segment 10945 11297 :=
  (link (link (link
    (leaf 10945 11034 (by decide +kernel))
    (leaf 11034 11040 (by decide +kernel))) (link
    (leaf 11040 11048 (by decide +kernel)) (link
    (leaf 11048 11064 (by decide +kernel))
    (leaf 11064 11161 (by decide +kernel))))) (link (link
    (leaf 11161 11166 (by decide +kernel)) (link
    (leaf 11166 11172 (by decide +kernel))
    (leaf 11172 11181 (by decide +kernel)))) (link
    (leaf 11181 11199 (by decide +kernel)) (link
    (leaf 11199 11292 (by decide +kernel))
    (leaf 11292 11297 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b74 : Segment 11297 11681 :=
  (link (link (link
    (leaf 11297 11304 (by decide +kernel))
    (leaf 11304 11316 (by decide +kernel))) (link
    (leaf 11316 11418 (by decide +kernel)) (link
    (leaf 11418 11424 (by decide +kernel))
    (leaf 11424 11432 (by decide +kernel))))) (link (link
    (leaf 11432 11447 (by decide +kernel)) (link
    (leaf 11447 11549 (by decide +kernel))
    (leaf 11549 11555 (by decide +kernel)))) (link
    (leaf 11555 11564 (by decide +kernel)) (link
    (leaf 11564 11583 (by decide +kernel))
    (leaf 11583 11681 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b75 : Segment 11681 12325 :=
  (link (link (link
    (leaf 11681 11691 (by decide +kernel))
    (leaf 11691 11713 (by decide +kernel))) (link
    (leaf 11713 11813 (by decide +kernel)) (link
    (leaf 11813 11833 (by decide +kernel))
    (leaf 11833 11939 (by decide +kernel))))) (link (link
    (leaf 11939 11952 (by decide +kernel)) (link
    (leaf 11952 12064 (by decide +kernel))
    (leaf 12064 12073 (by decide +kernel)))) (link
    (leaf 12073 12094 (by decide +kernel)) (link
    (leaf 12094 12204 (by decide +kernel))
    (leaf 12204 12325 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b76 : Segment 12325 14405 :=
  (link (link (link
    (leaf 12325 12346 (by decide +kernel))
    (leaf 12346 12462 (by decide +kernel))) (link
    (leaf 12462 12586 (by decide +kernel)) (link
    (leaf 12586 12714 (by decide +kernel))
    (leaf 12714 12842 (by decide +kernel))))) (link (link
    (leaf 12842 12975 (by decide +kernel)) (link
    (leaf 12975 13224 (by decide +kernel))
    (leaf 13224 13385 (by decide +kernel)))) (link
    (leaf 13385 13725 (by decide +kernel)) (link
    (leaf 13725 14065 (by decide +kernel))
    (leaf 14065 14405 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b77 : Segment 14405 16520 :=
  (link (link (link
    (leaf 14405 14745 (by decide +kernel))
    (leaf 14745 15085 (by decide +kernel))) (link
    (leaf 15085 15425 (by decide +kernel)) (link
    (leaf 15425 15765 (by decide +kernel))
    (leaf 15765 16105 (by decide +kernel))))) (link (link
    (leaf 16105 16445 (by decide +kernel)) (link
    (leaf 16445 16516 (by decide +kernel))
    (leaf 16516 16517 (by decide +kernel)))) (link
    (leaf 16517 16518 (by decide +kernel)) (link
    (leaf 16518 16519 (by decide +kernel))
    (leaf 16519 16520 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b78 : Segment 16520 16531 :=
  (link (link (link
    (leaf 16520 16521 (by decide +kernel))
    (leaf 16521 16522 (by decide +kernel))) (link
    (leaf 16522 16523 (by decide +kernel)) (link
    (leaf 16523 16524 (by decide +kernel))
    (leaf 16524 16525 (by decide +kernel))))) (link (link
    (leaf 16525 16526 (by decide +kernel)) (link
    (leaf 16526 16527 (by decide +kernel))
    (leaf 16527 16528 (by decide +kernel)))) (link
    (leaf 16528 16529 (by decide +kernel)) (link
    (leaf 16529 16530 (by decide +kernel))
    (leaf 16530 16531 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b79 : Segment 16531 16543 :=
  (link (link (link
    (leaf 16531 16532 (by decide +kernel))
    (leaf 16532 16533 (by decide +kernel))) (link
    (leaf 16533 16534 (by decide +kernel)) (link
    (leaf 16534 16535 (by decide +kernel))
    (leaf 16535 16536 (by decide +kernel))))) (link (link
    (leaf 16536 16537 (by decide +kernel)) (link
    (leaf 16537 16538 (by decide +kernel))
    (leaf 16538 16539 (by decide +kernel)))) (link
    (leaf 16539 16540 (by decide +kernel)) (link
    (leaf 16540 16541 (by decide +kernel))
    (leaf 16541 16543 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b80 : Segment 16543 16578 :=
  (link (link (link
    (leaf 16543 16544 (by decide +kernel))
    (leaf 16544 16546 (by decide +kernel))) (link
    (leaf 16546 16548 (by decide +kernel)) (link
    (leaf 16548 16550 (by decide +kernel))
    (leaf 16550 16552 (by decide +kernel))))) (link (link
    (leaf 16552 16554 (by decide +kernel)) (link
    (leaf 16554 16556 (by decide +kernel))
    (leaf 16556 16560 (by decide +kernel)))) (link
    (leaf 16560 16565 (by decide +kernel)) (link
    (leaf 16565 16571 (by decide +kernel))
    (leaf 16571 16578 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b81 : Segment 16578 16652 :=
  (link (link (link
    (leaf 16578 16586 (by decide +kernel))
    (leaf 16586 16596 (by decide +kernel))) (link
    (leaf 16596 16643 (by decide +kernel)) (link
    (leaf 16643 16644 (by decide +kernel))
    (leaf 16644 16646 (by decide +kernel))))) (link (link
    (leaf 16646 16647 (by decide +kernel)) (link
    (leaf 16647 16648 (by decide +kernel))
    (leaf 16648 16649 (by decide +kernel)))) (link
    (leaf 16649 16650 (by decide +kernel)) (link
    (leaf 16650 16651 (by decide +kernel))
    (leaf 16651 16652 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b82 : Segment 16652 16663 :=
  (link (link (link
    (leaf 16652 16653 (by decide +kernel))
    (leaf 16653 16654 (by decide +kernel))) (link
    (leaf 16654 16655 (by decide +kernel)) (link
    (leaf 16655 16656 (by decide +kernel))
    (leaf 16656 16657 (by decide +kernel))))) (link (link
    (leaf 16657 16658 (by decide +kernel)) (link
    (leaf 16658 16659 (by decide +kernel))
    (leaf 16659 16660 (by decide +kernel)))) (link
    (leaf 16660 16661 (by decide +kernel)) (link
    (leaf 16661 16662 (by decide +kernel))
    (leaf 16662 16663 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b83 : Segment 16663 16681 :=
  (link (link (link
    (leaf 16663 16664 (by decide +kernel))
    (leaf 16664 16665 (by decide +kernel))) (link
    (leaf 16665 16666 (by decide +kernel)) (link
    (leaf 16666 16667 (by decide +kernel))
    (leaf 16667 16669 (by decide +kernel))))) (link (link
    (leaf 16669 16670 (by decide +kernel)) (link
    (leaf 16670 16672 (by decide +kernel))
    (leaf 16672 16674 (by decide +kernel)))) (link
    (leaf 16674 16676 (by decide +kernel)) (link
    (leaf 16676 16678 (by decide +kernel))
    (leaf 16678 16681 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b84 : Segment 16681 16776 :=
  (link (link (link
    (leaf 16681 16683 (by decide +kernel))
    (leaf 16683 16686 (by decide +kernel))) (link
    (leaf 16686 16690 (by decide +kernel)) (link
    (leaf 16690 16695 (by decide +kernel))
    (leaf 16695 16702 (by decide +kernel))))) (link (link
    (leaf 16702 16711 (by decide +kernel)) (link
    (leaf 16711 16723 (by decide +kernel))
    (leaf 16723 16772 (by decide +kernel)))) (link
    (leaf 16772 16773 (by decide +kernel)) (link
    (leaf 16773 16774 (by decide +kernel))
    (leaf 16774 16776 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b85 : Segment 16776 16787 :=
  (link (link (link
    (leaf 16776 16777 (by decide +kernel))
    (leaf 16777 16778 (by decide +kernel))) (link
    (leaf 16778 16779 (by decide +kernel)) (link
    (leaf 16779 16780 (by decide +kernel))
    (leaf 16780 16781 (by decide +kernel))))) (link (link
    (leaf 16781 16782 (by decide +kernel)) (link
    (leaf 16782 16783 (by decide +kernel))
    (leaf 16783 16784 (by decide +kernel)))) (link
    (leaf 16784 16785 (by decide +kernel)) (link
    (leaf 16785 16786 (by decide +kernel))
    (leaf 16786 16787 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b86 : Segment 16787 16801 :=
  (link (link (link
    (leaf 16787 16788 (by decide +kernel))
    (leaf 16788 16789 (by decide +kernel))) (link
    (leaf 16789 16790 (by decide +kernel)) (link
    (leaf 16790 16791 (by decide +kernel))
    (leaf 16791 16792 (by decide +kernel))))) (link (link
    (leaf 16792 16793 (by decide +kernel)) (link
    (leaf 16793 16794 (by decide +kernel))
    (leaf 16794 16796 (by decide +kernel)))) (link
    (leaf 16796 16797 (by decide +kernel)) (link
    (leaf 16797 16799 (by decide +kernel))
    (leaf 16799 16801 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b87 : Segment 16801 16902 :=
  (link (link (link
    (leaf 16801 16803 (by decide +kernel))
    (leaf 16803 16806 (by decide +kernel))) (link
    (leaf 16806 16809 (by decide +kernel)) (link
    (leaf 16809 16812 (by decide +kernel))
    (leaf 16812 16815 (by decide +kernel))))) (link (link
    (leaf 16815 16820 (by decide +kernel)) (link
    (leaf 16820 16827 (by decide +kernel))
    (leaf 16827 16836 (by decide +kernel)))) (link
    (leaf 16836 16847 (by decide +kernel)) (link
    (leaf 16847 16901 (by decide +kernel))
    (leaf 16901 16902 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b88 : Segment 16902 16914 :=
  (link (link (link
    (leaf 16902 16903 (by decide +kernel))
    (leaf 16903 16904 (by decide +kernel))) (link
    (leaf 16904 16906 (by decide +kernel)) (link
    (leaf 16906 16907 (by decide +kernel))
    (leaf 16907 16908 (by decide +kernel))))) (link (link
    (leaf 16908 16909 (by decide +kernel)) (link
    (leaf 16909 16910 (by decide +kernel))
    (leaf 16910 16911 (by decide +kernel)))) (link
    (leaf 16911 16912 (by decide +kernel)) (link
    (leaf 16912 16913 (by decide +kernel))
    (leaf 16913 16914 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b89 : Segment 16914 16928 :=
  (link (link (link
    (leaf 16914 16915 (by decide +kernel))
    (leaf 16915 16916 (by decide +kernel))) (link
    (leaf 16916 16917 (by decide +kernel)) (link
    (leaf 16917 16918 (by decide +kernel))
    (leaf 16918 16919 (by decide +kernel))))) (link (link
    (leaf 16919 16920 (by decide +kernel)) (link
    (leaf 16920 16921 (by decide +kernel))
    (leaf 16921 16922 (by decide +kernel)))) (link
    (leaf 16922 16924 (by decide +kernel)) (link
    (leaf 16924 16926 (by decide +kernel))
    (leaf 16926 16928 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b90 : Segment 16928 17030 :=
  (link (link (link
    (leaf 16928 16930 (by decide +kernel))
    (leaf 16930 16932 (by decide +kernel))) (link
    (leaf 16932 16934 (by decide +kernel)) (link
    (leaf 16934 16937 (by decide +kernel))
    (leaf 16937 16940 (by decide +kernel))))) (link (link
    (leaf 16940 16944 (by decide +kernel)) (link
    (leaf 16944 16949 (by decide +kernel))
    (leaf 16949 16957 (by decide +kernel)))) (link
    (leaf 16957 16967 (by decide +kernel)) (link
    (leaf 16967 16981 (by decide +kernel))
    (leaf 16981 17030 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b91 : Segment 17030 17042 :=
  (link (link (link
    (leaf 17030 17031 (by decide +kernel))
    (leaf 17031 17032 (by decide +kernel))) (link
    (leaf 17032 17033 (by decide +kernel)) (link
    (leaf 17033 17035 (by decide +kernel))
    (leaf 17035 17036 (by decide +kernel))))) (link (link
    (leaf 17036 17037 (by decide +kernel)) (link
    (leaf 17037 17038 (by decide +kernel))
    (leaf 17038 17039 (by decide +kernel)))) (link
    (leaf 17039 17040 (by decide +kernel)) (link
    (leaf 17040 17041 (by decide +kernel))
    (leaf 17041 17042 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b92 : Segment 17042 17059 :=
  (link (link (link
    (leaf 17042 17043 (by decide +kernel))
    (leaf 17043 17044 (by decide +kernel))) (link
    (leaf 17044 17045 (by decide +kernel)) (link
    (leaf 17045 17047 (by decide +kernel))
    (leaf 17047 17048 (by decide +kernel))))) (link (link
    (leaf 17048 17050 (by decide +kernel)) (link
    (leaf 17050 17051 (by decide +kernel))
    (leaf 17051 17053 (by decide +kernel)))) (link
    (leaf 17053 17055 (by decide +kernel)) (link
    (leaf 17055 17057 (by decide +kernel))
    (leaf 17057 17059 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b93 : Segment 17059 17161 :=
  (link (link (link
    (leaf 17059 17062 (by decide +kernel))
    (leaf 17062 17065 (by decide +kernel))) (link
    (leaf 17065 17068 (by decide +kernel)) (link
    (leaf 17068 17072 (by decide +kernel))
    (leaf 17072 17078 (by decide +kernel))))) (link (link
    (leaf 17078 17088 (by decide +kernel)) (link
    (leaf 17088 17097 (by decide +kernel))
    (leaf 17097 17113 (by decide +kernel)))) (link
    (leaf 17113 17159 (by decide +kernel)) (link
    (leaf 17159 17160 (by decide +kernel))
    (leaf 17160 17161 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b94 : Segment 17161 17174 :=
  (link (link (link
    (leaf 17161 17162 (by decide +kernel))
    (leaf 17162 17163 (by decide +kernel))) (link
    (leaf 17163 17165 (by decide +kernel)) (link
    (leaf 17165 17166 (by decide +kernel))
    (leaf 17166 17167 (by decide +kernel))))) (link (link
    (leaf 17167 17168 (by decide +kernel)) (link
    (leaf 17168 17169 (by decide +kernel))
    (leaf 17169 17170 (by decide +kernel)))) (link
    (leaf 17170 17171 (by decide +kernel)) (link
    (leaf 17171 17172 (by decide +kernel))
    (leaf 17172 17174 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b95 : Segment 17174 17204 :=
  (link (link (link
    (leaf 17174 17175 (by decide +kernel))
    (leaf 17175 17177 (by decide +kernel))) (link
    (leaf 17177 17179 (by decide +kernel)) (link
    (leaf 17179 17181 (by decide +kernel))
    (leaf 17181 17183 (by decide +kernel))))) (link (link
    (leaf 17183 17185 (by decide +kernel)) (link
    (leaf 17185 17188 (by decide +kernel))
    (leaf 17188 17191 (by decide +kernel)))) (link
    (leaf 17191 17194 (by decide +kernel)) (link
    (leaf 17194 17199 (by decide +kernel))
    (leaf 17199 17204 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b96 : Segment 17204 17297 :=
  (link (link (link
    (leaf 17204 17212 (by decide +kernel))
    (leaf 17212 17225 (by decide +kernel))) (link
    (leaf 17225 17257 (by decide +kernel)) (link
    (leaf 17257 17289 (by decide +kernel))
    (leaf 17289 17290 (by decide +kernel))))) (link (link
    (leaf 17290 17291 (by decide +kernel)) (link
    (leaf 17291 17292 (by decide +kernel))
    (leaf 17292 17293 (by decide +kernel)))) (link
    (leaf 17293 17295 (by decide +kernel)) (link
    (leaf 17295 17296 (by decide +kernel))
    (leaf 17296 17297 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b97 : Segment 17297 17313 :=
  (link (link (link
    (leaf 17297 17298 (by decide +kernel))
    (leaf 17298 17299 (by decide +kernel))) (link
    (leaf 17299 17300 (by decide +kernel)) (link
    (leaf 17300 17301 (by decide +kernel))
    (leaf 17301 17302 (by decide +kernel))))) (link (link
    (leaf 17302 17303 (by decide +kernel)) (link
    (leaf 17303 17305 (by decide +kernel))
    (leaf 17305 17307 (by decide +kernel)))) (link
    (leaf 17307 17309 (by decide +kernel)) (link
    (leaf 17309 17311 (by decide +kernel))
    (leaf 17311 17313 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b98 : Segment 17313 17420 :=
  (link (link (link
    (leaf 17313 17316 (by decide +kernel))
    (leaf 17316 17319 (by decide +kernel))) (link
    (leaf 17319 17322 (by decide +kernel)) (link
    (leaf 17322 17326 (by decide +kernel))
    (leaf 17326 17332 (by decide +kernel))))) (link (link
    (leaf 17332 17341 (by decide +kernel)) (link
    (leaf 17341 17352 (by decide +kernel))
    (leaf 17352 17372 (by decide +kernel)))) (link
    (leaf 17372 17418 (by decide +kernel)) (link
    (leaf 17418 17419 (by decide +kernel))
    (leaf 17419 17420 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b99 : Segment 17420 17434 :=
  (link (link (link
    (leaf 17420 17421 (by decide +kernel))
    (leaf 17421 17422 (by decide +kernel))) (link
    (leaf 17422 17423 (by decide +kernel)) (link
    (leaf 17423 17425 (by decide +kernel))
    (leaf 17425 17426 (by decide +kernel))))) (link (link
    (leaf 17426 17427 (by decide +kernel)) (link
    (leaf 17427 17428 (by decide +kernel))
    (leaf 17428 17429 (by decide +kernel)))) (link
    (leaf 17429 17431 (by decide +kernel)) (link
    (leaf 17431 17432 (by decide +kernel))
    (leaf 17432 17434 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b100 : Segment 17434 17499 :=
  (link (link (link
    (leaf 17434 17436 (by decide +kernel))
    (leaf 17436 17438 (by decide +kernel))) (link
    (leaf 17438 17440 (by decide +kernel)) (link
    (leaf 17440 17442 (by decide +kernel))
    (leaf 17442 17445 (by decide +kernel))))) (link (link
    (leaf 17445 17449 (by decide +kernel)) (link
    (leaf 17449 17453 (by decide +kernel))
    (leaf 17453 17458 (by decide +kernel)))) (link
    (leaf 17458 17466 (by decide +kernel)) (link
    (leaf 17466 17477 (by decide +kernel))
    (leaf 17477 17499 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b101 : Segment 17499 17562 :=
  (link (link (link
    (leaf 17499 17547 (by decide +kernel))
    (leaf 17547 17548 (by decide +kernel))) (link
    (leaf 17548 17549 (by decide +kernel)) (link
    (leaf 17549 17550 (by decide +kernel))
    (leaf 17550 17551 (by decide +kernel))))) (link (link
    (leaf 17551 17552 (by decide +kernel)) (link
    (leaf 17552 17553 (by decide +kernel))
    (leaf 17553 17556 (by decide +kernel)))) (link
    (leaf 17556 17558 (by decide +kernel)) (link
    (leaf 17558 17560 (by decide +kernel))
    (leaf 17560 17562 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b102 : Segment 17562 17677 :=
  (link (link (link
    (leaf 17562 17564 (by decide +kernel))
    (leaf 17564 17567 (by decide +kernel))) (link
    (leaf 17567 17570 (by decide +kernel)) (link
    (leaf 17570 17573 (by decide +kernel))
    (leaf 17573 17577 (by decide +kernel))))) (link (link
    (leaf 17577 17583 (by decide +kernel)) (link
    (leaf 17583 17589 (by decide +kernel))
    (leaf 17589 17601 (by decide +kernel)))) (link
    (leaf 17601 17620 (by decide +kernel)) (link
    (leaf 17620 17676 (by decide +kernel))
    (leaf 17676 17677 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b103 : Segment 17677 17692 :=
  (link (link (link
    (leaf 17677 17678 (by decide +kernel))
    (leaf 17678 17679 (by decide +kernel))) (link
    (leaf 17679 17680 (by decide +kernel)) (link
    (leaf 17680 17681 (by decide +kernel))
    (leaf 17681 17682 (by decide +kernel))))) (link (link
    (leaf 17682 17683 (by decide +kernel)) (link
    (leaf 17683 17685 (by decide +kernel))
    (leaf 17685 17686 (by decide +kernel)))) (link
    (leaf 17686 17688 (by decide +kernel)) (link
    (leaf 17688 17690 (by decide +kernel))
    (leaf 17690 17692 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b104 : Segment 17692 17807 :=
  (link (link (link
    (leaf 17692 17695 (by decide +kernel))
    (leaf 17695 17698 (by decide +kernel))) (link
    (leaf 17698 17701 (by decide +kernel)) (link
    (leaf 17701 17705 (by decide +kernel))
    (leaf 17705 17710 (by decide +kernel))))) (link (link
    (leaf 17710 17716 (by decide +kernel)) (link
    (leaf 17716 17726 (by decide +kernel))
    (leaf 17726 17747 (by decide +kernel)))) (link
    (leaf 17747 17805 (by decide +kernel)) (link
    (leaf 17805 17806 (by decide +kernel))
    (leaf 17806 17807 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b105 : Segment 17807 17832 :=
  (link (link (link
    (leaf 17807 17809 (by decide +kernel))
    (leaf 17809 17810 (by decide +kernel))) (link
    (leaf 17810 17812 (by decide +kernel)) (link
    (leaf 17812 17813 (by decide +kernel))
    (leaf 17813 17816 (by decide +kernel))))) (link (link
    (leaf 17816 17818 (by decide +kernel)) (link
    (leaf 17818 17820 (by decide +kernel))
    (leaf 17820 17822 (by decide +kernel)))) (link
    (leaf 17822 17825 (by decide +kernel)) (link
    (leaf 17825 17828 (by decide +kernel))
    (leaf 17828 17832 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b106 : Segment 17832 17943 :=
  (link (link (link
    (leaf 17832 17836 (by decide +kernel))
    (leaf 17836 17842 (by decide +kernel))) (link
    (leaf 17842 17852 (by decide +kernel)) (link
    (leaf 17852 17868 (by decide +kernel))
    (leaf 17868 17933 (by decide +kernel))))) (link (link
    (leaf 17933 17934 (by decide +kernel)) (link
    (leaf 17934 17936 (by decide +kernel))
    (leaf 17936 17937 (by decide +kernel)))) (link
    (leaf 17937 17939 (by decide +kernel)) (link
    (leaf 17939 17941 (by decide +kernel))
    (leaf 17941 17943 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b107 : Segment 17943 18066 :=
  (link (link (link
    (leaf 17943 17946 (by decide +kernel))
    (leaf 17946 17949 (by decide +kernel))) (link
    (leaf 17949 17952 (by decide +kernel)) (link
    (leaf 17952 17956 (by decide +kernel))
    (leaf 17956 17961 (by decide +kernel))))) (link (link
    (leaf 17961 17968 (by decide +kernel)) (link
    (leaf 17968 17977 (by decide +kernel))
    (leaf 17977 17995 (by decide +kernel)))) (link
    (leaf 17995 18063 (by decide +kernel)) (link
    (leaf 18063 18064 (by decide +kernel))
    (leaf 18064 18066 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b108 : Segment 18066 18110 :=
  (link (link (link
    (leaf 18066 18067 (by decide +kernel))
    (leaf 18067 18069 (by decide +kernel))) (link
    (leaf 18069 18071 (by decide +kernel)) (link
    (leaf 18071 18073 (by decide +kernel))
    (leaf 18073 18076 (by decide +kernel))))) (link (link
    (leaf 18076 18079 (by decide +kernel)) (link
    (leaf 18079 18082 (by decide +kernel))
    (leaf 18082 18086 (by decide +kernel)))) (link
    (leaf 18086 18091 (by decide +kernel)) (link
    (leaf 18091 18099 (by decide +kernel))
    (leaf 18099 18110 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b109 : Segment 18110 18217 :=
  (link (link (link
    (leaf 18110 18135 (by decide +kernel))
    (leaf 18135 18192 (by decide +kernel))) (link
    (leaf 18192 18194 (by decide +kernel)) (link
    (leaf 18194 18196 (by decide +kernel))
    (leaf 18196 18198 (by decide +kernel))))) (link (link
    (leaf 18198 18200 (by decide +kernel)) (link
    (leaf 18200 18202 (by decide +kernel))
    (leaf 18202 18205 (by decide +kernel)))) (link
    (leaf 18205 18208 (by decide +kernel)) (link
    (leaf 18208 18212 (by decide +kernel))
    (leaf 18212 18217 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b110 : Segment 18217 18345 :=
  (link (link (link
    (leaf 18217 18221 (by decide +kernel))
    (leaf 18221 18230 (by decide +kernel))) (link
    (leaf 18230 18247 (by decide +kernel)) (link
    (leaf 18247 18321 (by decide +kernel))
    (leaf 18321 18323 (by decide +kernel))))) (link (link
    (leaf 18323 18326 (by decide +kernel)) (link
    (leaf 18326 18329 (by decide +kernel))
    (leaf 18329 18332 (by decide +kernel)))) (link
    (leaf 18332 18336 (by decide +kernel)) (link
    (leaf 18336 18340 (by decide +kernel))
    (leaf 18340 18345 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b111 : Segment 18345 18472 :=
  (link (link (link
    (leaf 18345 18354 (by decide +kernel))
    (leaf 18354 18366 (by decide +kernel))) (link
    (leaf 18366 18449 (by decide +kernel)) (link
    (leaf 18449 18451 (by decide +kernel))
    (leaf 18451 18453 (by decide +kernel))))) (link (link
    (leaf 18453 18455 (by decide +kernel)) (link
    (leaf 18455 18457 (by decide +kernel))
    (leaf 18457 18459 (by decide +kernel)))) (link
    (leaf 18459 18462 (by decide +kernel)) (link
    (leaf 18462 18467 (by decide +kernel))
    (leaf 18467 18472 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b112 : Segment 18472 18613 :=
  (link (link (link
    (leaf 18472 18478 (by decide +kernel))
    (leaf 18478 18488 (by decide +kernel))) (link
    (leaf 18488 18511 (by decide +kernel)) (link
    (leaf 18511 18580 (by decide +kernel))
    (leaf 18580 18582 (by decide +kernel))))) (link (link
    (leaf 18582 18585 (by decide +kernel)) (link
    (leaf 18585 18588 (by decide +kernel))
    (leaf 18588 18592 (by decide +kernel)))) (link
    (leaf 18592 18597 (by decide +kernel)) (link
    (leaf 18597 18603 (by decide +kernel))
    (leaf 18603 18613 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b113 : Segment 18613 18844 :=
  (link (link (link
    (leaf 18613 18634 (by decide +kernel))
    (leaf 18634 18709 (by decide +kernel))) (link
    (leaf 18709 18712 (by decide +kernel)) (link
    (leaf 18712 18716 (by decide +kernel))
    (leaf 18716 18721 (by decide +kernel))))) (link (link
    (leaf 18721 18728 (by decide +kernel)) (link
    (leaf 18728 18739 (by decide +kernel))
    (leaf 18739 18758 (by decide +kernel)))) (link
    (leaf 18758 18838 (by decide +kernel)) (link
    (leaf 18838 18841 (by decide +kernel))
    (leaf 18841 18844 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b114 : Segment 18844 19003 :=
  (link (link (link
    (leaf 18844 18848 (by decide +kernel))
    (leaf 18848 18853 (by decide +kernel))) (link
    (leaf 18853 18862 (by decide +kernel)) (link
    (leaf 18862 18874 (by decide +kernel))
    (leaf 18874 18965 (by decide +kernel))))) (link (link
    (leaf 18965 18968 (by decide +kernel)) (link
    (leaf 18968 18972 (by decide +kernel))
    (leaf 18972 18976 (by decide +kernel)))) (link
    (leaf 18976 18981 (by decide +kernel)) (link
    (leaf 18981 18991 (by decide +kernel))
    (leaf 18991 19003 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b115 : Segment 19003 19279 :=
  (link (link (link
    (leaf 19003 19095 (by decide +kernel))
    (leaf 19095 19100 (by decide +kernel))) (link
    (leaf 19100 19106 (by decide +kernel)) (link
    (leaf 19106 19113 (by decide +kernel))
    (leaf 19113 19127 (by decide +kernel))))) (link (link
    (leaf 19127 19224 (by decide +kernel)) (link
    (leaf 19224 19228 (by decide +kernel))
    (leaf 19228 19233 (by decide +kernel)))) (link
    (leaf 19233 19239 (by decide +kernel)) (link
    (leaf 19239 19250 (by decide +kernel))
    (leaf 19250 19279 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b116 : Segment 19279 19627 :=
  (link (link (link
    (leaf 19279 19356 (by decide +kernel))
    (leaf 19356 19361 (by decide +kernel))) (link
    (leaf 19361 19369 (by decide +kernel)) (link
    (leaf 19369 19381 (by decide +kernel))
    (leaf 19381 19481 (by decide +kernel))))) (link (link
    (leaf 19481 19487 (by decide +kernel)) (link
    (leaf 19487 19496 (by decide +kernel))
    (leaf 19496 19511 (by decide +kernel)))) (link
    (leaf 19511 19612 (by decide +kernel)) (link
    (leaf 19612 19618 (by decide +kernel))
    (leaf 19618 19627 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b117 : Segment 19627 20129 :=
  (link (link (link
    (leaf 19627 19646 (by decide +kernel))
    (leaf 19646 19742 (by decide +kernel))) (link
    (leaf 19742 19750 (by decide +kernel)) (link
    (leaf 19750 19760 (by decide +kernel))
    (leaf 19760 19868 (by decide +kernel))))) (link (link
    (leaf 19868 19877 (by decide +kernel)) (link
    (leaf 19877 19890 (by decide +kernel))
    (leaf 19890 19999 (by decide +kernel)))) (link
    (leaf 19999 20008 (by decide +kernel)) (link
    (leaf 20008 20021 (by decide +kernel))
    (leaf 20021 20129 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b118 : Segment 20129 21029 :=
  (link (link (link
    (leaf 20129 20141 (by decide +kernel))
    (leaf 20141 20256 (by decide +kernel))) (link
    (leaf 20256 20269 (by decide +kernel)) (link
    (leaf 20269 20387 (by decide +kernel))
    (leaf 20387 20401 (by decide +kernel))))) (link (link
    (leaf 20401 20517 (by decide +kernel)) (link
    (leaf 20517 20536 (by decide +kernel))
    (leaf 20536 20654 (by decide +kernel)))) (link
    (leaf 20654 20777 (by decide +kernel)) (link
    (leaf 20777 20902 (by decide +kernel))
    (leaf 20902 21029 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b119 : Segment 21029 24172 :=
  (link (link (link
    (leaf 21029 21160 (by decide +kernel))
    (leaf 21160 21292 (by decide +kernel))) (link
    (leaf 21292 21452 (by decide +kernel)) (link
    (leaf 21452 21792 (by decide +kernel))
    (leaf 21792 22132 (by decide +kernel))))) (link (link
    (leaf 22132 22472 (by decide +kernel)) (link
    (leaf 22472 22812 (by decide +kernel))
    (leaf 22812 23152 (by decide +kernel)))) (link
    (leaf 23152 23492 (by decide +kernel)) (link
    (leaf 23492 23832 (by decide +kernel))
    (leaf 23832 24172 (by decide +kernel))))))

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem b120 : Segment 24172 24576 :=
  (link
    (leaf 24172 24512 (by decide +kernel))
    (leaf 24512 24576 (by decide +kernel)))

set_option maxHeartbeats 0 in
theorem checked : Segment 0 24576 :=
  (link (link (link (link (link (link b0 (link b1 b2)) (link (link b3 b4) (link b5 b6))) (link (link (link b7 b8) (link b9 b10)) (link (link b11 b12) (link b13 b14)))) (link (link (link b15 (link b16 b17)) (link (link b18 b19) (link b20 b21))) (link (link (link b22 b23) (link b24 b25)) (link (link b26 b27) (link b28 b29))))) (link (link (link (link b30 (link b31 b32)) (link (link b33 b34) (link b35 b36))) (link (link (link b37 b38) (link b39 b40)) (link (link b41 b42) (link b43 b44)))) (link (link (link b45 (link b46 b47)) (link (link b48 b49) (link b50 b51))) (link (link (link b52 b53) (link b54 b55)) (link (link b56 b57) (link b58 b59)))))) (link (link (link (link (link b60 (link b61 b62)) (link (link b63 b64) (link b65 b66))) (link (link (link b67 b68) (link b69 b70)) (link (link b71 b72) (link b73 b74)))) (link (link (link b75 (link b76 b77)) (link (link b78 b79) (link b80 b81))) (link (link (link b82 b83) (link b84 b85)) (link (link b86 b87) (link b88 b89))))) (link (link (link (link b90 (link b91 b92)) (link (link b93 b94) (link b95 b96))) (link (link (link b97 b98) (link b99 b100)) (link (link b101 b102) (link b103 b104)))) (link (link (link (link b105 b106) (link b107 b108)) (link (link b109 b110) (link b111 b112))) (link (link (link b113 b114) (link b115 b116)) (link (link b117 b118) (link b119 b120)))))))

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H4 := by
  exact DistinctMeans.sound DistinctMeans.checked

