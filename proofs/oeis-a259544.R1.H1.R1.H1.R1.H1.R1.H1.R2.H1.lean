import OMAReductions.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2

-- Step oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction oeis-a259544.R1.H1.R1.H1.R1.H1.R1.H1.R2
-- Credit: @Falcury
-- H1 := ∀ b c d x y z : Nat, [0,b,c,d,x,y,z].Pairwise (· < ·) →     2*d≤z → z≤62 → ¬ (∀ u v : List Nat, u.Sublist [0,b,c,d,x,y,z] → v.Sublist [0,b,c,d,x,y,z] →         0 < u.length → 0 < v.length → u.sum * v.length = v.sum * u.length → u = v)

-- Source: https://oeis.org/A259544
-- @science-prince reduced the seven-point bound to this orientation.
-- As in Javier Múgica's medias.c linked by OEIS we can scale averages
-- to integral positions. Here 12 suffices for subset sizes one to four.
-- For each prefix we use bit shifts to form new sums and reject overlaps.
-- The only other comparison needed is between [0,c,d,x,y] and [0,c,d,z].
-- We only need sound rejection, so the masks may miss some collisions.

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
  let p := pairs s v
  let q := triples s v
  let r := fours s v
  Nat.beq (Nat.land s.t p) 0 &&
    Nat.beq (Nat.land (Nat.lor s.t p) q) 0 &&
    Nat.beq (Nat.land (Nat.lor (Nat.lor s.t p) q) r) 0

def every (lo hi : Nat) (f : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) true
    (fun i a => a && f (Nat.add lo i)) (Nat.sub hi lo)

def search (b : Nat) : Bool :=
  let sb := add (add init 0) b
  every (b+1) 31 fun c =>
    let sc := add sb c
    !(passes sb c) || every (c+1) 32 fun d =>
      let sd := add sc d
      !(passes sc d) || every (d+1) 61 fun x =>
        let sx := add sd x
        !(passes sd x) || every (x+1) 62 fun y =>
          let sy := add sx y
          !(passes sx y) || every (max (y+1) (2*d)) 63 fun z =>
            !(passes sy z) || Nat.beq (4*(c+d+x+y)) (5*(c+d+z))

def Sums (l : List Nat) (k d m : Nat) : Prop :=
  ∀ i, m.testBit i = true → ∃ u : List Nat, u.Sublist l ∧ u.length = k ∧ d * u.sum = i

def Hits (l : List Nat) (m : Nat) (P : List Nat → Prop) : Prop :=
  ∀ i, m.testBit i = true → ∃ u : List Nat, u.Sublist l ∧ 0 < u.length ∧
    12 * u.sum = i * u.length ∧ P u

def Good (l : List Nat) : Prop :=
  ∀ u v : List Nat, u.Sublist l → v.Sublist l → 0 < u.length → 0 < v.length →
    u.sum * v.length = v.sum * u.length → u = v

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

theorem newHit (ha : Sums l k d a) (hd : (k+1)*d = 12) :
    Hits (l ++ [v]) (a <<< (d*v)) (fun u => v ∈ u ∧ u.length = k+1) := by
  intro i hi
  obtain ⟨u,hu,he,ht,hv⟩ := extend ha i hi
  refine ⟨u, hu, by omega, ?_, hv, he⟩
  rw [he, ← hd, Nat.mul_assoc, ht, Nat.mul_comm]

theorem merge (ha : Hits l a P) (hb : Hits l b P) : Hits l (a ||| b) P := by
  intro i hi
  rw [Nat.testBit_or, Bool.or_eq_true] at hi
  exact hi.elim (ha i) (hb i)

theorem relax (ha : Hits l a P) (h : ∀ u, P u → Q u) : Hits l a Q := by
  intro i hi
  obtain ⟨u,hu,hp,he,hq⟩ := ha i hi
  exact ⟨u,hu,hp,he,h u hq⟩

theorem previous (hs : Valid l s) (hv : v ∉ l) :
    Hits (l ++ [v]) s.t (fun u => v ∉ u) := by
  intro i hi
  obtain ⟨u,hu,hp,he,_⟩ := hs.t i hi
  exact ⟨u,hu.trans (List.sublist_append_left _ _),hp,he,fun h => hv (hu.subset h)⟩

theorem advance (hs : Valid l s) (hv : v ∉ l) : Valid (l ++ [v]) (add s v) := by
  refine ⟨?_, build hs.a6 nilSums, build hs.a4 nilSums, build hs.a3 nilSums,
    build hs.b4 hs.a4, build hs.b3 hs.a3, build hs.c3 hs.b3⟩
  exact merge (merge (merge (merge (relax (previous hs hv) (fun _ _ => trivial))
    (relax (newHit hs.a6 rfl) (fun _ _ => trivial)))
    (relax (newHit hs.b4 rfl) (fun _ _ => trivial)))
    (relax (newHit hs.c3 rfl) (fun _ _ => trivial)))
    (relax (newHit (d := 12) nilSums rfl) (fun _ _ => trivial))

theorem apart (hg : Good l) (ha : Hits l a P) (hb : Hits l b Q)
    (h : ∀ u, P u → Q u → False) : Nat.beq (Nat.land a b) 0 = true := by
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  change (a &&& b).testBit i = _
  rw [Nat.testBit_and, Nat.zero_testBit]
  cases h1 : a.testBit i with
  | false => rfl
  | true =>
    cases h2 : b.testBit i with
    | false => rfl
    | true =>
      obtain ⟨u,hu,pu,eu,ru⟩ := ha i h1
      obtain ⟨w,hw,pw,ew,rw'⟩ := hb i h2
      have eq : u = w := by
        apply hg _ _ hu hw pu pw
        apply Nat.eq_of_mul_eq_mul_left (show 0 < 12 by decide)
        rw [← Nat.mul_assoc, eu, ← Nat.mul_assoc 12, ew, Nat.mul_right_comm]
      subst w
      exact (h u ru rw').elim

theorem keep (hs : Valid l s) (hv : v ∉ l) (hg : Good (l ++ [v])) : passes s v = true := by
  have old := previous hs hv
  have p := newHit (v := v) hs.a6 rfl
  have q := newHit (v := v) hs.b4 rfl
  have r := newHit (v := v) hs.c3 rfl
  have pre : Hits (l ++ [v]) (s.t ||| pairs s v) (fun u => v ∉ u ∨ u.length = 2) :=
    merge (relax old (fun _ hu => .inl hu)) (relax p (fun _ hu => .inr hu.2))
  have more : Hits (l ++ [v]) ((s.t ||| pairs s v) ||| triples s v)
      (fun u => v ∉ u ∨ u.length ≤ 3) :=
    merge (relax pre (fun _ hu => hu.imp_right (fun h => by omega)))
      (relax q (fun _ hu => .inr (by omega)))
  unfold passes
  simp only [Bool.and_eq_true]
  refine ⟨⟨apart hg old p (fun _ h1 h2 => h1 h2.1), apart hg pre q ?_⟩, apart hg more r ?_⟩
  · intro u hu hq
    exact hu.elim (fun h => h hq.1) (fun h => by omega)
  · intro u hu hr
    exact hu.elim (fun h => h hr.1) (fun h => by omega)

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

theorem proceed {a b : Bool} (e : (!a || b) = true) (h : a = true) : b = true := by
  simpa [h] using e

theorem restrict {r : List Nat} (h : Good (l ++ r)) : Good l :=
  fun u w hu hw => h u w (hu.trans (List.sublist_append_left _ _)) (hw.trans (List.sublist_append_left _ _))

set_option maxHeartbeats 800000 in
theorem sound (b c d x y z : Nat) (ord : [0,b,c,d,x,y,z].Pairwise (· < ·))
    (hd : 2*d ≤ z) (hz : z ≤ 62) (e : search b = true) (h : Good [0,b,c,d,x,y,z]) : False := by
  simp at ord
  have ha := advance initial (v := 0) (by simp)
  have hb := advance ha (v := b) (by simp; omega)
  have nc : c ∉ [0,b] := by simp; omega
  have nd : d ∉ [0,b,c] := by simp; omega
  have nx : x ∉ [0,b,c,d] := by simp; omega
  have ny : y ∉ [0,b,c,d,x] := by simp; omega
  have nz : z ∉ [0,b,c,d,x,y] := by simp; omega
  have hc := advance hb nc
  have hh := advance hc nd
  have hx := advance hh nx
  have hy := advance hx ny
  unfold search at e
  have ec := proceed (each e c (by omega) (by omega)) (keep hb nc (restrict (r := [d,x,y,z]) h))
  have ed := proceed (each ec d (by omega) (by omega)) (keep hc nd (restrict (r := [x,y,z]) h))
  have ex := proceed (each ed x (by omega) (by omega)) (keep hh nx (restrict (r := [y,z]) h))
  have ey := proceed (each ex y (by omega) (by omega)) (keep hx ny (restrict (r := [z]) h))
  have ez := proceed (each ey z (by omega) (by omega)) (keep hy nz h)
  rw [Nat.beq_eq] at ez
  have u : [0,c,d,x,y].Sublist [0,b,c,d,x,y,z] :=
    ((List.sublist_append_left [c,d,x,y] [z]).cons b).cons_cons 0
  have w : [0,c,d,z].Sublist [0,b,c,d,x,y,z] :=
    ((((((List.Sublist.refl [z]).cons y).cons x).cons_cons d).cons_cons c).cons b).cons_cons 0
  have eq := h _ _ u w (by simp) (by simp) (by simp; omega)
  have := congrArg List.length eq
  simp at this

-- Split by second entry, so the kernel can discard each block.
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
theorem checked (b : Nat) (hl : 0 < b) (hu : b < 30) : search b = true := by
  by_cases h1 : b = 1
  · subst b; decide +kernel
  by_cases h2 : b = 2
  · subst b; decide +kernel
  by_cases h3 : b = 3
  · subst b; decide +kernel
  by_cases h4 : b = 4
  · subst b; decide +kernel
  by_cases h5 : b = 5
  · subst b; decide +kernel
  by_cases h6 : b = 6
  · subst b; decide +kernel
  by_cases h7 : b = 7
  · subst b; decide +kernel
  by_cases h8 : b = 8
  · subst b; decide +kernel
  by_cases h9 : b = 9
  · subst b; decide +kernel
  by_cases h10 : b = 10
  · subst b; decide +kernel
  by_cases h11 : b = 11
  · subst b; decide +kernel
  by_cases h12 : b = 12
  · subst b; decide +kernel
  by_cases h13 : b = 13
  · subst b; decide +kernel
  by_cases h14 : b = 14
  · subst b; decide +kernel
  by_cases h15 : b = 15
  · subst b; decide +kernel
  by_cases h16 : b = 16
  · subst b; decide +kernel
  by_cases h17 : b = 17
  · subst b; decide +kernel
  by_cases h18 : b = 18
  · subst b; decide +kernel
  by_cases h19 : b = 19
  · subst b; decide +kernel
  by_cases h20 : b = 20
  · subst b; decide +kernel
  by_cases h21 : b = 21
  · subst b; decide +kernel
  by_cases h22 : b = 22
  · subst b; decide +kernel
  by_cases h23 : b = 23
  · subst b; decide +kernel
  by_cases h24 : b = 24
  · subst b; decide +kernel
  by_cases h25 : b = 25
  · subst b; decide +kernel
  by_cases h26 : b = 26
  · subst b; decide +kernel
  by_cases h27 : b = 27
  · subst b; decide +kernel
  by_cases h28 : b = 28
  · subst b; decide +kernel
  by_cases h29 : b = 29
  · subst b; decide +kernel
  omega

end DistinctMeans

theorem OMA.solution : OMA.R_oeis_a259544_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro b c d x y z ord hd hz
  apply DistinctMeans.sound b c d x y z ord hd hz
  simp at ord
  exact DistinctMeans.checked b (by omega) (by omega)
