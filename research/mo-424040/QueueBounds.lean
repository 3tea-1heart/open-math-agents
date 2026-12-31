import Std

/-!
MO 424040. Bits are relative to the index about to be scanned.
True means "matches now". Move multiplicities are retained.
Lean 4.19.0, standard library only. The finite lower witness uses
native_decide. The upper certificate is reduced by the kernel.
No cut-off is imposed on the path count in the theorem.
-/
namespace Parity321

abbrev Q := List Bool
abbrev State := Q × Q
def origin : State := ([], [])

def tick (q : Q) : Q := q.map Bool.not
def put (q : Q) : Q := tick q ++ [false]

def moves : State → List State
  | ([], []) => [origin, ([false], [false])]
  | (a :: u, b :: v) =>
      [(put (a :: u), put (b :: v))] ++
      (if a then [(put u, tick (b :: v))] else []) ++
      (if b then [(tick (a :: u), put v)] else []) ++
      (if a && b then [(tick u, tick v)] else [])
  | _ => []

def total (f : State → Nat) (l : List State) : Nat := (l.map f).sum
def step (f : State → Nat) (s : State) : Nat := total f (moves s)
def paths : Nat → State → Nat
  | 0 => fun s => if s = origin then 1 else 0
  | n+1 => step (paths n)

theorem total_le {f g : State → Nat} {a b : Nat}
    (h : ∀ s, a * f s ≤ b * g s) (l : List State) :
    a * total f l ≤ b * total g l := by
  induction l with
  | nil => simp [total]
  | cons s l ih =>
    simp only [total, List.map_cons, List.sum_cons, Nat.mul_add] at ih ⊢
    exact Nat.add_le_add (h s) ih

/- A finite witness need not be supported on a closed set of states.
   Its domination by actual returns is proved for every truncation list. -/
abbrev Table := Std.HashMap State Nat
def val (t : Table) (s : State) : Nat := t.getD s 0

def tabulate (domain : List State) (f : State → Nat) : Table :=
  domain.foldl (fun t s => t.insert s (f s)) ∅

theorem tabulate_le (domain : List State) (f : State → Nat) (s : State) :
    val (tabulate domain f) s ≤ f s := by
  suffices ∀ t : Table, val t s ≤ f s →
      val (domain.foldl (fun m q => m.insert q (f q)) t) s ≤ f s by
    apply this
    simp [val, Std.HashMap.getD_eq_getD_getElem?]
  induction domain with
  | nil => exact fun _ h => h
  | cons q l ih =>
    intro t h
    apply ih
    simp only [val, Std.HashMap.getD_eq_getD_getElem?, Std.HashMap.getElem?_insert] at h ⊢
    split
    · rename_i he
      have : q = s := eq_of_beq he
      subst q
      exact Nat.le_refl _
    · exact h

def approx (domain : List State) : Nat → Table
  | 0 => tabulate domain (paths 0)
  | n+1 => tabulate domain (step (val (approx domain n)))

theorem approx_le (d : List State) (n : Nat) (s : State) :
    val (approx d n) s ≤ paths n s := by
  induction n generalizing s with
  | zero => exact tabulate_le d (paths 0) s
  | succ n ih =>
    refine Nat.le_trans (tabulate_le d (step (val (approx d n))) s) ?_
    have h := total_le (a := 1) (b := 1) (f := val (approx d n)) (g := paths n)
      (by simpa only [Nat.one_mul] using ih) (moves s)
    simpa only [Nat.one_mul, paths, step] using h

def check (t : Table) (p q : Nat) : Bool :=
  t.toList.all fun e => decide (p * e.2 ≤ q * step (val t) e.1)

theorem check_sound {t : Table} {p q : Nat} (ok : check t p q = true) (s : State) :
    p * val t s ≤ q * step (val t) s := by
  unfold val
  rw [Std.HashMap.getD_eq_getD_getElem?]
  cases he : t[s]? with
  | none => simp
  | some v =>
    have h := List.all_eq_true.mp ok (s, v) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr he)
    exact of_decide_eq_true h

theorem propagate {d : List State} {k p q : Nat}
    (ok : check (approx d k) p q = true) (n : Nat) (s : State) :
    p^n * val (approx d k) s ≤ q^n * paths (k+n) s := by
  induction n generalizing s with
  | zero => simpa using approx_le d k s
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, Nat.add_succ, paths]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (check_sound ok s)) ?_
    rw [Nat.mul_left_comm, Nat.mul_comm (q^n) q, Nat.mul_assoc]
    exact Nat.mul_le_mul_left q (total_le ih (moves s))

/- Only certificate generation uses a height cap and exploration budget. -/
def explore (height : Nat) : Nat → List State
  | 0 => [origin]
  | n+1 =>
    let d := explore height n
    let next := (d.flatMap moves).filter fun s => s.1.length ≤ height
    (Std.HashSet.ofList next).toList

def domain := explore 8 32
def witness := approx domain 160
def num : Nat := 2251893
def den : Nat := 1000000

theorem certificate : check witness num den = true ∧ 0 < val witness origin := by
  native_decide

theorem lower (n : Nat) : 2251893^n ≤ 1000000^n * paths (160+n) origin := by
  have h := Nat.mul_le_mul_left (num^n) certificate.2
  rw [Nat.mul_one] at h
  exact Nat.le_trans h (propagate (d := domain) (k := 160) certificate.1 n origin)

#print axioms lower
end Parity321

namespace Parity321

-- A weight is a numerator and a denominator. Common factors need not be cancelled.
abbrev W := Nat × Nat
def scale (c w : W) : W := (c.1 * w.1, c.2 * w.2)
def base : Nat := 1000000
def cap : Nat := 2383200

-- Assign an integer budget to each child in units of 1/base of the parent.
def Fits (w : W) : List W → Nat → Prop
  | [], _ => True
  | z::zs, m => ∃ k r : Nat, k+r ≤ m ∧
      base * z.1 * w.2 ≤ k * w.1 * z.2 ∧ Fits w zs r

def test (w : W) : List W → Nat → Bool
  | [], _ => true
  | z::zs, m =>
    let a := base * z.1 * w.2
    let b := w.1 * z.2
    let k := (a+b-1)/b
    decide (k ≤ m ∧ a ≤ k * w.1 * z.2) && test w zs (m-k)

theorem test_sound (w : W) (l : List W) (m : Nat) (ok : test w l m = true) :
    Fits w l m := by
  induction l generalizing m with
  | nil => trivial
  | cons z l ih =>
    simp only [test, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact ⟨_, _, Nat.le_of_eq (Nat.add_sub_of_le ok.1.1), ok.1.2, ih _ ok.2⟩

theorem fits_scale {w : W} {l : List W} {m : Nat} (h : Fits w l m) (c : W) :
    Fits (scale c w) (l.map (scale c)) m := by
  induction l generalizing m with
  | nil => trivial
  | cons z l ih =>
    obtain ⟨k,r,hk,hz,hr⟩ := h
    refine ⟨k,r,hk,?_,ih hr⟩
    simpa only [scale, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
      Nat.mul_le_mul_left (c.1 * c.2) hz

def bit (a : Bool) : Nat := if a then 1 else 0
def lastBit (a : Bool) (u : Q) : Bool := u.getLast?.getD a
def reps : Q → Nat
  | a::b::u => bit (a == b) + reps (b::u)
  | _ => 0
def heads (u : Q) : Nat := bit (u.head?.getD false)
def tails (u : Q) : Nat := bit (u.getLast?.getD false)

-- g=8344/10000, x=169/100, y=9164/10000.
def weight (h m t e : Nat) : W :=
  (8344^h * 169^m * 9164^t * 100^e, 10000^h * 100^m * 10000^t * 169^e)
def wt (s : State) : W :=
  weight s.1.length (heads s.1 + heads s.2) (tails s.1 + tails s.2) (reps s.1 + reps s.2)

theorem wt_pos (s : State) : 0 < (wt s).2 := by
  simp only [wt, weight]
  repeat first | apply Nat.mul_pos | apply Nat.pow_pos | decide

theorem reps_tick (u : Q) : reps (tick u) = reps u := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    cases u with
    | nil => rfl
    | cons b u =>
      change bit ((!a) == (!b)) + reps (tick (b::u)) = bit (a == b) + reps (b::u)
      rw [ih]
      cases a <;> cases b <;> rfl

theorem reps_put (a : Bool) (u : Q) :
    reps (put (a::u)) = reps (a::u) + bit (lastBit a u) := by
  induction u generalizing a with
  | nil => cases a <;> rfl
  | cons b u ih =>
    change bit ((!a) == (!b)) + reps (put (b::u)) =
      (bit (a == b) + reps (b::u)) + bit (lastBit a (b::u))
    rw [ih, Nat.add_assoc]
    simp only [lastBit, List.getLast?_cons, Option.getD_some]
    cases a <;> cases b <;> rfl

theorem last_tick (a : Bool) (u : Q) :
    tails (tick (a::u)) = bit (!(lastBit a u)) := by
  simp [tails, tick, lastBit, List.getLast?_cons, List.getLast?_map]

theorem last_put (u : Q) : tails (put u) = 0 := by
  simp [tails, put, List.getLast?_append, bit]

theorem split_weight (h m t e H E : Nat) :
    weight (H+h) m t (E+e) = scale (weight H 0 0 E) (weight h m t e) := by
  simp only [weight, scale, Nat.pow_add, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_comm, Nat.mul_left_comm, Nat.one_mul]

-- At depth at least two the core consists of everything after the first
-- edge of each queue. Its common factors cancel in every child comparison.
def parent (a b c d p q : Bool) :=
  weight 1 (bit a + bit b) (bit p + bit q) (bit (a == c) + bit (b == d))

def children (a b c d p q : Bool) : List W :=
  let u := bit (a == c)
  let v := bit (b == d)
  [weight 2 (bit (!a) + bit (!b)) 0 (u + bit p + (v + bit q))] ++
  (if a then [weight 1 (bit (!c) + bit (!b)) (bit (!q)) (bit p + v)] else []) ++
  (if b then [weight 1 (bit (!a) + bit (!d)) (bit (!p)) (u + bit q)] else []) ++
  (if a && b then [weight 0 (bit (!c) + bit (!d)) (bit (!p) + bit (!q)) 0] else [])

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem local_test : ∀ a b c d p q : Bool,
    test (parent a b c d p q) (children a b c d p q) cap = true := by
  decide +kernel

theorem tail_cons (a : Bool) (u : Q) : tails (a::u) = bit (lastBit a u) := by
  simp [tails, lastBit, List.getLast?_cons]
theorem last_cons (a b : Bool) (u : Q) : lastBit a (b::u) = lastBit b u := by
  simp [lastBit, List.getLast?_cons]
theorem head_tick (a : Bool) (u : Q) : heads (tick (a::u)) = bit (!a) := rfl
theorem head_put (a : Bool) (u : Q) : heads (put (a::u)) = bit (!a) := rfl
theorem head_cons (a : Bool) (u : Q) : heads (a::u) = bit a := rfl
theorem len_tick (u : Q) : (tick u).length = u.length := by simp [tick]
theorem len_put (u : Q) : (put u).length = u.length+1 := by simp [put, tick]
theorem reps_cons (a b : Bool) (u : Q) :
    reps (a::b::u) = bit (a == b) + reps (b::u) := rfl

def core (c d : Bool) (u v : Q) :=
  weight (u.length+1) 0 0 (reps (c::u) + reps (d::v))

theorem parent_eq (a b c d : Bool) (u v : Q) :
    wt (a::c::u,b::d::v) =
    scale (core c d u v) (parent a b c d (lastBit c u) (lastBit d v)) := by
  simp only [wt, parent, core, ← split_weight, List.length_cons, head_cons,
    tail_cons, last_cons, reps_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem children_eq (a b c d : Bool) (u v : Q) :
    (moves (a::c::u,b::d::v)).map wt =
    (children a b c d (lastBit c u) (lastBit d v)).map (scale (core c d u v)) := by
  simp only [moves, children, List.map_append, List.map_cons, List.map_nil, apply_ite
    (List.map wt), apply_ite (List.map (scale (core c d u v)))]
  simp only [wt, core, ← split_weight, head_put, head_tick, last_put, last_tick, last_cons,
    len_put, len_tick, List.length_cons, reps_put, reps_tick, reps_cons, Nat.add_zero,
    Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem shallow_test : ∀ a b : Bool,
    test (wt ([a],[b])) ((moves ([a],[b])).map wt) cap = true := by
  decide +kernel

theorem budget (s : State) (h : s.1.length = s.2.length) :
    Fits (wt s) ((moves s).map wt) cap := by
  rcases s with ⟨_ | ⟨a, _ | ⟨c,u⟩⟩, _ | ⟨b, _ | ⟨d,v⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;> try omega
  · apply test_sound
    decide +kernel
  · exact test_sound _ _ _ (shallow_test a b)
  · rw [parent_eq, children_eq]
    exact fits_scale (test_sound _ _ _ (local_test ..)) _

theorem balanced (s : State) (h : s.1.length = s.2.length)
    (z : State) (hz : z ∈ moves s) : z.1.length = z.2.length := by
  rcases s with ⟨_ | ⟨a,u⟩, _ | ⟨b,v⟩⟩ <;> simp at h
  · simp [moves] at hz
    rcases hz with rfl | rfl <;> rfl
  · cases a <;> cases b <;> simp [moves] at hz <;>
      (repeat' apply Or.elim hz <;> intro hz) <;> subst z <;> simp [len_put, len_tick, h]

theorem total_bound {f : State → Nat} {A B : Nat} {w : W} {l : List State} {m : Nat}
    (h : Fits w (l.map wt) m)
    (ih : ∀ z ∈ l, A * f z * (wt z).2 ≤ B * (wt z).1) :
    base * A * total f l * w.2 ≤ m * B * w.1 := by
  induction l generalizing m with
  | nil => simp [total]
  | cons z l recHyp =>
    obtain ⟨k,r,hk,hz,hr⟩ := h
    have left : base * A * f z * w.2 ≤ k * B * w.1 := by
      apply Nat.le_of_mul_le_mul_right _ (wt_pos z)
      have s1 := Nat.mul_le_mul_left (base * w.2) (ih z (by simp))
      have s2 := Nat.mul_le_mul_left B hz
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at s1 s2 ⊢
      exact Nat.le_trans s1 s2
    have right := recHyp hr (fun t ht => ih t (List.mem_cons_of_mem z ht))
    refine Nat.le_trans ?_ (Nat.mul_le_mul_right w.1 (Nat.mul_le_mul_right B hk))
    rw [Nat.add_mul, Nat.add_mul]
    change base * A * (f z + total f l) * w.2 ≤ _
    rw [Nat.mul_add, Nat.add_mul]
    exact Nat.add_le_add left right

theorem upper_all (n : Nat) (s : State) (h : s.1.length = s.2.length) :
    base^n * paths n s * (wt s).2 ≤ cap^n * (wt s).1 := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = origin
    · subst s
      decide +kernel
    · simp [paths, hs]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ base, Nat.mul_comm _ cap, paths]
    exact total_bound (f := paths n) (budget s h) (fun z hz => ih z (balanced s h z hz))

theorem upper (n : Nat) : 1000000^n * paths n origin ≤ 2383200^n := by
  have h := upper_all n origin rfl
  change base^n * paths n origin * 1 ≤ cap^n * 1 at h
  simpa only [Nat.mul_one] using h

#print axioms upper
end Parity321
