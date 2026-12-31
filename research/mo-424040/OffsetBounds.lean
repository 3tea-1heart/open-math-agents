import Std

/-!
MO 424040. Bits are relative to the index about to be scanned.
True means "can be popped now". Move multiplicities are retained.
The parameter δ is false for matching parity and true for opposite parity.
No cut-off is imposed on the path count in the theorem.
See SHARP.md for the weight optimization and interpretation for 123-avoiders.
This file uses Std only and the finite tests reduce inside the kernel.
-/
namespace OffsetBounds
variable (δ : Bool)

abbrev Q := List Bool
abbrev State := Q × Q
def origin : State := ([], [])

def tick (q : Q) : Q := q.map Bool.not
def put (q : Q) : Q := tick q ++ [δ]

def moves : State → List State
  | ([], []) => if δ then [([true], [true])] else [origin, ([false], [false])]
  | (a :: u, b :: v) =>
      [(put δ (a :: u), put δ (b :: v))] ++
      (if a then [(put δ u, tick (b :: v))] else []) ++
      (if b then [(tick (a :: u), put δ v)] else []) ++
      (if a && b then [(tick u, tick v)] else [])
  | _ => []

def total (f : State → Nat) (l : List State) : Nat := (l.map f).sum
def step (f : State → Nat) (s : State) : Nat := total f (moves δ s)
def paths : Nat → State → Nat
  | 0 => fun s => if s = origin then 1 else 0
  | n+1 => step δ (paths n)

-- A weight is a numerator and a denominator. Common factors need not be cancelled.
abbrev W := Nat × Nat
def scale (c w : W) : W := (c.1 * w.1, c.2 * w.2)
def base : Nat := 1000000000
def cap : Nat := 2382975780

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
def key (b : Bool) : Bool := b != δ
def tails (u : Q) : Nat := bit (key δ (u.getLast?.getD δ))

-- Rational approximations to the optimal depth-independent parameters.
def weight (h m t e : Nat) : W :=
  (839286755214^h * 1685018324890^m * 916125949427^t * 1000000000000^e,
   1000000000000^h * 1000000000000^m * 1000000000000^t * 1685018324890^e)
def wt (s : State) : W :=
  weight s.1.length (heads s.1 + heads s.2) (tails δ s.1 + tails δ s.2) (reps s.1 + reps s.2)

theorem wt_pos (s : State) : 0 < (wt δ s).2 := by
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
    reps (put δ (a::u)) = reps (a::u) + bit (key δ (lastBit a u)) := by
  induction u generalizing a with
  | nil => cases δ <;> cases a <;> rfl
  | cons b u ih =>
    change bit ((!a) == (!b)) + reps (put δ (b::u)) =
      (bit (a == b) + reps (b::u)) + bit (key δ (lastBit a (b::u)))
    rw [ih, Nat.add_assoc]
    simp only [lastBit, List.getLast?_cons, Option.getD_some]
    cases a <;> cases b <;> rfl

theorem last_tick (a : Bool) (u : Q) :
    tails δ (tick (a::u)) = bit (!(key δ (lastBit a u))) := by
  cases δ <;> simp [tails, key, tick, lastBit, List.getLast?_cons, List.getLast?_map]

theorem last_put (u : Q) : tails δ (put δ u) = 0 := by
  cases δ <;> simp [tails, key, put, List.getLast?_append, bit]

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

theorem tail_cons (a : Bool) (u : Q) : tails δ (a::u) = bit (key δ (lastBit a u)) := by
  simp [tails, lastBit, List.getLast?_cons]
theorem last_cons (a b : Bool) (u : Q) : lastBit a (b::u) = lastBit b u := by
  simp [lastBit, List.getLast?_cons]
theorem head_tick (a : Bool) (u : Q) : heads (tick (a::u)) = bit (!a) := rfl
theorem head_put (a : Bool) (u : Q) : heads (put δ (a::u)) = bit (!a) := rfl
theorem head_cons (a : Bool) (u : Q) : heads (a::u) = bit a := rfl
theorem len_tick (u : Q) : (tick u).length = u.length := by simp [tick]
theorem len_put (u : Q) : (put δ u).length = u.length+1 := by simp [put, tick]
theorem reps_cons (a b : Bool) (u : Q) :
    reps (a::b::u) = bit (a == b) + reps (b::u) := rfl

def core (c d : Bool) (u v : Q) :=
  weight (u.length+1) 0 0 (reps (c::u) + reps (d::v))

theorem parent_eq (a b c d : Bool) (u v : Q) :
    wt δ (a::c::u,b::d::v) =
    scale (core c d u v) (parent a b c d (key δ (lastBit c u)) (key δ (lastBit d v))) := by
  simp only [wt, parent, core, ← split_weight, List.length_cons, head_cons,
    tail_cons, last_cons, reps_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem children_eq (a b c d : Bool) (u v : Q) :
    (moves δ (a::c::u,b::d::v)).map (wt δ) =
    (children a b c d (key δ (lastBit c u)) (key δ (lastBit d v))).map (scale (core c d u v)) := by
  simp only [moves, children, List.map_append, List.map_cons, List.map_nil, apply_ite
    (List.map (wt δ)), apply_ite (List.map (scale (core c d u v)))]
  simp only [wt, core, ← split_weight, head_put, head_tick, last_put, last_tick, last_cons,
    len_put, len_tick, List.length_cons, reps_put, reps_tick, reps_cons, Nat.add_zero,
    Nat.zero_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem shallow_test : ∀ δ a b : Bool,
    test (wt δ ([a],[b])) ((moves δ ([a],[b])).map (wt δ)) cap = true := by
  decide +kernel

theorem budget (s : State) (h : s.1.length = s.2.length) :
    Fits (wt δ s) ((moves δ s).map (wt δ)) cap := by
  rcases s with ⟨_ | ⟨a, _ | ⟨c,u⟩⟩, _ | ⟨b, _ | ⟨d,v⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at h <;> try omega
  · apply test_sound
    cases δ <;> decide +kernel
  · exact test_sound _ _ _ (shallow_test δ a b)
  · rw [parent_eq, children_eq]
    exact fits_scale (test_sound _ _ _ (local_test ..)) _

theorem balanced (s : State) (h : s.1.length = s.2.length)
    (z : State) (hz : z ∈ moves δ s) : z.1.length = z.2.length := by
  rcases s with ⟨_ | ⟨a,u⟩, _ | ⟨b,v⟩⟩ <;> simp at h
  · cases δ <;> simp [moves] at hz
    · rcases hz with rfl | rfl <;> rfl
    · subst z
      rfl
  · cases a <;> cases b <;> simp [moves] at hz <;>
      (repeat' apply Or.elim hz <;> intro hz) <;> subst z <;> simp [len_put, len_tick, h]

theorem total_bound {f : State → Nat} {A B : Nat} {w : W} {l : List State} {m : Nat}
    (h : Fits w (l.map (wt δ)) m)
    (ih : ∀ z ∈ l, A * f z * (wt δ z).2 ≤ B * (wt δ z).1) :
    base * A * total f l * w.2 ≤ m * B * w.1 := by
  induction l generalizing m with
  | nil => simp [total]
  | cons z l recHyp =>
    obtain ⟨k,r,hk,hz,hr⟩ := h
    have left : base * A * f z * w.2 ≤ k * B * w.1 := by
      apply Nat.le_of_mul_le_mul_right _ (wt_pos δ z)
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
    base^n * paths δ n s * (wt δ s).2 ≤ cap^n * (wt δ s).1 := by
  induction n generalizing s with
  | zero =>
    by_cases hs : s = origin
    · subst s
      cases δ <;> decide +kernel
    · simp [paths, hs]
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_comm _ base, Nat.mul_comm _ cap, paths]
    exact total_bound δ (f := paths δ n) (budget δ s h) (fun z hz => ih z (balanced δ s h z hz))

theorem upper (n : Nat) : 1000000000^n * paths δ n origin ≤ 2382975780^n := by
  have h := upper_all δ n origin rfl
  have he : wt δ origin = (1,1) := by cases δ <;> rfl
  rw [he] at h
  simpa only [Nat.mul_one] using h

#print axioms upper
end OffsetBounds
