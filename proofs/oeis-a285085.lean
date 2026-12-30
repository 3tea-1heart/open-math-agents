import OMAStatements.S_oeis_a285085

/-!
Shortened proof for OEIS A285085 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`G e w` says that, reading `w` from the running value `e` of `c * #(tracked letter) - length`, the value before each
letter lies in a fixed open interval for that letter. The substitution multiplies the running value by its small
eigenvalue and preserves `G` (`F`), so `G 0` holds for every iterate and the value at the n-th occurrence gives both bounds.
-/

open OMA.S_oeis_a285085

def T (y : ℕ) := (sigma y).flatMap sigma

abbrev W (k : ℕ) := iter (2 * k + 1)

def G : ℝ → List ℕ → Prop
  | _, [] => True
  | e, 0 :: w => 1 / 2 - √5 / 2 < e ∧ e < 1 ∧ G (e - 1) w
  | e, _ :: w => -1 / 2 - √5 / 2 < e ∧ e < 3 / 2 - √5 / 2 ∧ G (e + ((1 + √5) / 2) - 1) w

lemma I (k) : W (k + 1) = (W k).flatMap T := by
  simp [W, iter, Function.iterate_succ_apply', List.flatMap_assoc, mul_add]; rfl

lemma S : 2.2360 < √5 ∧ √5 < 2.2361 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

lemma F {e w} (h : G e w) : G ((7 / 2 - 3 / 2 * √5) * e) (w.flatMap T) := by
  have := S
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  induction w generalizing e with
  | nil => simp [G]
  | cons y w g =>
    rcases y with _ | y <;> obtain ⟨a, b, h⟩ := h <;> simp only [List.flatMap_cons, T, sigma, List.flatMap_nil, List.cons_append, List.nil_append, G] <;>
      and_intros <;> first | nlinarith | (convert g h using 1; grind)

lemma J (k) : G 0 (W k) := by
  induction k with
  | zero => have := S; simp [iter, sigma, G] <;> grind
  | succ k h => simpa [I] using F h

lemma H {e w n} (h : G e w) (l : n < w.length) : G (e + ((1 + √5) / 2) * (w.take n).countP (· ≠ 0) - n) [w[n]] := by
  induction w generalizing e n with
  | nil => simp at l
  | cons y w g =>
    rcases n with _ | n <;> rcases y with _ | y
    · simp_all [G]
    · simp_all [G]
    all_goals
      convert g h.2.2 (Nat.lt_of_succ_lt_succ l) using 1 <;> simp
      ring

lemma L (k) : k < (W k).length := by
  suffices ∀ w : List ℕ, 2 * w.length ≤ (w.flatMap T).length by
    induction k with
    | zero => decide
    | succ k h => rw [I]; have := this (W k); omega
  intro w
  induction w with
  | nil => simp
  | cons y w h => rcases y with _ | y <;> simp [T, sigma] at * <;> omega

lemma X {i k} (h : i ≤ k) : W i <+: W k :=
  Nat.rel_of_forall_rel_succ_of_le (r := (· <+: ·)) (f := W) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap T) h

lemma Z {k y} (h : y ∈ W k) : y < 2 := by
  induction k generalizing y with
  | zero => simp [iter, sigma] at h; omega
  | succ k g =>
    rw [I, List.mem_flatMap] at h
    obtain ⟨z, a, h⟩ := h
    rcases z with _ | z <;> simp [T, sigma] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A285083 i = 1

lemma A {n k} (h : n + 1 ≤ k) : A285083 (n + 1) = (W k)[n]'(h.trans (L k).le) := by
  have l := L (n + 1)
  rw [← (X h).getElem (by omega)]
  simp [A285083, show n < (W (n + 1)).length by omega]

lemma C {n k} (h : n ≤ k) : ((W k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have := Z ((W k).getElem_mem (n := n) (by omega))
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    simp [P, *, A h, List.countP_singleton]
    grind

lemma D (n : ℕ) : G (((1 + √5) / 2) * Nat.count P (n + 1) - n) [A285083 (n + 1)] := by
  have := L (n + 1)
  rw [← C n.le_succ, A le_rfl]
  simpa using H (J (n + 1)) (n := n) (by omega)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (4 * h.toFinset.card + 4 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  have g := D n
  have := S
  have : ((1 + √5) / 2) * Nat.count P (n + 1) ≤ n / 2 := by nlinarith
  generalize A285083 (n + 1) = y at g
  rcases y with _ | _ <;> linarith [g.1]

theorem OMA.solution : type_of% @OMA.S_oeis_a285085.main := fun n h => by
  obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' (Nat.nth_mem_of_infinite N (n - 1)).1
  have g := D m
  have c := Nat.count_nth_of_infinite N (n - 1)
  have q := (Nat.nth_mem_of_infinite N (n - 1)).2
  rw [e] at c q
  rw [c, q, Nat.cast_sub h] at g
  rw [a, e]
  obtain ⟨a, b, _⟩ := g
  have := S
  push_cast at *
  constructor <;> linarith
