import OMAStatements.S_oeis_a287727

/-!
Shortened proof for OEIS A287727 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`G e w` says that, reading `w` from the running value `e` of `c * #(tracked letter) - length`, the value before each
letter lies in a fixed open interval for that letter. The substitution multiplies the running value by its small
eigenvalue and preserves `G` (`F`), so `G 0` holds for every iterate and the value at the n-th occurrence gives both bounds.
-/

open OMA.S_oeis_a287727

abbrev W (k : ℕ) := (fib k).flatMap phi

def K : ℝ → List ℕ → Prop
  | _, [] => True
  | e, 0 :: w => -0.4 < e ∧ e < 0.3 ∧ K (e + (1/2 - √5 / 10)) w
  | e, _ :: w => 0 < e ∧ e < 0.6 ∧ K (e + (-√5 / 5)) w

def G : ℝ → List ℕ → Prop
  | _, [] => True
  | e, 0 :: w => -1 < e ∧ e < 1 ∧ G (e - 1) w
  | e, _ :: w => -1.1 < e ∧ e < 0.4 ∧ G (e + ((15 - √5) / 10) - 1) w

lemma I (k) : fib (k + 1) = (fib k).flatMap fibSigma := by
  simp [fib, Function.iterate_succ_apply']

lemma S : 2.2360 < √5 ∧ √5 < 2.2361 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

lemma F {e w} (h : K e w) : K ((1/2 - √5 / 2) * e) (w.flatMap fibSigma) ∧ G e (w.flatMap phi) := by
  have := S
  have q := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
  induction w generalizing e with
  | nil => simp [G, K]
  | cons y w g =>
    rcases y with _ | y <;> obtain ⟨a, b, h⟩ := h <;> simp only [List.flatMap_cons, fibSigma, phi, List.cons_append, List.nil_append, G, K] <;>
      and_intros <;> first | nlinarith | (convert (g h).1 using 1; grind) | (convert (g h).2 using 1; grind)

lemma J (k) : K 0 (fib k) := by
  induction k with
  | zero => have := S; simp [fib, K] <;> grind
  | succ k h => simpa [I] using (F h).1

lemma H {e w n} (h : G e w) (l : n < w.length) : G (e + ((15 - √5) / 10) * (w.take n).countP (· ≠ 0) - n) [w[n]] := by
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
  have : ∃ u, fib k = 0 :: u ∧ k ≤ u.length := by
    induction k with
    | zero => exact ⟨[], rfl, by simp⟩
    | succ k h =>
      obtain ⟨u, e, h⟩ := h
      refine ⟨1 :: u.flatMap fibSigma, by rw [I, e]; rfl, ?_⟩
      have : u.length ≤ (u.flatMap fibSigma).length := by
        clear * -
        induction u with
        | nil => simp
        | cons y w h => rcases y with _ | y <;> simp [fibSigma] at * <;> omega
      grind
  have h (w : List ℕ) : w.length ≤ (w.flatMap phi).length := by
    induction w with
    | nil => simp
    | cons y w h => rcases y with _ | y <;> simp [phi] at * <;> omega
  grind [h (fib k)]

lemma X {i k} (h : i ≤ k) : W i <+: W k :=
  (Nat.rel_of_forall_rel_succ_of_le (r := (· <+: ·)) (f := fib) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap fibSigma) h).flatMap phi

lemma Z {k y} (h : y ∈ W k) : y < 2 := by
  obtain ⟨z, a, h⟩ := List.mem_flatMap.1 h
  rcases z with _ | z <;> simp [phi] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A287725 i = 1

lemma A {n k} (h : n + 1 ≤ k) : A287725 (n + 1) = (W k)[n]'(h.trans (L k).le) := by
  have l := L (n + 1)
  rw [← (X h).getElem (by omega)]
  exact List.getD_eq_getElem (W (n + 1)) 0 (by omega)

lemma C {n k} (h : n ≤ k) : ((W k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have := Z ((W k).getElem_mem (n := n) (by omega))
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    simp [P, *, A h, List.countP_singleton]
    grind

lemma D (n : ℕ) : G (((15 - √5) / 10) * Nat.count P (n + 1) - n) [A287725 (n + 1)] := by
  have := L (n + 1)
  rw [← C n.le_succ, A le_rfl]
  simpa using H (w := W (n + 1)) (F (J (n + 1))).2 (n := n) (by omega)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (3 * h.toFinset.card + 7 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  have g := D n
  have := S
  have : ((15 - √5) / 10) * Nat.count P (n + 1) ≤ n / 2 := by nlinarith
  generalize A287725 (n + 1) = y at g
  rcases y with _ | _ <;> linarith [g.1]

theorem OMA.solution : type_of% @OMA.S_oeis_a287727.main := fun n h => by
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
