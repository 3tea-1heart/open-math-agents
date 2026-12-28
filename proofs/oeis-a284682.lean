import OMAStatements.S_oeis_a284682

/-!
Shortened proof for OEIS A284682 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`E u = c * #(tracked letter in u) - length u`, with `1 / c` the density, is multiplied by the small eigenvalue when
the substitution is applied (`F`). Every prefix of an iterate is the image of a prefix followed by a short
word, so `E u ^ 2 ≤ K * length u` follows by induction with the inequality of arithmetic and geometric means (`Q`).
So `(c * n - a n) ^ 2` is at most a constant times `a n ^ 1`, and `a n / n` tends to `c`.
-/

open OMA.S_oeis_a284682 Filter Asymptotics

def T (y : ℕ) := (sigma y).flatMap sigma

noncomputable def E (u : List ℕ) : ℝ := (1 + √13) / 2 * u.countP (· ≠ 0) - u.length

lemma I (k) : iter (k + 1) = (iter k).flatMap sigma := by
  simp [iter, Function.iterate_succ_apply']

lemma S : 3.60 < √13 ∧ √13 < 3.61 := by constructor <;> norm_num [Real.lt_sqrt, Real.sqrt_lt']

lemma F (w) : E (w.flatMap T) = (7 - √13) / 2 * E w ∧ 4 * w.length ≤ (w.flatMap T).length := by
  induction w with
  | nil => simp [E]
  | cons y w h => rcases y with _ | y <;> simp [E, T, sigma] at * <;> grind

lemma B {u} (h : u.length ≤ 7) : E u ^ 2 ≤ 28 * u.length := by
  have : (u.countP (· ≠ 0) : ℝ) ≤ u.length := mod_cast u.countP_le_length
  have : (u.length : ℝ) ≤ 7 := mod_cast h
  have := S
  have : E u ^ 2 ≤ (2 * u.length) ^ 2 := sq_le_sq' (by rw [E]; nlinarith) (by rw [E]; nlinarith)
  nlinarith

lemma Q (k) : ∀ u, u <+: iter (2 * k) → E u ^ 2 ≤ 999 * u.length := by
  induction k with
  | zero => exact fun u h => by linarith [B (h.length_le.trans (by decide))]
  | succ k q =>
    rw [show iter (2 * (k + 1)) = (iter (2 * k)).flatMap T by rw [mul_add, I, I, List.flatMap_assoc]; rfl]
    generalize iter (2 * k) = w at *
    induction w using List.reverseRecOn with
    | nil => simp [E]
    | append_singleton w y g =>
      intro u h
      rw [List.flatMap_append, List.flatMap_singleton] at h
      rcases List.prefix_or_prefix_of_prefix h (List.prefix_append ..) with h | ⟨t, rfl⟩
      · exact g (fun u h => q u (h.trans (List.prefix_append ..))) u h
      have := q w (List.prefix_append ..)
      obtain ⟨e, l⟩ := F w
      have := B (((List.prefix_append_right_inj _).1 h).length_le.trans (by rcases y with _ | y <;> simp [T, sigma]))
      have l : 4 * (w.length : ℝ) ≤ (w.flatMap T).length := mod_cast l
      have := S
      have : ((7 - √13) / 2) ^ 2 ≤ 3.6 := by nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 13 by simp)]
      rw [show E (w.flatMap T ++ t) = E (w.flatMap T) + E t by simp [E]; ring, e, List.length_append, Nat.cast_add]
      nlinarith [sq_nonneg ((7 - √13) / 2 * E w / 3 - 3 * E t)]

lemma L (k) : k < (iter k).length := by
  suffices ∃ u, iter k = 1 :: u ∧ k ≤ u.length by grind
  induction k with
  | zero => exact ⟨[], rfl, by simp⟩
  | succ k h =>
    obtain ⟨u, e, h⟩ := h
    refine ⟨0 :: 0 :: 0 :: u.flatMap sigma, by rw [I, e]; rfl, ?_⟩
    have : u.length ≤ (u.flatMap sigma).length := by
      clear * -
      induction u with
      | nil => simp
      | cons y w h => rcases y with _ | y <;> simp [sigma] at * <;> omega
    grind

lemma X {i k} (h : i ≤ k) : iter i <+: iter k :=
  Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap sigma) h

lemma Z {k y} (h : y ∈ iter k) : y < 2 := by
  induction k generalizing y with
  | zero => simp_all [iter]
  | succ k g =>
    rw [I, List.mem_flatMap] at h
    obtain ⟨z, a, h⟩ := h
    rcases z with _ | z <;> simp [sigma] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A284680 i = 1

lemma C {n k} (h : n ≤ k) : ((iter k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have l := L (n + 1)
    have : A284680 (n + 1) = (iter k)[n] := by
      rw [← (X h).getElem (by omega)]
      simp [A284680, show n < (iter (n + 1)).length by omega]
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    have := Z ((iter k).getElem_mem (n := n) (by omega))
    simp [P, *, List.countP_singleton]
    grind

lemma D (n : ℕ) : ((1 + √13) / 2 * Nat.count P (n + 1) - n) ^ 2 ≤ 999 * n := by
  rw [← C (show n ≤ 2 * n by omega)]
  simpa [E, (show n ≤ (iter (2 * n)).length by have := L (2 * n); omega)] using Q n _ (List.take_prefix n _)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (5 * h.toFinset.card + 4000 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  have : (1 + √13) / 2 * Nat.count P (n + 1) ≤ n / 2 := by nlinarith [S.2]
  nlinarith [D n]

theorem OMA.solution : type_of% @OMA.S_oeis_a284682.main := by
  have t : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono N).tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
  have : (fun n : ℕ => (1 + √13) / 2 * n) ~[atTop] fun n => (a n : ℝ) := by
    refine (IsBigO.trans_isLittleO (.of_bound 999 ?_) ((isLittleO_pow_pow_atTop_of_lt one_lt_two).comp_tendsto t)).of_pow two_ne_zero
    filter_upwards [eventually_ge_atTop 1] with n l
    have := D (a n)
    rw [Nat.count_succ, a, Nat.count_nth_of_infinite N, if_pos (Nat.nth_mem_of_infinite N _), Nat.sub_add_cancel l] at this
    simpa [a] using this
  refine (this.symm.div (.refl (u := fun n : ℕ => (n : ℝ)))).symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n h
  simp [field]
