import OMAStatements.S_oeis_a285532

/-!
Shortened proof for OEIS A285532 (the first proof on main keeps its credit; the idea of using the small eigenvalue
of the substitution is the same).

`E u = c * #(tracked letter in u) - length u`, with `1 / c` the density, is multiplied by the small eigenvalue when
the substitution is applied (`F`). Every prefix of an iterate is the image of a prefix followed by a short
word, so `E u ^ 4 ≤ K * length u ^ 3` follows by induction (`Q`; the second eigenvalue is too large for a square).
So `(c * n - a n) ^ 4` is at most a constant times `a n ^ 3`, and `a n / n` tends to `c`.
-/

open OMA.S_oeis_a285532 Filter Asymptotics

def T (y : ℕ) := (sigma y).flatMap sigma

noncomputable def E (u : List ℕ) : ℝ := 2 * u.countP (· ≠ 0) - u.length

lemma I (k) : iter (k + 1) = (iter k).flatMap T := by
  simp [iter, Function.iterate_succ_apply', List.flatMap_assoc]; rfl

lemma F (w) : E (w.flatMap T) = 4 * E w ∧ 8 * w.length ≤ (w.flatMap T).length := by
  induction w with
  | nil => simp [E]
  | cons y w h => rcases y with _ | y <;> simp [E, T, sigma] at * <;> grind

lemma B {u} (h : u.length ≤ 10) : E u ^ 4 ≤ 10 * u.length ^ 3 := by
  have : (u.countP (· ≠ 0) : ℝ) ≤ u.length := mod_cast u.countP_le_length
  have : (u.length : ℝ) ≤ 10 := mod_cast h
  have : E u ^ 2 ≤ u.length ^ 2 := sq_le_sq' (by rw [E]; linarith) (by rw [E]; linarith)
  nlinarith [pow_le_pow_left₀ (sq_nonneg _) this 2, mul_le_mul_of_nonneg_right ‹_ ≤ (10 : ℝ)› (pow_nonneg (u.length.cast_nonneg (α := ℝ)) 3)]

lemma Q (k) : ∀ u, u <+: iter k → E u ^ 4 ≤ 9999 * u.length ^ 3 := by
  induction k with
  | zero => exact fun u h => by linarith [B (h.length_le.trans (by decide)), pow_nonneg (u.length.cast_nonneg (α := ℝ)) 3]
  | succ k q =>
    rw [I]
    generalize iter k = w at *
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
      have l : 8 * (w.length : ℝ) ≤ (w.flatMap T).length := mod_cast l
      have l := pow_le_pow_left₀ (by positivity) l 3
      have p : (4 * E w + E t) ^ 2 ≤ 6 / 5 * (4 * E w) ^ 2 + 6 * E t ^ 2 := by nlinarith [sq_nonneg (4 * E w - 5 * E t)]
      have p := pow_le_pow_left₀ (sq_nonneg _) p 2
      rw [show E (w.flatMap T ++ t) = E (w.flatMap T) + E t by simp [E]; ring, e, List.length_append, Nat.cast_add]
      have : 0 ≤ ((w.flatMap T).length : ℝ) * t.length * ((w.flatMap T).length + t.length) := by positivity
      nlinarith [sq_nonneg ((4 * E w) ^ 2 - 25 * E t ^ 2), pow_nonneg (t.length.cast_nonneg (α := ℝ)) 3]

lemma L (k) : k < (iter k).length := by
  induction k with
  | zero => decide
  | succ k h => rw [I]; have := (F (iter k)).2; omega

lemma X {i k} (h : i ≤ k) : iter i <+: iter k :=
  Nat.rel_of_forall_rel_succ_of_le (· <+: ·) (fun k => by
    induction k with
    | zero => decide
    | succ k h => simpa only [← I] using h.flatMap T) h

lemma Z {k y} (h : y ∈ iter k) : y < 2 := by
  induction k generalizing y with
  | zero => simp_all [iter]
  | succ k g =>
    rw [I, List.mem_flatMap] at h
    obtain ⟨z, a, h⟩ := h
    rcases z with _ | z <;> simp [T, sigma] at h <;> omega

abbrev P (i : ℕ) := 1 ≤ i ∧ A285530 i = 1

lemma C {n k} (h : n ≤ k) : ((iter k).take n).countP (· ≠ 0) = Nat.count P (n + 1) := by
  induction n with
  | zero => simp [Nat.count_succ]
  | succ n g =>
    have := L k
    have l := L (n + 1)
    have : A285530 (n + 1) = (iter k)[n] := by
      rw [← (X h).getElem (by omega)]
      simp [A285530, show n < (iter (n + 1)).length by omega]
    rw [Nat.count_succ, ← g (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega), List.countP_append]
    have := Z ((iter k).getElem_mem (n := n) (by omega))
    simp [P, *, List.countP_singleton]
    grind

lemma D (n : ℕ) : ((2 : ℝ) * Nat.count P (n + 1) - n) ^ 4 ≤ 9999 * n ^ 3 := by
  rw [← C le_rfl]
  simpa [E, (L n).le] using Q n _ (List.take_prefix n _)

lemma N : (Set.ofPred P).Infinite := fun h => by
  obtain ⟨n, l⟩ := exists_nat_gt (4 * h.toFinset.card + 9 ^ 6 : ℝ)
  have : (Nat.count P (n + 1) : ℝ) ≤ h.toFinset.card := mod_cast Nat.count_le_card h _
  have := pow_le_pow_left₀ (by positivity) (show (n / 2 : ℝ) ≤ -(2 * Nat.count P (n + 1) - n) by linarith) 4
  have : (0 : ℝ) < n ^ 3 := by have : (0 : ℝ) < n := (by positivity : (0 : ℝ) ≤ _).trans_lt l
                               positivity
  nlinarith [D n]

theorem OMA.solution : type_of% @OMA.S_oeis_a285532.main := by
  have t : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp ((Nat.nth_strictMono N).tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
  have : (fun n : ℕ => (2 : ℝ) * n) ~[atTop] fun n => (a n : ℝ) := by
    refine (IsBigO.trans_isLittleO (.of_bound 9999 ?_) ((isLittleO_pow_pow_atTop_of_lt (show 3 < 4 by simp)).comp_tendsto t)).of_pow four_ne_zero
    filter_upwards [eventually_ge_atTop 1] with n l
    have := D (a n)
    rw [Nat.count_succ, a, Nat.count_nth_of_infinite N, if_pos (Nat.nth_mem_of_infinite N _), Nat.sub_add_cancel l] at this
    simpa [a, (show Even 4 by decide).pow_abs] using this
  refine (this.symm.div (.refl (u := fun n : ℕ => (n : ℝ)))).symm.tendsto_nhds (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n h
  simp [field]
