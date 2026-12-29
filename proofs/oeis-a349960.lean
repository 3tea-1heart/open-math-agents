import OMAStatements.S_oeis_a349960

namespace OMA.P_oeis_a349960

open OMA.S_oeis_a349960 Filter Topology

def len (x : ℕ) : ℕ := (Nat.digits 10 x).length

def cat (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cat s n * 10 ^ len (2 * n + s) + (2 * n + s)

lemma cat_even (n : ℕ) : cat 2 n = catEven n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cat, catEven, ih, show 2 * n + 2 = 2 * (n + 1) by omega]; rfl

lemma cat_odd (n : ℕ) : cat 1 n = catOdd n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [cat, catOdd, ih, len]

lemma cat_pos {s n : ℕ} (hs : 0 < s) (hn : 0 < n) : 0 < cat s n := by
  cases n with
  | zero => omega
  | succ n => unfold cat; omega

lemma len_append (x y : ℕ) : len (x * 10 ^ len y + y) = len x + len y := by
  simpa [len, Nat.mul_comm, Nat.add_comm] using
    (congrArg List.length (Nat.digits_append_digits (m := x) (n := y) (b := 10) (by decide))).symm

lemma len_cat (s n : ℕ) : len (cat s (n + 1)) = len (cat s n) + len (2 * n + s) := by
  rw [cat, len_append]

lemma len_pos {x : ℕ} (hx : 0 < x) : 0 < len x := by
  rw [len, Nat.length_digits _ _ (by decide) hx.ne']; omega

lemma len_succ_even {n : ℕ} (hn : 0 < n) : len (2 * n + 1) = len (2 * n) := by
  refine le_antisymm ((Nat.digits_length_le_iff (by decide) _).2 ?_)
    (Nat.length_digits_le_length_digits_succ _ _)
  have h : 2 * n < 10 ^ len (2 * n) := Nat.lt_base_pow_length_digits (by decide)
  obtain ⟨k, hk⟩ : 2 ∣ 10 ^ len (2 * n) :=
    dvd_trans (by decide : 2 ∣ 10) (dvd_pow_self _ (len_pos (by omega)).ne')
  omega

lemma lengths {n : ℕ} (hn : 0 < n) : len (cat 2 n) + 1 = len (cat 1 n) + len (2 * n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; decide
    · rw [len_cat, len_cat, len_succ_even (by omega), show 2 * (n + 1) = 2 * n + 2 by omega]
      have := ih (by omega); omega

noncomputable def dec (x : ℕ) : ℝ := (x : ℝ) / 10 ^ len x

lemma dec_append (x y : ℕ) :
    dec (x * 10 ^ len y + y) = dec x + (y : ℝ) / 10 ^ (len x + len y) := by
  unfold dec; rw [len_append]; push_cast; rw [pow_add]; field_simp

lemma dec_mono (s : ℕ) : Monotone (fun n => dec (cat s n)) :=
  monotone_nat_of_le_succ fun n => by
    rw [cat, dec_append]; exact le_add_of_nonneg_right (by positivity)

lemma dec_upper (s : ℕ) : Antitone (fun n => dec (cat s n) + 1 / 10 ^ len (cat s n)) :=
  antitone_nat_of_succ_le fun n => by
    rw [len_cat, cat, dec_append]
    have hy : ((2 * n + s : ℕ) : ℝ) + 1 ≤ 10 ^ len (2 * n + s) := by
      exact_mod_cast Nat.succ_le_of_lt
        (Nat.lt_base_pow_length_digits (b := 10) (m := 2 * n + s) (by decide))
    have h := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 10 ^ (len (cat s n) + len (2 * n + s)))).2 hy
    have he : (10 : ℝ) ^ len (2 * n + s) / 10 ^ (len (cat s n) + len (2 * n + s)) =
        1 / 10 ^ len (cat s n) := by rw [pow_add]; field_simp
    rw [he, add_div] at h
    linarith

lemma dec_bdd (s : ℕ) : BddAbove (Set.range fun n => dec (cat s n)) :=
  ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (le_add_of_nonneg_right (by positivity)).trans
      ((dec_upper s (Nat.zero_le n)).trans (by simp [dec, cat, len]))⟩

noncomputable def limit (s : ℕ) : ℝ := ⨆ n, dec (cat s n)

lemma dec_limit (s : ℕ) : Tendsto (fun n => dec (cat s n)) atTop (𝓝 (limit s)) :=
  tendsto_atTop_ciSup (dec_mono s) (dec_bdd s)

lemma prefix_interval (s m : ℕ) :
    dec (cat s m) ≤ limit s ∧ limit s ≤ dec (cat s m) + 1 / 10 ^ len (cat s m) := by
  refine ⟨le_ciSup (dec_bdd s) m, ciSup_le fun n => ?_⟩
  rcases le_total n m with h | h
  · exact (dec_mono s h).trans (le_add_of_nonneg_right (by positivity))
  · exact (le_add_of_nonneg_right (by positivity)).trans (dec_upper s h)

lemma limit_bounds :
    0 < limit 1 ∧ (1.81757197277277957 : ℝ) ≤ limit 2 / limit 1 ∧
      limit 2 / limit 1 < 1.81757197277277958 := by
  have pv : cat 1 14 = 13579111315171921232527 ∧ len (cat 1 14) = 23 ∧
      cat 2 14 = 246810121416182022242628 ∧ len (cat 2 14) = 24 := by decide
  obtain ⟨ho, hol, he, hel⟩ := pv
  obtain ⟨ol, ou⟩ := prefix_interval 1 14
  obtain ⟨el, eu⟩ := prefix_interval 2 14
  unfold dec at ol ou el eu
  rw [hol, ho] at ol ou
  rw [hel, he] at el eu
  norm_num at ol ou el eu
  have hp : 0 < limit 1 := by linarith
  exact ⟨hp, (le_div_iff₀ hp).2 (by linarith), (div_lt_iff₀ hp).2 (by linarith)⟩

def width (n : ℕ) : ℕ := len (2 * n) - 1

noncomputable def ratio (n : ℕ) : ℝ := dec (cat 2 n) / dec (cat 1 n)

lemma ratio_limit : Tendsto ratio atTop (𝓝 (limit 2 / limit 1)) :=
  (dec_limit 2).div (dec_limit 1) limit_bounds.1.ne'

lemma real_div_eq {n : ℕ} (hn : 0 < n) :
    (cat 2 n : ℝ) / cat 1 n = ratio n * 10 ^ width n := by
  have h := lengths hn
  have hl := len_pos (show 0 < 2 * n by omega)
  have he : len (cat 2 n) = len (cat 1 n) + width n := by unfold width; omega
  unfold ratio dec
  rw [he, pow_add]
  have hp : (cat 1 n : ℝ) ≠ 0 := by exact_mod_cast (cat_pos (by decide) hn).ne'
  field_simp

lemma floor_bound {n : ℕ} (hn : 0 < n) :
    (f n : ℝ) ≤ ratio n * 10 ^ width n ∧ ratio n * 10 ^ width n < (f n : ℝ) + 1 := by
  rw [← real_div_eq hn, f, ← cat_even, ← cat_odd]
  have hD : 0 < cat 1 n := cat_pos (by decide) hn
  have hp : (0 : ℝ) < cat 1 n := by exact_mod_cast hD
  exact ⟨(le_div_iff₀ hp).2 (by exact_mod_cast Nat.div_mul_le_self (cat 2 n) (cat 1 n)),
    (div_lt_iff₀ hp).2 (by exact_mod_cast (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _))⟩

lemma width_limit : Tendsto (fun n => (10 : ℕ) ^ width n) atTop atTop :=
  tendsto_atTop.2 fun B => by
    filter_upwards [eventually_ge_atTop (5 * B + 1)] with n hn
    have hl := len_pos (show 0 < 2 * n by omega)
    have hb : 2 * n < 10 ^ len (2 * n) := Nat.lt_base_pow_length_digits (by decide)
    rw [show len (2 * n) = width n + 1 by unfold width; omega, pow_succ] at hb
    omega

lemma good_digits : ∀ᶠ n in atTop, (10 : ℕ) ^ width n ≤ f n ∧ len (f n) = width n + 1 := by
  filter_upwards [ratio_limit.eventually (lt_mem_nhds (by linarith [limit_bounds.2.1] : (1 : ℝ) < _)),
    ratio_limit.eventually (gt_mem_nhds (by linarith [limit_bounds.2.2] : _ < (10 : ℝ))),
    eventually_gt_atTop 0] with n lo hi hn
  have hF := floor_bound hn
  have hp : (0 : ℝ) < 10 ^ width n := by positivity
  have hlow : (10 : ℕ) ^ width n ≤ f n := by
    have : ((10 : ℕ) ^ width n : ℝ) < (f n : ℝ) + 1 := by
      push_cast; nlinarith only [lo, hF.2, hp]
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  have hupp : f n < 10 ^ (width n + 1) := by
    have : (f n : ℝ) < ((10 : ℕ) ^ (width n + 1) : ℝ) := by
      push_cast; rw [pow_succ]; nlinarith only [hi, hF.1, hp]
    exact_mod_cast this
  exact ⟨hlow, le_antisymm ((Nat.digits_length_le_iff (by decide) _).2 hupp)
    (Nat.succ_le_of_lt ((Nat.lt_digits_length_iff (by decide) _).2 hlow))⟩

lemma new_infinite : (Set.ofPred IsNew).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  set M := (Finset.range (B + 1)).sup f
  obtain ⟨n, hbig, hn⟩ :=
    ((tendsto_atTop.1 width_limit (M + 1)).and (good_digits.and (eventually_ge_atTop 1))).exists
  have hfn : M + 1 ≤ f n := hbig.trans hn.1.1
  let p j := 1 ≤ j ∧ f j = f n
  have hex : ∃ j, p j := ⟨n, hn.2, rfl⟩
  classical
  have hi := Nat.find_spec hex
  have hle : Nat.find hex ≤ B :=
    hB ⟨hi.1, fun j hj hji he => Nat.find_min hex hji ⟨hj, he.trans hi.2⟩⟩
  have hval : f (Nat.find hex) ≤ M := Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
  omega

end OMA.P_oeis_a349960

open OMA.S_oeis_a349960 OMA.P_oeis_a349960 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a349960.main := by
  refine ⟨limit 2 / limit 1, ?_, limit_bounds.2⟩
  have hscale : Tendsto (fun n => (10 : ℝ) ^ width n) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp width_limit
  have hlow : Tendsto (fun n => ratio n - 1 / 10 ^ width n) atTop (𝓝 (limit 2 / limit 1)) := by
    simpa [one_div, Function.comp_def] using ratio_limit.sub (tendsto_inv_atTop_zero.comp hscale)
  have hnorm : Tendsto (fun n => (f n : ℝ) / 10 ^ (len (f n) - 1)) atTop
      (𝓝 (limit 2 / limit 1)) := by
    refine hlow.squeeze' ratio_limit ?_ ?_
    · filter_upwards [good_digits, eventually_gt_atTop 0] with n hd hn
      have hp : (0 : ℝ) < 10 ^ width n := by positivity
      have h : ratio n ≤ ((f n : ℝ) + 1) / 10 ^ width n := (le_div_iff₀ hp).2 (floor_bound hn).2.le
      rw [add_div] at h
      rw [hd.2, Nat.add_sub_cancel]; linarith
    · filter_upwards [good_digits, eventually_gt_atTop 0] with n hd hn
      rw [hd.2, Nat.add_sub_cancel]
      exact (div_le_iff₀ (by positivity)).2 (floor_bound hn).1
  exact hnorm.comp ((Nat.nth_strictMono new_infinite).tendsto_atTop.comp (tendsto_sub_atTop_nat 1))
