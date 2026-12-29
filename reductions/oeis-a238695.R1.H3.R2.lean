import OMAReductions.R_oeis_a238695_R1

-- Reduction oeis-a238695.R1.H3.R2 of the decimal normality question
-- Credit: @winsid96

/-!
Let P_N be the product of the first N factors, starting at 0!. Row N
uses only integer division to read its decimal digits. Count overlapping
words starting at the first N fractional positions, including words
that extend past position N. M counts the single digit 1.

The two tests below are together equivalent to normality. They ask for
lower estimates only, and only for words ending in 1.

The product lies between P_N and P_N + 16/N! for N ≥ 3. For fixed word
length and sufficiently large N the scaled floors differ by at most one.
After a carry, all affected finer digits change from 9 to 0. For a word
ending in 1 at most its last occurrence can therefore be lost or gained.

To recover the other words, partition a word by its next digit. At each
level the child ending in 1 has the required lower bound. After m levels
the possible relative deficit is at most (9/10)^m in the limit. Upper
bounds follow by subtracting the nine other children from their parent.
-/

namespace OMA.R_oeis_a238695_R1_H3_R2

open OMA.S_oeis_a238695 Filter Finset

/-- At least one tenth of the first N fractional digits of P_N are 1,
up to an arbitrarily small linear deficit. -/
def H1 : Prop :=
  let a := fun N i : ℕ =>
      ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
        (∏ k ∈ range N, k.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * N ≤ b * (10 * M N) + N

/-- For each history w, the count of w followed by 1 has no persistent
linear deficit relative to the count of 1 scaled by 10 to the length of w. -/
def H2 : Prop :=
  let a := fun N i : ℕ =>
      ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
        (∏ k ∈ range N, k.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
    ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop,
      b * M N ≤ b * (10 ^ k * C (k+1) (Fin.snoc w 1) N) + N

section

theorem product_envelope (p : ℕ → ℝ) (hp : p = (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ)))) :
    Monotone p ∧ (∀ n, 0 ≤ p n) ∧
      ∀ n m : ℕ, 3 ≤ n → n ≤ m →
        p m * (1 + 2 / (m.factorial : ℝ)) ≤ p n * (1 + 2 / (n.factorial : ℝ)) := by
  have hs (n : ℕ) : p (n+1) = p n * (1 + 1 / (n.factorial : ℝ)) := by
    rw [hp]
    exact prod_range_succ _ _
  have hn (n : ℕ) : 0 ≤ p n := by
    rw [hp]
    exact prod_nonneg fun _ _ => by positivity
  have hm : Monotone p := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hs]
    exact le_mul_of_one_le_right (hn n) (by simp only [le_add_iff_nonneg_right]; positivity)
  refine ⟨hm, hn, ?_⟩
  intro n m h3 hnm
  induction m, hnm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [hs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (hn m)
    have hf : (1 : ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
    have hu : 1 / (m.factorial : ℝ) ≤ 1 := by
      exact (div_le_iff₀ (by linarith : 0 < (m.factorial : ℝ))).mpr (by linarith)
    have hv : 0 ≤ 2 / ((m+1).factorial : ℝ) := by positivity
    have hstep : 2 * (2 / ((m+1).factorial : ℝ)) ≤ 1 / (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hmf : 0 < (m.factorial : ℝ) := by linarith
      have hmt : (3 : ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
      field_simp
      nlinarith
    rw [show 2 / (m.factorial : ℝ) = 2 * (1 / (m.factorial : ℝ)) by ring]
    linarith [mul_le_mul_of_nonneg_right hu hv]

theorem product_bound (p : ℕ → ℝ) (hp : p = (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ)))) :
    (∀ n, p n ≤ 8) ∧
    (∀ m n : ℕ, 3 ≤ n → n ≤ m → p m ≤ p n + 16 / (n.factorial : ℝ)) := by
  obtain ⟨hm, hn, he⟩ := product_envelope p hp
  have h3 : p 3 = 6 := by
    rw [hp]
    norm_num [prod_range_succ, Nat.factorial]
  have aux (m : ℕ) : p m ≤ p m * (1 + 2 / (m.factorial : ℝ)) :=
    le_mul_of_one_le_right (hn m) (by simp only [le_add_iff_nonneg_right]; positivity)
  have hb (n : ℕ) : p n ≤ 8 := by
    rcases le_total n 3 with h|h
    · exact (hm h).trans (by linarith)
    · refine (aux n).trans ((he 3 n le_rfl h).trans ?_)
      rw [h3]
      norm_num [Nat.factorial]
  refine ⟨hb, ?_⟩
  intro m n h hnm
  refine (aux m).trans ((he n m h hnm).trans ?_)
  rw [mul_add, mul_one, ← mul_div_assoc]
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith [hb n]) (by positivity)) _

theorem product_exists : ∃ c : ℝ, Tendsto (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))) atTop (nhds c) := by
  let p := (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ)))
  have hb : BddAbove (Set.range p) := by
    refine ⟨8, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (product_bound p rfl).1 n
  exact ⟨_, tendsto_atTop_ciSup (product_envelope p rfl).1 hb⟩

end

section

/-- A carry at a coarser position, with finer floors at most one apart,
forces the finer digits to be 9 and 0. -/
theorem carry {x y : ℝ} {i j : ℕ} (h : i < j)
    (hc : ⌊x * 10 ^ (i+1)⌋ < ⌊y * 10 ^ (i+1)⌋)
    (hf : ⌊y * 10 ^ (j+1)⌋ ≤ ⌊x * 10 ^ (j+1)⌋ + 1) :
    digit x j = 9 ∧ digit y j = 0 := by
  let u := ⌊y * 10 ^ (i+1)⌋
  let D := (10 : ℤ) ^ (j-i)
  have hd : 10 ∣ D := dvd_pow_self _ (by omega)
  have hx : x * 10 ^ (i+1) < (u : ℝ) := Int.floor_lt.mp hc
  have hy : (u : ℝ) ≤ y * 10 ^ (i+1) := Int.floor_le _
  have hi : ⌊x * 10 ^ (j+1)⌋ < u * D := by
    rw [Int.floor_lt, Int.cast_mul]
    dsimp [D]
    push_cast
    rw [show j+1 = (i+1)+(j-i) by omega, pow_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right hx (by positivity)
  have hj : u * D ≤ ⌊y * 10 ^ (j+1)⌋ := by
    rw [Int.le_floor, Int.cast_mul]
    dsimp [D]
    push_cast
    rw [show j+1 = (i+1)+(j-i) by omega, pow_add, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (by positivity)
  have hu : 10 ∣ u * D := dvd_mul_of_dvd_right hd _
  unfold digit
  omega

lemma floor_gap {x y : ℝ} {m j : ℕ} (h : j < m)
    (hle : x ≤ y) (hsmall : (y-x) * 10 ^ m < 1) :
    ⌊y * 10 ^ (j+1)⌋ ≤ ⌊x * 10 ^ (j+1)⌋ + 1 := by
  have hp : (10 : ℝ) ^ (j+1) ≤ 10 ^ m :=
    pow_le_pow_right₀ (by norm_num) h
  have he := (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hle)).trans_lt hsmall
  rw [Int.floor_le_iff, Int.cast_add, Int.cast_one]
  linarith [Int.lt_floor_add_one (x * 10 ^ (j+1))]

lemma card_near {s t : Finset ℕ} (h : ∀ i ∈ s, ∀ j ∈ s, i < j → i ∈ t) :
    s.card ≤ t.card + 1 := by
  by_cases hne : s.Nonempty
  · have sub : s.erase (s.max' hne) ⊆ t := by
      intro i hi
      obtain ⟨hne', hi⟩ := mem_erase.mp hi
      exact h i hi _ (max'_mem s hne) (lt_of_le_of_ne (le_max' s i hi) hne')
    have := card_le_card sub
    rw [card_erase_of_mem (max'_mem s hne)] at this
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp hne]

end

section

theorem precision (p : ℕ → ℝ) (hp : p = (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))))
    {c : ℝ} (hc : Tendsto p atTop (nhds c)) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, p N ≤ c ∧ (c - p N) * 10 ^ (N+k+1) < 1 := by
  have ht : Tendsto (fun N : ℕ => 16 * (10 : ℝ) ^ (k+1) *
      (10 ^ N / (N.factorial : ℝ))) atTop (nhds 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop (10 : ℝ)).const_mul
      (16 * (10 : ℝ) ^ (k+1))
  filter_upwards [eventually_ge_atTop 3, ht.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))]
    with N hn hsmall
  have h₁ : p N ≤ c := ge_of_tendsto hc (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (product_envelope p hp).1 hm)
  have h₂ : c ≤ p N + 16 / (N.factorial : ℝ) := le_of_tendsto hc (by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (product_bound p hp).2 m N hn hm)
  refine ⟨h₁, ?_⟩
  calc
    _ ≤ 16 / (N.factorial : ℝ) * 10 ^ (N+k+1) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 16 * (10 : ℝ) ^ (k+1) * (10 ^ N / (N.factorial : ℝ)) := by
      rw [Nat.add_assoc, pow_add]
      ring
    _ < 1 := hsmall

theorem marker_counts {x y : ℝ} {N k : ℕ} (hle : x ≤ y)
    (hsmall : (y-x) * 10 ^ (N+k+1) < 1)
    (w : Fin (k+1) → ℕ) (hw : w (Fin.last k) = 1) :
    let C := fun z : ℝ => ((range N).filter fun i => ∀ j : Fin (k+1), digit z (i + j.val) = w j).card
    C x ≤ C y + 1 ∧ C y ≤ C x + 1 := by
  have eq (i j : ℕ) (h : i < j) (hj : j < N)
      (hm : digit x (j+k) = 1 ∨ digit y (j+k) = 1) (a : Fin (k+1)) :
      digit x (i+a.val) = digit y (i+a.val) := by
    have hh : ⌊x * 10 ^ (i+a.val+1)⌋ ≤ ⌊y * 10 ^ (i+a.val+1)⌋ :=
      Int.floor_mono (mul_le_mul_of_nonneg_right hle (by positivity))
    rcases hh.eq_or_lt with he | ht
    · unfold digit
      rw [he]
    · obtain ⟨h₁, h₂⟩ := carry (i := i+a.val) (j := j+k) (by omega) ht
        (floor_gap (by omega) hle hsmall)
      omega
  constructor
  · apply card_near
    intro i hi j hj hij
    obtain ⟨hi, hx⟩ := mem_filter.mp hi
    obtain ⟨hj, hx'⟩ := mem_filter.mp hj
    have hm : digit x (j+k) = 1 := (hx' (Fin.last k)).trans hw
    refine mem_filter.mpr ⟨hi, fun a => ?_⟩
    exact (eq i j hij (mem_range.mp hj) (Or.inl hm) a).symm.trans (hx a)
  · apply card_near
    intro i hi j hj hij
    obtain ⟨hi, hy⟩ := mem_filter.mp hi
    obtain ⟨hj, hy'⟩ := mem_filter.mp hj
    have hm : digit y (j+k) = 1 := (hy' (Fin.last k)).trans hw
    refine mem_filter.mpr ⟨hi, fun a => ?_⟩
    exact (eq i j hij (mem_range.mp hj) (Or.inr hm) a).trans (hy a)

theorem marker_error (p : ℕ → ℝ) (hp : p = (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))))
    {c : ℝ} (hc : Tendsto p atTop (nhds c))
    {k : ℕ} (w : Fin (k+1) → ℕ) (hw : w (Fin.last k) = 1)
    (ε : ℝ) (hε : 0 < ε) :
    let D := fun (x : ℝ) (N : ℕ) =>
      ((range N).filter fun i => ∀ j : Fin (k+1), digit x (i + j.val) = w j).card / (N : ℝ)
    ∀ᶠ N : ℕ in atTop, |D (p N) N - D c N| < ε := by
  have ht : Tendsto (fun n : ℕ => 1 / (n : ℝ)) atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  filter_upwards [precision p hp hc k, ht.eventually (gt_mem_nhds hε)] with N h hN
  obtain ⟨h₁, h₂⟩ := marker_counts h.1 h.2 w hw
  let C := fun z : ℝ => ((range N).filter fun i => ∀ j : Fin (k+1), digit z (i + j.val) = w j).card
  have aux (x y : ℝ) (hxy : C x ≤ C y + 1) :
      (C x : ℝ) / N ≤ (C y : ℝ) / N + 1 / N := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hxy) (by positivity)
  change |(C (p N) : ℝ) / N - (C c : ℝ) / N| < ε
  change (1 : ℝ) / N < ε at hN
  rw [abs_lt]
  constructor <;> linarith [aux _ _ h₁, aux _ _ h₂]

end

section

theorem snoc_valid {k : ℕ} {w : Fin k → ℕ} (hw : ∀ j, w j < 10)
    {d : ℕ} (hd : d < 10) :
    ∀ j, Fin.snoc (α := fun _ => ℕ) w d j < 10 := by
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exact ⟨hw, hd⟩

theorem digit_partition (x : ℝ) (k : ℕ) (w : Fin k → ℕ) (N : ℕ) :
    let D := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      (((range N).filter fun i => ∀ j : Fin k, digit x (i + j.val) = w j).card / (N : ℝ))
    D k w N = ∑ d ∈ range 10, D (k+1) (Fin.snoc w d) N := by
  let S := (range N).filter fun i => ∀ j : Fin k, digit x (i + j.val) = w j
  let f := fun i => digit x (i+k)
  have he (d : ℕ) :
      ((range N).filter fun i => ∀ j : Fin (k+1),
        digit x (i + j.val) = Fin.snoc (α := fun _ => ℕ) w d j) = S.filter (fun i => f i = d) := by
    ext i
    simp only [S, f, mem_filter, Fin.forall_fin_succ', Fin.snoc_castSucc,
      Fin.snoc_last, Fin.val_castSucc, Fin.val_last, and_assoc]
  have hf : S.filter (fun i => f i ∈ range 10) = S := by
    apply filter_true_of_mem
    intro i _
    rw [mem_range]
    unfold f digit
    omega
  have hc := sum_card_fiberwise_eq_card_filter S (range 10) f
  rw [hf] at hc
  dsimp only
  simp_rw [he]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, hc]

theorem empty_frequency (x : ℝ) (w : Fin 0 → ℕ) :
    Tendsto (fun N : ℕ => (((range N).filter fun i => ∀ j : Fin 0, digit x (i + j.val) = w j).card / (N : ℝ))) atTop (nhds 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  simp [hn]

end

section

lemma nine_siblings (F : (k : ℕ) → (Fin k → ℕ) → ℕ → ℝ)
    (part : ∀ k (w : Fin k → ℕ) n,
      F k w n = ∑ d ∈ range 10, F (k+1) (Fin.snoc w d) n)
    {k : ℕ} (w : Fin k → ℕ) {d : ℕ} (hd : d < 10) (n : ℕ) (b : ℝ)
    (h : ∀ j ∈ (range 10).erase d, b ≤ F (k+1) (Fin.snoc w j) n) :
    9 * b + F (k+1) (Fin.snoc w d) n ≤ F k w n := by
  have hmem := mem_range.mpr hd
  rw [part k w n, ← sum_erase_add _ _ hmem]
  apply add_le_add_left
  have hsum := sum_le_sum h
  simpa only [sum_const, card_erase_of_mem hmem, card_range, show 10 - 1 = (9:ℕ) by decide,
    nsmul_eq_mul, Nat.cast_ofNat] using hsum

theorem branch_lower (F : (k : ℕ) → (Fin k → ℕ) → ℕ → ℝ)
    (pos : ∀ k w n, 0 ≤ F k w n)
    (part : ∀ k (w : Fin k → ℕ) n,
      F k w n = ∑ d ∈ range 10, F (k+1) (Fin.snoc w d) n)
    (mark : ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1 / 10 ^ (k+1) - ε ≤ F (k+1) (Fin.snoc w 1) n)
    (m k : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < 10) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, 1 / 10 ^ k * (1 - (9/10 : ℝ) ^ m) - ε ≤ F k w n := by
  induction m generalizing k ε with
  | zero =>
    filter_upwards with n
    simp only [pow_zero, sub_self, mul_zero, zero_sub]
    exact le_trans (by linarith) (pos k w n)
  | succ m ih =>
    have hε' : 0 < ε / 10 := by positivity
    have hh : ∀ᶠ n in atTop, ∀ j ∈ (range 10).erase 1,
        1 / 10 ^ (k+1) * (1 - (9/10 : ℝ) ^ m) - ε/10 ≤
          F (k+1) (Fin.snoc w j) n := by
      rw [eventually_all_finset]
      intro j hj
      exact ih _ _ (snoc_valid hw (mem_range.mp (mem_of_mem_erase hj))) _ hε'
    filter_upwards [hh, mark k w hw _ hε'] with n hn ht
    have hb := nine_siblings F part w (by decide : 1 < 10) n _ hn
    rw [pow_succ (9/10 : ℝ)]
    rw [pow_succ, div_mul_eq_div_div] at hb ht
    linarith

theorem all_lower (F : (k : ℕ) → (Fin k → ℕ) → ℕ → ℝ)
    (pos : ∀ k w n, 0 ≤ F k w n)
    (part : ∀ k (w : Fin k → ℕ) n,
      F k w n = ∑ d ∈ range 10, F (k+1) (Fin.snoc w d) n)
    (mark : ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1 / 10 ^ (k+1) - ε ≤ F (k+1) (Fin.snoc w 1) n)
    (k : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < 10) (b : ℝ) (hb : b < 1 / 10 ^ k) :
    ∀ᶠ n in atTop, b < F k w n := by
  let ε : ℝ := (1 / 10 ^ k - b) / 3
  have he : 0 < ε := by dsimp [ε]; linarith
  have hpow : Tendsto (fun m : ℕ => (1 / 10 ^ k : ℝ) * (9/10 : ℝ)^m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num : (9:ℝ)/10 < 1)).const_mul (1/10^k : ℝ)
  obtain ⟨m, hm⟩ := (hpow.eventually (gt_mem_nhds he)).exists
  filter_upwards [branch_lower F pos part mark m k w hw ε he] with n hn
  change (1 / 10 ^ k : ℝ) * (9/10 : ℝ)^m < ε at hm
  dsimp [ε] at hm hn
  linarith

theorem normal_from_marker (F : (k : ℕ) → (Fin k → ℕ) → ℕ → ℝ)
    (pos : ∀ k w n, 0 ≤ F k w n)
    (part : ∀ k (w : Fin k → ℕ) n,
      F k w n = ∑ d ∈ range 10, F (k+1) (Fin.snoc w d) n)
    (mark : ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1 / 10 ^ (k+1) - ε ≤ F (k+1) (Fin.snoc w 1) n)
    (base : ∀ w, Tendsto (F 0 w) atTop (nhds 1))
    (k : ℕ) (w : Fin k → ℕ) (hw : ∀ j, w j < 10) :
    Tendsto (F k w) atTop (nhds (1 / 10 ^ k)) := by
  induction k with
  | zero => simpa using base w
  | succ k ih =>
    apply tendsto_order.mpr
    refine ⟨all_lower F pos part mark _ _ hw, ?_⟩
    intro b hb
    let u := Fin.init w
    let d := w (Fin.last k)
    have hu : ∀ j, u j < 10 := fun j => hw j.castSucc
    have hd : d < 10 := hw _
    have he : Fin.snoc u d = w := Fin.snoc_init_self w
    let δ : ℝ := (b - 1/10^(k+1)) / 11
    have hp : 0 < δ := by dsimp [δ]; linarith
    have hh : ∀ᶠ n in atTop, ∀ j ∈ (range 10).erase d,
        1 / 10 ^ (k+1) - δ ≤ F (k+1) (Fin.snoc u j) n := by
      rw [eventually_all_finset]
      intro j hj
      have hv := snoc_valid hu (mem_range.mp (mem_of_mem_erase hj))
      filter_upwards [all_lower F pos part mark _ _ hv (1/10^(k+1)-δ) (by linarith)] with n hn
      exact hn.le
    have upper : (1:ℝ)/10^k < 1/10^k + δ := by linarith
    filter_upwards [hh, (ih u hu).eventually (gt_mem_nhds upper)] with n hn ht
    have h9 := nine_siblings F part u hd n _ hn
    rw [he] at h9
    have hpw : (1:ℝ) / 10^k = 10 * (1/10^(k+1)) := by
      rw [pow_succ, div_mul_eq_div_div]
      ring
    change F k u n < 1 / 10^k + δ at ht
    dsimp [δ] at h9 ht
    linarith

end

section

theorem product_digit (p : ℕ → ℝ) (hp : p = (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ)))) (N i : ℕ) :
    let a := fun N i : ℕ =>
      ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
        (∏ k ∈ range N, k.factorial)) % 10
    digit (p N) i = a N i := by
  let u := ∏ k ∈ range N, (k.factorial + 1)
  let v := ∏ k ∈ range N, k.factorial
  have hv : p N = (u : ℝ) / (v : ℝ) := by
    rw [hp]
    dsimp only [u, v]
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply prod_congr rfl
    intro k _
    have hf : (k.factorial : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_add, Nat.cast_one, add_div, div_self hf]
  have he : p N * 10 ^ (i+1) = (↑(u * 10 ^ (i+1) : ℕ) : ℝ) / v := by
    rw [hv]
    push_cast
    ring
  unfold digit
  rw [he, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  change (↑(u * 10 ^ (i+1) / v : ℕ) % (10 : ℤ)).toNat = u * 10 ^ (i+1) / v % 10
  omega

theorem tolerance (f g : ℕ → ℕ) :
    (∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * f N ≤ b * g N + N) ↔
    (∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, (f N : ℝ)/N ≤ (g N : ℝ)/N + ε) := by
  have eq (N b : ℕ) (hN : 0 < N) (hb : 0 < b) :
      b * f N ≤ b * g N + N ↔ (f N : ℝ)/N ≤ (g N : ℝ)/N + 1/b := by
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have h : b * f N ≤ b * g N + N ↔
        (b : ℝ) * f N ≤ (b : ℝ) * g N + N := by norm_cast
    rw [h]
    field_simp
  constructor
  · intro h ε hε
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt hε
    filter_upwards [h (b+1) (by omega), eventually_ge_atTop 1] with N hn hN
    have he := (eq N (b+1) hN (by omega)).mp hn
    push_cast at he
    linarith
  · intro h b hb
    filter_upwards [h (1/b) (by positivity), eventually_ge_atTop 1] with N hn hN
    exact (eq N b hN hb).mpr hn

end

section

theorem combine_tests (M C : ℕ → ℕ) (k : ℕ)
    (hm : ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * N ≤ b * (10 * M N) + N)
    (hc : ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * M N ≤ b * (10 ^ k * C N) + N)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N in atTop, 1 / 10 ^ (k+1) - ε ≤ (C N : ℝ) / N := by
  have h₁ := (tolerance (fun n => n) (fun n => 10 * M n)).mp hm (ε / 2) (by positivity)
  have h₂ := (tolerance M (fun n => 10 ^ k * C n)).mp hc (ε / 2) (by positivity)
  filter_upwards [h₁, h₂, eventually_ge_atTop 1] with N ha hb hn
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  push_cast at ha hb
  rw [div_self hN, mul_div_assoc] at ha
  rw [mul_div_assoc] at hb
  have hp : (1 : ℝ) ≤ 10 ^ k := one_le_pow₀ (by norm_num)
  have he := mul_le_mul_of_nonneg_right hp hε.le
  rw [sub_le_iff_le_add, div_le_iff₀ (by positivity), pow_succ]
  linarith

theorem necessary_test (f g : ℕ → ℕ) (a : ℝ)
    (hf : Tendsto (fun n : ℕ => (f n : ℝ) / n) atTop (nhds a))
    (hg : Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (nhds a)) :
    ∀ b : ℕ, 0 < b → ∀ᶠ N in atTop, b * f N ≤ b * g N + N := by
  apply (tolerance f g).mpr
  intro ε hε
  filter_upwards [hf.eventually (gt_mem_nhds (show a < a + ε/2 by linarith)),
    hg.eventually (lt_mem_nhds (show a - ε/2 < a by linarith))] with n hu hl
  linarith

theorem scale_freq (g : ℕ → ℕ) (a : ℕ) (p : ℝ)
    (h : Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (nhds p)) :
    Tendsto (fun n : ℕ => ((↑(a * g n) : ℝ) / n)) atTop (nhds (a * p)) := by
  simpa only [Nat.cast_mul, mul_div_assoc] using h.const_mul (a : ℝ)

end

section

theorem row_error {c : ℝ} (hc : Tendsto (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))) atTop (nhds c))
    {k : ℕ} (w : Fin (k+1) → ℕ) (hw : w (Fin.last k) = 1) (ε : ℝ) (hε : 0 < ε) :
    let a := fun N i : ℕ =>
        ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
          (∏ k ∈ range N, k.factorial)) % 10
    let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
        ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
    ∀ᶠ N in atTop,
      |(C (k+1) w N : ℝ)/N - (((range N).filter fun i => ∀ j : Fin (k+1), digit c (i + j.val) = w j).card / (N : ℝ))| < ε := by
  let p := (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ)))
  filter_upwards [marker_error p rfl hc w hw ε hε] with N hN
  simp_rw [product_digit p rfl] at hN
  exact hN

theorem row_limit {c : ℝ} (hc : Tendsto (fun N : ℕ => ∏ k ∈ range N, (1 + 1 / (k.factorial : ℝ))) atTop (nhds c))
    (normal : NormalBase10 c) {k : ℕ} (w : Fin (k+1) → ℕ)
    (hw : ∀ j, w j < 10) (hl : w (Fin.last k) = 1) :
    let a := fun N i : ℕ =>
        ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
          (∏ k ∈ range N, k.factorial)) % 10
    let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
        ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
    Tendsto (fun N : ℕ => (C (k+1) w N : ℝ)/N) atTop (nhds (1 / 10 ^ (k+1))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hp : 0 < ε/2 := by positivity
  filter_upwards [row_error hc w hl _ hp,
    Metric.tendsto_nhds.mp (normal _ (by omega) w hw) _ hp] with n h₁ h₂
  rw [Real.dist_eq] at h₂ ⊢
  exact (abs_sub_le _ _ _).trans_lt (by
    exact (add_lt_add h₁ h₂).trans_eq (by ring))

end

theorem converse (h : OMA.R_oeis_a238695_R1.H3) : H1 ∧ H2 := by
  obtain ⟨c, hc⟩ := product_exists
  have normal := h c hc
  let a := fun N i : ℕ =>
      ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
        (∏ k ∈ range N, k.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  have hm : Tendsto (fun N : ℕ => (M N : ℝ) / N) atTop (nhds (1 / 10)) := by
    simpa only [Nat.zero_add, pow_one] using
      row_limit hc normal (k := 0) (fun _ => 1) (by intro; decide) rfl
  constructor
  · apply necessary_test (fun n => n) (fun n => 10 * M n) 1
    · apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop 1] with N hN
      exact (div_self (by positivity : (N : ℝ) ≠ 0)).symm
    · have hu := scale_freq M 10 _ hm
      norm_num at hu ⊢
      exact hu
  · intro k w hw
    let V := C (k+1) (Fin.snoc w 1)
    have hv : Tendsto (fun N : ℕ => (V N : ℝ)/N) atTop (nhds (1/10^(k+1))) :=
      row_limit hc normal _ (snoc_valid hw (by decide : 1 < 10)) (Fin.snoc_last _ _)
    apply necessary_test M (fun n => 10 ^ k * V n) _ hm
    have hu := scale_freq V (10 ^ k) _ hv
    have he : ((↑(10 ^ k : ℕ)) : ℝ) * (1 / 10 ^ (k+1)) = 1 / 10 := by
      push_cast
      rw [pow_succ]
      field_simp
    rw [he] at hu
    exact hu

theorem main : H1 → H2 → OMA.R_oeis_a238695_R1.H3 := by
  intro h₁ h₂ c hc
  let a := fun N i : ℕ =>
      ((∏ k ∈ range N, (k.factorial + 1)) * 10 ^ (i+1) /
        (∏ k ∈ range N, k.factorial)) % 10
  let C := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      ((range N).filter fun i => ∀ j : Fin k, a N (i + j.val) = w j).card
  let M := C 1 (fun _ => 1)
  let F := fun (k : ℕ) (w : Fin k → ℕ) (N : ℕ) =>
      (((range N).filter fun i => ∀ j : Fin k, digit c (i + j.val) = w j).card / (N : ℝ))
  have mark : ∀ k (w : Fin k → ℕ), (∀ j, w j < 10) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        1 / 10 ^ (k+1) - ε ≤ F (k+1) (Fin.snoc w 1) n := by
    intro k w hw ε hε
    have hp : 0 < ε/2 := by positivity
    let v : Fin (k+1) → ℕ := Fin.snoc w 1
    have hv : v (Fin.last k) = 1 := Fin.snoc_last _ _
    filter_upwards [combine_tests M (C (k+1) v) k h₁ (h₂ k w hw) _ hp,
      row_error hc v hv _ hp] with n hl he
    change |(C (k+1) v n : ℝ) / n - F (k+1) v n| < ε / 2 at he
    change 1 / 10 ^ (k+1) - ε ≤ F (k+1) v n
    linarith [(abs_lt.mp he).2]
  intro k _ w hw
  exact normal_from_marker F (by intro i u n; dsimp [F]; positivity)
    (digit_partition c) mark (empty_frequency c) k w hw

end OMA.R_oeis_a238695_R1_H3_R2
