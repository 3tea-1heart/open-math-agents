import OMAReductions.R_oeis_a035313_R1

-- Reduction oeis-a035313.R1.H2.R1 of step oeis-a035313.R1.H2
-- Credit: @czm111111
-- Sources: https://oeis.org/A035313 and https://oeis.org/A035312
-- Uses the diagonal growth and collision theorems of Zorach in PR #34423.

/-!
# Localizing collisions in the Zorach triangle

Index cells by (k,i) where k is the column and k+i is the row.
Thus i measures distance from the right edge. Here are two useful facts.

* In any fixed strip near the edge, a sufficiently late trial entry
  can collide only with an old entry in **the same column**. Adjacent
  columns in this strip are separated on an exponential scale.
* After division by 2^k the entries satisfy an averaging recurrence.
  A weighted sum of squares controls every order of forward difference
  in k. In particular the twelfth difference is O((k+1)⁻³).

H1 is a real analysis question about separation in such an array.
It does not involve the greedy rule. H2 asks for bounded gaps between
rows free of interior collisions, ignoring a fixed strip at each end
and allowing the trial number to have been used already.
-/

namespace OMA.R_oeis_a035313_R1_H2_R1

open OMA.S_oeis_a035313 Zorach Filter Topology Finset

/-- Find arbitrarily late finite windows of separation in a smooth
averaging array with unbounded first column in the lag coordinate. -/
def H1 : Prop :=
  ∀ u : ℕ → ℕ → ℝ, (∀ n i, 2 * u (n+1) i = u n i + u n (i+1)) →
    Tendsto (fun n => u n 0) atTop atTop →
    (∀ n : ℕ, |u n 0| ≤ ((n:ℝ)+2)^3) →
    (∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^3 *
      |((fwdDiff 1)^[12] (fun t => u t 0)) n| ≤ C) →
    ∀ R N : ℕ, ∃ M ≥ N, ∀ k : ℕ, M ≤ k → k ≤ M+R →
      ∀ i j : ℕ, i < j → j ≤ R → 1 < ((k:ℝ)+1)^2 * |u k j - u k i|

/-- Interior test. A fixed number of columns at both ends are discarded. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∃ B W L N : ℕ, ∀ t ≥ N, ∃ n ≥ t, n ≤ t+L ∧
    (m ∈ (state n).1 ∨ ∀ k : ℕ, B < k → k+W ≤ n →
      (nextRow (state n).2 m).getD k 0 ∉ (state n).1)

/-- Pascal summation for functions on the levels of a Boolean cube. -/
private lemma pascal (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ range (n+1+1), ((n+1).choose d : ℝ) * f d) =
      ∑ d ∈ range (n+1), (n.choose d : ℝ) * (f d + f (d+1)) := by
  rw [sum_range_succ']
  simp_rw [Nat.choose_succ_succ', Nat.cast_add, add_mul, mul_add]
  rw [sum_add_distrib, sum_add_distrib]
  have e : (∑ d ∈ range (n+1), (n.choose (d+1) : ℝ) * f (d+1)) + f 0 =
      ∑ d ∈ range (n+1), (n.choose d : ℝ) * f d := by
    have e' := sum_range_succ' (fun d => (n.choose d : ℝ) * f d) (n+1)
    rw [sum_range_succ] at e'
    simpa using e'.symm
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul]
  linarith

/-- At a node of the averaging recurrence, the squared mean and the
squared half-difference add to the mean of the two squares.
Staggering the time coordinate by d makes Pascal's identity exact. -/
theorem energy (u : ℕ → ℕ → ℝ)
    (step : ∀ n i, 2 * u (n+1) i = u n i + u n (i+1))
    (init : ∀ i : ℕ, |u 0 i| ≤ ((i:ℝ)+2)^3) (n i : ℕ) :
    (∑ d ∈ range (n+1), (n.choose d : ℝ) *
      (((fwdDiff 1)^[d] (fun t => u t i)) (n-d))^2) ≤ ((n:ℝ) + i + 2)^6 := by
  let D := fun (d n i : ℕ) => ((fwdDiff 1)^[d] (fun t => u t i)) n
  have inc (d n i : ℕ) : D (d+1) n i = D d (n+1) i - D d n i := by
    simp only [D, Function.iterate_succ_apply']
    rfl
  have avg (d n i : ℕ) : 2 * D d (n+1) i = D d n i + D d n (i+1) := by
    induction d generalizing n i with
    | zero => exact step n i
    | succ d ih =>
      rw [inc, inc, inc]
      linarith [ih n i, ih (n+1) i]
  change (∑ d ∈ range (n+1), (n.choose d : ℝ) * (D d (n-d) i)^2) ≤ _
  induction n generalizing i with
  | zero =>
    have h := pow_le_pow_left₀ (abs_nonneg _) (init i) 2
    simpa [D, sq_abs, ← pow_mul] using h
  | succ n ih =>
    rw [pascal n (fun d => (D d (n+1-d) i)^2)]
    calc
      _ = ∑ d ∈ range (n+1), ((n.choose d : ℝ) * (D d (n-d) i)^2 +
          (n.choose d : ℝ) * (D d (n-d) (i+1))^2) / 2 := by
        apply sum_congr rfl
        intro d hd
        have le := mem_range.mp hd
        rw [show n+1-d = n-d+1 by omega, Nat.add_sub_add_right, inc]
        have he : D d (n-d) (i+1) = 2*D d (n-d+1) i - D d (n-d) i := by
          linarith [avg d (n-d) i]
        rw [he]
        ring
      _ ≤ _ := by
        rw [← sum_div, sum_add_distrib]
        have h := ih (i+1)
        push_cast at h ⊢
        have h' := (ih i).trans (pow_le_pow_left₀ (by positivity)
          (show (n:ℝ)+i+2 ≤ (n:ℝ)+1+i+2 by linarith) 6)
        linarith

/-- Only the d-th summand at time n+d is needed. -/
theorem smooth (u : ℕ → ℕ → ℝ)
    (step : ∀ n i, 2 * u (n+1) i = u n i + u n (i+1))
    (init : ∀ i : ℕ, |u 0 i| ≤ ((i:ℝ)+2)^3) (d n : ℕ) :
    ((n:ℝ)+1)^d * (((fwdDiff 1)^[d] (fun t => u t 0)) n)^2 ≤
      (d.factorial:ℝ) * ((n:ℝ)+d+2)^6 := by
  have h := energy u step init (n+d) 0
  have hterm := le_trans
    (single_le_sum (f := fun j => ((n+d).choose j : ℝ) *
      (((fwdDiff 1)^[j] (fun t => u t 0)) (n+d-j))^2)
      (fun _ _ => by positivity) (mem_range.mpr (show d < n+d+1 by omega))) h
  rw [Nat.add_sub_cancel] at hterm
  push_cast at hterm
  simp only [add_zero] at hterm
  have lower : ((n:ℝ)+1)^d ≤ (d.factorial:ℝ) * (n+d).choose d := by
    have h' := Nat.pow_sub_le_descFactorial (n+d) d
    rw [show n+d+1-d = n+1 by omega, Nat.descFactorial_eq_factorial_mul_choose] at h'
    exact_mod_cast h'
  refine le_trans (mul_le_mul_of_nonneg_right lower (sq_nonneg _)) ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hterm (by positivity)

private lemma decay {x z b : ℝ} (hx : 0 ≤ x) (hb : 1 ≤ b)
    (h : (x+1)^12 * z^2 ≤ b * (x+12+2)^6) :
    (x+1)^3 * |z| ≤ b * 14^3 := by
  have hb' : 0 ≤ b := by linarith
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  apply le_of_mul_le_mul_left _ (show 0 < (x+1)^6 by positivity)
  calc
    _ = (x+1)^12 * z^2 := by rw [mul_pow, sq_abs]; ring
    _ ≤ b * (x+12+2)^6 := h
    _ ≤ b^2 * (14 * (x+1))^6 := by
      have h' : b ≤ b^2 := by nlinarith
      gcongr
      linarith
    _ = _ := by ring

private lemma twelfth (u : ℕ → ℕ → ℝ)
    (step : ∀ n i, 2 * u (n+1) i = u n i + u n (i+1))
    (init : ∀ i : ℕ, |u 0 i| ≤ ((i:ℝ)+2)^3) :
    ∃ C : ℝ, ∀ n : ℕ, ((n:ℝ)+1)^3 * |((fwdDiff 1)^[12] (fun t => u t 0)) n| ≤ C := by
  refine ⟨(Nat.factorial 12:ℝ) * 14^3, fun n => ?_⟩
  refine decay (by positivity) (by exact_mod_cast (show 1 ≤ Nat.factorial 12 from Nat.factorial_pos 12)) ?_
  simpa only [Nat.cast_ofNat] using smooth u step init 12 n

variable {T : ℕ → ℕ → ℝ}

private lemma positive_diag (n : ℕ) : (0:ℝ) < a n := by
  have mem : (state n).2.getD n 0 ∈ (state n).2 := by
    rw [List.getD_eq_getElem _ _ (show n < (state n).2.length by rw [row_length]; omega)]
    exact List.getElem_mem _
  have eq : a n = (state n).2.getD n 0 := by
    simp [a, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, row_length,
      List.getD_eq_getElem?_getD]
  rw [eq]
  exact_mod_cast row_pos _ _ mem

/-- Each fixed lag is asymptotic to the diagonal in the same column.
The induction uses the already proved ratio limit, not a conjectured
asymptotic formula for the row starts. -/
private lemma strip (recT : ∀ n i, T (n+1) i = T n i + T n (i+1))
    (diag : ∀ n, T n 0 = a n) (i : ℕ) :
    Tendsto (fun n => T n i / a n) atTop (𝓝 1) := by
  induction i with
  | zero =>
    simp only [diag, div_self (positive_diag _).ne']
    exact tendsto_const_nhds
  | succ i ih =>
    have h := ((ih.comp (tendsto_add_atTop_nat 1)).mul ratio).sub ih
    rw [show (1:ℝ)*2-1 = 1 by norm_num] at h
    apply h.congr'
    filter_upwards with n
    dsimp only [Function.comp_apply]
    have hn := (positive_diag n).ne'
    have hn' := (positive_diag (n+1)).ne'
    rw [recT]
    field_simp
    ring

/-- In any fixed strip all the cells of column n+1 exceed all those
of column n by more than 2^(n+1), once n is large enough. -/
private lemma gaps (recT : ∀ n i, T (n+1) i = T n i + T n (i+1))
    (diag : ∀ n, T n 0 = a n) (R : ℕ) :
    ∀ᶠ n in atTop, ∀ i ≤ R, ∀ j ≤ R, T n i + 2^(n+1) < T (n+1) j := by
  apply (eventually_all_finite (Set.finite_Iic R)).mpr
  intro i _
  apply (eventually_all_finite (Set.finite_Iic R)).mpr
  intro j _
  have h := ((strip recT diag j).add (strip recT diag (j+1))).sub (strip recT diag i)
  filter_upwards [h.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1+1-1 by norm_num)),
    diagonal_normalized_unbounded.eventually (eventually_gt_atTop 4)] with n hn hn'
  rw [← add_div, ← sub_div, lt_div_iff₀ (positive_diag n)] at hn
  rw [lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)] at hn'
  rw [recT, pow_succ]
  linarith

/-- Separate all unequal columns from a late one, even if the other
column itself is small. -/
private lemma distant (recT : ∀ n i, T (n+1) i = T n i + T n (i+1))
    (diag : ∀ n, T n 0 = a n) (pos : ∀ n i, 0 ≤ T n i) (R : ℕ) :
    ∀ᶠ k in atTop, ∀ i ≤ R, ∀ j ≤ R, ∀ l : ℕ, l ≠ k →
      2^k < |T k i - T l j| := by
  have mono (i) : Monotone (fun k => T k i) := by
    apply monotone_nat_of_le_succ
    intro k
    rw [recT]
    exact le_add_of_nonneg_right (pos _ _)
  obtain ⟨N, h⟩ := eventually_atTop.1 (gaps recT diag R)
  filter_upwards [eventually_ge_atTop (N+1)] with k hk
  intro i hi j hj l hl
  rcases lt_or_gt_of_ne hl with hl | hl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hh := h k (by omega) j hj i hi
    have hm : T l j ≤ T k j := mono j (by omega)
    exact lt_of_lt_of_le (by linarith : (2:ℝ)^(k+1) < T (k+1) i - T l j)
      (le_abs_self _)
  · have hh := h k (by omega) i hi j hj
    have hm : T (k+1) j ≤ T l j := mono j hl
    rw [pow_succ] at hh
    have hp : (0:ℝ) < 2^k := by positivity
    exact lt_of_lt_of_le (by linarith : (2:ℝ)^k < -(T k i - T l j)) (neg_le_abs _)

/-- Changing the first entry of a trial row translates the whole row. -/
private lemma translate (l : List ℕ) (m b k : ℕ) (hk : k ≤ l.length) :
    (nextRow l m).getD k 0 + b = (nextRow l b).getD k 0 + m := by
  induction l generalizing k m b with
  | nil =>
    have : k = 0 := by simpa using hk
    subst k
    exact Nat.add_comm _ _
  | cons a l ih =>
    cases k with
    | zero => simp [nextRow, List.scanl_cons, Nat.add_comm]
    | succ k =>
      have h := ih (m+a) (b+a) k (by simpa using hk)
      simp only [nextRow, List.scanl_cons, List.getD_eq_getElem?_getD, List.getElem?_cons_succ] at h ⊢
      omega

private lemma small_poly (m R : ℕ) :
    ∀ᶠ k : ℕ in atTop, ((k:ℝ)+1)^2 * (((k:ℝ)+R+2)^3 + m) < 2^k := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 5 (show (1:ℝ) < 2 by norm_num)
  filter_upwards [eventually_ge_atTop (R+2), eventually_ge_atTop m,
    h.eventually (gt_mem_nhds (show (0:ℝ) < 1/36 by norm_num))] with k hk hm he
  have hr : (R:ℝ)+2 ≤ k := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ k := by exact_mod_cast hm
  have h1 : 1 ≤ (k:ℝ) := by linarith
  have h3 : (m:ℝ) ≤ (k:ℝ)^3 :=
    hm'.trans (by simpa using pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide))
  rw [div_lt_iff₀ (by positivity : 0 < (2:ℝ)^k)] at he
  calc
    _ ≤ (2*(k:ℝ))^2 * ((2*(k:ℝ))^3 + (k:ℝ)^3) := by
      gcongr <;> linarith
    _ = 36*(k:ℝ)^5 := by ring
    _ < _ := by linarith

/-- A collision forces the true cells to differ only by the discrepancy
between the true initial term and m. -/
private lemma error_bound
    (hT : ∀ k i : ℕ, T k i = ((state (k+i)).2.getD k 0 : ℝ))
    {n k i s j m R : ℕ} (hn : n+1 = k+i) (hi : i ≤ R) (hk : k ≤ n)
    (hj : j ≤ s)
    (he : (nextRow (state n).2 m).getD k 0 = (state s).2.getD j 0) :
    |T k i - T j (s-j)| ≤ ((k:ℝ)+R+2)^3 + m := by
  let b := (state (n+1)).2.headD 0
  have shift := translate (state n).2 m b k (by rw [row_length]; omega)
  rw [he] at shift
  have old : nextRow (state n).2 b = (state (n+1)).2 := (row_from_start n).symm
  rw [old] at shift
  have eq : ((state s).2.getD j 0:ℝ) + b =
      ((state (n+1)).2.getD k 0:ℝ) + m := by exact_mod_cast shift
  have bound : (b:ℝ) ≤ ((k:ℝ)+R+2)^3 := by
    have b' : b ≤ (k+R+2)^3 := (start_bound (n+1)).trans
      (Nat.pow_le_pow_left (by omega) _)
    exact_mod_cast b'
  rw [hT, hT, ← hn, Nat.add_sub_of_le hj]
  exact abs_le.mpr ⟨by linarith [(Nat.cast_nonneg (α:=ℝ) b)],
    by linarith [(Nat.cast_nonneg (α:=ℝ) m)]⟩

/-- At any fixed distance from the right edge, a late collision must
come from the same column. The quantitative estimate is retained for
that remaining case. -/
theorem locate (m R : ℕ) (hm : 0 < m)
    (hT : ∀ k i : ℕ, T k i = ((state (k+i)).2.getD k 0 : ℝ))
    (recT : ∀ k i, T (k+1) i = T k i + T k (i+1))
    (diag : ∀ n, T n 0 = a n) :
    ∀ᶠ k in atTop, ∀ n i : ℕ, n+1 = k+i → i ≤ R → k ≤ n →
      (nextRow (state n).2 m).getD k 0 ∈ (state n).1 →
      ∃ p < i, ((k:ℝ)+1)^2 * |T k i / 2^k - T k p / 2^k| < 1 := by
  have pos : ∀ k i, 0 ≤ T k i := by intro k i; rw [hT]; positivity
  filter_upwards [eventually_gt_atTop 0, small_poly m R, distant recT diag pos R]
    with k hk hpoly hdist
  intro n i hn hi hb h
  obtain ⟨s, hs, hold⟩ := used_to_row_le h
  obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp hold
  have hjs : j ≤ s := by rw [row_length] at hj; omega
  have hit : (nextRow (state n).2 m).getD k 0 = (state s).2.getD j 0 := by
    rw [List.getD_eq_getElem _ _ hj]
    exact he.symm
  have cone := collision_cone hm hs hjs hk (by omega) hit
  have hp : s-j < i := by omega
  have small : ((k:ℝ)+1)^2 * |T k i - T j (s-j)| < 2^k :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (error_bound hT hn hi hb hjs hit) (sq_nonneg _)) hpoly
  have hjk : j = k := by
    by_contra hne
    have gap := hdist i hi (s-j) (by omega) j hne
    have sq : (1:ℝ) ≤ ((k:ℝ)+1)^2 := by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)]
    exact gap.not_ge (le_trans (le_mul_of_one_le_left (abs_nonneg _) sq) small.le)
  subst j
  refine ⟨s-k, hp, ?_⟩
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^k), ← mul_div_assoc,
    div_lt_iff₀ (by positivity : (0:ℝ) < 2^k), one_mul]
  exact small

/-- Arbitrarily late runs of any given length with no collisions in
a prescribed right strip, conditional only on the analytic hypothesis. -/
theorem clear_strip (sep : H1) (m : ℕ) (hm : 0 < m) (W L N : ℕ) :
    ∃ t ≥ N, ∀ n ≥ t, n ≤ t+L → ∀ k : ℕ, n < k+W → k ≤ n →
      (nextRow (state n).2 m).getD k 0 ∉ (state n).1 := by
  let T := fun k i : ℕ => ((state (k+i)).2.getD k 0 : ℝ)
  have recT (k i) : T (k+1) i = T k i + T k (i+1) := by
    dsimp [T]
    rw [show k+1+i=k+i+1 by omega, row_add (show k ≤ k+i by omega),
      Nat.cast_add, Nat.add_assoc]
    exact add_comm _ _
  have diag (k) : T k 0 = a k := by
    simp [T, a, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, row_length,
      List.getD_eq_getElem?_getD]
  let u := fun k i => T k i / 2^k
  have step (k i) : 2 * u (k+1) i = u k i + u k (i+1) := by
    dsimp [u]
    rw [recT, pow_succ]
    ring
  have init (i) : |u 0 i| ≤ ((i:ℝ)+2)^3 := by
    simp only [u, T, pow_zero, div_one, Nat.zero_add, List.getD_eq_getElem?_getD,
      ← List.head?_eq_getElem?, ← List.headD_eq_head?_getD,
      abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _)]
    exact_mod_cast start_bound i
  have big : Tendsto (fun k => u k 0) atTop atTop := by
    simp only [u, diag]
    exact diagonal_normalized_unbounded
  have ub (k : ℕ) : |u k 0| ≤ ((k:ℝ)+2)^3 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs, ← pow_mul]
    simpa using smooth u step init 0 k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (locate m W hm (T := T) (fun _ _ => rfl) recT diag)
  obtain ⟨M, ge, good⟩ := sep u step big ub (twelfth u step init) (W+L) (max K N)
  refine ⟨M+W, by omega, ?_⟩
  intro n hn hle k hk hb hit
  have hw : n+1-k ≤ W := by omega
  obtain ⟨p, hp, close⟩ := hK k (by omega) n (n+1-k) (by omega) hw hb hit
  exact close.not_ge (good k (by omega) (by omega) p _ hp (by omega)).le

theorem main : H1 → H2 → OMA.R_oeis_a035313_R1.H2 := by
  intro sep bulk m hm
  obtain ⟨B, W, L, N, hb⟩ := bulk m hm
  refine ⟨B, ?_⟩
  intro K
  obtain ⟨t, ht, clean⟩ := clear_strip sep m hm W L (max N K)
  obtain ⟨n, hn, hn', h⟩ := hb t (by omega)
  refine ⟨n, by omega, ?_⟩
  rcases h with done | middle
  · exact Or.inl done
  right
  intro k hk hkn
  rcases le_or_gt (k+W) n with h | h
  · exact middle k hk h
  exact clean n hn hn' k h hkn

end OMA.R_oeis_a035313_R1_H2_R1
