import OMAStatements.S_oeis_a282577

-- The two-step grid argument follows the Rule 553 description in A282579.

open OMA.S_oeis_a282577 PowerSeries

private def cell (code : ℕ) : ℕ → ℤ → ℤ → Bool
  | 0 => fun i j => decide (i = 0 ∧ j = 0)
  | t + 1 => fun i j => code.testBit ((cell code t i j).toNat + 2 * ((cell code t (i + 1) j).toNat +
      (cell code t (i - 1) j).toNat + (cell code t i (j + 1)).toNat + (cell code t i (j - 1)).toNat))

private theorem state_eq_cell (t : ℕ) (x y : ℤ) :
    state t (x, y) = cell 553 t x y := by
  induction t generalizing x y with
  | zero => simp [state, cell]
  | succ t ih =>
    simp only [state, rule, nbrs, List.countP_cons, List.countP_nil, ih, cell]
    cases cell 553 t x y <;> cases cell 553 t (x + 1) y <;>
      cases cell 553 t (x - 1) y <;> cases cell 553 t x (y + 1) <;>
      cases cell 553 t x (y - 1) <;> rfl


-- The even-even sublattice at odd times follows this simpler rule.
private def U (c a b d e : Bool) : Bool :=
  c && decide (a.toNat+b.toNat+d.toNat+e.toNat ≠ 3)

private def f : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x ≠ 0 ∨ y ≠ 0)
  | m+1, x, y => U (f m x y) (f m (x+1) y) (f m (x-1) y) (f m x (y+1)) (f m x (y-1))

-- Only one parity class can change at a step.
private theorem same (m : ℕ) (x y : ℤ) (h : (x+y)%2 = (m:ℤ)%2) :
    f (m+1) x y = f m x y := by
  induction m generalizing x y with
  | zero =>
    have e (i j : ℤ) (h : (i+j)%2 = 1) : f 0 i j = true := by
      rw [f, decide_eq_true_iff]; omega
    rw [f.eq_2, e (x+1) y (by omega), e (x-1) y (by omega), e x (y+1) (by omega),
      e x (y-1) (by omega)]
    cases f 0 x y <;> rfl
  | succ m ih =>
    rw [f, ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega), f.eq_2]
    simp [U]

private def R (c a b d e : Bool) :=
  (553 : ℕ).testBit (c.toNat + 2*(a.toNat+b.toNat+d.toNat+e.toNat))

private theorem step (t : ℕ) (x y : ℤ) :
    cell 553 (t+1) x y = R (cell 553 t x y) (cell 553 t (x+1) y)
      (cell 553 t (x-1) y) (cell 553 t x (y+1)) (cell 553 t x (y-1)) := rfl

private structure Grid (m : ℕ) : Prop where
  v : ∀ x y, cell 553 (2*m+1) (2*x) (2*y) = f m x y
  h : ∀ x y, cell 553 (2*m+1) (2*x+1) (2*y) = (f m x y && f m (x+1) y)
  k : ∀ x y, cell 553 (2*m+1) (2*x) (2*y+1) = (f m x y && f m x (y+1))
  c : ∀ x y, cell 553 (2*m+1) (2*x+1) (2*y+1) = true

private theorem first (x y : ℤ) :
    cell 553 1 x y = decide (1 < x.natAbs+y.natAbs) := by
  by_cases h : 1 < x.natAbs+y.natAbs
  · have e (i j : ℤ) (hn : 0 < i.natAbs+j.natAbs) : cell 553 0 i j = false := by
      rw [cell,decide_eq_false_iff_not]; omega
    rw [step, e x y (by omega), e (x+1) y (by omega), e (x-1) y (by omega),
      e x (y+1) (by omega), e x (y-1) (by omega), decide_eq_true h]
    rfl
  · obtain rfl|rfl|rfl : x = -1 ∨ x = 0 ∨ x = 1 := by omega
    all_goals obtain rfl|rfl|rfl : y = -1 ∨ y = 0 ∨ y = 1 := by omega
    all_goals rfl

private theorem left (i : ℤ) : 2*i-1 = 2*(i-1)+1 := by omega
private theorem right (i : ℤ) : 2*i+1+1 = 2*(i+1) := by omega

set_option maxHeartbeats 1000000 in
private theorem grid (m : ℕ) : Grid m := by
  induction m with
  | zero =>
    constructor <;> intro x y <;> rw [first] <;> apply Bool.eq_iff_iff.mpr <;>
      simp only [Bool.and_eq_true, f, decide_eq_true_eq, eq_self, iff_true] <;> omega
  | succ m ih =>
    have hh : ∀ p q : Bool, R (p && q) q p true true = (p && q) := by decide
    have kk : ∀ p q : Bool, R (p && q) true true q p = (p && q) := by decide
    constructor <;> intro x y <;>
      rw [show 2*(m+1)+1 = 2*m+2+1 by omega, step] <;>
      simp only [step (2*m+1), left, right, sub_add_cancel, add_sub_cancel_right,
        ih.v, ih.h, ih.k, ih.c, hh, kk]
    · rw [f]
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e
      revert a b c d e
      decide
    · have h : f (m+1) x y = f m x y ∨ f (m+1) (x+1) y = f m (x+1) y := by
        by_cases h : (x+y)%2 = (m:ℤ)%2
        · exact .inl (same m x y h)
        · exact .inr (same m (x+1) y (by omega))
      simp only [f.eq_2, add_sub_cancel_right] at h ⊢
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e, f m (x+1+1) y = g,
        f m (x+1) (y+1) = i, f m (x+1) (y-1) = j at h ⊢
      revert a b c d e g i j
      decide +kernel
    · have h : f (m+1) x y = f m x y ∨ f (m+1) x (y+1) = f m x (y+1) := by
        by_cases h : (x+y)%2 = (m:ℤ)%2
        · exact .inl (same m x y h)
        · exact .inr (same m x (y+1) (by omega))
      simp only [f.eq_2, add_sub_cancel_right] at h ⊢
      generalize f m x y = a, f m (x+1) y = b, f m (x-1) y = c,
        f m x (y+1) = d, f m x (y-1) = e, f m x (y+1+1) = g,
        f m (x+1) (y+1) = i, f m (x-1) (y+1) = j at h ⊢
      revert a b c d e g i j
      decide +kernel
    · generalize f m x y = a, f m (x+1) y = b, f m x (y+1) = c, f m (x+1) (y+1) = d
      revert a b c d
      decide

private theorem far (m : ℕ) (x y : ℤ) (h : m < x.natAbs+y.natAbs) : f m x y = true := by
  induction m generalizing x y with
  | zero => rw [f,decide_eq_true_iff]; omega
  | succ m ih =>
    rw [f, ih x y (by omega), ih (x+1) y (by omega), ih (x-1) y (by omega),
      ih x (y+1) (by omega), ih x (y-1) (by omega)]
    rfl

private theorem inside (m k : ℕ) (hk : k ≤ m) : f m k 0 = false := by
  induction m generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    rfl
  | succ m ih =>
    rw [f]
    rcases Nat.eq_or_lt_of_le hk with rfl|h
    · rw [far m _ _ (by omega), far m (_+1) _ (by omega),
        far m _ (0+1) (by omega), far m _ (0-1) (by omega),
        show ((m+1 : ℕ):ℤ)-1 = m by omega, ih m le_rfl]
      rfl
    · rw [ih k (by omega)]
      rfl
private theorem axis (m k : ℕ) (hk : k ≤ 2*m+2) :
    cell 553 (2*m+2) k 0 = decide (k < 2*m+2 ∧ k%2 = 0) := by
  have g := grid m
  obtain ⟨i, rfl | rfl⟩ : ∃ i, k = 2*i ∨ k = 2*i+1 := ⟨k/2, by omega⟩
  · push_cast
    rw [show (0:ℤ) = 2*0 by rfl, step, left (i:ℤ), left 0, g.v, g.h, g.h, g.k, g.k,
      sub_add_cancel, sub_add_cancel]
    by_cases h : i ≤ m
    · rw [inside m i h, Bool.and_false, Bool.and_false, Bool.false_and, Bool.false_and, decide_eq_true (by omega)]
      rfl
    · obtain rfl : i = m+1 := by omega
      rw [show ((m+1 : ℕ):ℤ)-1 = m by omega, inside m m le_rfl,
        far m _ _ (by omega), far m (_+1) _ (by omega),
        far m _ (0+1) (by omega), far m _ (0-1) (by omega), decide_eq_false (by omega)]
      rfl
  · push_cast
    rw [show (0:ℤ) = 2*0 by rfl, step, right, add_sub_cancel_right, left 0,
      g.h, g.v, g.v, g.c, g.c, inside m i (by omega), decide_eq_false (by omega)]
    cases f m (i+1) 0 <;> rfl


private theorem digit (n k : ℕ) (hn : 0 < n) (hk : k ≤ n) :
    state n ((k:ℤ)-n,0) ↔ 2 ∣ n ∧ k ≠ 0 ∧ 2 ∣ k := by
  have sym (t : ℕ) : ∀ x y, cell 553 t (-x) y = cell 553 t x y := by
    induction t <;> unfold cell <;> grind
  rw [state_eq_cell, show (k:ℤ)-n = -((n-k:ℕ):ℤ) by omega, sym]
  generalize hl : n-k = l
  obtain ⟨m,rfl|rfl⟩ : ∃ m, n = 2*m+1 ∨ n = 2*m+2 := ⟨(n-1)/2,by omega⟩
  · have g := grid m
    have h : cell 553 (2*m+1) l 0 = false := by
      obtain ⟨i, rfl | rfl⟩ : ∃ i, l = 2*i ∨ l = 2*i+1 := ⟨l/2,by omega⟩
      · push_cast
        rw [show (0:ℤ) = 2*0 by rfl, g.v, inside m i (by omega)]
      · push_cast
        rw [show (0:ℤ) = 2*0 by rfl, g.h, inside m i (by omega)]
        rfl
    simp [h]
  · rw [axis m l (by omega), decide_eq_true_eq]
    omega

private theorem shift (n : ℕ) (hn : 0 < n) :
    a (n+2) = 4*a n + if 2 ∣ n then 1 else 0 := by
  rw [a, Finset.sum_range_succ, Finset.sum_range_succ, a, Finset.mul_sum, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k hk => ?_
    have h := Finset.mem_range.mp hk
    simp only [digit (n+2) k (by omega) (by omega), digit n k hn (by omega),
      show n+2-k = n-k+2 by omega,pow_add]
    grind
  · simp only [digit (n+2) (n+1) (by omega) (by omega), digit (n+2) (n+2) (by omega) le_rfl,
      show n+2-(n+1)=1 by omega, Nat.sub_self, pow_zero, pow_one]
    grind

theorem OMA.solution : type_of% @OMA.S_oeis_a282577.main := by
  have u (n : ℕ) : (a n : ℚ) = if n = 0 then 1 else
      if 2 ∣ n then (2^n-1)/3 else 0 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num [show a 0 = 1 by decide]
    | one => norm_num [show a 1 = 0 by decide]
    | more n ih _ =>
      by_cases h : n = 0
      · subst n
        norm_num [show a 2 = 1 by decide]
      rw [shift n (by omega)]
      push_cast
      rw [ih]
      simp [h, pow_add]
      split <;> ring
  refine ⟨?_,?_,?_,?_⟩
  · intro n h he
    simpa [even_iff_two_dvd.mp he, show n ≠ 0 by omega] using u n
  · intro n h ho
    have e := u n
    rw [if_neg (by omega), if_neg (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr ho)] at e
    exact_mod_cast e
  · intro n h
    qify
    obtain ⟨m,rfl⟩ : ∃ m, n=m+5 := ⟨n-5,by omega⟩
    simp [u]
    grind
  · rw [eq_mul_inv_iff_mul_eq (by simp [map_ofNat])]
    ext n
    rw [show ((1-2*X^2)^2 : ℚ⟦X⟧) = 1-4*X^2+4*X^4 by ring]
    revert n
    rintro (_|_|_|_|_|n) <;>
      simp [A, u, mul_add, mul_sub, ← mul_assoc, ← map_ofNat C] <;> grind
