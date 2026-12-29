import OMAStatements.S_mo_38221_c2

namespace OMA.P_mo_38221_c2
open OMA.S_mo_38221_c2

variable {n : ℕ}

theorem pd_succ (x y : Fin n → Bool) (j : ℕ) (h : j < n) :
    prefixDist (j + 1) x y = prefixDist j x y + if x ⟨j, h⟩ ≠ y ⟨j, h⟩ then 1 else 0 := by
  unfold prefixDist
  split_ifs with hx
  · rw [← Finset.card_insert_of_notMem (a := (⟨j, h⟩ : Fin n)) (by simp)]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hk : k.val = j
      · left; exact Fin.ext hk
      · right; exact ⟨by omega, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by simp, hx⟩
      · exact ⟨by omega, h2⟩
  · rw [add_zero]
    congr 1
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hk
      have : k = ⟨j, h⟩ := Fin.ext (by simp; omega)
      subst this
      exact hx h2
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩

theorem pd_zero (x y : Fin n → Bool) : prefixDist 0 x y = 0 := by
  simp [prefixDist]

theorem pd_congr (x y z : Fin n → Bool) (j : ℕ) (h : ∀ k : Fin n, k.val < j → y k = z k) :
    prefixDist j x y = prefixDist j x z := by
  unfold prefixDist
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [← h k h1]⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rwa [h k h1]⟩

theorem pd_eq_zero (x y : Fin n → Bool) (j : ℕ) (h : prefixDist j x y = 0) (k : Fin n)
    (hk : k.val < j) : x k = y k := by
  unfold prefixDist at h
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  by_contra hc
  exact h (Finset.mem_univ k) ⟨hk, hc⟩

theorem D_le_iff (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (x y : Fin n → Bool) (r : ℝ)
    (hr : 0 ≤ r) :
    D f x y ≤ r ↔ ∀ j, j < n → (prefixDist (j + 1) x y : ℝ) ≤ r * f (j + 1) := by
  unfold D
  constructor
  · intro h j hj
    have := (le_ciSup (f := fun i : Fin n => (prefixDist (i.val + 1) x y : ℝ) / f (i.val + 1))
      (Set.finite_range _).bddAbove ⟨j, hj⟩).trans h
    exact (div_le_iff₀ (hf _ (by omega))).1 this
  · intro h
    refine Real.iSup_le (fun i => ?_) hr
    exact (div_le_iff₀ (hf _ (by omega))).2 (h i.val i.isLt)

theorem D_nonneg (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (x y : Fin n → Bool) :
    0 ≤ D f x y :=
  Real.iSup_nonneg (fun i => div_nonneg (Nat.cast_nonneg _) (hf _ (by omega)).le)

theorem D_pos_iff (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (x y : Fin n → Bool) :
    0 < D f x y ↔ x ≠ y := by
  rw [← not_iff_not, not_lt, not_ne_iff, D_le_iff f hf x y 0 le_rfl]
  constructor
  · intro h
    funext k
    have := h k.val k.isLt
    rw [zero_mul] at this
    exact pd_eq_zero x y (k.val + 1) (by exact_mod_cast le_antisymm this (Nat.cast_nonneg _)) k
      (by omega)
  · rintro rfl j hj
    simp [prefixDist]

open Classical in
noncomputable def nbhd (f : ℕ → ℝ) (r : ℝ) (A : Finset (Fin n → Bool)) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun x => ∃ y ∈ A, D f x y ≤ r)

theorem boundary_eq (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (r : ℝ)
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) : boundary f r A = nbhd f r A \ A := by
  classical
  have : Nonempty A := hA.to_subtype
  ext x
  simp only [boundary, nbhd, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
  have hle : ∀ y : A, distTo f x A ≤ D f x y := fun y =>
    ciInf_le (f := fun y : A => D f x y) (Set.finite_range _).bddBelow y
  obtain ⟨y0, hy0⟩ := exists_eq_ciInf_of_finite (f := fun y : A => D f x y)
  change D f x y0 = distTo f x A at hy0
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨y0, y0.2, by rw [hy0]; exact h2⟩, fun hx => ?_⟩
    exact (D_pos_iff f hf x x).1 (h1.trans_le (hle ⟨x, hx⟩)) rfl
  · rintro ⟨⟨y, hy, h1⟩, h2⟩
    refine ⟨?_, (hle ⟨y, hy⟩).trans h1⟩
    rw [← hy0, D_pos_iff f hf]
    rintro h
    exact h2 (h ▸ y0.2)

theorem boundary_card (f : ℕ → ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (r : ℝ) (hr : 0 ≤ r)
    (A : Finset (Fin n → Bool)) (hA : A.Nonempty) :
    (boundary f r A).card + A.card = (nbhd f r A).card := by
  classical
  rw [boundary_eq f hf r A hA]
  apply Finset.card_sdiff_add_card_eq_card
  intro x hx
  simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨x, hx, (D_le_iff f hf x x r hr).2 fun j hj => ?_⟩
  have := mul_nonneg hr (hf (j + 1) (by omega)).le
  simpa [prefixDist] using this

/-- the string with ones exactly in the positions of the interval `[a, b)` -/
def seg (n a b : ℕ) : Fin n → Bool := fun k => decide (a ≤ k.val ∧ k.val < b)

theorem pd_seg (a b j : ℕ) (hj : j ≤ n) :
    prefixDist j (seg n a b) (fun _ => false) = min j b - a := by
  induction j with
  | zero => simp [pd_zero]
  | succ j ih =>
    rw [pd_succ _ _ j (by omega), ih (by omega)]
    by_cases h : a ≤ j ∧ j < b
    · simp [seg, h]; omega
    · simp [seg, h]; omega

theorem seg_ne {a b c d : ℕ} (k : ℕ) (hk : k < n)
    (h : ¬ ((a ≤ k ∧ k < b) ↔ (c ≤ k ∧ k < d))) : seg n a b ≠ seg n c d := by
  intro he
  have := congrFun he ⟨k, hk⟩
  simp only [seg, decide_eq_decide] at this
  exact h this

theorem card4 {α : Type*} [DecidableEq α] {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d)
    (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [h1, h2, h3]),
    Finset.card_insert_of_notMem (by simp [h4, h5]),
    Finset.card_insert_of_notMem (by simp [h6]), Finset.card_singleton]

theorem key (N c : ℕ) (f : ℕ → ℝ) (r : ℝ) (hf : ∀ j, 1 ≤ j → 0 < f j) (hr : 0 < r)
    (h0 : 1 ≤ N → f N < f (N + 1)) (h12 : f (N + 1) ≤ f (N + 2)) (h13 : f (N + 1) ≤ f (N + 3))
    (h2 : f (N + 3) < 2 * f (N + 1))
    (k1 : (c : ℝ) ≤ r * f (N + 1)) (k2 : r * f (N + 1) < c + 1)
    (k3 : (c : ℝ) + 1 ≤ r * f (N + 3))
    (hc : c ≤ N) (hy : ∀ i, 1 ≤ i → i ≤ c → (i : ℝ) ≤ r * f (N - c + i)) :
    ¬ BallsMinimal (N + 3) f r := by
  classical
  intro H
  have f1 := hf (N + 1) (by omega)
  have f2 := hf (N + 2) (by omega)
  have f3 := hf (N + 3) (by omega)
  have hp : (0 : ℝ) ≤ 1 / f (N + 1) := by positivity
  set z : Fin (N + 3) → Bool := fun _ => false with hz
  -- the ball
  have hball : ball (N + 3) f (1 / f (N + 1)) =
      {seg _ 0 0, seg _ N (N + 1), seg _ (N + 1) (N + 2), seg _ (N + 2) (N + 3)} := by
    ext x
    simp only [ball, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    rw [D_le_iff f hf _ _ _ hp]
    constructor
    · intro h
      have t0 : prefixDist N x z = 0 := by
        rcases Nat.eq_zero_or_pos N with h' | h'
        · subst h'; exact pd_zero _ _
        · have := h (N - 1) (by omega)
          rw [show N - 1 + 1 = N by omega] at this
          have h3 : 1 / f (N + 1) * f N < 1 := by
            rw [one_div, inv_mul_lt_iff₀ f1]; simpa using h0 h'
          have h4 : (prefixDist N x z : ℝ) < 1 := this.trans_lt h3
          have h5 : prefixDist N x z < 1 := by exact_mod_cast h4
          omega
      have t3 : prefixDist (N + 3) x z ≤ 1 := by
        have := h (N + 2) (by omega)
        have h3 : 1 / f (N + 1) * f (N + 3) < 2 := by
          rw [one_div, inv_mul_lt_iff₀ f1]; linarith
        have h4 : (prefixDist (N + 3) x z : ℝ) < 2 := this.trans_lt h3
        have h5 : prefixDist (N + 3) x z < 2 := by exact_mod_cast h4
        omega
      have s1 := pd_succ x z N (by omega)
      have s2 := pd_succ x z (N + 1) (by omega)
      have s3 : prefixDist (N + 3) x z = prefixDist (N + 2) x z +
          if x ⟨N + 2, by omega⟩ ≠ z ⟨N + 2, by omega⟩ then 1 else 0 :=
        pd_succ x z (N + 2) (by omega)
      have hlow := pd_eq_zero x z N t0
      have ext4 : ∀ a b : ℕ, N ≤ a → 
          (x ⟨N, by omega⟩ = decide (a ≤ N ∧ N < b)) →
          (x ⟨N + 1, by omega⟩ = decide (a ≤ N + 1 ∧ N + 1 < b)) →
          (x ⟨N + 2, by omega⟩ = decide (a ≤ N + 2 ∧ N + 2 < b)) → x = seg _ a b := by
        intro a b ha q1 q2 q3
        funext ⟨k, hk⟩
        rcases (by omega : k < N ∨ k = N ∨ k = N + 1 ∨ k = N + 2) with h | h | h | h
        · rw [hlow ⟨k, hk⟩ h]
          simp only [hz, seg]
          symm
          rw [decide_eq_false_iff_not]
          omega
        · subst h; exact q1
        · subst h; exact q2
        · subst h; exact q3
      have e0 : seg (N + 3) 0 0 = seg (N + 3) N N := by
        funext k
        simp only [seg, decide_eq_decide]
        omega
      rw [e0]
      have hz0 : ∀ k, z k = false := fun _ => rfl
      simp only [hz0] at s1 s2 s3
      rw [show N + 1 + 1 = N + 2 from rfl] at s2
      cases q1 : x ⟨N, by omega⟩ <;> cases q2 : x ⟨N + 1, by omega⟩ <;>
        cases q3 : x ⟨N + 2, by omega⟩ <;> simp only [q1, q2, q3] at s1 s2 s3
      · left; apply ext4 <;> simp [q1, q2, q3]
      · right; right; right; apply ext4 <;> simp [q1, q2, q3]
      · right; right; left; apply ext4 <;> simp [q1, q2, q3]
      · exfalso; simp only [ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, reduceCtorEq] at s1 s2 s3; omega
      · right; left; apply ext4 <;> simp [q1, q2, q3]
      all_goals exfalso; simp only [ne_eq, not_true_eq_false, not_false_eq_true, if_true, if_false, reduceCtorEq] at s1 s2 s3; omega
    · have gen : ∀ a b, (b ≤ a ∨ (N ≤ a ∧ b = a + 1)) → ∀ j, j < N + 3 →
          (prefixDist (j + 1) (seg (N + 3) a b) z : ℝ) ≤ 1 / f (N + 1) * f (j + 1) := by
        intro a b hab j hj
        rw [pd_seg a b (j + 1) (by omega)]
        have fj := hf (j + 1) (by omega)
        by_cases hq : min (j + 1) b - a = 0
        · rw [hq]; push_cast; positivity
        · have : min (j + 1) b - a = 1 := by omega
          rw [this, Nat.cast_one, one_div, le_inv_mul_iff₀ f1, mul_one]
          rcases (by omega : j = N ∨ j = N + 1 ∨ j = N + 2) with h | h | h <;> subst h
          · exact le_rfl
          · exact h12
          · exact h13
      rintro (h | h | h | h) <;> rw [h] <;> apply gen <;> omega
  -- the competitor
  set A : Finset (Fin (N + 3) → Bool) :=
    {seg _ 0 0, seg _ (N + 1) (N + 2), seg _ (N + 2) (N + 3), seg _ (N + 1) (N + 3)} with hA
  have cB : (ball (N + 3) f (1 / f (N + 1))).card = 4 := by
    rw [hball]
    apply card4
    · exact seg_ne N (by omega) (by omega)
    · exact seg_ne (N + 1) (by omega) (by omega)
    · exact seg_ne (N + 2) (by omega) (by omega)
    · exact seg_ne N (by omega) (by omega)
    · exact seg_ne N (by omega) (by omega)
    · exact seg_ne (N + 1) (by omega) (by omega)
  have cA : A.card = 4 := by
    apply card4
    · exact seg_ne (N + 1) (by omega) (by omega)
    · exact seg_ne (N + 2) (by omega) (by omega)
    · exact seg_ne (N + 1) (by omega) (by omega)
    · exact seg_ne (N + 1) (by omega) (by omega)
    · exact seg_ne (N + 2) (by omega) (by omega)
    · exact seg_ne (N + 1) (by omega) (by omega)
  have hAlow : ∀ a ∈ A, ∀ k : Fin (N + 3), k.val < N + 1 → a k = false := by
    intro a ha k hk
    simp only [hA, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with h | h | h | h <;> subst h <;> simp only [seg, decide_eq_false_iff_not] <;> omega
  have HH := H (1 / f (N + 1)) A (cA.trans cB.symm)
  have b1 := boundary_card f hf r hr.le (ball (N + 3) f (1 / f (N + 1)))
    (Finset.card_pos.1 (by omega))
  have b2 := boundary_card f hf r hr.le A (Finset.card_pos.1 (by omega))
  have hss : nbhd f r A ⊂ nbhd f r (ball (N + 3) f (1 / f (N + 1))) := by
    rw [Finset.ssubset_iff_of_subset]
    · -- witness
      refine ⟨fun k => decide (N - c ≤ k.val ∧ k.val < N + 1), ?_, ?_⟩
      · simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨seg _ N (N + 1), by rw [hball]; simp, ?_⟩
        rw [D_le_iff f hf _ _ _ hr.le]
        have hpd : ∀ j, j ≤ N + 3 → prefixDist j (seg (N + 3) (N - c) (N + 1))
            (seg (N + 3) N (N + 1)) = min j N - (N - c) := by
          intro j
          induction j with
          | zero => simp [pd_zero]
          | succ j ih =>
            intro hj
            rw [pd_succ _ _ j (by omega), ih (by omega)]
            simp only [seg, ne_eq, decide_eq_decide]
            split_ifs with hh <;> omega
        intro j hj
        change (prefixDist (j + 1) (seg (N + 3) (N - c) (N + 1)) _ : ℝ) ≤ _
        rw [hpd (j + 1) (by omega)]
        have fj := hf (j + 1) (by omega)
        by_cases hjN : j + 1 ≤ N
        · by_cases hq : j + 1 ≤ N - c
          · rw [show min (j + 1) N - (N - c) = 0 by omega]; push_cast; positivity
          · have := hy (j + 1 - (N - c)) (by omega) (by omega)
            rw [show N - c + (j + 1 - (N - c)) = j + 1 by omega] at this
            rwa [show min (j + 1) N = j + 1 by omega]
        · rw [show min (j + 1) N - (N - c) = c by omega]
          have : f (N + 1) ≤ f (j + 1) := by
            rcases (by omega : j = N ∨ j = N + 1 ∨ j = N + 2) with h | h | h <;> subst h
            · exact le_rfl
            · exact h12
            · exact h13
          exact k1.trans (mul_le_mul_of_nonneg_left this hr.le)
      · simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_and]
        intro a ha h
        rw [D_le_iff f hf _ _ _ hr.le] at h
        have h1 := h N (by omega)
        rw [pd_congr _ a z (N + 1) (fun k hk => hAlow a ha k hk)] at h1
        have h3 := pd_seg (n := N + 3) (N - c) (N + 1) (N + 1) (by omega)
        unfold seg at h3
        rw [h3, show min (N + 1) (N + 1) - (N - c) = c + 1 by omega] at h1
        push_cast at h1
        linarith
    · intro x hx
      simp only [nbhd, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨a, ha, h⟩ := hx
      rw [D_le_iff f hf _ _ _ hr.le] at h
      have main : ∀ b : Fin (N + 3) → Bool, (∀ k : Fin (N + 3), k.val < N + 1 → b k = false) →
          x ⟨N + 1, by omega⟩ = b ⟨N + 1, by omega⟩ → D f x b ≤ r := by
        intro b hb hb1
        rw [D_le_iff f hf _ _ _ hr.le]
        have hcong : ∀ j, j ≤ N + 1 → prefixDist j x b = prefixDist j x a := fun j hj =>
          pd_congr x b a j (fun k hk => by rw [hb k (by omega), hAlow a ha k (by omega)])
        have hu : prefixDist (N + 1) x b ≤ c := by
          have h1 := (h N (by omega)).trans_lt k2
          rw [← hcong (N + 1) le_rfl] at h1
          have : prefixDist (N + 1) x b < c + 1 := by exact_mod_cast h1
          omega
        have s2 := pd_succ x b (N + 1) (by omega)
        have s3 := pd_succ x b (N + 2) (by omega)
        rw [if_neg (by simpa using hb1), show N + 1 + 1 = N + 2 from rfl] at s2
        have s3' : prefixDist (N + 3) x b ≤ prefixDist (N + 2) x b + 1 := by
          rw [s3]; split_ifs <;> omega
        intro j hj
        rcases (by omega : j ≤ N ∨ j = N + 1 ∨ j = N + 2) with hh | hh | hh
        · rw [hcong (j + 1) (by omega)]; exact h j hj
        · subst hh
          have : (prefixDist (N + 1 + 1) x b : ℝ) ≤ c := by
            exact_mod_cast (show prefixDist (N + 2) x b ≤ c by omega)
          exact this.trans (k1.trans (mul_le_mul_of_nonneg_left h12 hr.le))
        · subst hh
          have : (prefixDist (N + 2 + 1) x b : ℝ) ≤ c + 1 := by
            exact_mod_cast (show prefixDist (N + 3) x b ≤ c + 1 by omega)
          exact this.trans k3
      rw [hball]
      cases q : x ⟨N + 1, by omega⟩
      · refine ⟨seg _ 0 0, by simp, main _ (fun k hk => by simp [seg]) (by simp [q, seg])⟩
      · refine ⟨seg _ (N + 1) (N + 2), by simp, main _ (fun k hk => ?_) (by simp [q, seg])⟩
        simp only [seg, decide_eq_false_iff_not]; omega
  have := Finset.card_lt_card hss
  omega

theorem sqrt_pos : ∀ j, 1 ≤ j → 0 < sqrtWeight j := fun j hj =>
  Real.sqrt_pos.2 (by exact_mod_cast hj)

theorem part1 (n : ℕ) (hn : 4 ≤ n) : ∃ r : ℝ, 0 < r ∧ ¬ BallsMinimal n sqrtWeight r := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have hN : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have f3 := sqrt_pos (N + 3) (by omega)
  have mono : ∀ a b : ℕ, a < b → sqrtWeight a < sqrtWeight b := fun a b h =>
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast h)
  have h4 : sqrtWeight (N + 3) ≤ 2 * sqrtWeight N := by
    unfold sqrtWeight
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    push_cast; linarith
  have m0 := mono N (N + 1) (by omega)
  have m1 := mono (N + 1) (N + 2) (by omega)
  have m2 := mono (N + 2) (N + 3) (by omega)
  refine ⟨2 / sqrtWeight (N + 3), by positivity, key N 1 sqrtWeight _ sqrt_pos (by positivity)
    (fun _ => m0) m1.le (m1.trans m2).le (by linarith) ?_ ?_ ?_ hN ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ f3]; push_cast; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ f3]; push_cast; linarith
  · rw [div_mul_cancel₀ _ f3.ne']; norm_num
  · intro i h1 h2
    obtain rfl : i = 1 := by omega
    rw [show N - 1 + 1 = N by omega, div_mul_eq_mul_div, le_div_iff₀ f3]; push_cast; linarith

theorem logWeight_pos : ∀ j, 1 ≤ j → 0 < logWeight j := by
  intro j hj
  unfold logWeight
  split_ifs with h
  · norm_num
  · have : (1 : ℝ) < j := by exact_mod_cast (by omega : 1 < j)
    exact div_pos (by linarith) (Real.logb_pos (by norm_num) this)

theorem log_mono (j : ℕ) (hj : 3 ≤ j) : logWeight j < logWeight (j + 1) := by
  have hj' : (3 : ℝ) ≤ j := by exact_mod_cast hj
  have l2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have l1 : 1 < Real.log j := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    linarith [Real.exp_one_lt_d9]
  have l3 : Real.log ((j : ℝ) + 1) < Real.log j + 1 / j := by
    have h := Real.log_lt_sub_one_of_pos (x := ((j : ℝ) + 1) / j) (by positivity)
      (by rw [ne_eq, div_eq_one_iff_eq (by positivity)]; linarith)
    rw [Real.log_div (by positivity) (by positivity), add_div, div_self (by positivity)] at h
    linarith
  have l4 : 0 < Real.log ((j : ℝ) + 1) := Real.log_pos (by linarith)
  unfold logWeight
  rw [if_neg (by omega), if_neg (by omega), Real.logb, Real.logb]
  push_cast
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_lt_div_iff₀ (by linarith) l4]
  have l5 : (j : ℝ) * Real.log ((j : ℝ) + 1) < (j + 1) * Real.log j := by
    have : (j : ℝ) * Real.log ((j : ℝ) + 1) < j * (Real.log j + 1 / j) :=
      mul_lt_mul_of_pos_left l3 (by linarith)
    rw [mul_add, mul_one_div_cancel (by positivity)] at this
    linarith
  nlinarith [mul_lt_mul_of_pos_left l5 l2]

theorem log_double (N : ℕ) (hN : 3 ≤ N) : logWeight (N + 3) ≤ 2 * logWeight N := by
  have hN' : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have l1 : 0 < Real.logb 2 N := Real.logb_pos (by norm_num) (by linarith)
  have l2 : Real.logb 2 N ≤ Real.logb 2 ((N : ℝ) + 3) :=
    Real.logb_le_logb_of_le (by norm_num) (by linarith) (by linarith)
  unfold logWeight
  rw [if_neg (by omega), if_neg (by omega), ← mul_div_assoc]
  push_cast
  exact div_le_div₀ (by linarith) (by linarith) l1 l2

theorem part3 (n : ℕ) (hn : 6 ≤ n) : ∃ r : ℝ, 0 < r ∧ ¬ BallsMinimal n logWeight r := by
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 3 := ⟨n - 3, by omega⟩
  have hN : 3 ≤ N := by omega
  have f3 := logWeight_pos (N + 3) (by omega)
  have h4 := log_double N hN
  have m0 := log_mono N (by omega)
  have m1 := log_mono (N + 1) (by omega)
  have m2 := log_mono (N + 2) (by omega)
  refine ⟨2 / logWeight (N + 3), by positivity, key N 1 logWeight _ logWeight_pos (by positivity)
    (fun _ => m0) m1.le (m1.trans m2).le (by linarith) ?_ ?_ ?_ (by omega) ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ f3]; push_cast; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ f3]; push_cast; linarith [m1.trans m2]
  · rw [div_mul_cancel₀ _ f3.ne']; norm_num
  · intro i h1 h2
    obtain rfl : i = 1 := by omega
    rw [show N - 1 + 1 = N by omega, div_mul_eq_mul_div, le_div_iff₀ f3]; push_cast; linarith

theorem part2 (r m : ℕ) (hr : 1 ≤ r) (hm : 2 * r ≤ m) :
    ¬ BallsMinimal (m ^ 2) sqrtWeight (r : ℝ) := by
  have hrm : 1 ≤ r * m := Nat.mul_pos (by omega) (by omega)
  have hm2 : 4 ≤ m ^ 2 := by nlinarith
  have hs : r * m + 2 ≤ m ^ 2 := by nlinarith
  obtain ⟨N, hN⟩ : ∃ N, m ^ 2 = N + 3 := ⟨m ^ 2 - 3, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, r * m = c + 1 := ⟨r * m - 1, by omega⟩
  rw [hN]
  have hNr : (N : ℝ) = (m : ℝ) ^ 2 - 3 := by
    have : ((m ^ 2 : ℕ) : ℝ) = N + 3 := by exact_mod_cast hN
    push_cast at this; linarith
  have hcr : (c : ℝ) = r * m - 1 := by
    have : ((r * m : ℕ) : ℝ) = c + 1 := by exact_mod_cast hc
    push_cast at this; linarith
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hm' : 2 * (r : ℝ) ≤ m := by exact_mod_cast hm
  have hrmr : 2 * (r : ℝ) ^ 2 ≤ r * m := by nlinarith
  have mono : ∀ a b : ℕ, a < b → sqrtWeight a < sqrtWeight b := fun a b h =>
    Real.sqrt_lt_sqrt (Nat.cast_nonneg _) (by exact_mod_cast h)
  have h3 : sqrtWeight (N + 3) = m := by
    unfold sqrtWeight
    rw [← hN]; push_cast; exact Real.sqrt_sq (by linarith)
  have m0 := mono N (N + 1) (by omega)
  have m1 := mono (N + 1) (N + 2) (by omega)
  have m2 := mono (N + 2) (N + 3) (by omega)
  have low : ∀ (a j : ℕ), (a : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * j → (a : ℝ) ≤ r * sqrtWeight j := by
    intro a j h
    unfold sqrtWeight
    have := Real.le_sqrt_of_sq_le h
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at this
  refine key N c sqrtWeight _ sqrt_pos (by linarith)
    (fun _ => m0) m1.le (m1.trans m2).le ?_ ?_ ?_ ?_ (by omega) ?_
  · rw [h3]
    unfold sqrtWeight
    have : (m : ℝ) / 2 < Real.sqrt ((N + 1 : ℕ) : ℝ) := by
      apply Real.lt_sqrt_of_sq_lt
      push_cast; rw [hNr]; nlinarith
    linarith
  · apply low
    push_cast; rw [hNr, hcr]; nlinarith
  · have := mul_lt_mul_of_pos_left (m1.trans m2) (show (0 : ℝ) < r by linarith)
    rw [h3] at this
    rw [hcr]; linarith
  · rw [h3, hcr]; linarith
  · intro i h1 h2
    apply low
    have hcN : c ≤ N := by omega
    rw [Nat.cast_add, Nat.cast_sub hcN, hNr]
    have h1' : (1 : ℝ) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ c := by exact_mod_cast h2
    have e1 : (i : ℝ) ^ 2 ≤ c * i := by nlinarith
    have e2 : (0 : ℝ) ≤ (m : ℝ) ^ 2 - 3 - c := by
      have : ((r * m + 2 : ℕ) : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) := by exact_mod_cast hs
      push_cast at this; rw [hcr]; linarith
    rcases le_total (c : ℝ) ((r : ℝ) ^ 2) with h | h
    · have e3 : (c : ℝ) * i ≤ (r : ℝ) ^ 2 * i := mul_le_mul_of_nonneg_right h (by linarith)
      have e4 : 0 ≤ (r : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 3 - c) := by positivity
      linarith
    · have e3 : ((c : ℝ) - (r : ℝ) ^ 2) * i ≤ ((c : ℝ) - (r : ℝ) ^ 2) * c :=
        mul_le_mul_of_nonneg_left h2' (by linarith)
      have e4 : (c : ℝ) ^ 2 ≤ (r : ℝ) ^ 2 * ((m : ℝ) ^ 2 - 3) := by rw [hcr]; nlinarith
      linarith

end OMA.P_mo_38221_c2

theorem OMA.solution : type_of% @OMA.S_mo_38221_c2.main := by
  exact ⟨OMA.P_mo_38221_c2.part1, OMA.P_mo_38221_c2.part2, OMA.P_mo_38221_c2.part3⟩
