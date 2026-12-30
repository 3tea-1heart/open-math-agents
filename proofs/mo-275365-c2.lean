import OMAStatements.S_mo_275365_c2
namespace OMA.P_mo_275365_c2
open Finset

theorem alt (x : ℕ → ℚ) (s : Finset ℕ) : ∀ (c : ℚ) (k : ℕ), k < s.card →
    ∑ A ∈ s.powerset, (-1 : ℚ) ^ A.card * (c + ∑ i ∈ A, x i) ^ k = 0 := by
  induction s using Finset.induction_on with
  | empty => intro c k hk; simp at hk
  | insert a s ha ih =>
    intro c k hk
    rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
    have h1 : ∀ A ∈ s.powerset, (-1 : ℚ) ^ A.card * (c + ∑ i ∈ A, x i) ^ k +
        (-1 : ℚ) ^ (insert a A).card * (c + ∑ i ∈ insert a A, x i) ^ k =
        ∑ j ∈ range k, (-(x a ^ (k - j) * (k.choose j : ℚ))) *
          ((-1 : ℚ) ^ A.card * (c + ∑ i ∈ A, x i) ^ j) := by
      intro A hA
      have haA : a ∉ A := fun h => ha (Finset.mem_powerset.1 hA h)
      rw [Finset.card_insert_of_notMem haA, Finset.sum_insert haA,
        show c + (x a + ∑ i ∈ A, x i) = (c + ∑ i ∈ A, x i) + x a by ring,
        add_pow (c + ∑ i ∈ A, x i) (x a) k, Finset.sum_range_succ, pow_succ, mul_add]
      simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
      rw [Finset.mul_sum]
      have : ∑ j ∈ range k, (-(x a ^ (k - j) * (k.choose j : ℚ))) *
          ((-1 : ℚ) ^ A.card * (c + ∑ i ∈ A, x i) ^ j) =
          ∑ i_1 ∈ range k, (-1 : ℚ) ^ A.card * -1 *
            ((c + ∑ i ∈ A, x i) ^ i_1 * x a ^ (k - i_1) * (k.choose i_1 : ℚ)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [this]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [← Finset.mul_sum, ih c j, mul_zero]
    rw [Finset.card_insert_of_notMem ha] at hk
    have := Finset.mem_range.1 hj
    omega

/-- the coefficient attached to a nonempty subset -/
noncomputable def w (x : ℕ → ℚ) (A : Finset ℕ) : ℚ :=
  if A = ∅ then 0 else (∑ i ∈ A, x i) ^ (A.card - 1)

open Polynomial in
theorem key (x : ℕ → ℚ) : ∀ (n : ℕ) (s : Finset ℕ), s.card = n → ∀ c : ℚ,
    ∑ A ∈ s.powerset, C (w x A) * (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n - A.card) =
      (n : ℚ[X]) * (X + C (c + ∑ i ∈ s, x i)) ^ (n - 1) := by
  intro n
  induction n with
  | zero =>
    intro s hs c
    rw [Finset.card_eq_zero] at hs
    subst hs
    simp [w]
  | succ n ih =>
    intro s hs c
    have hder : derivative (∑ A ∈ s.powerset,
        C (w x A) * (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n + 1 - A.card)) =
        derivative (((n + 1 : ℕ) : ℚ[X]) * (X + C (c + ∑ i ∈ s, x i)) ^ (n + 1 - 1)) := by
      have h1 : ∀ A ∈ s.powerset, derivative (C (w x A) *
          (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n + 1 - A.card)) =
          ∑ b ∈ s \ A, C (w x A) *
            (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n - A.card) := by
        intro A hA
        have hc := Finset.card_sdiff_of_subset (Finset.mem_powerset.1 hA)
        rw [Finset.sum_const, hc, hs, nsmul_eq_mul, derivative_C_mul, derivative_X_add_C_pow,
          show n + 1 - A.card - 1 = n - A.card by omega]
        simp only [map_natCast]
        ring
      rw [derivative_sum, Finset.sum_congr rfl h1,
        Finset.sum_comm' (t' := s) (s' := fun b => (s.erase b).powerset)]
      · have h2 : ∀ b ∈ s, ∑ A ∈ (s.erase b).powerset, C (w x A) *
            (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n - A.card) =
            (n : ℚ[X]) * (X + C (c + ∑ i ∈ s, x i)) ^ (n - 1) := by
          intro b hb
          have := ih (s.erase b) (by rw [Finset.card_erase_of_mem hb, hs]; rfl) (c + x b)
          rw [show c + x b + ∑ i ∈ s.erase b, x i = c + ∑ i ∈ s, x i by
            rw [← Finset.add_sum_erase s x hb]; ring] at this
          exact this
        rw [Finset.sum_congr rfl h2, Finset.sum_const, hs, nsmul_eq_mul, derivative_mul,
          derivative_natCast, derivative_X_add_C_pow]
        simp
      · intro A b
        simp only [Finset.mem_powerset, Finset.mem_sdiff, Finset.subset_erase]
        tauto
    have hev : eval (-(c + ∑ i ∈ s, x i)) (∑ A ∈ s.powerset,
        C (w x A) * (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n + 1 - A.card)) =
        eval (-(c + ∑ i ∈ s, x i))
          (((n + 1 : ℕ) : ℚ[X]) * (X + C (c + ∑ i ∈ s, x i)) ^ (n + 1 - 1)) := by
      rw [eval_finsetSum]
      simp only [eval_mul, eval_pow, eval_add, eval_X, eval_C, eval_natCast, neg_add_cancel,
        Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
        rw [show ({a} : Finset ℕ) = insert a ∅ from rfl,
          Finset.sum_powerset_insert (Finset.notMem_empty a)]
        simp [w]
      · rw [zero_pow (by omega), mul_zero]
        have h3 := alt x s 0 n (by omega)
        have h4 : ∀ A ∈ s.powerset, w x A * (-(c + ∑ i ∈ s, x i) +
            (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n + 1 - A.card) =
            (-1) ^ (n + 1) * ((-1 : ℚ) ^ A.card * (0 + ∑ i ∈ A, x i) ^ n) := by
          intro A hA
          have hc := Finset.card_le_card (Finset.mem_powerset.1 hA)
          by_cases hA0 : A = ∅
          · subst hA0
            simp [w, h0.ne']
          · have hpos := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA0)
            rw [w, if_neg hA0, show -(c + ∑ i ∈ s, x i) + (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i) =
              (-1) * ∑ i ∈ A, x i by ring, mul_pow, zero_add]
            obtain ⟨d, hd⟩ : ∃ d, n + 1 = A.card + d := ⟨n + 1 - A.card, by omega⟩
            rw [show n + 1 - A.card = d by omega, hd, pow_add,
              show n = (A.card - 1) + d by omega, pow_add]
            have : ((-1 : ℚ) ^ A.card) * (-1) ^ A.card = 1 := by
              rw [← mul_pow]; simp
            linear_combination (-(∑ i ∈ A, x i) ^ (A.card - 1) * (∑ i ∈ A, x i) ^ d * (-1) ^ d) * this
        rw [Finset.sum_congr rfl h4, ← Finset.mul_sum, h3, mul_zero]
    have hz : derivative ((∑ A ∈ s.powerset,
        C (w x A) * (X + C (c + ∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (n + 1 - A.card)) -
        ((n + 1 : ℕ) : ℚ[X]) * (X + C (c + ∑ i ∈ s, x i)) ^ (n + 1 - 1)) = 0 := by
      rw [derivative_sub, hder, sub_self]
    have hC := eq_C_of_derivative_eq_zero hz
    have hE := congrArg (eval (-(c + ∑ i ∈ s, x i))) hC
    rw [eval_sub, hev, sub_self, eval_C] at hE
    rw [← hE, C_0] at hC
    exact sub_eq_zero.1 hC

theorem keyval (x : ℕ → ℚ) (s : Finset ℕ) (z : ℚ) :
    ∑ A ∈ s.powerset, w x A * (z + (∑ i ∈ s, x i - ∑ i ∈ A, x i)) ^ (s.card - A.card) =
      (s.card : ℚ) * (z + ∑ i ∈ s, x i) ^ (s.card - 1) := by
  have := congrArg (Polynomial.eval z) (key x s.card s rfl 0)
  rw [Polynomial.eval_finsetSum] at this
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_C, Polynomial.eval_natCast, zero_add] at this
  exact this

/-- Hurwitz type identity: sum over proper nonempty subsets. -/
theorem hur (x : ℕ → ℚ) (s : Finset ℕ) (hs : s.Nonempty) :
    ∑ A ∈ s.powerset, w x A * w x (s \ A) =
      2 * ((s.card : ℚ) - 1) * (∑ i ∈ s, x i) ^ (s.card - 2) := by
  obtain ⟨a, ha⟩ := hs
  obtain ⟨t, hat, rfl⟩ : ∃ t, a ∉ t ∧ insert a t = s :=
    ⟨s.erase a, Finset.notMem_erase a s, Finset.insert_erase ha⟩
  have h1 : ∀ A ∈ t.powerset, w x A * w x (insert a t \ A) =
      w x A * (x a + (∑ i ∈ t, x i - ∑ i ∈ A, x i)) ^ (t.card - A.card) := by
    intro A hA
    have hAt := Finset.mem_powerset.1 hA
    have haA : a ∉ A := fun h => hat (hAt h)
    have hne : insert a t \ A ≠ ∅ :=
      Finset.nonempty_iff_ne_empty.1 ⟨a, by simp [haA]⟩
    have hsub : A ⊆ insert a t := hAt.trans (Finset.subset_insert a t)
    have hs := Finset.sum_sdiff (f := x) hsub
    rw [Finset.sum_insert hat] at hs
    have hle := Finset.card_le_card hAt
    congr 1
    rw [w, if_neg hne, Finset.card_sdiff_of_subset hsub, Finset.card_insert_of_notMem hat]
    congr 1
    · linarith
    · omega
  have h2 : ∑ A ∈ t.powerset, w x (insert a A) * w x (insert a t \ insert a A) =
      ∑ A ∈ t.powerset, w x A * w x (insert a t \ A) := by
    refine Finset.sum_nbij' (fun A => t \ A) (fun A => t \ A) ?_ ?_ ?_ ?_ ?_
    · intro A _; simp
    · intro A _; simp
    · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA)
    · intro A hA; exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.1 hA)
    · intro A hA
      have hAt := Finset.mem_powerset.1 hA
      have e1 : insert a t \ insert a A = t \ A := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
        by_cases h : i = a
        · subst h; simp [hat]
        · simp [h]
      have e2 : insert a t \ (t \ A) = insert a A := by
        ext i; simp only [Finset.mem_sdiff, Finset.mem_insert]
        have := @hAt i
        by_cases h : i = a
        · subst h; simp [hat]
        · simp only [h, false_or]; tauto
      rw [e1, e2, mul_comm]
  rw [Finset.sum_powerset_insert hat, h2, Finset.sum_congr rfl h1, keyval,
    Finset.card_insert_of_notMem hat, Finset.sum_insert hat,
    show t.card + 1 - 2 = t.card - 1 by omega]
  push_cast; ring

theorem sum_union_powerset (P Q : Finset ℕ) (h : Disjoint P Q) (g : Finset ℕ → ℚ) :
    ∑ A ∈ (P ∪ Q).powerset, g A = ∑ A ∈ P.powerset, ∑ B ∈ Q.powerset, g (A ∪ B) := by
  induction Q using Finset.induction_on generalizing g with
  | empty => simp
  | insert a Q ha ih =>
    rw [Finset.disjoint_insert_right] at h
    have h1 : a ∉ P ∪ Q := by simp [h.1, ha]
    rw [Finset.union_insert, Finset.sum_powerset_insert h1, ih h.2, ih h.2,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.sum_powerset_insert ha]
    simp only [Finset.union_insert]

/-- the weight in terms of the numbers of elements of weight `1` and `-1` -/
def W (i j : ℕ) : ℚ := if i + j = 0 then 0 else ((i : ℚ) - j) ^ (i + j - 1)

theorem bin (p q : ℕ) (hpq : 0 < p + q) :
    ∑ i ∈ range (p + 1), ∑ j ∈ range (q + 1),
      (p.choose i : ℚ) * ((q.choose j : ℚ) * (W i j * W (p - i) (q - j))) =
      2 * ((p : ℚ) + q - 1) * ((p : ℚ) - q) ^ (p + q - 2) := by
  set x : ℕ → ℚ := fun k => if k < p then 1 else -1 with hx
  set P := range p with hP
  set Q := Finset.Ico p (p + q) with hQ
  have hd : Disjoint P Q := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [hP, hQ, Finset.mem_range, Finset.mem_Ico] at ha hb; omega
  have cP : P.card = p := by simp [hP]
  have cQ : Q.card = q := by simp [hQ]
  have sP : ∀ A ⊆ P, ∑ i ∈ A, x i = A.card := by
    intro A hA
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℚ))]
    · simp
    · intro i hi
      have := hA hi
      simp only [hP, Finset.mem_range] at this
      simp [hx, this]
  have sQ : ∀ A ⊆ Q, ∑ i ∈ A, x i = -(A.card : ℚ) := by
    intro A hA
    rw [Finset.sum_congr rfl (g := fun _ => (-1 : ℚ))]
    · simp
    · intro i hi
      have := hA hi
      simp only [hQ, Finset.mem_Ico] at this
      simp [hx, this.1]
  have hw : ∀ A ⊆ P, ∀ B ⊆ Q, w x (A ∪ B) = W A.card B.card := by
    intro A hA B hB
    have hAB : Disjoint A B := Finset.disjoint_of_subset_left hA (Finset.disjoint_of_subset_right hB hd)
    have hc := Finset.card_union_of_disjoint hAB
    have he : A ∪ B = ∅ ↔ A.card + B.card = 0 := by rw [← Finset.card_eq_zero, hc]
    unfold w W
    simp only [he]
    rw [hc, Finset.sum_union hAB, sP A hA, sQ B hB, sub_eq_add_neg]
  have h := hur x (P ∪ Q) (by
    rw [← Finset.card_pos, Finset.card_union_of_disjoint hd, cP, cQ]; exact hpq)
  rw [sum_union_powerset P Q hd, Finset.card_union_of_disjoint hd, cP, cQ,
    Finset.sum_union hd, sP P subset_rfl, sQ Q subset_rfl, cP, cQ] at h
  have h2 : ∀ A ∈ P.powerset, ∑ B ∈ Q.powerset, w x (A ∪ B) * w x ((P ∪ Q) \ (A ∪ B)) =
      ∑ j ∈ range (q + 1), (q.choose j : ℚ) * (W A.card j * W (p - A.card) (q - j)) := by
    intro A hA
    have hA := Finset.mem_powerset.1 hA
    have h3 : ∀ B ∈ Q.powerset, w x (A ∪ B) * w x ((P ∪ Q) \ (A ∪ B)) =
        (fun j => W A.card j * W (p - A.card) (q - j)) B.card := by
      intro B hB
      have hB := Finset.mem_powerset.1 hB
      have e : (P ∪ Q) \ (A ∪ B) = (P \ A) ∪ (Q \ B) := by
        ext i
        have h1 := @hA i
        have h2 := @hB i
        have h3 : i ∈ P → i ∉ Q := fun h => Finset.disjoint_left.1 hd h
        simp only [Finset.mem_sdiff, Finset.mem_union]
        tauto
      rw [e, hw A hA B hB, hw _ Finset.sdiff_subset _ Finset.sdiff_subset,
        Finset.card_sdiff_of_subset hA, Finset.card_sdiff_of_subset hB, cP, cQ]
    rw [Finset.sum_congr rfl h3, Finset.sum_powerset_apply_card
      (fun j => W A.card j * W (p - A.card) (q - j)), cQ]
    simp only [nsmul_eq_mul]
  rw [Finset.sum_congr rfl h2] at h
  rw [Finset.sum_powerset_apply_card (fun i => ∑ j ∈ range (q + 1),
    (q.choose j : ℚ) * (W i j * W (p - i) (q - j))), cP] at h
  simp only [nsmul_eq_mul, Finset.mul_sum] at h
  rw [h]; push_cast; ring

theorem chdiv (a k : ℕ) (hk : 1 ≤ k) :
    (a.choose (k - 1) : ℚ) * (1 / (k : ℚ)) = ((a + 1).choose k : ℚ) / (a + 1) := by
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h : ((a : ℚ) + 1) * a.choose k = (a + 1).choose (k + 1) * (k + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq a k
  have h1 : (k : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (a : ℚ) + 1 ≠ 0 := by positivity
  rw [Nat.add_sub_cancel]
  push_cast
  field_simp
  linear_combination h

theorem zp (a : ℕ) : ((a : ℚ) + 1) ^ ((a : ℤ) - 1) = ((a : ℚ) + 1) ^ a / (a + 1) := by
  rw [zpow_sub_one₀ (by positivity), zpow_natCast, div_eq_mul_inv]

/-- one term of the clean double sum -/
def f (a b : ℕ) (q : ℕ × ℕ) : ℚ :=
  (((a : ℚ) - 2 * q.1 + 1) ^ a * ((a + 1).choose q.1 : ℚ)) *
    (((b : ℚ) - 2 * q.2 + 1) ^ b * ((b + 1).choose q.2 : ℚ))

theorem bracket (a b l : ℕ) (hl : 1 ≤ l) :
    ((a : ℚ) + 1) ^ ((a : ℤ) - 1) * ((b : ℚ) - 2 * l + 1) ^ b * (b.choose (l - 1) : ℚ) +
      (l : ℚ) * ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal l).filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2),
        (((a : ℚ) - 2 * q.1 + 1) ^ a * (a.choose (q.1 - 1) : ℚ) * (1 / (q.1 : ℚ)) *
          (((b : ℚ) - 2 * q.2 + 1) ^ b * (b.choose (q.2 - 1) : ℚ) * (1 / (q.2 : ℚ)))) +
      ((b : ℚ) + 1) ^ ((b : ℤ) - 1) * ((a : ℚ) - 2 * l + 1) ^ a * (a.choose (l - 1) : ℚ) =
    (l : ℚ) / ((a + 1) * (b + 1)) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l, f a b q := by
  have ha : (a : ℚ) + 1 ≠ 0 := by positivity
  have hb : (b : ℚ) + 1 ≠ 0 := by positivity
  have hl0 : (l : ℚ) ≠ 0 := by positivity
  have h1 : ∀ q ∈ (Finset.HasAntidiagonal.antidiagonal l).filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2),
        (((a : ℚ) - 2 * q.1 + 1) ^ a * (a.choose (q.1 - 1) : ℚ) * (1 / (q.1 : ℚ)) *
          (((b : ℚ) - 2 * q.2 + 1) ^ b * (b.choose (q.2 - 1) : ℚ) * (1 / (q.2 : ℚ)))) =
        1 / ((a + 1) * (b + 1)) * f a b q := by
    intro q hq
    have hq := (Finset.mem_filter.1 hq).2
    rw [mul_assoc _ (a.choose (q.1 - 1) : ℚ), mul_assoc _ (b.choose (q.2 - 1) : ℚ),
      chdiv a _ hq.1, chdiv b _ hq.2, f]
    field_simp
  have h2 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l, f a b q =
      f a b (0, l) + f a b (l, 0) +
      ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal l).filter (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2), f a b q := by
    have h3 : ∀ q ∈ Finset.HasAntidiagonal.antidiagonal l, f a b q =
        ((if q = (0, l) then f a b q else 0) + (if q = (l, 0) then f a b q else 0)) +
          (if 1 ≤ q.1 ∧ 1 ≤ q.2 then f a b q else 0) := by
      rintro ⟨u, v⟩ hq
      have hq := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      simp only [Prod.mk.injEq] at hq ⊢
      by_cases hu : u = 0
      · have : ¬ (u = l ∧ v = 0) := by omega
        rw [if_pos (by omega), if_neg this, if_neg (by omega)]; ring
      · by_cases hv : v = 0
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]; ring
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]; ring
    rw [Finset.sum_congr rfl h3, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_filter,
      Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (by simp), if_pos (by simp)]
  have ca := chdiv a l hl
  have cb := chdiv b l hl
  have ca' : (a.choose (l - 1) : ℚ) = l * (((a + 1).choose l : ℚ) / (a + 1)) := by
    rw [← ca]; field_simp
  have cb' : (b.choose (l - 1) : ℚ) = l * (((b + 1).choose l : ℚ) / (b + 1)) := by
    rw [← cb]; field_simp
  rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, h2, zp, zp, ca', cb']
  simp only [f, Nat.choose_zero_right, Nat.cast_zero, Nat.cast_one, mul_zero, sub_zero, mul_one]
  field_simp
  ring

theorem outer (a b : ℕ) : ((a + b).choose a : ℚ) / ((a + 1) * (b + 1)) =
    ((a + b + 2).choose (a + 1) : ℚ) / ((a + b + 1) * (a + b + 2)) := by
  have e : a + b + 2 = (a + 1) + (b + 1) := by ring
  rw [e, Nat.cast_add_choose, Nat.cast_add_choose, show (a + 1) + (b + 1) = (a + b + 1) + 1 by ring,
    Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
  have h1 := Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero a)
  have h2 := Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero b)
  have h3 : (a : ℚ) + 1 ≠ 0 := by positivity
  have h4 : (b : ℚ) + 1 ≠ 0 := by positivity
  have h5 : (a : ℚ) + b + 1 ≠ 0 := by positivity
  have h6 : (a : ℚ) + b + 2 ≠ 0 := by positivity
  have h7 : (a : ℚ) + b + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem multi (i i' j j' : ℕ) :
    ((i + i' + (j + j')).choose (i + j) : ℚ) * (i + j).choose j * (i' + j').choose j' =
      (i + i' + (j + j')).choose (j + j') * ((i + i').choose i * (j + j').choose j) := by
  have e1 : ((i + i' + (j + j')).choose (i + j) : ℚ) =
      (i + i' + (j + j')).factorial / ((i + j).factorial * (i' + j').factorial) := by
    rw [show i + i' + (j + j') = (i + j) + (i' + j') by ring, Nat.cast_add_choose]
  have e2 : ((i + i' + (j + j')).choose (j + j') : ℚ) =
      (i + i' + (j + j')).factorial / ((j + j').factorial * (i + i').factorial) := by
    rw [show i + i' + (j + j') = (j + j') + (i + i') by ring, Nat.cast_add_choose]
  have e3 : ((i + j).choose j : ℚ) = (i + j).factorial / (j.factorial * i.factorial) := by
    rw [add_comm i j, Nat.cast_add_choose]
  have e4 : ((i' + j').choose j' : ℚ) = (i' + j').factorial / (j'.factorial * i'.factorial) := by
    rw [add_comm i' j', Nat.cast_add_choose]
  rw [e1, e2, e3, e4, Nat.cast_add_choose, Nat.cast_add_choose]
  have h := fun n => Nat.cast_ne_zero (R := ℚ).2 (Nat.factorial_ne_zero n)
  have h1 := h i
  have h2 := h i'
  have h3 := h j
  have h4 := h j'
  have h5 := h (i + j)
  have h6 := h (i' + j')
  have h7 := h (i + i')
  have h8 := h (j + j')
  field_simp

/-- the summand indexed by the size `m` of the subset and the number `j` of its negative elements -/
def G (M l m j : ℕ) : ℚ :=
  (M.choose m : ℚ) * m.choose j * (M - m).choose (l - j) * (W (m - j) j * W (M - m - (l - j)) (l - j))

theorem inner (p l j : ℕ) (hj : j ≤ l) :
    ∑ m ∈ range (p + l + 1), G (p + l) l m j =
      ∑ i ∈ range (p + 1), ((p + l).choose l : ℚ) *
        ((p.choose i : ℚ) * ((l.choose j : ℚ) * (W i j * W (p - i) (l - j)))) := by
  symm
  refine Finset.sum_of_injOn (fun i => i + j) ?_ ?_ ?_ ?_
  · intro a _ b _ h; simpa using h
  · intro a ha
    simp only [Finset.coe_range, Set.mem_Iio] at ha ⊢; omega
  · intro m hm hm'
    simp only [Finset.coe_range, Set.mem_image, Set.mem_Iio, not_exists, not_and] at hm'
    have hm := Finset.mem_range.1 hm
    unfold G
    rcases Nat.lt_or_ge m j with h | h
    · rw [Nat.choose_eq_zero_of_lt h]; simp
    · have := hm' (m - j)
      rw [Nat.choose_eq_zero_of_lt (show p + l - m < l - j by omega)]; simp
  · intro i hi
    have hi := Finset.mem_range.1 hi
    obtain ⟨i', rfl⟩ : ∃ i', p = i + i' := ⟨p - i, by omega⟩
    obtain ⟨j', rfl⟩ : ∃ j', l = j + j' := ⟨l - j, by omega⟩
    have hh := multi i i' j j'
    simp only [G]
    rw [show i + i' + (j + j') - (i + j) = i' + j' by omega, show j + j' - j = j' by omega,
      show i + j - j = i by omega, show i' + j' - j' = i' by omega, show i + i' - i = i' by omega]
    linear_combination (-(W i j * W i' j')) * hh

theorem fG (a b l : ℕ) (j : ℕ) (hj : j ≤ l) :
    ((a + b + 2).choose (a + 1) : ℚ) * f a b (j, l - j) = G (a + b + 2) l (a + 1) j := by
  unfold f G
  rw [show a + b + 2 - (a + 1) = b + 1 by omega]
  rcases Nat.lt_or_ge (a + 1) j with h | h
  · rw [Nat.choose_eq_zero_of_lt h]; simp
  rcases Nat.lt_or_ge (b + 1) (l - j) with h' | h'
  · simp only [Nat.choose_eq_zero_of_lt h']; simp
  obtain ⟨k, hk⟩ : ∃ k, l - j = k := ⟨_, rfl⟩
  simp only [hk] at *
  have e1 : W (a + 1 - j) j = ((a : ℚ) - 2 * j + 1) ^ a := by
    rw [W, if_neg (by omega), Nat.cast_sub h, show a + 1 - j + j - 1 = a by omega]
    push_cast; ring
  have e2 : W (b + 1 - k) k = ((b : ℚ) - 2 * k + 1) ^ b := by
    rw [W, if_neg (by omega), Nat.cast_sub h', show b + 1 - k + k - 1 = b by omega]
    push_cast; ring
  rw [e1, e2]; ring

theorem total (n l : ℕ) (hn : 1 ≤ n) (hl : 1 ≤ l) :
    ∑ m ∈ range (n + 1 + 1), ∑ j ∈ range (l + 1), G (n + 1) l m j =
      2 * (n : ℚ) * (n + 1).choose l * ((n : ℚ) - 2 * l + 1) ^ (n - 1) := by
  rcases Nat.lt_or_ge (n + 1) l with h | h
  · rw [Nat.choose_eq_zero_of_lt h]
    simp only [Nat.cast_zero, mul_zero, zero_mul]
    refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun j hj => ?_
    have hm := Finset.mem_range.1 hm
    have hj := Finset.mem_range.1 hj
    unfold G
    rcases Nat.lt_or_ge m j with h1 | h1
    · rw [Nat.choose_eq_zero_of_lt h1]; simp
    · rw [Nat.choose_eq_zero_of_lt (show n + 1 - m < l - j by omega)]; simp
  · obtain ⟨p, hp⟩ : ∃ p, n + 1 = p + l := ⟨n + 1 - l, by omega⟩
    have hpq : (n : ℚ) + 1 = p + l := by exact_mod_cast hp
    rw [Finset.sum_comm, hp]
    rw [Finset.sum_congr rfl fun j hj => inner p l j (by have := Finset.mem_range.1 hj; omega),
      Finset.sum_comm]
    simp only [← Finset.mul_sum]
    have hb := bin p l (by omega)
    simp only [← Finset.mul_sum] at hb
    rw [hb, show n - 1 = p + l - 2 by omega, show (n : ℚ) - 2 * l + 1 = p - l by linarith,
      show (n : ℚ) = p + l - 1 by linarith]
    ring

end OMA.P_mo_275365_c2

theorem OMA.solution : type_of% @OMA.S_mo_275365_c2.main := by
  intro n l hn hl
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  have ht := OMA.P_mo_275365_c2.total (N + 1) l hn hl
  rw [Nat.add_sub_cancel] at ht ⊢
  have hz0 : ∑ j ∈ Finset.range (l + 1), OMA.P_mo_275365_c2.G (N + 1 + 1) l 0 j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simp [OMA.P_mo_275365_c2.G, OMA.P_mo_275365_c2.W]
    · simp [OMA.P_mo_275365_c2.G, Nat.choose_eq_zero_of_lt h]
  have hz1 : ∑ j ∈ Finset.range (l + 1), OMA.P_mo_275365_c2.G (N + 1 + 1) l (N + 1 + 1) j = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases Nat.eq_zero_or_pos (l - j) with h | h
    · simp [OMA.P_mo_275365_c2.G, OMA.P_mo_275365_c2.W, h]
    · simp [OMA.P_mo_275365_c2.G, Nat.choose_eq_zero_of_lt h]
  rw [Finset.sum_range_succ, hz1, add_zero, Finset.sum_range_succ', hz0, add_zero] at ht
  have hterm : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal N, (N.choose p.1 : ℚ) *
        (((p.1 : ℚ) + 1) ^ ((p.1 : ℤ) - 1) * ((p.2 : ℚ) - 2 * l + 1) ^ p.2 *
            (p.2.choose (l - 1) : ℚ) +
          (l : ℚ) * ∑ q ∈ (Finset.HasAntidiagonal.antidiagonal l).filter
              (fun q => 1 ≤ q.1 ∧ 1 ≤ q.2),
            (((p.1 : ℚ) - 2 * q.1 + 1) ^ p.1 * (p.1.choose (q.1 - 1) : ℚ) * (1 / (q.1 : ℚ)) *
              (((p.2 : ℚ) - 2 * q.2 + 1) ^ p.2 * (p.2.choose (q.2 - 1) : ℚ) * (1 / (q.2 : ℚ)))) +
          ((p.2 : ℚ) + 1) ^ ((p.2 : ℤ) - 1) * ((p.1 : ℚ) - 2 * l + 1) ^ p.1 *
            (p.1.choose (l - 1) : ℚ)) =
      (l : ℚ) / ((N + 1) * (N + 2)) * ∑ j ∈ Finset.range (l + 1),
        OMA.P_mo_275365_c2.G (N + 1 + 1) l (p.1 + 1) j := by
    rintro ⟨a, b⟩ hab
    have hab := Finset.HasAntidiagonal.mem_antidiagonal.1 hab
    simp only at hab
    subst hab
    have ho := OMA.P_mo_275365_c2.outer a b
    have hs : ∑ j ∈ Finset.range (l + 1), OMA.P_mo_275365_c2.G (a + b + 1 + 1) l (a + 1) j =
        ((a + b + 2).choose (a + 1) : ℚ) *
          ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l, OMA.P_mo_275365_c2.f a b q := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj =>
        (OMA.P_mo_275365_c2.fG a b l j (by have := Finset.mem_range.1 hj; omega)).symm
    rw [hs]
    simp only
    rw [OMA.P_mo_275365_c2.bracket a b l hl]
    push_cast
    linear_combination ((l : ℚ) * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal l,
      OMA.P_mo_275365_c2.f a b q) * ho
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only
  rw [ht]
  have hc := OMA.P_mo_275365_c2.chdiv (N + 1) l hl
  have hl0 : (l : ℚ) ≠ 0 := by positivity
  have hc' : ((N + 1).choose (l - 1) : ℚ) =
      l * (((N + 1 + 1).choose l : ℚ) / (((N + 1 : ℕ) : ℚ) + 1)) := by
    rw [← hc]; field_simp
  rw [hc']
  have h1 : (N : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (N : ℚ) + 2 ≠ 0 := by positivity
  have h3 : (N : ℚ) + 1 + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring
