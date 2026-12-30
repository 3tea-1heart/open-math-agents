import OMAStatements.S_oeis_a238879_c2
import Mathlib

namespace OMA.OEISA238879C2

open OMA.S_oeis_a238879_c2

open OMA.S_oeis_a238879_c2

theorem T_congr {p q p' q' : ℕ} (h1 : p = p') (h2 : q = q') : T p q = T p' q' := by
  rw [h1, h2]

theorem ch_congr {u u' v v' : ℕ} (h1 : u = u') (h2 : v = v') : u.choose v = u'.choose v' := by
  rw [h1, h2]

theorem T_zz : T 0 0 = 1 := by
  rw [T, if_pos ⟨rfl, rfl⟩]

theorem T_lt (p q : ℕ) (h : q < p) : T p q = 0 := by
  have h0 : ¬ (p = 0 ∧ q = 0) := by omega
  rw [T, if_neg h0, if_pos h]

theorem T_unfold (p q : ℕ) (h0 : ¬ (p = 0 ∧ q = 0)) (hpq : p ≤ q) :
    T p q = (if 2 ≤ p then T (p - 2) q else 0) +
      q % 2 * (if 1 ≤ p then T (p - 1) (q - 1) else 0) +
      (if 2 ≤ q then T p (q - 2) else 0) := by
  conv_lhs => rw [T]
  simp only [if_neg h0, if_neg (not_lt.mpr hpq), dite_eq_ite]

theorem T_even (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hq : q % 2 = 0) :
    T p q = T (p - 2) q + T p (q - 2) := by
  have h0 : ¬ (p = 0 ∧ q = 0) := by omega
  have hq2 : 2 ≤ q := by omega
  rw [T_unfold p q h0 hpq, if_pos hp, hq, zero_mul, add_zero, if_pos hq2]

theorem T_col (q : ℕ) (hq2 : 2 ≤ q) (hq : q % 2 = 0) : T 0 q = T 0 (q - 2) := by
  have h0 : ¬ ((0 : ℕ) = 0 ∧ q = 0) := by omega
  have h2 : ¬ (2 ≤ 0) := by omega
  rw [T_unfold 0 q h0 (Nat.zero_le q), if_neg h2, hq, zero_mul, add_zero, zero_add, if_pos hq2]

theorem T_col_one : ∀ d : ℕ, T 0 (2 * d) = 1 := by
  intro d
  induction d with
  | zero => exact T_zz
  | succ d ih =>
    rw [T_col (2 * (d + 1)) (by omega) (by omega),
      T_congr (rfl : 0 = 0) (show 2 * (d + 1) - 2 = 2 * d by omega)]
    exact ih

theorem T_oo (p q : ℕ) (hp : 1 ≤ p) (hpq : p ≤ q) (hq : q % 2 = 1) :
    T p q = (if 2 ≤ p then T (p - 2) q else 0) + T (p - 1) (q - 1) +
      (if 2 ≤ q then T p (q - 2) else 0) := by
  have h0 : ¬ (p = 0 ∧ q = 0) := by omega
  rw [T_unfold p q h0 hpq, hq, one_mul, if_pos hp]

theorem T_par : ∀ s p q : ℕ, p + q = s → (p + q) % 2 = 1 → T p q = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro p q hs hodd
    by_cases hlt : q < p
    · exact T_lt p q hlt
    · have hpq : p ≤ q := by omega
      have h0 : ¬ (p = 0 ∧ q = 0) := by omega
      have t1 : (if 2 ≤ p then T (p - 2) q else 0) = 0 := by
        split_ifs with h
        · exact ih (p - 2 + q) (by omega) (p - 2) q rfl (by omega)
        · rfl
      have t2 : (if 1 ≤ p then T (p - 1) (q - 1) else 0) = 0 := by
        split_ifs with h
        · exact ih (p - 1 + (q - 1)) (by omega) (p - 1) (q - 1) rfl (by omega)
        · rfl
      have t3 : (if 2 ≤ q then T p (q - 2) else 0) = 0 := by
        split_ifs with h
        · exact ih (p + (q - 2)) (by omega) p (q - 2) rfl (by omega)
        · rfl
      have hu := T_unfold p q h0 hpq
      rw [t1, t2, t3] at hu
      omega

theorem algB (k d t1 t3 x y : ℤ) (hk : 0 < k + d) (h1 : (k + d + 1) * t1 = (d + 2) * x)
    (h3 : (k + d) * t3 = d * y) (ha : k * y = (k + d) * x) :
    (k + d + 1) * (t1 + t3) = (d + 1) * (x + y) := by
  have h : (k + d) * ((k + d + 1) * (t1 + t3)) = (k + d) * ((d + 1) * (x + y)) := by
    linear_combination (k + d) * h1 + (k + d + 1) * h3 - ha
  exact mul_left_cancel₀ (ne_of_gt hk) h

theorem algU (k d t2 x y : ℤ) (hk : 0 < k + d + 1) (h2 : (k + d + 1) * t2 = (d + 1) * y)
    (ha : k * y = (k + d + 1) * x) :
    (d + 2) * x + t2 + d * y = (d + 1) * (x + y) := by
  have h : (k + d + 1) * ((d + 2) * x + t2 + d * y) = (k + d + 1) * ((d + 1) * (x + y)) := by
    linear_combination h2 - ha
  exact mul_left_cancel₀ (ne_of_gt hk) h

theorem CF : ∀ s i d p q n : ℕ, 2 * i + d = s → p = 2 * i → q = 2 * (i + d) → n = 2 * i + d →
    ((i + d + 1) * T p q = (d + 1) * n.choose i ∧
      T (p + 1) (q + 1) = (d + 1) * (n + 1).choose i) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro i d p q n hs hp hq hn
    have hB : (i + d + 1) * T p q = (d + 1) * n.choose i := by
      cases i with
      | zero =>
        have hT : T p q = 1 := by
          rw [T_congr (show p = 0 by omega) (show q = 2 * d by omega)]
          exact T_col_one d
        rw [hT, Nat.choose_zero_right]
        omega
      | succ i' =>
        have hE := T_even p q (by omega) (by omega) (by omega)
        have h1 := (ih (2 * i' + (d + 1)) (by omega) i' (d + 1) (p - 2) q (n - 1) rfl
          (by omega) (by omega) (by omega)).1
        have h3 : (i' + 1 + d) * T p (q - 2) = d * (n - 1).choose (i' + 1) := by
          cases d with
          | zero => rw [T_lt p (q - 2) (by omega), Nat.mul_zero, Nat.zero_mul]
          | succ d' =>
            exact (ih (2 * (i' + 1) + d') (by omega) (i' + 1) d' p (q - 2) (n - 1) rfl
              (by omega) (by omega) (by omega)).1
        have hP : n.choose (i' + 1) = (n - 1).choose i' + (n - 1).choose (i' + 1) := by
          have h := Nat.choose_succ_succ' (n - 1) i'
          rwa [show n - 1 + 1 = n by omega] at h
        have hA := Nat.choose_succ_right_eq (n - 1) i'
        rw [show n - 1 - i' = i' + 1 + d by omega] at hA
        rw [hE, hP]
        have hz := algB ((i' : ℤ) + 1) d (T (p - 2) q) (T p (q - 2)) ((n - 1).choose i')
          ((n - 1).choose (i' + 1)) (by positivity)
          (by have h := congrArg (Nat.cast : ℕ → ℤ) h1; push_cast at h; linear_combination h)
          (by exact_mod_cast h3)
          (by have h := congrArg (Nat.cast : ℕ → ℤ) hA; push_cast at h; linear_combination h)
        have gz : (((i' + 1 + d + 1) * (T (p - 2) q + T p (q - 2)) : ℕ) : ℤ)
            = (((d + 1) * ((n - 1).choose i' + (n - 1).choose (i' + 1)) : ℕ) : ℤ) := by
          push_cast
          linear_combination hz
        exact_mod_cast gz
    refine ⟨hB, ?_⟩
    have hO := T_oo (p + 1) (q + 1) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hO
    cases i with
    | zero =>
      have hTpq : T p q = 1 := by
        rw [T_congr (show p = 0 by omega) (show q = 2 * d by omega)]
        exact T_col_one d
      rw [if_neg (show ¬ 2 ≤ p + 1 by omega), hTpq] at hO
      rw [Nat.choose_zero_right]
      cases d with
      | zero =>
        rw [if_neg (show ¬ 2 ≤ q + 1 by omega)] at hO
        omega
      | succ d' =>
        have h3 := (ih (2 * 0 + d') (by omega) 0 d' p (q - 2) (n - 1) rfl
          (by omega) (by omega) (by omega)).2
        have e3 : T (p + 1) (q + 1 - 2) = T (p + 1) (q - 2 + 1) := T_congr rfl (by omega)
        rw [if_pos (show 2 ≤ q + 1 by omega), e3, h3, Nat.choose_zero_right] at hO
        omega
    | succ i' =>
      have en : n - 1 + 1 = n := by omega
      have h1 := (ih (2 * i' + (d + 1)) (by omega) i' (d + 1) (p - 2) q (n - 1) rfl
        (by omega) (by omega) (by omega)).2
      rw [en] at h1
      have e1 : T (p + 1 - 2) (q + 1) = T (p - 2 + 1) (q + 1) := T_congr (by omega) rfl
      have h3 : T (p + 1) (q + 1 - 2) = d * n.choose (i' + 1) := by
        cases d with
        | zero => rw [T_lt (p + 1) (q + 1 - 2) (by omega), Nat.zero_mul]
        | succ d' =>
          have h := (ih (2 * (i' + 1) + d') (by omega) (i' + 1) d' p (q - 2) (n - 1) rfl
            (by omega) (by omega) (by omega)).2
          rw [en] at h
          rw [T_congr (rfl : p + 1 = p + 1) (show q + 1 - 2 = q - 2 + 1 by omega)]
          exact h
      rw [if_pos (show 2 ≤ p + 1 by omega), e1, h1, if_pos (show 2 ≤ q + 1 by omega), h3] at hO
      rw [hO, Nat.choose_succ_succ' n i']
      have hA := Nat.choose_succ_right_eq n i'
      rw [show n - i' = i' + 1 + d + 1 by omega] at hA
      have hz := algU ((i' : ℤ) + 1) d (T p q) (n.choose i') (n.choose (i' + 1)) (by positivity)
        (by exact_mod_cast hB)
        (by have h := congrArg (Nat.cast : ℕ → ℤ) hA; push_cast at h; linear_combination h)
      have gz : (((d + 1 + 1) * n.choose i' + T p q + d * n.choose (i' + 1) : ℕ) : ℤ)
          = (((d + 1) * (n.choose i' + n.choose (i' + 1)) : ℕ) : ℤ) := by
        push_cast
        linear_combination hz
      exact_mod_cast gz

theorem CFB (i d : ℕ) :
    (i + d + 1) * T (2 * i) (2 * (i + d)) = (d + 1) * (2 * i + d).choose i :=
  (CF (2 * i + d) i d (2 * i) (2 * (i + d)) (2 * i + d) rfl rfl rfl rfl).1

theorem CFU (i d : ℕ) :
    T (2 * i + 1) (2 * (i + d) + 1) = (d + 1) * (2 * i + d + 1).choose i :=
  (CF (2 * i + d) i d (2 * i) (2 * (i + d)) (2 * i + d) rfl rfl rfl rfl).2

theorem T_diag (n : ℕ) : T (2 * n) (2 * n) = catalan n := by
  have h := CFB n 0
  have h2 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  have h' : (n + 1) * T (2 * n) (2 * n) = (n + 1) * catalan n := by
    rw [h2]
    simpa using h
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h'

theorem sum_even_only (f : ℕ → ℕ) (hf : ∀ i, f (2 * i + 1) = 0) :
    ∀ N, ∑ p ∈ Finset.range (2 * N + 1), f p = ∑ i ∈ Finset.range (N + 1), f (2 * i) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 := by ring
    have e2 : 2 * N + 1 + 1 = 2 * (N + 1) := by ring
    rw [e, Finset.sum_range_succ f (2 * N + 1 + 1), Finset.sum_range_succ f (2 * N + 1), ih,
      hf N, add_zero, Finset.sum_range_succ (fun i => f (2 * i)) (N + 1), e2]

theorem sum_odd_only (f : ℕ → ℕ) (hf : ∀ i, f (2 * i) = 0) :
    ∀ N, ∑ p ∈ Finset.range (2 * N), f p = ∑ i ∈ Finset.range N, f (2 * i + 1) := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have e : 2 * (N + 1) = 2 * N + 1 + 1 := by ring
    rw [e, Finset.sum_range_succ f (2 * N + 1), Finset.sum_range_succ f (2 * N), ih, hf N,
      add_zero, Finset.sum_range_succ (fun i => f (2 * i + 1)) N]

theorem even_partial (m : ℕ) : ∀ j, j ≤ m →
    ∑ i ∈ Finset.range (j + 1), T (2 * i) (2 * m) = T (2 * j) (2 * m + 2) := by
  intro j
  induction j with
  | zero =>
    intro _
    have a1 : T (2 * 0) (2 * m) = 1 := by
      rw [T_congr (show 2 * 0 = 0 by omega) (rfl : 2 * m = 2 * m)]
      exact T_col_one m
    have a2 : T (2 * 0) (2 * m + 2) = 1 := by
      rw [T_congr (show 2 * 0 = 0 by omega) (show 2 * m + 2 = 2 * (m + 1) by omega)]
      exact T_col_one (m + 1)
    rw [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, a1, a2]
  | succ j ih =>
    intro hj
    have hE := T_even (2 * (j + 1)) (2 * m + 2) (by omega) (by omega) (by omega)
    have e1 : T (2 * (j + 1) - 2) (2 * m + 2) = T (2 * j) (2 * m + 2) := T_congr (by omega) rfl
    have e2 : T (2 * (j + 1)) (2 * m + 2 - 2) = T (2 * (j + 1)) (2 * m) := T_congr rfl (by omega)
    rw [Finset.sum_range_succ, ih (by omega), hE, e1, e2]

theorem a_even (m : ℕ) : a (2 * m) = catalan (m + 1) := by
  have h1 : a (2 * m) = ∑ i ∈ Finset.range (m + 1), T (2 * i) (2 * m) := by
    unfold a
    exact sum_even_only (fun p => T p (2 * m))
      (fun i => T_par _ (2 * i + 1) (2 * m) rfl (by omega)) m
  have hE := T_even (2 * (m + 1)) (2 * (m + 1)) (by omega) le_rfl (by omega)
  have e1 : T (2 * (m + 1) - 2) (2 * (m + 1)) = T (2 * m) (2 * m + 2) :=
    T_congr (by omega) (by omega)
  have e2 : T (2 * (m + 1)) (2 * (m + 1) - 2) = 0 := T_lt _ _ (by omega)
  rw [e1, e2, add_zero] at hE
  rw [h1, even_partial m m le_rfl, ← hE]
  exact T_diag (m + 1)

theorem odd_partial (m : ℕ) : ∀ j, j ≤ m →
    ∑ i ∈ Finset.range (j + 1), (m - i + 1) * (m + i + 1).choose i
      = (m - j) * (m + j + 2).choose j + (m + j + 3).choose j := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    rw [Finset.sum_range_succ, ih (by omega)]
    obtain ⟨e, rfl⟩ : ∃ e, m = j + 1 + e := ⟨m - (j + 1), by omega⟩
    have d1 : j + 1 + e - j = e + 1 := by omega
    have d2 : j + 1 + e - (j + 1) = e := by omega
    have p1 : (j + 1 + e + j + 3).choose (j + 1)
        = (j + 1 + e + j + 2).choose j + (j + 1 + e + j + 2).choose (j + 1) :=
      Nat.choose_succ_succ' _ _
    have p2 : (j + 1 + e + j + 4).choose (j + 1)
        = (j + 1 + e + j + 3).choose j + (j + 1 + e + j + 3).choose (j + 1) :=
      Nat.choose_succ_succ' _ _
    have s1 : j + 1 + e + (j + 1) + 1 = j + 1 + e + j + 2 := by omega
    have s2 : j + 1 + e + (j + 1) + 2 = j + 1 + e + j + 3 := by omega
    have s3 : j + 1 + e + (j + 1) + 3 = j + 1 + e + j + 4 := by omega
    rw [d1, d2, s1, s2, s3, p2, p1]
    ring

theorem a_odd (m : ℕ) : a (2 * m + 1) = A002054 (m + 1) := by
  have h1 : a (2 * m + 1) = ∑ i ∈ Finset.range (m + 1), T (2 * i + 1) (2 * m + 1) := by
    unfold a
    rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring]
    exact sum_odd_only (fun p => T p (2 * m + 1))
      (fun i => T_par _ (2 * i) (2 * m + 1) rfl (by omega)) (m + 1)
  have h2 : ∀ i ∈ Finset.range (m + 1),
      T (2 * i + 1) (2 * m + 1) = (m - i + 1) * (m + i + 1).choose i := by
    intro i hi
    have hi' : i < m + 1 := Finset.mem_range.mp hi
    have h := CFU i (m - i)
    have e1 : T (2 * i + 1) (2 * (i + (m - i)) + 1) = T (2 * i + 1) (2 * m + 1) :=
      T_congr rfl (by omega)
    have e2 : 2 * i + (m - i) + 1 = m + i + 1 := by omega
    rw [e1, e2] at h
    exact h
  have h3 : (m + m + 3).choose m = A002054 (m + 1) := by
    unfold A002054
    exact ch_congr (by omega) (by omega)
  rw [h1, Finset.sum_congr rfl h2, odd_partial m m le_rfl, Nat.sub_self, Nat.zero_mul,
    Nat.zero_add]
  exact h3

theorem main' : 
    (∀ n : ℕ, a (2 * n) = catalan (n + 1)) ∧
    (∀ n : ℕ, a (2 * n + 1) = A002054 (n + 1))
    := by
  exact ⟨a_even, a_odd⟩

end OMA.OEISA238879C2

theorem OMA.solution : type_of% @OMA.S_oeis_a238879_c2.main := by
  exact OMA.OEISA238879C2.main'
