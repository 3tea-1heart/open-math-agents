import OMAStatements.S_oeis_a395726_c2
import Mathlib

/-!
Proof of oeis-a395726-c2. Outline.

Columns are indexed by blocks: every `k ≥ 1` is `tri (G+1) + r` with `1 ≤ r ≤ G+1`, where
`tri F = F (F-1) / 2`, and then `f k = G+1`, `t k = r` (`exists_block`, `f_block`, `t_block`).
In these coordinates the rule of the array reads
`A (n+1) (tri (G+1) + r) = A (n+1) (tri G + (r-1)) + (G+1) A n (tri (G+1) + r)` (`recA`).

`master`: `A n (tri (G+1) + r) = r S2(n+G, G+1) + S2(n+G, G)` for `0 ≤ r ≤ G+1`, by induction.
Conjecture 3 follows since consecutive columns differ by `S2(n+G, G+1)` (`diff`).

Conjecture 2: the column series `Gs k` satisfies `Gs k (1 - f(k) X) = Gs (k - f k)` (`Grec`),
so by induction it is the reciprocal of the product of `1 - c X` over `c` in `0..G+1` with
`G+2-r` left out (`colProd`); `prodIf` identifies this with the printed product.

Conjecture 1: with `Rsum` the printed sum, `(F-1)! A n k = Rsum n F r` by induction on the
block and on `n` (`conj1`); the step is a termwise binomial identity and the case `n = 0` is
the vanishing of high finite differences of polynomials (`base_sum`).
-/

namespace OMA.P_oeis_a395726_c2
open OMA.S_oeis_a395726_c2 Finset


theorem A_zero (k : ℕ) : A 0 k = 1 := by rw [A]
theorem A_succ_zero (n : ℕ) : A (n + 1) 0 = 0 := by rw [A]
theorem A_succ_succ (n k : ℕ) :
    A (n + 1) (k + 1) = A (n + 1) (k + 1 - f (k + 1)) + f (k + 1) * A n (k + 1) := by rw [A]

/-- `tri F = F (F-1) / 2`, the number of columns before the block with `f = F`. -/
def tri (F : ℕ) : ℕ := F * (F - 1) / 2

theorem tri_zero : tri 0 = 0 := by simp [tri]
theorem tri_one : tri 1 = 0 := by simp [tri]
theorem tri_succ (F : ℕ) : tri (F + 1) = tri F + F := by
  rcases F with _ | G
  · simp [tri]
  · unfold tri
    simp only [Nat.add_sub_cancel]
    rw [show (G + 1 + 1) * (G + 1) = G * (G + 1) + 2 * (G + 1) by ring,
      show (G + 1) * G = G * (G + 1) by ring]
    omega
theorem two_tri (G : ℕ) : 2 * tri (G + 1) = (G + 1) * G := by
  induction G with
  | zero => simp [tri_one]
  | succ G ih => rw [tri_succ]; nlinarith

theorem f_block (G r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ G + 1) : f (tri (G + 1) + r) = G + 1 := by
  unfold f
  have hT := two_tri G
  have e1 : (2 * G + 1) ^ 2 = 4 * ((G + 1) * G) + 1 := by ring
  have e2 : (2 * G + 3) ^ 2 = 4 * ((G + 1) * G) + 8 * G + 9 := by ring
  have lo : 2 * G + 1 ≤ Nat.sqrt (8 * (tri (G + 1) + r) - 7) :=
    Nat.le_sqrt'.mpr (by omega)
  have hi : Nat.sqrt (8 * (tri (G + 1) + r) - 7) < 2 * G + 3 :=
    Nat.sqrt_lt'.mpr (by omega)
  omega

theorem t_block (G r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ G + 1) : t (tri (G + 1) + r) = r := by
  unfold t
  rw [f_block G r h1 h2]
  show tri (G + 1) + r - tri (G + 1) = r
  omega

theorem exists_block (k : ℕ) (hk : 1 ≤ k) :
    ∃ G r, 1 ≤ r ∧ r ≤ G + 1 ∧ k = tri (G + 1) + r := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨0, 1, le_rfl, le_rfl, by simp [tri_one]⟩
  | succ k hk ih =>
    obtain ⟨G, r, h1, h2, rfl⟩ := ih
    by_cases h : r ≤ G
    · exact ⟨G, r + 1, by omega, by omega, by omega⟩
    · exact ⟨G + 1, 1, le_rfl, by omega, by rw [tri_succ (G + 1)]; omega⟩

/-- The rule of the array in block coordinates. -/
theorem recA (n G r : ℕ) (h1 : 1 ≤ r) (h2 : r ≤ G + 1) :
    A (n + 1) (tri (G + 1) + r) =
      A (n + 1) (tri G + (r - 1)) + (G + 1) * A n (tri (G + 1) + r) := by
  obtain ⟨k, hk⟩ : ∃ k, tri (G + 1) + r = k + 1 := ⟨tri (G + 1) + r - 1, by omega⟩
  have h := A_succ_succ n k
  rw [← hk, f_block G r h1 h2] at h
  rw [h, show tri (G + 1) + r - (G + 1) = tri G + (r - 1) by rw [tri_succ]; omega]

/-- The columns in terms of Stirling numbers of the second kind. -/
theorem master : ∀ G r, r ≤ G + 1 → ∀ n,
    A n (tri (G + 1) + r) = r * Nat.stirlingSecond (n + G) (G + 1) + Nat.stirlingSecond (n + G) G := by
  intro G
  induction G using Nat.strong_induction_on with
  | _ G ih =>
    have h0 : ∀ n, A n (tri (G + 1)) = Nat.stirlingSecond (n + G) G := by
      intro n
      rcases G with _ | H
      · rw [tri_one]
        rcases n with _ | n
        · simp [A_zero]
        · simp [A_succ_zero]
      · rw [tri_succ (H + 1), ih H (by omega) (H + 1) le_rfl n]
        exact (Nat.stirlingSecond_succ_succ (n + H) H).symm
    intro r hr n
    rcases r with _ | s
    · simpa using h0 n
    · induction n with
      | zero =>
        rw [A_zero, Nat.zero_add, Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_succ_self G),
          Nat.stirlingSecond_self]
        omega
      | succ n ihn =>
        rw [recA n G (s + 1) (by omega) hr, ihn, Nat.add_sub_cancel]
        rcases G with _ | H
        · obtain rfl : s = 0 := by omega
          have e := h0 (n + 1)
          rw [tri_one] at e
          rw [tri_zero, e]
          have e1 := Nat.stirlingSecond_succ_succ n 0
          simp only [Nat.add_zero, Nat.zero_add] at e1 ⊢
          rw [e1]
          ring
        · rw [ih H (by omega) s (by omega) (n + 1)]
          have e1 := Nat.stirlingSecond_succ_succ (n + H + 1) (H + 1)
          have e2 := Nat.stirlingSecond_succ_succ (n + H + 1) H
          rw [show n + 1 + (H + 1) = n + H + 1 + 1 by omega, e1, e2,
            show n + 1 + H = n + H + 1 by omega, show n + (H + 1) = n + H + 1 by omega]
          ring

/-- Consecutive columns differ by one Stirling number. -/
theorem diff (n k : ℕ) : A n (k + 1) = A n k + Nat.stirlingSecond (n + f (k + 1) - 1) (f (k + 1)) := by
  obtain ⟨G, r, h1, h2, hk⟩ := exists_block (k + 1) (by omega)
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  have hk' : k = tri (G + 1) + s := by omega
  rw [hk, f_block G (s + 1) h1 h2, master G (s + 1) h2 n, hk', master G s (by omega) n,
    show n + (G + 1) - 1 = n + G by omega]
  ring

theorem conj3 (n k : ℕ) (hn : 0 < n) :
    A n k = ∑ j ∈ Icc 1 k, Nat.stirlingSecond (n + f j - 1) (f j) := by
  induction k with
  | zero =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp [A_succ_zero]
  | succ k ih => rw [Finset.sum_Icc_succ_top (by omega), ← ih, diff]

open PowerSeries in
/-- The column series. -/
noncomputable def Gs (k : ℕ) : PowerSeries ℚ := PowerSeries.mk fun n => (A n k : ℚ)

open PowerSeries in
theorem Grec (k : ℕ) (hk : 1 ≤ k) : Gs k * (1 - C ((f k : ℕ) : ℚ) * X) = Gs (k - f k) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  ext n
  rcases n with _ | n
  · simp [Gs, A_zero]
  · rw [mul_sub, mul_one, map_sub, ← mul_assoc, coeff_succ_mul_X, mul_comm (Gs (j + 1)),
      coeff_C_mul]
    simp only [Gs, coeff_mk]
    rw [A_succ_succ]
    push_cast
    ring

open PowerSeries in
/-- The product of `1 - c X` over `c` in `0..F` with `m` left out. -/
noncomputable def Pset (F m : ℕ) : PowerSeries ℚ :=
  ∏ c ∈ (range (F + 1)).erase m, (1 - C ((c : ℕ) : ℚ) * X)

open PowerSeries in
theorem Pset_succ (F m : ℕ) (hm : m ≤ F) :
    Pset (F + 1) m = (1 - C ((F + 1 : ℕ) : ℚ) * X) * Pset F m := by
  unfold Pset
  rw [Finset.range_add_one (n := F + 1), Finset.erase_insert_of_ne (by omega),
    Finset.prod_insert (by simp)]

open PowerSeries in
theorem Pset_self (F : ℕ) : Pset F F = ∏ c ∈ range F, (1 - C ((c : ℕ) : ℚ) * X) := by
  unfold Pset
  rw [Finset.range_add_one, Finset.erase_insert (by simp)]

open PowerSeries in
theorem colProd : ∀ G r, 1 ≤ r → r ≤ G + 1 →
    Gs (tri (G + 1) + r - 1) * Pset (G + 1) (G + 2 - r) = 1 := by
  intro G
  induction G using Nat.strong_induction_on with
  | _ G ih =>
    intro r h1 h2
    rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | hr
    · rw [show G + 2 - 1 = G + 1 by omega, Pset_self, Nat.add_sub_cancel]
      rcases G with _ | H
      · rw [tri_one]
        have : Gs 0 = 1 := by
          ext n
          rcases n with _ | n
          · simp [Gs, A_zero]
          · simp [Gs, A_succ_zero]
        rw [this]
        simp
      · have hk : 1 ≤ tri (H + 1 + 1) := by rw [tri_succ]; omega
        have hf : f (tri (H + 1 + 1)) = H + 1 := by
          rw [tri_succ (H + 1)]; exact f_block H (H + 1) (by omega) le_rfl
        have hG := Grec _ hk
        rw [hf, show tri (H + 1 + 1) - (H + 1) = tri (H + 1) + 1 - 1 by
          rw [tri_succ (H + 1)]; omega] at hG
        have hI := ih H (by omega) 1 le_rfl (by omega)
        rw [show H + 2 - 1 = H + 1 by omega, Pset_self] at hI
        rw [Finset.prod_range_succ, mul_comm (∏ c ∈ range (H + 1), _), ← mul_assoc, hG, hI]
    · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
      obtain ⟨H, rfl⟩ : ∃ H, G = H + 1 := ⟨G - 1, by omega⟩
      have hk : 1 ≤ tri (H + 1 + 1) + (s + 2) - 1 := by omega
      have hf : f (tri (H + 1 + 1) + (s + 2) - 1) = H + 2 := by
        rw [show tri (H + 1 + 1) + (s + 2) - 1 = tri (H + 1 + 1) + (s + 1) by omega]
        exact f_block (H + 1) (s + 1) (by omega) (by omega)
      have hG := Grec _ hk
      rw [hf, show tri (H + 1 + 1) + (s + 2) - 1 - (H + 2) = tri (H + 1) + (s + 1) - 1 by
        rw [tri_succ (H + 1)]; omega] at hG
      have hI := ih H (by omega) (s + 1) (by omega) (by omega)
      rw [show H + 2 - (s + 1) = H + 1 - s by omega] at hI
      rw [show H + 1 + 2 - (s + 2) = H + 1 - s by omega, Pset_succ (H + 1) _ (by omega),
        ← mul_assoc, hG, hI]

open PowerSeries in
theorem prodIf (m N : ℕ) (h : m ≤ N) :
    ∏ j ∈ range N, (1 - C ((j : ℚ) + if m ≤ j then 1 else 0) * X) = Pset N m := by
  induction N, h using Nat.le_induction with
  | base =>
    rw [Pset_self]
    refine Finset.prod_congr rfl fun j hj => ?_
    rw [if_neg (by simpa using Finset.mem_range.mp hj)]
    simp
  | succ N hN ih =>
    rw [Finset.prod_range_succ, ih, if_pos hN, Pset_succ N m hN, mul_comm]
    push_cast
    rfl

open PowerSeries in
theorem conj2 (k : ℕ) :
    PowerSeries.mk (fun n => (A n k : ℚ)) *
      ∏ j ∈ Finset.range (f (k + 1)),
        (1 - PowerSeries.C ((j : ℚ) + if t (k + 1) > f (k + 1) - j then 1 else 0) *
          PowerSeries.X) = 1 := by
  obtain ⟨G, r, h1, h2, hk⟩ := exists_block (k + 1) (by omega)
  rw [hk, f_block G r h1 h2, t_block G r h1 h2]
  have hp : ∏ j ∈ range (G + 1), (1 - C ((j : ℚ) + if r > G + 1 - j then 1 else 0) * X)
      = Pset (G + 1) (G + 2 - r) := by
    rw [← prodIf (G + 2 - r) (G + 1) (by omega)]
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    have hiff : (r > G + 1 - j) ↔ (G + 2 - r ≤ j) := by omega
    simp only [hiff]
  rw [hp]
  have := colProd G r h1 h2
  rw [show tri (G + 1) + r - 1 = k by omega] at this
  exact this

/-- The sum of conjecture 1 (without the division), for `f k = F` and `t k = r`. -/
noncomputable def Rsum (n F r : ℕ) : ℚ :=
  ∑ j ∈ Icc 1 F, ((F - 1).choose (j - 1) : ℚ) * ((F : ℚ) - (r : ℚ) - (j : ℚ)) *
    (j : ℚ) ^ (n + F - 2) * (-1) ^ (F + j + 1)

theorem Icc_range (g : ℕ → ℚ) (N : ℕ) : ∑ j ∈ Icc 1 N, g j = ∑ i ∈ range N, g (i + 1) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_range_succ, ih]

theorem Rsum_two (n G r : ℕ) : Rsum n (G + 2) r =
    ∑ i ∈ range (G + 2), ((G + 1).choose i : ℚ) * ((G : ℚ) + 1 - r - i) *
      ((i : ℚ) + 1) ^ (n + G) * (-1) ^ (G + i) := by
  unfold Rsum
  rw [Icc_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (-1 : ℚ) ^ (G + 2 + (i + 1) + 1) = (-1) ^ (G + i) := by
    rw [show G + 2 + (i + 1) + 1 = (G + i) + 2 * 2 by omega, pow_add, pow_mul]
    norm_num
  rw [hs, show n + (G + 2) - 2 = n + G by omega]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

theorem Rsum_succ (n G r : ℕ) : Rsum (n + 1) (G + 1) r =
    ∑ i ∈ range (G + 1), (G.choose i : ℚ) * ((G : ℚ) - r - i) *
      ((i : ℚ) + 1) ^ (n + G) * (-1) ^ (G + i + 1) := by
  unfold Rsum
  rw [Icc_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : (-1 : ℚ) ^ (G + 1 + (i + 1) + 1) = (-1) ^ (G + i + 1) := by
    rw [show G + 1 + (i + 1) + 1 = (G + i + 1) + 2 * 1 by omega, pow_add, pow_mul]
    norm_num
  rw [hs, show n + 1 + (G + 1) - 2 = n + G by omega]
  simp only [Nat.add_sub_cancel]
  push_cast
  ring

/-- Top finite difference of `x^N`, evaluated at `1`. -/
theorem fd_top (N : ℕ) :
    ∑ k ∈ range (N + 1), ((-1 : ℚ) ^ (N - k) * (N.choose k : ℚ)) * ((k : ℚ) + 1) ^ N
      = (N.factorial : ℚ) := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun x : ℚ => x ^ N) N 1
  rw [fwdDiff_iter_eq_factorial] at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [show ((N.factorial : ℚ → ℚ) 1) = (N.factorial : ℚ) from rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- A finite difference of order `N+1` kills `x^N`. -/
theorem fd_low (N : ℕ) :
    ∑ k ∈ range (N + 2), ((-1 : ℚ) ^ (N + 1 - k) * ((N + 1).choose k : ℚ)) * ((k : ℚ) + 1) ^ N
      = 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℚ) (fun x : ℚ => x ^ N) (N + 1) 1
  rw [fwdDiff_iter_pow_eq_zero_of_lt (Nat.lt_succ_self N)] at h
  simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one] at h
  rw [show ((0 : ℚ → ℚ) 1) = (0 : ℚ) from rfl] at h
  rw [h]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  ring

/-- The case `n = 0` of conjecture 1 for `F = H + 2`. -/
theorem base_sum (H r : ℕ) :
    ∑ i ∈ range (H + 2), ((H + 1).choose i : ℚ) * ((H : ℚ) + 1 - r - i) *
      ((i : ℚ) + 1) ^ H * (-1) ^ (H + i) = ((H + 1).factorial : ℚ) := by
  have e1 := fd_top (H + 1)
  have e0 := fd_low H
  have key : ∑ i ∈ range (H + 2), ((H + 1).choose i : ℚ) * ((H : ℚ) + 1 - r - i) *
      ((i : ℚ) + 1) ^ H * (-1) ^ (H + i)
      = ∑ k ∈ range (H + 1 + 1), ((-1 : ℚ) ^ (H + 1 - k) * ((H + 1).choose k : ℚ)) *
          ((k : ℚ) + 1) ^ (H + 1)
        - ((H : ℚ) + 2 - r) * ∑ k ∈ range (H + 2),
          ((-1 : ℚ) ^ (H + 1 - k) * ((H + 1).choose k : ℚ)) * ((k : ℚ) + 1) ^ H := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    have hs : (-1 : ℚ) ^ (H + i) = -(-1) ^ (H + 1 - i) := by
      have h2 : (-1 : ℚ) ^ (H + i + 1) = (-1) ^ (H + 1 - i) := by
        rw [show H + i + 1 = (H + 1 - i) + 2 * i by omega, pow_add, pow_mul]
        simp
      rw [← h2, pow_succ]
      ring
    rw [hs, pow_succ]
    ring
  rw [key, e1, e0]
  ring

theorem A_one (n : ℕ) : A n 1 = 1 := by
  induction n with
  | zero => exact A_zero 1
  | succ n ih =>
    have h := recA n 0 1 le_rfl le_rfl
    rw [tri_one, tri_zero] at h
    simp only [Nat.zero_add, Nat.sub_self] at h
    rw [h, A_succ_zero, ih]

theorem choose_cast (H i : ℕ) :
    ((H + 1).choose i : ℚ) * ((H : ℚ) + 1 - i) = ((H : ℚ) + 1) * (H.choose i : ℚ) := by
  by_cases hi : i ≤ H + 1
  · have h := Nat.choose_mul_succ_eq H i
    have h' : ((H.choose i * (H + 1) : ℕ) : ℚ)
        = (((H + 1).choose i * (H + 1 - i) : ℕ) : ℚ) := by rw [h]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi] at h'
    push_cast at h'
    linarith
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem Rsum_succ_ext (n G r : ℕ) : Rsum (n + 1) (G + 1) r =
    ∑ i ∈ range (G + 2), (G.choose i : ℚ) * ((G : ℚ) - r - i) *
      ((i : ℚ) + 1) ^ (n + G) * (-1) ^ (G + i + 1) := by
  rw [Rsum_succ, Finset.sum_range_succ _ (G + 1), Nat.choose_succ_self]
  simp

theorem Rsum_succ_ext2 (n G r : ℕ) : Rsum (n + 1) (G + 1) r =
    ∑ i ∈ range (G + 3), (G.choose i : ℚ) * ((G : ℚ) - r - i) *
      ((i : ℚ) + 1) ^ (n + G) * (-1) ^ (G + i + 1) := by
  rw [Rsum_succ_ext, Finset.sum_range_succ _ (G + 2),
    Nat.choose_eq_zero_of_lt (show G < G + 2 by omega)]
  simp

/-- Step identity for `r ≥ 2`. -/
theorem step_two (n H s : ℕ) : Rsum (n + 1) (H + 2) (s + 2) =
    ((H : ℚ) + 1) * Rsum (n + 1) (H + 1) (s + 1) + ((H : ℚ) + 2) * Rsum n (H + 2) (s + 2) := by
  rw [Rsum_two, Rsum_two, Rsum_succ_ext, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc := choose_cast H i
  have hx : ((i : ℚ) + 1) ^ (n + 1 + H) = ((i : ℚ) + 1) ^ (n + H) * ((i : ℚ) + 1) := by
    rw [show n + 1 + H = n + H + 1 by omega, pow_succ]
  have hs : (-1 : ℚ) ^ (H + i + 1) = -(-1) ^ (H + i) := by rw [pow_succ]; ring
  rw [hx, hs]
  push_cast
  linear_combination (-((H : ℚ) + 1 - (s + 2) - i) * ((i : ℚ) + 1) ^ (n + H) *
    (-1) ^ (H + i)) * hc

/-- Step identity for `r = 1`, `F ≥ 3`. -/
theorem step_one (n J : ℕ) : Rsum (n + 1) (J + 3) 1 =
    ((J : ℚ) + 2) * ((J : ℚ) + 1) * Rsum (n + 1) (J + 1) (J + 1)
      + ((J : ℚ) + 3) * Rsum n (J + 3) 1 := by
  rw [Rsum_two, Rsum_two, Rsum_succ_ext2, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc1 := choose_cast (J + 1) i
  have hc0 := choose_cast J i
  have hx : ((i : ℚ) + 1) ^ (n + 1 + (J + 1))
      = ((i : ℚ) + 1) ^ (n + J) * ((i : ℚ) + 1) * ((i : ℚ) + 1) := by
    rw [show n + 1 + (J + 1) = n + J + 1 + 1 by omega, pow_succ, pow_succ]
  have hx' : ((i : ℚ) + 1) ^ (n + (J + 1)) = ((i : ℚ) + 1) ^ (n + J) * ((i : ℚ) + 1) := by
    rw [show n + (J + 1) = n + J + 1 by omega, pow_succ]
  have hs : (-1 : ℚ) ^ (J + 1 + i) = (-1) ^ (J + i + 1) := by
    rw [show J + 1 + i = J + i + 1 by omega]
  rw [hx, hx', hs]
  push_cast at hc1 ⊢
  linear_combination (-((J : ℚ) + 1 - i) * ((i : ℚ) + 1) ^ (n + J) * ((i : ℚ) + 1) *
    (-1) ^ (J + i + 1)) * hc1 - (((J : ℚ) + 2) * ((i : ℚ) + 1) ^ (n + J) * ((i : ℚ) + 1) *
    (-1) ^ (J + i + 1)) * hc0

/-- Conjecture 1 in block coordinates, multiplied out. -/
theorem conj1' : ∀ G r, 1 ≤ r → r ≤ G + 1 → ∀ n,
    (G.factorial : ℚ) * (A n (tri (G + 1) + r) : ℚ) = Rsum n (G + 1) r := by
  intro G
  induction G using Nat.strong_induction_on with
  | _ G ih =>
    intro r h1 h2 n
    rcases G with _ | H
    · obtain rfl : r = 1 := by omega
      rw [tri_one, A_one]
      simp [Rsum]
      norm_num
    · induction n with
      | zero =>
        rw [A_zero, Rsum_two, Nat.zero_add, base_sum]
        simp
      | succ n ihn =>
        rw [recA n (H + 1) r h1 h2]
        rcases (by omega : r = 1 ∨ 2 ≤ r) with rfl | hr
        · rcases H with _ | J
          · -- F = 2, r = 1
            rw [tri_one, Nat.sub_self, Nat.add_zero, A_succ_zero]
            have e := ihn
            rw [Rsum_two] at e
            rw [Rsum_two]
            simp [Finset.sum_range_succ] at e ⊢
            rw [pow_succ]
            linarith
          · have hI := ih J (by omega) (J + 1) (by omega) le_rfl (n + 1)
            rw [step_one, ← hI, ← ihn, Nat.sub_self, Nat.add_zero, tri_succ (J + 1)]
            rw [Nat.factorial_succ (J + 1), Nat.factorial_succ J]
            push_cast
            ring_nf
        · obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
          have hI := ih H (by omega) (s + 1) (by omega) (by omega) (n + 1)
          rw [step_two, ← hI, ← ihn, Nat.factorial_succ H,
            show s + 2 - 1 = s + 1 by omega]
          push_cast
          ring

theorem conj1 (n k : ℕ) (hk : 0 < k) :
    (A n k : ℚ) = (∑ j ∈ Finset.Icc 1 (f k),
      ((f k - 1).choose (j - 1) : ℚ) * ((f k : ℚ) - (t k : ℚ) - (j : ℚ)) *
        (j : ℚ) ^ (n + f k - 2) * (-1) ^ (f k + j + 1)) / ((f k - 1).factorial : ℚ) := by
  obtain ⟨G, r, h1, h2, rfl⟩ := exists_block k hk
  rw [f_block G r h1 h2, t_block G r h1 h2]
  show (A n (tri (G + 1) + r) : ℚ) = Rsum n (G + 1) r / ((G + 1 - 1).factorial : ℚ)
  rw [Nat.add_sub_cancel, ← conj1' G r h1 h2 n]
  have hne : (G.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero G
  field_simp

theorem result :
    (∀ n k : ℕ, 0 < k →
      (A n k : ℚ) = (∑ j ∈ Finset.Icc 1 (f k),
        ((f k - 1).choose (j - 1) : ℚ) * ((f k : ℚ) - (t k : ℚ) - (j : ℚ)) *
          (j : ℚ) ^ (n + f k - 2) * (-1) ^ (f k + j + 1)) / ((f k - 1).factorial : ℚ)) ∧
    (∀ k : ℕ,
      PowerSeries.mk (fun n => (A n k : ℚ)) *
        ∏ j ∈ Finset.range (f (k + 1)),
          (1 - PowerSeries.C ((j : ℚ) + if t (k + 1) > f (k + 1) - j then 1 else 0) *
            PowerSeries.X) = 1) ∧
    (∀ n k : ℕ, 0 < n →
      A n k = ∑ j ∈ Finset.Icc 1 k, Nat.stirlingSecond (n + f j - 1) (f j)) :=
  ⟨conj1, conj2, conj3⟩

end OMA.P_oeis_a395726_c2

theorem OMA.solution : type_of% @OMA.S_oeis_a395726_c2.main := OMA.P_oeis_a395726_c2.result
