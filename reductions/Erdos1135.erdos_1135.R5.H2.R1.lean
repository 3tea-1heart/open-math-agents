import OMAReductions.R_Erdos1135_erdos_1135_R5

-- Reduction Erdos1135.erdos_1135.R5.H2.R1 of step Erdos1135.erdos_1135.R5.H2
-- Credit: @LiamQuatrevaux
-- Non-congruence split of the n = 3 mod 4 branch into crossing existence (H1)
-- and crossing implies eventual descent (H2). The kernel-checked lemmas show that
-- every finite ballot class has arbitrary long Mersenne (all-odd) tails, so no finite
-- two-adic certificate can close these classes; see notes/erdos1135-noyau-2026-12-27.md.

namespace OMA.R_Erdos1135_erdos_1135_R5_H2_R1

open CollatzConjecture Function

private lemma oddCount_succ (T : ℕ → ℕ) (n j : ℕ) :
    ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card =
      ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card + T^[j] n % 2 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : T^[j] n % 2 = 1
  · rw [if_pos h]
    have hnot : j ∉ (Finset.range j).filter (fun i => T^[i] n % 2 = 1) := by
      simp
    rw [Finset.card_insert_of_notMem hnot, h]
  · rw [if_neg h]
    have h0 : T^[j] n % 2 = 0 := by omega
    rw [h0, Nat.add_zero]

private lemma oddCount_first (T : ℕ → ℕ) (n j : ℕ) :
    ((Finset.range (j + 1)).filter (fun i => T^[i] n % 2 = 1)).card =
      n % 2 + ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card := by
  induction j with
  | zero => simpa using oddCount_succ T n 0
  | succ j ih =>
    have h1 := oddCount_succ T n (j + 1)
    have h2 := oddCount_succ T (T n) j
    have hiter : T^[j + 1] n = T^[j] (T n) := iterate_succ_apply (f := T) j n
    rw [h1, ih, hiter, h2, Nat.add_assoc]

private lemma T_lift (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j q : ℕ) :
    T (2 ^ (j + 1) * q + n) = 2 ^ j * (3 ^ (n % 2) * q) + T n := by
  have one : ∀ x b : ℕ,
      T (2 * x + b) = (if b % 2 = 0 then 1 else 3) * x + T b := by
    intro x b
    rw [hT (2 * x + b), hT b]
    split_ifs <;> omega
  have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
  have harg : 2 ^ (j + 1) * q + n = 2 * (2 ^ j * q) + n := by
    rw [hp]; ring
  rw [harg, one (2 ^ j * q) n]
  have hcoef : (if n % 2 = 0 then 1 else 3) * (2 ^ j * q) =
      2 ^ j * (3 ^ (n % 2) * q) := by
    have hmodlt := Nat.mod_lt n (by decide : 0 < 2)
    rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
    · simp [h0]
    · have hne : n % 2 ≠ 0 := by omega
      rw [if_neg hne, h1]
      norm_num
      ring
  rw [hcoef]

private lemma affine_iterate (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j : ℕ) :
    ∃ c : ℕ, 2 ^ j * T^[j] n =
      3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n + c := by
  induction j generalizing n with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨c, hc⟩ := ih (T n)
    have hstep : 2 * T n = 3 ^ (n % 2) * n + n % 2 := by
      rw [hT n]
      have hlt := Nat.mod_lt n (by decide : 0 < 2)
      rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
      · rw [if_pos h0, h0]
        norm_num
        omega
      · have hne : n % 2 ≠ 0 := by omega
        rw [if_neg hne, h1]
        norm_num
        omega
    refine ⟨3 ^ ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card * (n % 2) + 2 * c, ?_⟩
    rw [iterate_succ_apply (f := T) j n, oddCount_first T n j]
    calc
      2 ^ (j + 1) * T^[j] (T n)
          = 2 * (2 ^ j * T^[j] (T n)) := by rw [pow_succ]; ring
      _ = 2 * (3 ^ ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card * T n + c) := by rw [hc]
      _ = 3 ^ ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card * (2 * T n) + 2 * c := by ring
      _ = 3 ^ ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card * (3 ^ (n % 2) * n + n % 2) + 2 * c := by rw [hstep]
      _ = 3 ^ (n % 2 + ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card) * n +
          (3 ^ ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card * (n % 2) + 2 * c) := by
            rw [pow_add]; ring

private lemma lift_affine (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j q : ℕ) :
    ((Finset.range j).filter (fun i => T^[i] (2 ^ j * q + n) % 2 = 1)).card =
        ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ∧
      T^[j] (2 ^ j * q + n) =
        3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * q + T^[j] n := by
  induction j generalizing n q with
  | zero => simp
  | succ j ih =>
    have hpow : (2 ^ (j + 1) * q + n) % 2 = n % 2 := by
      have hp : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
      rw [hp, Nat.mul_assoc, Nat.mul_add_mod_self_left]
    obtain ⟨hcnt, hiter⟩ := ih (T n) (3 ^ (n % 2) * q)
    constructor
    · rw [oddCount_first T (2 ^ (j + 1) * q + n) j, hpow]
      have hcard : ((Finset.range j).filter
          (fun i => T^[i] (T (2 ^ (j + 1) * q + n)) % 2 = 1)).card =
          ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card := by
        rw [T_lift T hT n j q]
        exact hcnt
      rw [hcard]
      exact (oddCount_first T n j).symm
    · rw [iterate_succ_apply (f := T) j (2 ^ (j + 1) * q + n)]
      rw [T_lift T hT n j q, hiter]
      rw [oddCount_first T n j, iterate_succ_apply (f := T) j n]
      rw [pow_add]
      ring

private lemma descent_crossing (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j : ℕ) (hdrop : T^[j] n < n) :
    3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card < 2 ^ j := by
  obtain ⟨c, hc⟩ := affine_iterate T hT n j
  have hmul2 : 2 ^ j * T^[j] n < 2 ^ j * n :=
    mul_lt_mul_of_pos_left hdrop (Nat.two_pow_pos j)
  rw [hc] at hmul2
  have hmlt : 3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n < 2 ^ j * n :=
    lt_of_le_of_lt (Nat.le_add_right _ _) hmul2
  exact Nat.lt_of_mul_lt_mul_right hmlt

private lemma up_of_slope (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (n j : ℕ) (hn : 0 < n)
    (hslope : 2 ^ j < 3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card) :
    n < T^[j] n := by
  obtain ⟨c, hc⟩ := affine_iterate T hT n j
  have hmul : 2 ^ j * n < 3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n :=
    (Nat.mul_lt_mul_right hn).mpr hslope
  have hle : 3 ^ ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card * n ≤ 2 ^ j * T^[j] n := by
    rw [hc]
    exact Nat.le_add_right _ _
  have hlt : 2 ^ j * n < 2 ^ j * T^[j] n := lt_of_lt_of_le hmul hle
  exact (Nat.mul_lt_mul_left (Nat.two_pow_pos j)).mp hlt

private lemma oddCount_add (T : ℕ → ℕ) (n j L : ℕ) :
    ((Finset.range (j + L)).filter (fun i => T^[i] n % 2 = 1)).card =
      ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card +
        ((Finset.range L).filter (fun i => T^[i] (T^[j] n) % 2 = 1)).card := by
  induction L with
  | zero => simp
  | succ L ih =>
    have h1 : ((Finset.range (j + (L + 1))).filter (fun i => T^[i] n % 2 = 1)).card =
        ((Finset.range (j + L)).filter (fun i => T^[i] n % 2 = 1)).card + T^[j + L] n % 2 := by
      have hj : j + (L + 1) = (j + L) + 1 := by omega
      rw [hj]
      exact oddCount_succ T n (j + L)
    have hiter : T^[L] (T^[j] n) = T^[j + L] n := by
      rw [show j + L = L + j by omega, iterate_add_apply]
    rw [h1, ih, oddCount_succ T (T^[j] n) L, hiter]
    omega

private lemma all_ones_of_dvd (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (L x m : ℕ) (hm : 0 < m) (hx : x + 1 = 2 ^ L * m) :
    ((Finset.range L).filter (fun i => T^[i] x % 2 = 1)).card = L := by
  induction L generalizing x m with
  | zero => simp
  | succ L ih =>
    let A := 2 ^ L * m
    have hp : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    have hx2 : x + 1 = 2 * A := by
      rw [hx, hp]; dsimp [A]; ring
    have hmod : x % 2 = 1 := by omega
    have hTx1 : T x + 1 = 2 ^ L * (3 * m) := by
      rw [hT x, if_neg (by omega : x % 2 ≠ 0)]
      have hrhs : 2 ^ L * (3 * m) = 3 * A := by dsimp [A]; ring
      rw [hrhs]
      omega
    have hrec : ((Finset.range L).filter (fun i => T^[i] (T x) % 2 = 1)).card = L :=
      ih (T x) (3 * m) (by omega) hTx1
    rw [oddCount_first T x L, hmod, hrec]
    omega

private lemma all_ones_dvd (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (j n : ℕ)
    (h : ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card = j) :
    2 ^ j ∣ n + 1 := by
  induction j generalizing n with
  | zero => exact one_dvd _
  | succ j ih =>
    have hfirst := oddCount_first T n j
    have hcardle : ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card ≤ j := by
      simpa using Finset.card_filter_le (Finset.range j)
        (fun i => T^[i] (T n) % 2 = 1)
    have hmodlt := Nat.mod_lt n (by decide : 0 < 2)
    have hpar : n % 2 = 1 := by omega
    have hrec : ((Finset.range j).filter (fun i => T^[i] (T n) % 2 = 1)).card = j := by omega
    have hdvd : 2 ^ j ∣ T n + 1 := ih (T n) hrec
    have hTx : T n = (3 * n + 1) / 2 := by
      rw [hT n, if_neg (by omega : n % 2 ≠ 0)]
    have hTx1 : T n + 1 = 3 * ((n + 1) / 2) := by
      rw [hTx]; omega
    have hx1 : n + 1 = 2 * ((n + 1) / 2) := by omega
    have hcop : Nat.Coprime (2 ^ j) 3 := by
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp
      · rw [Nat.coprime_pow_left_iff hj]
        decide
    rw [hTx1] at hdvd
    have hdvd2 : 2 ^ j ∣ (n + 1) / 2 := hcop.dvd_of_dvd_mul_left hdvd
    obtain ⟨q, hq⟩ := hdvd2
    refine ⟨q, ?_⟩
    rw [hx1, hq, pow_succ]
    ring

private lemma no_all_ones (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (n : ℕ) :
    ∃ j : ℕ, ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card ≠ j := by
  by_contra h
  have hall : ∀ j : ℕ, ((Finset.range j).filter (fun i => T^[i] n % 2 = 1)).card = j := by
    intro j
    by_contra hne
    exact h ⟨j, hne⟩
  have hdvd := all_ones_dvd T hT (n + 1) n (hall (n + 1))
  have hle : 2 ^ (n + 1) ≤ n + 1 := Nat.le_of_dvd (Nat.succ_pos n) hdvd
  have hlt : n + 1 < 2 ^ (n + 1) :=
    Nat.lt_pow_self (n := n + 1) (a := 2) (by norm_num)
  omega

private lemma affine_dvd_neg (c : ℕ) (hc : c % 2 = 1) (d : ℕ) :
    ∀ L : ℕ, ∃ q m : ℕ, c * q + d + 1 = 2 ^ L * m := by
  intro L
  induction L with
  | zero => exact ⟨0, d + 1, by simp⟩
  | succ L ih =>
    obtain ⟨q, m, hm⟩ := ih
    let b := m % 2
    refine ⟨q + 2 ^ L * b, (m + c * b) / 2, ?_⟩
    have hmpar : m % 2 = 0 ∨ m % 2 = 1 := by
      have := Nat.mod_lt m (by decide : 0 < 2)
      omega
    have heven : (m + c * b) % 2 = 0 := by
      dsimp [b]
      rcases hmpar with h0 | h1
      · rw [h0, Nat.mul_zero, Nat.add_zero]
        exact h0
      · rw [h1, Nat.mul_one]
        omega
    have hm2 : c * (q + 2 ^ L * b) + d + 1 = 2 ^ L * (m + c * b) := by
      calc
        c * (q + 2 ^ L * b) + d + 1
            = (c * q + d + 1) + 2 ^ L * (c * b) := by ring
        _ = 2 ^ L * m + 2 ^ L * (c * b) := by rw [hm]
        _ = 2 ^ L * (m + c * b) := by ring
    have hdiv : 2 * ((m + c * b) / 2) = m + c * b := by omega
    rw [pow_succ, Nat.mul_assoc, hdiv]
    exact hm2

theorem ballot_class_long_excursion (T : ℕ → ℕ)
    (hT : ∀ n, T n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2)
    (j B n : ℕ) (hB : j ≤ B)
    (hballot : ∀ t : ℕ, 1 ≤ t → t ≤ j →
      2 ^ t < 3 ^ ((Finset.range t).filter
        (fun i => T^[i] n % 2 = 1)).card) :
    ∃ x : ℕ, x % 2 ^ j = n % 2 ^ j ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ B → x < T^[t] x := by
  let s : ℕ → ℕ → ℕ := fun k y =>
    ((Finset.range k).filter (fun i => T^[i] y % 2 = 1)).card
  let L := B - j
  let c := 3 ^ s j n
  let d := T^[j] n
  have hballot_s : ∀ t : ℕ, 1 ≤ t → t ≤ j → 2 ^ t < 3 ^ s t n := by
    intro t ht1 htj
    simpa [s] using hballot t ht1 htj
  have hpowodd : ∀ k : ℕ, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [pow_succ, Nat.mul_mod, ih]
  have hc : c % 2 = 1 := by
    simpa [c] using hpowodd (s j n)
  obtain ⟨q0, m0, hq0⟩ := affine_dvd_neg c hc d L
  let q := q0 + 2 ^ L
  let m := m0 + c
  have hqm : c * q + d + 1 = 2 ^ L * m := by
    dsimp [q, m]
    calc
      c * (q0 + 2 ^ L) + d + 1
          = (c * q0 + d + 1) + 2 ^ L * c := by ring
      _ = 2 ^ L * m0 + 2 ^ L * c := by rw [hq0]
      _ = 2 ^ L * (m0 + c) := by ring
  let x := 2 ^ j * q + n
  have hx_class : x % 2 ^ j = n % 2 ^ j := by
    dsimp [x]
    rw [Nat.mul_add_mod_self_left]
  have hqpos : 0 < q := by
    dsimp [q]
    have h := Nat.two_pow_pos L
    omega
  have hxpos : 0 < x := by
    have hprod : 0 < 2 ^ j * q := Nat.mul_pos (Nat.two_pow_pos j) hqpos
    dsimp [x]
    exact lt_of_lt_of_le hprod (Nat.le_add_right _ _)
  obtain ⟨hsx_raw, hTx_raw⟩ := lift_affine T hT n j q
  have hsx : s j x = s j n := by
    simpa [s, x] using hsx_raw
  have hTxj : T^[j] x = c * q + d := by
    simpa [s, x, c, d] using hTx_raw
  have hTxj1 : T^[j] x + 1 = 2 ^ L * m := by
    rw [hTxj]
    exact hqm
  have hcpos : 0 < c := by
    dsimp [c]
    exact Nat.pow_pos (by norm_num : 0 < 3)
  have hmpos : 0 < m := by
    dsimp [m]
    omega
  have hallL_raw := all_ones_of_dvd T hT L (T^[j] x) m hmpos hTxj1
  have hallL : s L (T^[j] x) = L := by
    simpa [s] using hallL_raw
  refine ⟨x, hx_class, ?_⟩
  intro t ht1 htB
  by_cases htj : t ≤ j
  · have hxdecomp : x = 2 ^ t * (2 ^ (j - t) * q) + n := by
      dsimp [x]
      calc
        2 ^ j * q + n = 2 ^ (t + (j - t)) * q + n := by
          rw [Nat.add_sub_of_le htj]
        _ = 2 ^ t * (2 ^ (j - t) * q) + n := by
          rw [pow_add]
          ring
    have hst_raw := (lift_affine T hT n t (2 ^ (j - t) * q)).1
    have hst : s t (2 ^ t * (2 ^ (j - t) * q) + n) = s t n := by
      simpa [s] using hst_raw
    have hstx : s t x = s t n := by
      rw [hxdecomp]
      exact hst
    have hslope : 2 ^ t < 3 ^ s t x := by
      rw [hstx]
      exact hballot_s t ht1 htj
    exact up_of_slope T hT x t hxpos hslope
  · have hjt : j < t := by omega
    let r := t - j
    have hjr : j + r = t := by
      dsimp [r]
      omega
    have hrL : r ≤ L := by
      dsimp [r, L]
      omega
    have hy_r : T^[j] x + 1 = 2 ^ r * (2 ^ (L - r) * m) := by
      calc
        T^[j] x + 1 = 2 ^ L * m := hTxj1
        _ = 2 ^ (r + (L - r)) * m := by
          rw [Nat.add_sub_of_le hrL]
        _ = (2 ^ r * 2 ^ (L - r)) * m := by
          rw [pow_add]
        _ = 2 ^ r * (2 ^ (L - r) * m) := by
          ring
    have hmrpos : 0 < 2 ^ (L - r) * m :=
      Nat.mul_pos (Nat.two_pow_pos (L - r)) hmpos
    have hallr_raw :=
      all_ones_of_dvd T hT r (T^[j] x) (2 ^ (L - r) * m) hmrpos hy_r
    have hallr : s r (T^[j] x) = r := by
      simpa [s] using hallr_raw
    have hst : s t x = s j n + r := by
      have hraw : s (j + r) x = s j x + s r (T^[j] x) := by
        simpa [s] using oddCount_add T x j r
      rw [hjr, hsx, hallr] at hraw
      exact hraw
    have hslope : 2 ^ t < 3 ^ s t x := by
      rw [hst]
      by_cases hj0 : j = 0
      · subst j
        have h0 : s 0 n = 0 := by
          simp [s]
        have hrt : r = t := by
          dsimp [r]
        have h2t : 2 ^ t < 3 ^ t := by
          exact Nat.pow_lt_pow_left (by norm_num : (2 : ℕ) < 3) (by omega)
        simpa [h0, hrt] using h2t
      · have hjpos : 1 ≤ j := by omega
        have hsj : 2 ^ j < 3 ^ s j n := hballot_s j hjpos le_rfl
        have h2r : 2 ^ r < 3 ^ r := by
          apply Nat.pow_lt_pow_left (by norm_num : (2 : ℕ) < 3)
          dsimp [r]
          omega
        have hmul : 2 ^ j * 2 ^ r < 3 ^ s j n * 3 ^ r :=
          Nat.mul_lt_mul_of_lt_of_lt hsj h2r
        calc
          2 ^ t = 2 ^ (j + r) := by rw [hjr]
          _ = 2 ^ j * 2 ^ r := by rw [pow_add]
          _ < 3 ^ s j n * 3 ^ r := hmul
          _ = 3 ^ (s j n + r) := by rw [pow_add]
    exact up_of_slope T hT x t hxpos hslope

def H1 : Prop :=
  ∀ n : ℕ, 2 < n →
    ∃ j : ℕ, 0 < j ∧
      3 ^ ((Finset.range j).filter (fun i => (fun v : ℕ =>
        if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)).card < 2 ^ j

def H2 : Prop :=
  ∀ n : ℕ, 2 < n →
    (∃ j : ℕ, 0 < j ∧
      3 ^ ((Finset.range j).filter (fun i => (fun v : ℕ =>
        if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)^[i] n % 2 = 1)).card < 2 ^ j) →
    ∃ m : ℕ, collatzStep^[m] n < n

theorem main : H1 → H2 → OMA.R_Erdos1135_erdos_1135_R5.H2 := by
  intro h1 h2 n hn
  exact h2 n (by omega) (h1 n (by omega))

end OMA.R_Erdos1135_erdos_1135_R5_H2_R1
