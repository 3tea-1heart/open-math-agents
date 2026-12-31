import OMAStatements.S_mo_334112_c2
import Mathlib

/-!
Proof of `mo-334112-c2`:
Following `fedja`'s comment on https://mathoverflow.net/questions/334112:
1. For `ps : List ℝ` with all entries in `[0, 1]`, `p m = bernoulliPMF ps m` is nonnegative,
   supported in `{0, …, ps.length}`, sums to `1`, and is strongly log-concave (PF₂) with no
   internal zeros: `∀ i j, i ≤ j → p i * p (j + 1) ≤ p (i + 1) * p j`, proved by induction on
   `ps` (discrete convolution with `(1 - u) + u t`).
2. The tail probabilities `q m = ∑ j ∈ Ico m (ps.length + 1), p j` satisfy `q 0 = 1`, `q` is
   antitone, `q m = 0` for `m > ps.length`, and `q` is log-concave:
   `q m * q (m + 2) ≤ q (m + 1) * q (m + 1)`, hence `q j ^ m ≤ q m ^ j` for all `m ≤ j`.
3. If `q (k + 1) = 0`, then `E[min(X, k)] = E[X]`. Otherwise set `r = q (k + 1) ^ (1 / (k + 1))`;
   then `q m ≥ r ^ m` for `1 ≤ m ≤ k` and `q m ≤ r ^ m` for `m ≥ k + 1`.
   Summing the geometric bounds gives `E[min(X, k)] ≥ (1 - r ^ k) * E[X]
   ≥ (1 - α ^ (k / (k + 1))) * E[X]`.
-/

namespace OMA.P_mo_334112_c2

open OMA.S_mo_334112_c2 Finset

private lemma pmf_nonneg : ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) → ∀ m : ℕ,
    0 ≤ bernoulliPMF ps m
  | [], _, 0 => by simp [bernoulliPMF]
  | [], _, _ + 1 => by simp [bernoulliPMF]
  | p :: ps, hps, 0 => by
    have hp := hps p (by simp)
    have hih := pmf_nonneg ps (fun q hq => hps q (by simp [hq])) 0
    simp only [bernoulliPMF]
    exact mul_nonneg (by linarith) hih
  | p :: ps, hps, m + 1 => by
    have hp := hps p (by simp)
    have h1 := pmf_nonneg ps (fun q hq => hps q (by simp [hq])) (m + 1)
    have h2 := pmf_nonneg ps (fun q hq => hps q (by simp [hq])) m
    simp only [bernoulliPMF]
    exact add_nonneg (mul_nonneg (by linarith) h1) (mul_nonneg hp.1 h2)

private lemma pmf_eq_zero_of_gt : ∀ (ps : List ℝ) (m : ℕ), ps.length < m →
    bernoulliPMF ps m = 0
  | [], 0, h => by omega
  | [], _ + 1, _ => rfl
  | _ :: ps, 0, h => by simp at h
  | p :: ps, m + 1, h => by
    simp only [List.length_cons] at h
    simp only [bernoulliPMF, pmf_eq_zero_of_gt ps (m + 1) (by omega),
      pmf_eq_zero_of_gt ps m (by omega), mul_zero, add_zero]

private lemma pmf_sum_eq_one : ∀ (ps : List ℝ),
    ∑ m ∈ range (ps.length + 1), bernoulliPMF ps m = 1
  | [] => by simp [bernoulliPMF]
  | p :: ps => by
    have hih := pmf_sum_eq_one ps
    rw [List.length_cons, show ps.length + 1 + 1 = (ps.length + 1) + 1 by rfl,
      sum_range_succ']
    simp only [bernoulliPMF]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hshift : (1 - p) * bernoulliPMF ps 0 +
        (1 - p) * ∑ k ∈ range (ps.length + 1), bernoulliPMF ps (k + 1) =
        (1 - p) * ∑ k ∈ range (ps.length + 1), bernoulliPMF ps k := by
      have hz : bernoulliPMF ps (ps.length + 1) = 0 := pmf_eq_zero_of_gt ps _ (by omega)
      rw [← mul_add, add_comm, ← sum_range_succ', sum_range_succ, hz, add_zero]
    linarith [hshift, hih]

private def sh (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => a m

private lemma pmf_slc_and_niz : ∀ (ps : List ℝ), (∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) →
    (∀ i j : ℕ, i ≤ j →
      bernoulliPMF ps i * bernoulliPMF ps (j + 1) ≤
      bernoulliPMF ps (i + 1) * bernoulliPMF ps j) ∧
    (∀ i j l : ℕ, i ≤ j → j ≤ l →
      0 < bernoulliPMF ps i → 0 < bernoulliPMF ps l → 0 < bernoulliPMF ps j)
  | [], _ => by
    constructor
    · intro i j _
      cases i <;> simp [bernoulliPMF]
    · intro i j l hij hjl hi hl
      have : i = 0 := by cases i <;> simp_all [bernoulliPMF]
      have : l = 0 := by cases l <;> simp_all [bernoulliPMF]
      have : j = 0 := by omega
      subst this; simp [bernoulliPMF]
  | p :: ps, hps => by
    have hp := hps p (by simp)
    have hu : 0 ≤ 1 - p := by linarith
    have hv : 0 ≤ p := hp.1
    set a : ℕ → ℝ := bernoulliPMF ps
    have ha_nn : ∀ m, 0 ≤ a m := pmf_nonneg ps (fun q hq => hps q (by simp [hq]))
    obtain ⟨h_slc, h_niz⟩ := pmf_slc_and_niz ps (fun q hq => hps q (by simp [hq]))
    have hc_eq : ∀ m, bernoulliPMF (p :: ps) m = (1 - p) * a m + p * sh a m := by
      intro m; cases m <;> simp [bernoulliPMF, a, sh]
    constructor
    · intro i j hij
      simp only [hc_eq]
      rcases eq_or_lt_of_le hij with rfl | hlt
      · linarith
      · have ht1 : a i * a (j + 1) ≤ a (i + 1) * a j := h_slc i j hij
        have hsh_nn : ∀ m, 0 ≤ sh a m := fun m => by cases m <;> [exact le_rfl; exact ha_nn _]
        have ht2 : sh a i * sh a (j + 1) ≤ sh a (i + 1) * sh a j := by
          cases i with
          | zero => simp only [sh, zero_mul]; exact mul_nonneg (ha_nn 0) (hsh_nn j)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' => exact h_slc i' j' (by omega)
        have ht3 : sh a i * a (j + 1) ≤ a (i + 1) * sh a j := by
          cases i with
          | zero => simp only [sh, zero_mul]; exact mul_nonneg (ha_nn 1) (hsh_nn j)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [sh]
              by_cases hz : a (i' + 1) = 0
              · by_cases h1 : a i' = 0
                · simp [h1]; exact mul_nonneg (ha_nn _) (ha_nn _)
                · have h2 : a (j' + 2) = 0 := by
                    by_contra hne
                    have := h_niz i' (i' + 1) (j' + 2) (by omega) (by omega)
                      (lt_of_le_of_ne (ha_nn i') (Ne.symm h1))
                      (lt_of_le_of_ne (ha_nn (j' + 2)) (Ne.symm hne))
                    linarith
                  simp [h2]; exact mul_nonneg (ha_nn _) (ha_nn _)
              · have hpos : 0 < a (i' + 1) := lt_of_le_of_ne (ha_nn (i' + 1)) (Ne.symm hz)
                have hA : a i' * a (j' + 2) ≤ a (i' + 1) * a (j' + 1) := h_slc i' (j' + 1) (by omega)
                have hB : a (i' + 1) * a (j' + 1) ≤ a (i' + 2) * a j' := h_slc (i' + 1) j' (by omega)
                exact le_trans hA hB
        have hsh_eq : sh a (i + 1) = a i := rfl
        have hsh_eq2 : sh a (j + 1) = a j := rfl
        rw [hsh_eq, hsh_eq2] at ht2 ⊢
        nlinarith [mul_nonneg hu hu, mul_nonneg hv hv, mul_nonneg hu hv]
    · intro i j l hij hjl hi hl
      simp only [hc_eq] at hi hl ⊢
      have hsh_nn : ∀ m, 0 ≤ sh a m := fun m => by cases m <;> [exact le_rfl; exact ha_nn _]
      have hi_or : (0 < 1 - p ∧ 0 < a i) ∨ (0 < p ∧ 0 < sh a i) := by
        by_contra h; push Not at h
        have h1 : (1 - p) * a i ≤ 0 := by
          rcases eq_or_lt_of_le hu with he | hpos
          · simp [← he]
          · exact mul_nonpos_of_nonneg_of_nonpos hu (h.1 hpos)
        have h2 : p * sh a i ≤ 0 := by
          rcases eq_or_lt_of_le hv with he | hpos
          · simp [← he]
          · exact mul_nonpos_of_nonneg_of_nonpos hv (h.2 hpos)
        linarith
      have hl_or : (0 < 1 - p ∧ 0 < a l) ∨ (0 < p ∧ 0 < sh a l) := by
        by_contra h; push Not at h
        have h1 : (1 - p) * a l ≤ 0 := by
          rcases eq_or_lt_of_le hu with he | hpos
          · simp [← he]
          · exact mul_nonpos_of_nonneg_of_nonpos hu (h.1 hpos)
        have h2 : p * sh a l ≤ 0 := by
          rcases eq_or_lt_of_le hv with he | hpos
          · simp [← he]
          · exact mul_nonpos_of_nonneg_of_nonpos hv (h.2 hpos)
        linarith
      rcases hi_or with ⟨hu', hai⟩ | ⟨hv', hshi⟩ <;> rcases hl_or with ⟨_, hal⟩ | ⟨hv2, hshl⟩
      · have hj := h_niz i j l hij hjl hai hal
        linarith [mul_pos hu' hj, mul_nonneg hv (hsh_nn j)]
      · cases l with
        | zero => simp [sh] at hshl
        | succ l' =>
          simp only [sh] at hshl
          rcases eq_or_lt_of_le hjl with rfl | hjlt
          · linarith [mul_pos hv2 hshl, mul_nonneg hu (ha_nn (l' + 1))]
          · have hj := h_niz i j l' hij (by omega) hai hshl
            linarith [mul_pos hu' hj, mul_nonneg hv (hsh_nn j)]
      · cases i with
        | zero => simp [sh] at hshi
        | succ i' =>
          simp only [sh] at hshi
          rcases eq_or_lt_of_le hij with rfl | hilt
          · linarith [mul_pos hv' hshi, mul_nonneg hu (ha_nn (i' + 1))]
          · cases j with
            | zero => omega
            | succ j' =>
              have hj := h_niz i' j' l (by omega) (by omega) hshi hal
              simp only [sh]
              linarith [mul_pos hv' hj, mul_nonneg hu (ha_nn (j' + 1))]
      · cases i with
        | zero => simp [sh] at hshi
        | succ i' =>
          cases l with
          | zero => simp [sh] at hshl
          | succ l' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [sh] at hshi hshl ⊢
              have hj := h_niz i' j' l' (by omega) (by omega) hshi hshl
              linarith [mul_pos hv' hj, mul_nonneg hu (ha_nn (j' + 1))]

private def tail (ps : List ℝ) (m : ℕ) : ℝ :=
  ∑ j ∈ Ico m (ps.length + 1), bernoulliPMF ps j

private lemma tail_zero (ps : List ℝ) : tail ps 0 = 1 := by
  simpa [tail, Nat.Ico_zero_eq_range] using pmf_sum_eq_one ps

private lemma tail_nonneg (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (m : ℕ) :
    0 ≤ tail ps m :=
  sum_nonneg fun j _ => pmf_nonneg ps hps j

private lemma tail_eq_zero_of_gt (ps : List ℝ) (m : ℕ) (hm : ps.length < m) :
    tail ps m = 0 := by
  simp [tail, Ico_eq_empty_of_le (by omega : ps.length + 1 ≤ m)]

private lemma tail_succ (ps : List ℝ) (m : ℕ) :
    tail ps m = bernoulliPMF ps m + tail ps (m + 1) := by
  unfold tail
  by_cases hm : m < ps.length + 1
  · rw [Finset.sum_eq_sum_Ico_succ_bot hm]
  · have h1 : Ico m (ps.length + 1) = ∅ := Ico_eq_empty_of_le (by omega)
    have h2 : Ico (m + 1) (ps.length + 1) = ∅ := Ico_eq_empty_of_le (by omega)
    simp [h1, h2, pmf_eq_zero_of_gt ps m (by omega)]

private lemma tail_antitone (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) :
    Antitone (tail ps) := by
  apply antitone_nat_of_succ_le
  intro m
  rw [tail_succ ps m]
  linarith [pmf_nonneg ps hps m]

private lemma tail_lc (ps : List ℝ) (hps : ∀ p ∈ ps, 0 ≤ p ∧ p ≤ 1) (m : ℕ) :
    tail ps m * tail ps (m + 2) ≤ tail ps (m + 1) * tail ps (m + 1) := by
  have hslc := (pmf_slc_and_niz ps hps).1
  have hp_nn := pmf_nonneg ps hps
  have h1 : tail ps m = bernoulliPMF ps m + tail ps (m + 1) := tail_succ ps m
  have h2 : tail ps (m + 1) = bernoulliPMF ps (m + 1) + tail ps (m + 2) := tail_succ ps (m + 1)
  have hmain : bernoulliPMF ps m * tail ps (m + 2) ≤ bernoulliPMF ps (m + 1) * tail ps (m + 1) := by
    unfold tail
    rw [mul_sum, mul_sum]
    have hshift : ∑ j ∈ Ico (m + 2) (ps.length + 1), bernoulliPMF ps m * bernoulliPMF ps j =
        ∑ t ∈ Ico (m + 1) ps.length, bernoulliPMF ps m * bernoulliPMF ps (t + 1) := by
      refine Finset.sum_bij (fun j _ => j - 1) ?_ ?_ ?_ ?_
      · intro j hj; simp only [mem_Ico] at hj ⊢; omega
      · intro j₁ hj₁ j₂ hj₂ heq; simp only [mem_Ico] at hj₁ hj₂; omega
      · intro t ht; simp only [mem_Ico] at ht; exact ⟨t + 1, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [mem_Ico] at hj; congr 2; omega
    rw [hshift]
    calc ∑ t ∈ Ico (m + 1) ps.length, bernoulliPMF ps m * bernoulliPMF ps (t + 1)
        ≤ ∑ t ∈ Ico (m + 1) ps.length, bernoulliPMF ps (m + 1) * bernoulliPMF ps t :=
          Finset.sum_le_sum fun t ht => hslc m t (by simp only [mem_Ico] at ht; omega)
      _ ≤ ∑ t ∈ Ico (m + 1) (ps.length + 1), bernoulliPMF ps (m + 1) * bernoulliPMF ps t :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun x hx => by simp only [mem_Ico] at hx ⊢; omega)
            (fun _ _ _ => mul_nonneg (hp_nn _) (hp_nn _))
  calc tail ps m * tail ps (m + 2)
      = bernoulliPMF ps m * tail ps (m + 2) + tail ps (m + 1) * tail ps (m + 2) := by
          rw [h1]; ring
    _ ≤ bernoulliPMF ps (m + 1) * tail ps (m + 1) + tail ps (m + 1) * tail ps (m + 2) := by
          linarith
    _ = tail ps (m + 1) * (bernoulliPMF ps (m + 1) + tail ps (m + 2)) := by ring
    _ = tail ps (m + 1) * tail ps (m + 1) := by rw [← h2]

/-- For any nonnegative antitone log-concave sequence with `q 0 = 1`, `q j ^ m ≤ q m ^ j` for `m ≤ j`. -/
private lemma tail_pow_bound (q : ℕ → ℝ) (hnn : ∀ m, 0 ≤ q m) (hanti : Antitone q) (hq0 : q 0 = 1)
    (hlc : ∀ m, q m * q (m + 2) ≤ q (m + 1) * q (m + 1)) :
    ∀ m j : ℕ, m ≤ j → q j ^ m ≤ q m ^ j := by
  have hstep : ∀ i j : ℕ, i ≤ j → q i * q (j + 1) ≤ q (i + 1) * q j := by
    intro i j hij
    induction j with
    | zero =>
      have : i = 0 := by omega
      subst this; linarith
    | succ j ih =>
      rcases eq_or_lt_of_le hij with rfl | hlt
      · linarith
      · have h1 : q i * q (j + 1) ≤ q (i + 1) * q j := ih (by omega)
        have h2 : q j * q (j + 2) ≤ q (j + 1) * q (j + 1) := hlc j
        by_cases hz : q (j + 1) = 0
        · have hz2 : q (j + 2) = 0 := le_antisymm ((hanti (by omega)).trans_eq hz) (hnn _)
          simp [hz, hz2]
        · have hpos : 0 < q (j + 1) := lt_of_le_of_ne (hnn _) (Ne.symm hz)
          have hmul : q (j + 1) * (q i * q (j + 2)) ≤ q (j + 1) * (q (i + 1) * q (j + 1)) := by
            by_cases hqj : q j = 0
            · have hz1 : q (j + 1) = 0 := le_antisymm ((hanti (by omega)).trans_eq hqj) (hnn _)
              exact absurd hz1 hz
            · have hqjpos : 0 < q j := lt_of_le_of_ne (hnn _) (Ne.symm hqj)
              have hprod : q j * (q i * q (j + 2)) ≤ q j * (q (i + 1) * q (j + 1)) := by
                calc q j * (q i * q (j + 2))
                    = q i * (q j * q (j + 2)) := by ring
                  _ ≤ q i * (q (j + 1) * q (j + 1)) := mul_le_mul_of_nonneg_left h2 (hnn i)
                  _ = (q i * q (j + 1)) * q (j + 1) := by ring
                  _ ≤ (q (i + 1) * q j) * q (j + 1) := mul_le_mul_of_nonneg_right h1 (hnn _)
                  _ = q j * (q (i + 1) * q (j + 1)) := by ring
              -- Wait: we only needed to cancel q j > 0!
              have := le_of_mul_le_mul_left hprod hqjpos
              exact mul_le_mul_of_nonneg_left this (hnn _)
          exact le_of_mul_le_mul_left hmul hpos
  -- Step 2: prove `q (m + 1) ^ m ≤ q m ^ (m + 1)` by induction on `m`.
  have hconsec : ∀ m : ℕ, q (m + 1) ^ m ≤ q m ^ (m + 1) := by
    intro m
    induction m with
    | zero => simp [hq0]
    | succ m ih =>
      -- q (m+2) ^ (m+1) = q (m+2) ^ m * q (m+2)
      -- Wait: multiply by q m ^ (m+1):
      -- (q (m+1) * q (m+2)) ^ (m+1) ≤ (q (m+1) ^ 2) ^ ... even simpler:
      -- from q m * q (m+2) ≤ q (m+1)^2, raise to m+1: q m ^ (m+1) * q (m+2) ^ (m+1) ≤ q (m+1) ^ (2m+2)
      -- combined with q (m+1)^m ≤ q m ^ (m+1) (when q (m+1) > 0): cancel q (m+1)^m!
      by_cases hz : q (m + 1) = 0
      · have hz2 : q (m + 2) = 0 := le_antisymm ((hanti (by omega)).trans_eq hz) (hnn _)
        simp [hz, hz2]
      · have hpos : 0 < q (m + 1) := lt_of_le_of_ne (hnn _) (Ne.symm hz)
        have hlc_pow : (q m * q (m + 2)) ^ (m + 1) ≤ (q (m + 1) * q (m + 1)) ^ (m + 1) :=
          pow_le_pow_left₀ (mul_nonneg (hnn _) (hnn _)) (hlc m) (m + 1)
        have hchain : q (m + 1) ^ m * q (m + 2) ^ (m + 1) ≤ q (m + 1) ^ m * q (m + 1) ^ (m + 2) := by
          calc q (m + 1) ^ m * q (m + 2) ^ (m + 1)
              ≤ q m ^ (m + 1) * q (m + 2) ^ (m + 1) :=
                mul_le_mul_of_nonneg_right ih (pow_nonneg (hnn _) _)
            _ = (q m * q (m + 2)) ^ (m + 1) := by rw [← mul_pow]
            _ ≤ (q (m + 1) * q (m + 1)) ^ (m + 1) := hlc_pow
            _ = q (m + 1) ^ m * q (m + 1) ^ (m + 2) := by ring
        exact le_of_mul_le_mul_left hchain (pow_pos hpos m)
  -- Step 3: deduce `q j ^ m ≤ q m ^ j` for all `m ≤ j` by induction on `j`.
  intro m j hmj
  induction j with
  | zero =>
    have : m = 0 := by omega
    subst this; simp [hq0]
  | succ j ih =>
    rcases eq_or_lt_of_le hmj with rfl | hlt
    · exact le_rfl
    · by_cases hz : q j = 0
      · have hz2 : q (j + 1) = 0 := le_antisymm ((hanti (by omega)).trans_eq hz) (hnn _)
        have hm0 : m ≤ j := by omega
        by_cases hmz : m = 0
        · subst hmz; simp [hq0]
        · simp [hz2, hmz]; exact pow_nonneg (hnn _) _
      · have hpos : 0 < q j := lt_of_le_of_ne (hnn _) (Ne.symm hz)
        have h1 : q j ^ m ≤ q m ^ j := ih (by omega)
        have h2 : q (j + 1) ^ j ≤ q j ^ (j + 1) := hconsec j
        have h3 : (q (j + 1) ^ m) ^ j ≤ (q m ^ (j + 1)) ^ j := by
          calc (q (j + 1) ^ m) ^ j
              = (q (j + 1) ^ j) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (q j ^ (j + 1)) ^ m := pow_le_pow_left₀ (pow_nonneg (hnn _) _) h2 m
            _ = (q j ^ m) ^ (j + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
            _ ≤ (q m ^ j) ^ (j + 1) := pow_le_pow_left₀ (pow_nonneg (hnn _) _) h1 (j + 1)
            _ = (q m ^ (j + 1)) ^ j := by rw [← pow_mul, ← pow_mul, mul_comm]
        rcases eq_or_lt_of_le (Nat.zero_le j) with rfl | hjpos
        · have : m = 0 := by omega
          subst this; simp [hq0]
        · exact le_of_pow_le_pow_left₀ hjpos.ne' (pow_nonneg (hnn _) _) h3

/-- Tail-sum identity: `expect ps (fun m => (m : ℝ)) = ∑ m ∈ Ico 1 (ps.length + 1), tail ps m`. -/
private lemma expect_eq_sum_tail (ps : List ℝ) :
    expect ps (fun m => (m : ℝ)) = ∑ m ∈ Ico 1 (ps.length + 1), tail ps m := by
  unfold OMA.S_mo_334112_c2.expect tail
  have h1 : ∑ m ∈ Ico 1 (ps.length + 1), ∑ j ∈ Ico m (ps.length + 1), bernoulliPMF ps j =
      ∑ j ∈ range (ps.length + 1), ∑ m ∈ Ico 1 (j + 1), bernoulliPMF ps j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_Ico, mem_range] at hx ⊢
      omega
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp_all
    · intro y hy
      simp only [mem_sigma, mem_Ico, mem_range] at hy
      exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
    · intro _ _; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_const, Nat.card_Ico, show j + 1 - 1 = j by omega, nsmul_eq_mul, mul_comm]

/-- Truncated tail-sum identity:
    `expect ps (fun m => ((min m k : ℕ) : ℝ)) = ∑ m ∈ Ico 1 (k + 1), tail ps m`. -/
private lemma expect_min_eq_sum_tail (ps : List ℝ) (k : ℕ) :
    expect ps (fun m => ((min m k : ℕ) : ℝ)) = ∑ m ∈ Ico 1 (k + 1), tail ps m := by
  unfold OMA.S_mo_334112_c2.expect tail
  have h1 : ∑ m ∈ Ico 1 (k + 1), ∑ j ∈ Ico m (ps.length + 1), bernoulliPMF ps j =
      ∑ j ∈ range (ps.length + 1), ∑ m ∈ Ico 1 (min j k + 1), bernoulliPMF ps j := by
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_sigma, mem_Ico, mem_range] at hx ⊢
      omega
    · intro x₁ _ x₂ _ h
      cases x₁; cases x₂; simp_all
    · intro y hy
      simp only [mem_sigma, mem_Ico, mem_range] at hy
      exact ⟨⟨y.2, y.1⟩, by simp only [mem_sigma, mem_Ico]; omega, rfl⟩
    · intro _ _; rfl
  rw [h1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_const, Nat.card_Ico, show min j k + 1 - 1 = min j k by omega, nsmul_eq_mul, mul_comm]

private lemma prob_gt_eq_tail (ps : List ℝ) (k : ℕ) :
    expect ps (fun m => if k < m then (1 : ℝ) else 0) = tail ps (k + 1) := by
  unfold OMA.S_mo_334112_c2.expect tail
  calc ∑ m ∈ range (ps.length + 1), bernoulliPMF ps m * (if k < m then (1 : ℝ) else 0)
      = ∑ m ∈ (range (ps.length + 1)).filter (fun m => k < m), bernoulliPMF ps m := by
          rw [sum_filter]
          refine sum_congr rfl fun m _ => ?_
          split_ifs <;> ring
    _ = ∑ m ∈ Ico (k + 1) (ps.length + 1), bernoulliPMF ps m := by
          congr 1; ext m; simp only [mem_filter, mem_range, mem_Ico]; omega

end OMA.P_mo_334112_c2

theorem OMA.solution : type_of% @OMA.S_mo_334112_c2.main := by
  intro k hk α hα0 hα1
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hexp_pos : (0 : ℝ) < (k : ℝ) / ((k : ℝ) + 1) := div_pos hkpos hk1pos
  have hαpow_lt : α ^ ((k : ℝ) / ((k : ℝ) + 1)) < 1 :=
    Real.rpow_lt_one hα0.le hα1 hexp_pos
  have hc_pos : 0 < 1 - α ^ ((k : ℝ) / ((k : ℝ) + 1)) := sub_pos.mpr hαpow_lt
  refine ⟨1 - α ^ ((k : ℝ) / ((k : ℝ) + 1)), hc_pos, ?_⟩
  intro ps hps _ htail_lt
  rw [OMA.P_mo_334112_c2.prob_gt_eq_tail] at htail_lt
  rw [OMA.P_mo_334112_c2.expect_eq_sum_tail, OMA.P_mo_334112_c2.expect_min_eq_sum_tail]
  set q := OMA.P_mo_334112_c2.tail ps
  have hqnn : ∀ m, 0 ≤ q m := OMA.P_mo_334112_c2.tail_nonneg ps hps
  have hq0 : q 0 = 1 := OMA.P_mo_334112_c2.tail_zero ps
  have hqanti : Antitone q := OMA.P_mo_334112_c2.tail_antitone ps hps
  have hqlc := OMA.P_mo_334112_c2.tail_lc ps hps
  have hpow := OMA.P_mo_334112_c2.tail_pow_bound q hqnn hqanti hq0 hqlc
  have hqzero : ∀ m, ps.length < m → q m = 0 := OMA.P_mo_334112_c2.tail_eq_zero_of_gt ps
  -- Split total sum into head `Ico 1 (k + 1)` and overflow `Ico (k + 1) (max (ps.length + 1) (k + 1))`.
  set N := max (ps.length + 1) (k + 1)
  have htot_eq : ∑ m ∈ Finset.Ico 1 (ps.length + 1), q m =
      ∑ m ∈ Finset.Ico 1 (k + 1), q m + ∑ m ∈ Finset.Ico (k + 1) N, q m := by
    have hpad : ∑ m ∈ Finset.Ico 1 (ps.length + 1), q m = ∑ m ∈ Finset.Ico 1 N, q m := by
      refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_Ico] at hx ⊢; omega) ?_
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      exact hqzero x (by omega)
    rw [hpad, ← Finset.sum_Ico_consecutive q (by omega : 1 ≤ k + 1) (by omega : k + 1 ≤ N)]
  rw [htot_eq]
  set H := ∑ m ∈ Finset.Ico 1 (k + 1), q m
  set T := ∑ m ∈ Finset.Ico (k + 1) N, q m
  have hHnn : 0 ≤ H := Finset.sum_nonneg fun _ _ => hqnn _
  have hTnn : 0 ≤ T := Finset.sum_nonneg fun _ _ => hqnn _
  by_cases hqk : q (k + 1) = 0
  · have hT0 : T = 0 := Finset.sum_eq_zero fun m hm =>
      le_antisymm ((hqanti (Finset.mem_Ico.mp hm).1).trans_eq hqk) (hqnn m)
    rw [hT0, add_zero]
    have hcle : 1 - α ^ ((k : ℝ) / ((k : ℝ) + 1)) ≤ 1 := by
      linarith [Real.rpow_nonneg hα0.le ((k : ℝ) / ((k : ℝ) + 1))]
    nlinarith
  · have hqk_pos : 0 < q (k + 1) := lt_of_le_of_ne (hqnn _) (Ne.symm hqk)
    set r : ℝ := q (k + 1) ^ ((1 : ℝ) / ((k : ℝ) + 1))
    have hr_pos : 0 < r := Real.rpow_pos_of_pos hqk_pos _
    have hr_pow : r ^ (k + 1) = q (k + 1) := by
      change (q (k + 1) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ (k + 1) = q (k + 1)
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqk_pos.le]
      have : (1 : ℝ) / ((k : ℝ) + 1) * ((k + 1 : ℕ) : ℝ) = 1 := by push_cast; field_simp
      rw [this, Real.rpow_one]
    have hr_lt1 : r < 1 := by
      have hlt1 : q (k + 1) < 1 := htail_lt.trans hα1
      exact Real.rpow_lt_one hqk_pos.le hlt1 (div_pos one_pos hk1pos)
    have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
    have hrk_eq : r ^ k = q (k + 1) ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
      change (q (k + 1) ^ ((1 : ℝ) / ((k : ℝ) + 1))) ^ k = _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hqk_pos.le]
      congr 1; ring
    have hrk_le : r ^ k ≤ α ^ ((k : ℝ) / ((k : ℝ) + 1)) := by
      rw [hrk_eq]
      exact Real.rpow_le_rpow hqk_pos.le htail_lt.le hexp_pos.le
    -- Head lower bound: `∑_{m=1}^k r^m ≤ H`.
    have hhead_lb : ∑ m ∈ Finset.Ico 1 (k + 1), r ^ m ≤ H := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hmk : m ≤ k + 1 := by have := (Finset.mem_Ico.mp hm).2; omega
      have hp := hpow m (k + 1) hmk
      have : (r ^ m) ^ (k + 1) ≤ q m ^ (k + 1) := by
        calc (r ^ m) ^ (k + 1) = (r ^ (k + 1)) ^ m := by rw [← pow_mul, ← pow_mul, mul_comm]
          _ = q (k + 1) ^ m := by rw [hr_pow]
          _ ≤ q m ^ (k + 1) := hp
      exact le_of_pow_le_pow_left₀ (by omega : k + 1 ≠ 0) (hqnn m) this
    -- Tail upper bound: `T ≤ ∑_{m=k+1}^{N-1} r^m`.
    have htail_ub : T ≤ ∑ m ∈ Finset.Ico (k + 1) N, r ^ m := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hkm : k + 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hp := hpow (k + 1) m hkm
      have : q m ^ (k + 1) ≤ (r ^ m) ^ (k + 1) := by
        calc q m ^ (k + 1) ≤ q (k + 1) ^ m := hp
          _ = (r ^ (k + 1)) ^ m := by rw [hr_pow]
          _ = (r ^ m) ^ (k + 1) := by rw [← pow_mul, ← pow_mul, mul_comm]
      exact le_of_pow_le_pow_left₀ (by omega : k + 1 ≠ 0) (pow_nonneg hr_pos.le m) this
    -- Geometric sums multiplied by `1 - r`:
    have hgeom : ∀ a b : ℕ, a ≤ b →
        (1 - r) * ∑ m ∈ Finset.Ico a b, r ^ m = r ^ a - r ^ b := by
      intro a b hab
      induction b with
      | zero =>
        have : a = 0 := by omega
        subst this; simp
      | succ b ih =>
        rcases eq_or_lt_of_le hab with rfl | hlt
        · simp
        · rw [Finset.sum_Ico_succ_top (by omega : a ≤ b), mul_add, ih (by omega)]
          ring
    have hH_geom : r - r ^ (k + 1) ≤ (1 - r) * H := by
      have hg := hgeom 1 (k + 1) (by omega)
      rw [pow_one] at hg
      nlinarith [hhead_lb, h1mr]
    have hT_geom : (1 - r) * T ≤ r ^ (k + 1) := by
      have hg := hgeom (k + 1) N (by omega)
      nlinarith [htail_ub, h1mr, pow_nonneg hr_pos.le N]
    -- Target: `(1 - α^(k/(k+1))) * (H + T) ≤ H`, follows from `(1 - r^k) * (H + T) ≤ H`,
    -- i.e. `T ≤ r^k * (H + T)`, i.e. `(1 - r^k) * T ≤ r^k * H`!
    have hkey : (1 - r ^ k) * T ≤ r ^ k * H := by
      have h1 : (1 - r) * ((1 - r ^ k) * T) ≤ (1 - r ^ k) * r ^ (k + 1) := by
        have h1mrk : 0 ≤ 1 - r ^ k := by linarith
        nlinarith [hT_geom]
      have h2 : (1 - r ^ k) * r ^ (k + 1) = r ^ k * (r - r ^ (k + 1)) := by ring
      have h3 : r ^ k * (r - r ^ (k + 1)) ≤ (1 - r) * (r ^ k * H) := by
        have hrk_nn : 0 ≤ r ^ k := pow_nonneg hr_pos.le k
        nlinarith [hH_geom]
      exact le_of_mul_le_mul_left (h1.trans (h2.le.trans h3)) h1mr
    have hstep1 : (1 - r ^ k) * (H + T) ≤ H := by linarith
    have hstep2 : (1 - α ^ ((k : ℝ) / ((k : ℝ) + 1))) * (H + T) ≤ (1 - r ^ k) * (H + T) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    exact hstep2.trans hstep1
