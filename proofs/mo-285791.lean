import OMAStatements.S_mo_285791
import Mathlib

/-! Let `b = 1 + ε / 4` and `m = √d + 1`. Encode a monotone probability vector `p` by the numbers `#{i | b⁻¹ ^ (j + 1) ≤ p i}`,
`j < m`: at most `(m ^ 2) ^ m` codes. If `p` and `q` have the same code, their level sets, being initial segments of equal size,
coincide, so `q i ≤ b * p i + b⁻¹ ^ m` for every `i` (theorem `E`: take the `n` with `b⁻¹ ^ (n + 1) < q i ≤ b⁻¹ ^ n`), and
symmetrically. Summing, the distance is at most `ε / 2 + d * b⁻¹ ^ m < ε`. Finally `(m ^ 2) ^ m < exp (t d)` for large `d`. Both
limits are `m ^ 2 / c ^ m → 0`, with `c = b` and `c = exp (t / 4)`. The previous proof used the same geometric thresholds; new
here are the choice `m ≈ √d`, which makes the asymptotics immediate, and the direct comparison in theorem `E`. -/

open Finset Filter Real

theorem E {b : ℝ} (e : 1 < b) {m d : ℕ} {p q : Fin d → ℝ} (u : Antitone p ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1) (v : Antitone q ∧ (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) (h : ∀ j < m, #{i | b⁻¹ ^ (j + 1) ≤ q i} = #{i | b⁻¹ ^ (j + 1) ≤ p i}) (i) : q i ≤ b * p i + b⁻¹ ^ m := by
  have := u.2.1 i
  have r := inv_lt_one_of_one_lt₀ e
  by_contra! k
  obtain ⟨n, a, c⟩ := exists_nat_pow_near_of_lt_one (k.trans' (by positivity)) ((single_le_sum (fun i _ => v.2.1 i) (mem_univ i)).trans_eq v.2.2) (by positivity) r
  obtain l | l := lt_or_ge n m
  · have : b⁻¹ ^ (n + 1) ≤ p i := by
      by_contra! s
      refine absurd (h n l) (card_lt_card ⟨fun j => ?_, fun k => ?_⟩).ne'
      · have := @u.1 i j
        have := @v.1 j i
        grind
      · have := @k i
        grind
    have : b⁻¹ ^ n = b * b⁻¹ ^ (n + 1) := by grind
    have : 0 < b⁻¹ ^ m := by positivity
    nlinarith
  · nlinarith [pow_le_pow_of_le_one (by positivity) r.le l]

theorem OMA.solution : type_of% @OMA.S_mo_285791.main := by
  rintro ε e ⟨t, ht, H⟩
  have T {b c : ℝ} (h : 1 < b) (k : 0 < c) := (tendsto_pow_const_div_const_pow_of_one_lt 2 h).eventually (gt_mem_nhds k)
  have q : 1 < 1 + ε / 4 := by linarith
  obtain ⟨M, hM⟩ := eventually_atTop.1 ((T q (half_pos e)).and (T (one_lt_exp_iff.2 (by positivity : 0 < t / 4)) one_pos))
  obtain ⟨d, N, p, D, hN, hp, hs⟩ := H ((M + 1) ^ 2)
  obtain ⟨m, k, l, w⟩ : ∃ m > M, d < m ^ 2 ∧ m ^ 2 ≤ 4 * d := by
    have := Nat.le_sqrt'.2 D
    exact ⟨d.sqrt + 1, by omega, Nat.lt_succ_sqrt' d, by nlinarith [Nat.sqrt_le' d]⟩
  obtain ⟨u, v⟩ := hM m k.le
  have K : N ≤ (m ^ 2) ^ m := by
    simpa using Fintype.card_le_of_injective (fun a (j : Fin m) => (⟨#{i | (1 + ε / 4)⁻¹ ^ (j + 1 : ℕ) ≤ p a i}, (card_le_univ _).trans_lt (by simpa)⟩ : Fin (m ^ 2))) fun a b h => by
      by_contra n
      have c j (k : j < m) := Fin.val_eq_of_eq (congr_fun h ⟨j, k⟩)
      have := (hs a b n).trans_le (sum_le_sum (g := fun i => ε / 4 * (p a i + p b i) + (1 + ε / 4)⁻¹ ^ m) fun i _ => abs_le.2 (by
        constructor <;> nlinarith [E q (hp a) (hp b) (fun j k => (c j k).symm) i, E q (hp b) (hp a) c i, (hp a).2.1 i, (hp b).2.1 i]))
      simp [sum_add_distrib, ← mul_sum, (hp _).2.2] at this
      rify at l
      have : 0 < ((1 + ε / 4) ^ m)⁻¹ := by positivity
      rw [div_eq_mul_inv] at u
      nlinarith
  refine hN.not_gt ?_
  calc (N : ℝ) ≤ (m ^ 2) ^ m := by exact_mod_cast K
    _ < (exp (t / 4) ^ m) ^ m := pow_lt_pow_left₀ ((div_lt_one (by positivity)).1 v) (by positivity) (by omega)
    _ ≤ _ := by
      rw [← exp_nat_mul, ← exp_nat_mul]
      rify at w
      exact exp_le_exp.2 (by nlinarith)
