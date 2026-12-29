import OMAReductions.R_oeis_a288537_R1

-- Reduction oeis-a288537.R1.H2.R1 of step oeis-a288537.R1.H2
-- Credit: @xterLeVrai
-- Statement: @gaudinfrederic, https://oeis.org/A288537 (Thiel's conjecture).
-- Parent reduction: @perturbedmuffin, https://github.com/lefttosolve2/open-math-agents/pull/226064
-- Motivation: @vavo's folded-cut parity analysis of A288537:
-- https://github.com/vavo/open-math-agents-submissions/tree/bfbd3d4dc80607e3b7eb8a01bddfc2c499fbc5f9/research/a288537-2861

namespace OMA.R_oeis_a288537_R1_H2_R1

open OMA.S_oeis_a288537

/-- Width drift, with no condition on the distribution of the digits. -/
def H1 : Prop :=
  ∀ b n : ℕ, 2 ≤ b → 1 ≤ n →
    let L := fun k => Nat.digits b (iter b n k)
    (∀ B : ℕ, ∃ k, B < (L k).length) →
      ∃ Q K : ℕ, 1 ≤ Q ∧ ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1

/-- On a unit-drift tail, the one-step multiplicity laws eventually become
affine in each phase, with even linear part apart from a width term.
The coefficients need not be positive, bounded, or the same across phases. -/
def H2 : Prop :=
  ∀ b n Q : ℕ, 2 ≤ b → 1 ≤ n → 1 ≤ Q →
    let L := fun k => Nat.digits b (iter b n k)
    (∃ K : ℕ, ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1) →
      ∃ K : ℕ, ∀ k ≥ K, ∀ i : ℕ, ∃ a c : ℤ, ∃ w : ℕ → ℤ, ∀ t : ℕ,
        let r := k + t * Q
        ((L (r + 1)).count i : ℤ) = a + c * (L r).length +
          2 * ∑ j ∈ Finset.range b, w j * ((L r).count j : ℤ)

theorem bounded_period (b n B : ℕ) (hb : 2 ≤ b)
    (h : ∀ k, (Nat.digits b (iter b n k)).length ≤ B) :
    ∃ p, IsPeriod b n p := by
  let f : ℕ → Fin (b ^ B) := fun k =>
    ⟨iter b n k, lt_of_lt_of_le (Nat.lt_base_pow_length_digits hb)
      (Nat.pow_le_pow_right (by omega) (h k))⟩
  obtain ⟨i, j, hne, he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have e : iter b n i = iter b n j := congrArg Fin.val he
  rcases lt_or_gt_of_ne hne with hij | hji
  · refine ⟨j - i, by omega, i, ?_⟩
    rwa [Nat.add_sub_of_le hij.le, eq_comm]
  · refine ⟨i - j, by omega, j, ?_⟩
    rwa [Nat.add_sub_of_le hji.le]

/-- The affine width term drops out at second order. Every further
time step then contributes one more factor of two. -/
theorem gain (b Q K : ℕ) (L : ℕ → List ℕ)
    (hw : ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1)
    (ha : ∀ k ≥ K, ∀ i : ℕ, ∃ a c : ℤ, ∃ w : ℕ → ℤ, ∀ t : ℕ,
      let r := k + t * Q
      ((L (r + 1)).count i : ℤ) = a + c * (L r).length +
        2 * ∑ j ∈ Finset.range b, w j * ((L r).count j : ℤ)) :
    ∀ m i : ℕ, (2 : ℤ) ^ m ∣
      ((L (K + m + Q + Q)).count i : ℤ) - 2 * (L (K + m + Q)).count i +
        (L (K + m)).count i := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro i
    let k := K + m
    have hk : K ≤ k := Nat.le_add_right _ _
    obtain ⟨a, c, w, h⟩ := ha k hk i
    have e₀ := h 0
    have e₁ := h 1
    have e₂ := h 2
    simp only [zero_mul, add_zero, one_mul, two_mul Q, ← Nat.add_assoc] at e₀ e₁ e₂
    rw [show K + m.succ = k + 1 from rfl, show k + 1 + Q = k + Q + 1 by omega,
      show k + Q + 1 + Q = k + Q + Q + 1 by omega, e₂, e₁, e₀,
      hw (k + Q) (by omega), hw k hk, pow_succ']
    push_cast
    have hd : (2 : ℤ) ^ m ∣ ∑ j ∈ Finset.range b, w j *
        (((L (k + Q + Q)).count j : ℤ) - 2 * (L (k + Q)).count j + (L k).count j) :=
      Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (ih j) _
    refine (mul_dvd_mul_left 2 hd).trans (dvd_of_eq ?_)
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    simp only [show ∀ x y : ℤ, x * (2 * y) = 2 * (x * y) by intros; ring,
      ← Finset.mul_sum]
    ring

theorem width_bound (Q K : ℕ) (L : ℕ → List ℕ) (hq : 1 ≤ Q)
    (hw : ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1) :
    ∃ C : ℕ, ∀ m, (L (K + m)).length ≤ C + m := by
  let C := ∑ r ∈ Finset.range Q, (L (K + r)).length
  refine ⟨C, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hm : m < Q
    · have hl : (L (K + m)).length ≤ C :=
        Finset.single_le_sum (f := fun r => (L (K + r)).length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hm)
      omega
    · have hl := ih (m - Q) (by omega)
      have he := hw (K + (m - Q)) (by omega)
      rw [show K + (m - Q) + Q = K + m by omega] at he
      omega

theorem exp_bound (m : ℕ) (hm : 6 ≤ m) : 8 * (m + 1) < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m _ ih => rw [pow_succ]; omega

theorem rigidity (Q K C : ℕ) (L : ℕ → List ℕ)
    (hw : ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1)
    (hc : ∀ m, (L (K + m)).length ≤ C + m)
    (hd : ∀ m i : ℕ, (2 : ℤ) ^ m ∣
      ((L (K + m + Q + Q)).count i : ℤ) - 2 * (L (K + m + Q)).count i +
        (L (K + m)).count i) :
    ∀ k ≥ K + C + 6, ∀ i, (L k).count i ≤ (L (k + Q)).count i := by
  have hz (k : ℕ) (hk : K + C + 6 ≤ k) (i : ℕ) :
      ((L (k + Q + Q)).count i : ℤ) - 2 * (L (k + Q)).count i + (L k).count i = 0 := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show K ≤ k by omega)
    have he := exp_bound m (by omega)
    have e₀ := hc m
    have e₁ := hw (K + m) (by omega)
    have e₂ := hw (K + m + Q) (by omega)
    have b₀ := List.count_le_length (l := L (K + m)) (a := i)
    have b₁ := List.count_le_length (l := L (K + m + Q)) (a := i)
    have b₂ := List.count_le_length (l := L (K + m + Q + Q)) (a := i)
    obtain ⟨z, eq⟩ := hd m i
    have hp : (8 : ℤ) * (m + 1) < 2 ^ m := by exact_mod_cast he
    rcases lt_trichotomy z 0 with hn | rfl | hpz
    · have q := mul_le_mul_of_nonneg_left (show z ≤ -1 by omega)
        (show (0 : ℤ) ≤ 2 ^ m by positivity)
      omega
    · simpa using eq
    · have q := mul_le_mul_of_nonneg_left (show 1 ≤ z by omega)
        (show (0 : ℤ) ≤ 2 ^ m by positivity)
      omega
  intro k hk i
  by_contra! hn
  have fall (t : ℕ) : ∃ r ≥ k, (L (r + Q)).count i < (L r).count i ∧
      (L r).count i + t ≤ (L k).count i := by
    induction t with
    | zero => exact ⟨k, le_rfl, hn, le_rfl⟩
    | succ t ih =>
      obtain ⟨r, hr, hr₁, hr₂⟩ := ih
      have := hz r (by omega) i
      exact ⟨r + Q, by omega, by omega, by omega⟩
  obtain ⟨r, _, _, hr⟩ := fall ((L k).count i + 1)
  omega

theorem insert_one (u v : List ℕ) (hw : v.length = u.length + 1)
    (hc : ∀ i, u.count i ≤ v.count i) : ∃ d ∈ v, v.Perm (d :: u) := by
  obtain ⟨w, hp, hs⟩ := List.subperm_iff_count.mpr hc
  obtain ⟨s, he⟩ := hs.exists_perm_append
  have ep := he.trans (hp.append_right s)
  have hl := ep.length_eq
  rw [List.length_append] at hl
  obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (show s.length = 1 by omega)
  have e : v.Perm (d :: u) := ep.trans List.perm_append_comm
  exact ⟨d, e.mem_iff.mpr (by simp), e⟩

theorem main : H1 → H2 → OMA.R_oeis_a288537_R1.H2 := by
  intro h₁ h₂ b n hb hn
  let L := fun k => Nat.digits b (iter b n k)
  by_cases hu : ∀ B : ℕ, ∃ k, B < (L k).length
  · obtain ⟨Q, K₀, hq, hw⟩ := h₁ b n hb hn hu
    obtain ⟨K₁, ha⟩ := h₂ b n Q hb hn hq ⟨K₀, hw⟩
    let K := max K₀ K₁
    have hw' : ∀ k ≥ K, (L (k + Q)).length = (L k).length + 1 :=
      fun k hk => hw k (le_trans (le_max_left _ _) hk)
    obtain ⟨C, hc⟩ := width_bound Q K L hq hw'
    have hd := gain b Q K L hw' (fun k hk => ha k (le_trans (le_max_right _ _) hk))
    refine Or.inr ⟨Q, K + C + 6, hq, fun k hk => ?_⟩
    obtain ⟨d, hm, hp⟩ := insert_one (L k) (L (k + Q)) (hw' k (by omega))
      (rigidity Q K C L hw' hc hd k hk)
    exact ⟨d, Nat.digits_lt_base hb hm, hp⟩
  · push Not at hu
    obtain ⟨B, hB⟩ := hu
    exact Or.inl (bounded_period b n B hb hB)

end OMA.R_oeis_a288537_R1_H2_R1
