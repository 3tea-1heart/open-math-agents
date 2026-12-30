import OMAStatements.S_mo_289460

namespace OMA_Helpers
open OMA.S_mo_289460

theorem cubic_aux (p a b c d : ℤ) (hp : Prime p) (ha : ¬ p ∣ a) (hb : p ∣ b) (hc : p ∣ c)
    (hd : p ∣ d) (hd2 : ¬ p ^ 2 ∣ d) (x y : ℤ) (h : p ^ 2 ∣ cubicForm a b c d x y) :
    p ^ 3 ∣ cubicForm a b c d x y := by
  unfold cubicForm at *
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨d, rfl⟩ := hd
  obtain ⟨k, hk⟩ := h
  have hx : p ∣ x := by
    have : p ∣ a * x ^ 3 := ⟨p * k - b * x ^ 2 * y - c * x * y ^ 2 - d * y ^ 3, by linear_combination hk⟩
    exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd this).resolve_left ha)
  obtain ⟨x, rfl⟩ := hx
  have hy : p ∣ y := by
    have h1 : p * (d * y ^ 3) =
        p * (p * (k - a * p * x ^ 3 - b * p * x ^ 2 * y - c * x * y ^ 2)) := by
      linear_combination hk
    have h2 : p ∣ d * y ^ 3 := ⟨_, mul_left_cancel₀ hp.ne_zero h1⟩
    refine hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h2).resolve_left fun h3 => hd2 ?_)
    rw [pow_two]
    exact mul_dvd_mul_left p h3
  obtain ⟨y, rfl⟩ := hy
  exact ⟨a * x ^ 3 + p * b * x ^ 2 * y + p * c * x * y ^ 2 + p * d * y ^ 3, by ring⟩

theorem cubic_ne (p a b c d : ℤ) (hp : Prime p) (ha : ¬ p ∣ a) (hb : p ∣ b) (hc : p ∣ c)
    (hd : p ∣ d) (hd2 : ¬ p ^ 2 ∣ d) (x y : ℤ) :
    cubicForm a b c d x y ≠ p ^ 2 ∧ cubicForm a b c d x y ≠ -p ^ 2 := by
  have key : ¬ p ^ 3 ∣ p ^ 2 := by
    intro h
    have := (pow_dvd_pow_iff hp.ne_zero hp.not_isUnit).1 h
    omega
  have h0 := cubic_aux p a b c d hp ha hb hc hd hd2 x y
  constructor
  · intro h
    rw [h] at h0
    exact key (h0 dvd_rfl)
  · intro h
    rw [h] at h0
    exact key ((dvd_neg).1 (h0 ((dvd_neg).2 dvd_rfl)))

theorem form_aux (n : ℕ) (p : ℤ) (a : ℕ → ℤ) (hn : 2 ≤ n) (hp : Prime p) (ha : ¬ p ∣ a 0)
    (hi : ∀ i, 1 ≤ i → i ≤ n → p ∣ a i) (han : ¬ p ^ 2 ∣ a n) (j : ℕ) :
    ∀ (x y : ℤ), p ^ j ∣ form n a x y → ¬ p ^ (j + 1) ∣ form n a x y →
        j % n = 0 ∨ j % n = 1 := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  intro x y h1 h2
  by_cases hj : j = 0
  · left; simp [hj]
  have hx : p ∣ x := by
    have h3 : p ∣ form n a x y := (dvd_pow_self p hj).trans h1
    unfold form at h3
    rw [Finset.sum_range_succ', dvd_add_right] at h3
    · simp only [pow_zero, mul_one, Nat.sub_zero] at h3
      exact hp.dvd_of_dvd_pow ((hp.dvd_or_dvd h3).resolve_left ha)
    · refine Finset.dvd_sum fun i hi' => ?_
      have := Finset.mem_range.1 hi'
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (hi _ (by omega) (by omega)) _) _
  by_cases hy : p ∣ y
  · obtain ⟨x, rfl⟩ := hx
    obtain ⟨y, rfl⟩ := hy
    have e : form n a (p * x) (p * y) = p ^ n * form n a x y := by
      unfold form
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi' => ?_
      have := Finset.mem_range.1 hi'
      have e2 : p ^ n = p ^ (n - i) * p ^ i := by rw [← pow_add]; congr 1; omega
      rw [e2]; ring
    rw [e] at h1 h2
    have hnj : n ≤ j := by
      by_contra hlt
      exact h2 (Dvd.dvd.mul_right (pow_dvd_pow p (by omega)) _)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnj
    have hpn : p ^ n ≠ 0 := pow_ne_zero _ hp.ne_zero
    rw [pow_add, mul_dvd_mul_iff_left hpn] at h1
    rw [add_assoc, pow_add, mul_dvd_mul_iff_left hpn] at h2
    have := ih k (by omega) x y h1 h2
    simpa using this
  · right
    have h4 : ¬ p ^ 2 ∣ form n a x y := by
      unfold form
      rw [Finset.sum_range_succ, dvd_add_right]
      · simp only [Nat.sub_self, pow_zero, mul_one]
        intro h5
        exact han (hp.pow_dvd_of_dvd_mul_right 2 (fun h => hy (hp.dvd_of_dvd_pow h)) h5)
      · refine Finset.dvd_sum fun i hi' => ?_
        have := Finset.mem_range.1 hi'
        refine Dvd.dvd.mul_right ?_ _
        by_cases h0 : i = 0
        · subst h0
          exact Dvd.dvd.mul_left ((pow_dvd_pow_of_dvd hx 2).trans (pow_dvd_pow x (by omega))) _
        · rw [pow_two]
          exact mul_dvd_mul (hi _ (by omega) (by omega)) (hx.trans (dvd_pow_self x (by omega)))
    have : j = 1 := by
      by_contra hne
      exact h4 ((pow_dvd_pow p (by omega)).trans h1)
    subst this
    exact Nat.mod_eq_of_lt (by omega)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_289460.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p a b c d hp ha hb hc hd hd2
    refine ⟨?_, ?_, OMA_Helpers.cubic_ne p a b c d hp ha hb hc hd hd2⟩
    · obtain ⟨b, rfl⟩ := hb
      obtain ⟨c, rfl⟩ := hc
      obtain ⟨d, rfl⟩ := hd
      refine ⟨p ^ 2 * b ^ 2 * c ^ 2 - 4 * a * p * c ^ 3 - 4 * p ^ 2 * b ^ 3 * d
        - 27 * a ^ 2 * d ^ 2 + 18 * a * p * b * c * d, ?_⟩
      simp only [Cubic.discr]
      ring
    · rintro h x y rfl h2
      exact OMA_Helpers.cubic_aux p a b c d hp ha hb hc hd hd2 x y h2
  · intro n p a hn hp ha hi han j
    exact OMA_Helpers.form_aux n p a hn hp ha hi han j
  · norm_num [Cubic.discr]
  · intro h hh
    constructor
    · rintro ⟨x, y, rfl⟩
      have key := OMA_Helpers.cubic_ne 3 1 (-6) 9 (-3) Int.prime_three (by decide) (by decide)
        (by decide) (by decide) (by decide) (x + y) x
      have e : OMA.S_mo_289460.cubicForm 1 (-6) 9 (-3) (x + y) x =
          OMA.S_mo_289460.cubicForm 1 0 (-3) 1 x y := by
        unfold OMA.S_mo_289460.cubicForm; ring
      rw [e] at key
      norm_num at key
      exact key
    · rintro ⟨h9, h9'⟩
      have hu : h ≤ 81 := Int.le_of_dvd (by norm_num) hh
      have hl : -h ≤ 81 := Int.le_of_dvd (by norm_num) ((neg_dvd).2 hh)
      have hl' : -81 ≤ h := by omega
      have hc : h = 1 ∨ h = -1 ∨ h = 3 ∨ h = -3 ∨ h = 27 ∨ h = -27 ∨ h = 81 ∨ h = -81 := by
        clear hl
        interval_cases h <;> first | omega | (exfalso; revert hh; decide)
      unfold OMA.S_mo_289460.cubicForm
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨1, 0, by norm_num⟩
      · exact ⟨-1, 0, by norm_num⟩
      · exact ⟨2, 1, by norm_num⟩
      · exact ⟨-2, -1, by norm_num⟩
      · exact ⟨3, 0, by norm_num⟩
      · exact ⟨-3, 0, by norm_num⟩
      · exact ⟨6, 3, by norm_num⟩
      · exact ⟨-6, -3, by norm_num⟩
