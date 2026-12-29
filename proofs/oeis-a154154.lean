import OMAStatements.S_oeis_a154154

namespace OMA.S_oeis_a154154

open PowerSeries



/-- The positive solutions of X^2 + 239 = 8Y^2 in increasing order: two chains of
(X, Y) -> (3X + 8Y, X + 3Y), started at (7, 6) and (27, 11) and interleaved. -/
def XY : ℕ → ℕ × ℕ
  | 0 => (7, 6)
  | 1 => (27, 11)
  | j + 2 => (3 * (XY j).1 + 8 * (XY j).2, (XY j).1 + 3 * (XY j).2)

theorem pell : ∀ j, (XY j).1 ^ 2 + 239 = 8 * (XY j).2 ^ 2
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by simp only [XY]; nlinarith [pell j]

theorem odd_X : ∀ j, (XY j).1 % 2 = 1
  | 0 => rfl
  | 1 => rfl
  | j + 2 => by have := odd_X j; simp only [XY]; omega

theorem mono : ∀ j, (XY j).1 < (XY (j + 1)).1 ∧ (XY j).2 < (XY (j + 1)).2
  | 0 => by decide
  | 1 => by decide
  | j + 2 => by have := mono j; simp only [XY]; omega

/-- Every solution in natural numbers is in the list. -/
theorem complete (Y : ℕ) : ∀ X : ℕ, X ^ 2 + 239 = 8 * Y ^ 2 → ∃ j, XY j = (X, Y) := by
  induction Y using Nat.strong_induction_on with
  | _ Y ih =>
    intro X h
    rcases Nat.lt_or_ge Y 17 with hY | hY
    · have hX : X < 46 := by nlinarith
      interval_cases Y <;> interval_cases X <;>
        first
        | exact ⟨0, rfl⟩
        | exact ⟨1, rfl⟩
        | (exfalso; revert h; decide)
    · have h1 : 8 * Y < 3 * X := by
        by_contra hc
        push Not at hc
        nlinarith [Nat.mul_le_mul hc hc]
      have h2 : 2 * Y < X := by nlinarith
      have h3 : X < 3 * Y := by nlinarith
      have hp : (3 * X - 8 * Y) ^ 2 + 239 = 8 * (3 * Y - X) ^ 2 := by
        zify [h1.le, h3.le]
        nlinarith [h]
      obtain ⟨j, hj⟩ := ih (3 * Y - X) (by omega) (3 * X - 8 * Y) hp
      refine ⟨j + 2, ?_⟩
      rw [XY, hj]
      simp only [Prod.mk.injEq]
      omega

/-- The j-th term, j >= 0: k_j = X_j / 2 (X_j = 2 k_j + 1). -/
def f (j : ℕ) : ℕ := (XY j).1 / 2

theorem P_f (j : ℕ) : P (f j) := by
  refine ⟨(XY j).2, ?_⟩
  have hp := pell j
  have ho := odd_X j
  unfold f
  set X := (XY j).1
  set Y := (XY j).2
  obtain ⟨k, hk⟩ : ∃ k, X = 2 * k + 1 := ⟨X / 2, by omega⟩
  rw [hk, show (2 * k + 1) / 2 = k by omega]
  rw [hk] at hp
  have he : k * (k + 1) = 2 * (k * (k + 1) / 2) :=
    (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm
  have e2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
  rw [e2] at hp
  generalize k * (k + 1) / 2 = T at he hp ⊢
  generalize k * (k + 1) = U at he hp
  generalize Y ^ 2 = M at hp ⊢
  omega

theorem P_iff (k : ℕ) : P k ↔ ∃ j, f j = k := by
  constructor
  · rintro ⟨m, hm⟩
    have he : k * (k + 1) = 2 * (k * (k + 1) / 2) :=
      (Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd).symm
    have hp : (2 * k + 1) ^ 2 + 239 = 8 * m ^ 2 := by
      have e2 : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
      rw [e2]
      generalize k * (k + 1) / 2 = T at he hm
      generalize k * (k + 1) = U at he
      generalize m ^ 2 = M at hm ⊢
      omega
    obtain ⟨j, hj⟩ := complete m (2 * k + 1) hp
    refine ⟨j, ?_⟩
    unfold f
    rw [hj]
    omega
  · rintro ⟨j, rfl⟩
    exact P_f j

theorem f_strictMono : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro j
  have h1 := (mono j).1
  have o1 := odd_X j
  have o2 := odd_X (j + 1)
  unfold f
  omega

theorem P_infinite : (Set.ofPred P).Infinite :=
  Set.infinite_of_injective_forall_mem f_strictMono.injective (fun j => P_f j)

theorem nth_eq (j : ℕ) : Nat.nth P j = f j := by
  have hS : ∀ n : ℕ, n ∈ { n : ℕ | ∀ hf : Set.Finite (Set.ofPred P), n < hf.toFinset.card } :=
    fun n hf => absurd hf P_infinite
  refine (Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn f ?_ ?_ ?_ (hS j)).symm
  · intro k hk
    obtain ⟨i, hi⟩ := (P_iff k).1 hk
    exact ⟨i, hS i, hi⟩
  · intro i _
    exact P_f i
  · intro i _ j _ hij
    exact f_strictMono hij

theorem a_eq (n : ℕ) (_hn : 1 ≤ n) : a n = f (n - 1) := by
  rw [a, nth_eq]

/-- X_{j+4} = 6 X_{j+2} - X_j. -/
theorem X_rec (j : ℕ) : ((XY (j + 4)).1 : ℤ) = 6 * (XY (j + 2)).1 - (XY j).1 := by
  rw [show j + 4 = (j + 2) + 2 by ring, XY, XY]
  simp only
  push_cast
  ring

theorem f_rec (j : ℕ) : (f (j + 4) : ℤ) = 6 * f (j + 2) - f j + 2 := by
  have h := X_rec j
  have o0 := odd_X j
  have o2 := odd_X (j + 2)
  have o4 := odd_X (j + 4)
  unfold f
  omega

/-- The conjectured recurrence (for n > 5, where all terms are defined). -/
theorem recurrence (n : ℕ) (hn : 5 < n) :
    (a n : ℤ) = a (n - 1) + 6 * a (n - 2) - 6 * a (n - 3) - a (n - 4) + a (n - 5) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
  have := f_rec (m + 1)
  simp [a, nth_eq] at *
  linarith [f_rec m]

/-- Controls: the entry's terms a(1..10). -/
theorem controls : a 1 = 3 ∧ a 2 = 13 ∧ a 3 = 34 ∧ a 4 = 84 ∧ a 5 = 203 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [a_eq _ (by norm_num)] <;> rfl

/-- The g.f. with the denominator (1 - x)(x^2 - 2x - 1)(x^2 + 2x - 1) cleared. -/
theorem gfD : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) =
      3 * X + 10 * X ^ 2 + 3 * X ^ 3 - 10 * X ^ 4 - 4 * X ^ 5 := by
  ring_nf
  ext (_|_|_|_|_|_|m) <;>
    simp [← map_ofNat C,coeff_mul_X_pow',coeff_X_pow,coeff_X,controls] <;> try norm_num
  have h := recurrence (m+6) (by omega)
  qify at h
  simp at h
  linear_combination h

/-- The first conjectured g.f., with its denominator as written cleared. -/
theorem gf1 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    ((X - 1) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1)) =
      X * (-3 - 10 * X - 3 * X ^ 2 + 10 * X ^ 3 + 4 * X ^ 4) := by
  linear_combination -gfD

/-- The second conjectured g.f., the partial fraction form. -/
theorem gf2 : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) =
    C (1 / 2 : ℚ) * (8 + (-5 - 2 * X) * (X ^ 2 + 2 * X - 1)⁻¹ +
      (12 + 29 * X) * (X ^ 2 - 2 * X - 1)⁻¹ + (X - 1)⁻¹) := by
  set D : PowerSeries ℚ := (1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) with hD
  have hD0 : D ≠ 0 := by
    intro h0
    have := congrArg constantCoeff h0
    simp [hD] at this
  have i1 : (X - 1 : PowerSeries ℚ)⁻¹ * (X - 1) = 1 := PowerSeries.inv_mul_cancel _ (by simp)
  have i2 : (X ^ 2 + 2 * X - 1 : PowerSeries ℚ)⁻¹ * (X ^ 2 + 2 * X - 1) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  have i3 : (X ^ 2 - 2 * X - 1 : PowerSeries ℚ)⁻¹ * (X ^ 2 - 2 * X - 1) = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp)
  have half : (C (1 / 2 : ℚ) : PowerSeries ℚ) * 2 = 1 := by
    rw [show (2 : PowerSeries ℚ) = C 2 from (map_ofNat C 2).symm, ← map_mul]
    norm_num
  apply mul_right_cancel₀ hD0
  rw [gfD]
  rw [hD]
  let t : PowerSeries ℚ := C (1 / 2 : ℚ)
  linear_combination
    -(3 * X + 10 * X ^ 2 + 3 * X ^ 3 - 10 * X ^ 4 - 4 * X ^ 5) * half +
    t * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1) * i1 -
    t * (-5 - 2 * X) * (1 - X) * (X ^ 2 - 2 * X - 1) * i2 -
    t * (12 + 29 * X) * (1 - X) * (X ^ 2 + 2 * X - 1) * i3

end OMA.S_oeis_a154154

theorem OMA.solution : type_of% @OMA.S_oeis_a154154.main :=
  open OMA.S_oeis_a154154 in ⟨recurrence, gf1, gf2⟩
