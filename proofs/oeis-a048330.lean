import OMAStatements.S_oeis_a048330

-- Original proof by @jleguina.

namespace OMA.S_oeis_a048330

/-- The conjecture (the recurrence). -/
def Conjecture : Prop := ∀ n : ℕ, 8 ≤ n → (a n : ℤ) = 6 * a (n - 4) - 5 * a (n - 8)

/-- The base-5 repunit `1 + 5 + … + 5^(k-1)`. -/
def R : ℕ → ℕ
  | 0 => 0
  | k + 1 => 5 * R k + 1

theorem ofDigits_replicate (k d : ℕ) : Nat.ofDigits 5 (List.replicate k d) = d * R k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih, R]
    ring

theorem digits_rep (k d : ℕ) (hd1 : 1 ≤ d) (hd5 : d < 5) :
    Nat.digits 5 (d * R k) = List.replicate k d := by
  rw [← ofDigits_replicate]
  apply Nat.digits_ofDigits 5 (by norm_num)
  · intro l hl
    rw [List.eq_of_mem_replicate hl]
    exact hd5
  · intro h
    rw [List.getLast_replicate]
    omega

/-- The enumeration: `f 0 = 0`, `f (4q + r + 1) = (r + 1) * R (q + 1)` for `r < 4`. -/
def f : ℕ → ℕ
  | 0 => 0
  | j+1 => (j%4 + 1) * R (j/4 + 1)

theorem f_rep (j : ℕ) : Rep (f j) := by
  cases j with
  | zero => intro x hx; simp [f] at hx
  | succ j =>
    intro x hx y hy
    rw [f, digits_rep _ _ (by omega) (by omega)] at hx hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]

theorem f_surj (m : ℕ) (hm : Rep m) : ∃ j, f j = m := by
  by_cases h0 : m = 0
  · exact ⟨0, by simp [f, h0]⟩
  obtain ⟨d, _, hdL⟩ := List.exists_cons_of_ne_nil
    (Nat.digits_ne_nil_iff_ne_zero.mpr h0 : Nat.digits 5 m ≠ [])
  have hmD : d ∈ Nat.digits 5 m := by simp [hdL]
  let k := (Nat.digits 5 m).length
  have hrep : Nat.digits 5 m = List.replicate k d :=
    List.eq_replicate_iff.mpr ⟨rfl, fun x hx => hm x hx d hmD⟩
  have hd5 : d < 5 := Nat.digits_lt_base (by norm_num) hmD
  have hk : 1 ≤ k := by simp [k, hdL]
  have hm' : m = d * R k := by
    conv_lhs => rw [← Nat.ofDigits_digits 5 m, hrep]
    rw [ofDigits_replicate]
  have hd0 : d ≠ 0 := fun h => h0 (by rw [hm', h, zero_mul])
  refine ⟨4 * (k-1) + (d-1) + 1, ?_⟩
  rw [f, hm', show (4*(k-1)+(d-1)) % 4 + 1 = d by omega,
    show (4*(k-1)+(d-1)) / 4 + 1 = k by omega]

/-- Append one more copy of the same base-five digit. At zero this starts with 4. -/
theorem f_step (j : ℕ) : f (j + 4) = 5 * f j + ((j + 3) % 4 + 1) := by
  cases j with
  | zero => decide
  | succ j =>
    rw [show j+1+4 = j+4+1 by omega, f, f, show (j+4)%4 = j%4 by omega,
      show (j+4)/4 = j/4+1 by omega, R]
    ring

theorem f_lt_succ (j : ℕ) : f j < f (j + 1) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 | 2 | 3 => decide
    | k+4 =>
      have := ih k (by omega)
      rw [f_step, show k+4+1 = k+1+4 by omega, f_step (k+1)]
      omega

theorem f_strictMono : StrictMono f := strictMono_nat_of_lt_succ f_lt_succ

theorem Rep_infinite : (Set.ofPred Rep).Infinite :=
  (Set.infinite_range_of_injective f_strictMono.injective).mono (Set.range_subset_iff.2 f_rep)

theorem f_eq_nth (n : ℕ) : f n = Nat.nth Rep n := by
  refine Nat.eq_nth_of_strictMonoOn_of_mapsTo_of_surjOn (p := Rep) f ?_ (fun i _ => f_rep i)
    (f_strictMono.strictMonoOn _) (fun hf => (Rep_infinite hf).elim)
  intro m hm
  obtain ⟨j, hj⟩ := f_surj m hm
  exact ⟨j, fun hf => (Rep_infinite hf).elim, hj⟩

theorem conjecture_true : Conjecture := by
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, ← f_eq_nth, Nat.reduceSubDiff]
  have h1 := f_step j
  have h2 := f_step (j + 4)
  simp only [add_assoc, Nat.reduceAdd] at h2
  omega

open PowerSeries in
/-- Mathar's g.f. as an identity of formal power series: from `x^8` on the coefficients of the
product are the recurrence, below they are `a(0..7)`. -/
theorem gf_identity :
    PowerSeries.mk (fun n => (a n : ℚ)) * ((X - 1) * (1 + X) * (X ^ 2 + 1) * (5 * X ^ 4 - 1)) =
      X * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3) := by
  have hN : (X * (1 + 2 * X + 3 * X ^ 2 + 4 * X ^ 3) : ℚ⟦X⟧) =
      C 1 * X ^ 1 + C 2 * X ^ 2 + C 3 * X ^ 3 + C 4 * X ^ 4 := by
    simp only [map_ofNat, map_one]
    ring
  have e : ∀ A : ℚ⟦X⟧, A * ((X - 1) * (1 + X) * (X ^ 2 + 1) * (5 * X ^ 4 - 1)) =
      A - C 6 * (A * X ^ 4) + C 5 * (A * X ^ 8) := by
    intro A
    simp only [map_ofNat]
    ring
  rw [hN, e]
  ext n
  simp only [map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C]
  rcases Nat.lt_or_ge n 8 with hn | hn
  · interval_cases n <;> norm_num [a, ← f_eq_nth, f, R]
  · have hr : (a n : ℚ) = 6 * a (n - 4) - 5 * a (n - 8) := by
      exact_mod_cast conjecture_true n hn
    simp (disch := omega) [hn, if_neg, if_pos]
    linarith

end OMA.S_oeis_a048330

theorem OMA.solution : type_of% @OMA.S_oeis_a048330.main :=
  ⟨OMA.S_oeis_a048330.gf_identity, OMA.S_oeis_a048330.conjecture_true⟩
