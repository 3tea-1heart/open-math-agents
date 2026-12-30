import OMAStatements.S_oeis_a185858

open OMA.S_oeis_a185858 PowerSeries

private abbrev Row := Fin 3 → Fin 2

-- Only vertical neighbours exist (one subblock per band of three rows).
private def VV (n : ℕ) (A : Fin (n + 2) → Row) : Prop :=
  ∀ i, i + 1 < n → trace A i 0 ≠ trace A (i + 1) 0

private noncomputable instance (n : ℕ) : DecidablePred (VV n) := Classical.decPred _

private theorem valid_iff (n : ℕ) (A : Fin (n + 2) → Row) : valid n A ↔ VV n A := by
  constructor
  · intro h i hi
    exact h ⟨i, by omega⟩ 0 ⟨i + 1, hi⟩ 0 (Or.inr ⟨rfl, Or.inl rfl⟩)
  · intro h i j i' j' hn
    have := i.isLt; have := i'.isLt; have := j.isLt; have := j'.isLt
    have hj : (j : ℕ) = 0 := by omega
    have hj' : (j' : ℕ) = 0 := by omega
    rw [hj, hj']
    rcases hn with ⟨_, h1 | h1⟩ | ⟨_, h1 | h1⟩
    · omega
    · omega
    · rw [← h1]; exact h i (by omega)
    · rw [← h1]; exact (h i' (by omega)).symm


-- Rotate each column so that each original diagonal becomes one row.
private def offset (n : ℕ) (j : Fin 3) : Fin (n+2) := ⟨j.val%(n+2), Nat.mod_lt _ (by omega)⟩

private def rot (n : ℕ) : (Fin (n+2) → Row) ≃ (Fin (n+2) → Row) where
  toFun A i j := A (i+offset n j) j
  invFun A i j := A (i-offset n j) j
  left_inv A := by funext i j; simp
  right_inv A := by funext i j; simp

private def weight (x : Row) : Fin 4 :=
  ⟨(x 0).val+(x 1).val+(x 2).val, by omega⟩

private theorem diag {n : ℕ} (A : Fin (n+2) → Row) (i : ℕ) (hi : i < n) :
    trace A i 0 = (weight (rot n A ⟨i, by omega⟩)).val := by
  have shift (j : Fin 3) : rot n A ⟨i, by omega⟩ j =
      A ⟨i+j.val, by omega⟩ j := by
    change A (⟨i, by omega⟩ + offset n j) j = _
    congr 1
    apply Fin.ext
    simp [Fin.val_add, offset, Nat.mod_eq_of_lt (by omega : j.val < n+2),
      Nat.mod_eq_of_lt (by omega : i+j.val < n+2)]
  simp only [weight, trace, entry]
  rw [shift, shift, shift, dif_pos (by omega), dif_pos (by omega), dif_pos (by omega)]
  rfl

-- The two unused rows account for the 64 empty continuations.
private def ok (n p : ℕ) (A : Fin (n+2) → Row) : Prop :=
  (0 < n → p ≠ (weight (A 0)).val) ∧
  ∀ i : ℕ, ∀ h : i+1 < n, (weight (A ⟨i,by omega⟩)).val ≠
    (weight (A ⟨i+1,by omega⟩)).val

private noncomputable instance (n p : ℕ) : DecidablePred (ok n p) := Classical.decPred _
private noncomputable def G (n p : ℕ) := (Finset.univ.filter (ok n p)).card

private theorem card_eq (n : ℕ) : a n = G n 4 / 128 := by
  have h (A) : valid n A ↔ ok n 4 (rot n A) := by
    rw [valid_iff]
    unfold VV ok
    have low : 4 ≠ (weight (rot n A 0)).val := by omega
    rw [and_iff_right (fun _ => low)]
    apply forall_congr'
    intro i
    apply forall_congr'
    intro hi
    rw [diag _ _ (by omega), diag _ _ hi]
  unfold a G
  congr 1
  exact Finset.card_equiv (rot n) (by intro A; simp [h])

private theorem ok_cons (m p : ℕ) (r : Row) (A : Fin (m+2) → Row) :
    ok (m+1) p (Fin.cons r A) ↔ p ≠ (weight r).val ∧ ok m (weight r).val A := by
  unfold ok
  simp only [Nat.succ_pos, true_implies, Fin.cons_zero]
  apply and_congr_right
  intro _
  constructor
  · intro h
    exact ⟨fun hm => by simpa using h 0 (by omega), fun i hi => h (i+1) (by omega)⟩
  · rintro ⟨h0,h⟩ (_|i) hi
    · simpa using h0 (by omega)
    · exact h i (by omega)

private theorem card_cons {α : Type} [Fintype α] [DecidableEq α] (n : ℕ)
    (P : (Fin (n + 1) → α) → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      ∑ c : α, (Finset.univ.filter fun y : Fin n → α => P (Fin.cons c y)).card := by
  simp only [Finset.card_filter]
  rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
  simp [Fin.consEquiv]
  simp only [Finset.card_filter]
  congr! 3


-- A binary triple has weights 0,1,2,3 with multiplicities 1,3,3,1.
private theorem weighted (f : ℕ → ℕ) :
    (∑ r : Row, f (weight r).val) = f 0+3*f 1+3*f 2+f 3 := by
  have mult : ∀ i : Fin 4,
      (Finset.univ.filter (fun r => weight r = i)).card = ![1,3,3,1] i := by decide +kernel
  rw [← Finset.sum_fiberwise Finset.univ weight]
  have fiber (i) : (∑ r ∈ Finset.univ.filter (fun r => weight r = i), f (weight r).val) =
      ![1,3,3,1] i * f i.val := by
    rw [Finset.sum_congr rfl (g := fun _ => f i.val)
      (fun r hr => by rw [(Finset.mem_filter.mp hr).2]), Finset.sum_const, mult, smul_eq_mul]
  simp_rw [fiber]
  simp [Fin.sum_univ_succ]
  ring

private theorem start (p : ℕ) : G 0 p = 64 := by
  have e : ok 0 p = fun _ => True := by ext; simp [ok]
  norm_num [G, e, Row, Fintype.card_fun]

private theorem step (n p : ℕ) : G (n+1) p =
    (if p = 0 then 0 else G n 0) + 3*(if p = 1 then 0 else G n 1) +
    3*(if p = 2 then 0 else G n 2) + (if p = 3 then 0 else G n 3) := by
  rw [← weighted (fun j => if p = j then 0 else G n j)]
  unfold G
  rw [card_cons (n+2)]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with h
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun A _ ha => ((ok_cons n p r A).mp ha).1 h
  · congr 1
    ext A
    simp [ok_cons, h]

private theorem recG (m : ℕ) : G (m+3) 4 = 4*G (m+2) 4 + 9*G (m+1) 4 := by
  simp [step]
  ring

private theorem a1 : a 1 = 4 := by norm_num [card_eq, step, start]
private theorem a2 : a 2 = 22 := by norm_num [card_eq, step, start]

private theorem a_rec (m : ℕ) : a (m+3) = 4*a (m+2)+9*a (m+1) := by
  have dvd : 128 ∣ G (m+1) 4 ∧ 128 ∣ G (m+2) 4 := by
    induction m with
    | zero => norm_num [step, start]
    | succ m ih =>
      refine ⟨ih.2,?_⟩
      rw [recG]
      exact Nat.dvd_add (ih.2.mul_left _) (ih.1.mul_left _)
  rw [card_eq, card_eq, card_eq, recG]
  omega

private theorem gf :
    (1 - 4 * X - 9 * X ^ 2) * mk (fun n => if n = 0 then 0 else (a n : ℤ)) =
      (2 * X * (2 + 3 * X) : PowerSeries ℤ) := by

  ext n
  rcases n with _|_|_|n <;>
    simp [← map_ofNat C, -eq_intCast, sub_mul, mul_add, mul_assoc, pow_succ,
      coeff_X, a1, a2, a_rec]

private noncomputable def R (n : ℕ) : ℝ :=
  ((2 - Real.sqrt 13) ^ n * (-4 + Real.sqrt 13) + (2 + Real.sqrt 13) ^ n * (4 + Real.sqrt 13)) /
    (3 * Real.sqrt 13)

private theorem R_rec (j : ℕ) : R (j + 2) = 4 * R (j + 1) + 9 * R j := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have step : ∀ x : ℝ, x ^ 2 = 4 * x + 9 → x ^ (j + 2) = 4 * x ^ (j + 1) + 9 * x ^ j :=
    fun x h => by linear_combination x ^ j * h
  have h1 := step (2 - Real.sqrt 13) (by linear_combination hs)
  have h2 := step (2 + Real.sqrt 13) (by linear_combination hs)
  unfold R
  rw [h1, h2]
  ring

private theorem R_base (k : ℕ) (c : ℝ) (hc : (2 - Real.sqrt 13) ^ k * (-4 + Real.sqrt 13) +
    (2 + Real.sqrt 13) ^ k * (4 + Real.sqrt 13) = c * Real.sqrt 13) : R k = c / 3 := by
  have h5 : Real.sqrt 13 ≠ 0 := by positivity
  rw [R, hc]
  field_simp

private theorem closed (m : ℕ) : (a (m + 1) : ℝ) = R (m + 1) ∧ (a (m + 2) : ℝ) = R (m + 2) := by
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [a1, R_base 1 12 (by linear_combination 0 * hs)]; norm_num
    · rw [a2, R_base 2 66 (by linear_combination (2 * Real.sqrt 13) * hs)]; norm_num
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨h2, ?_⟩
    have hr : (a (m + 3) : ℝ) = 4 * (a (m + 2) : ℝ) + 9 * (a (m + 1) : ℝ) := by
      exact_mod_cast a_rec m
    rw [show m + 1 + 2 = m + 1 + 2 from rfl, R_rec (m + 1), show m + 1 + 1 = m + 2 by ring,
      show m + 1 + 2 = m + 3 by ring, hr, h1, h2]

theorem OMA.solution : type_of% @OMA.S_oeis_a185858.main := by
  refine ⟨gf, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [(closed m).1, R]

