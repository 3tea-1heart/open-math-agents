import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! For a cut with one fractional block, expand the weight and clear its denominator. -/

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro h m q hsym hd hcuts
  let u (I : Finset (Sum (Fin 7) Bool)) (i : Sum (Fin 7) Bool) : ℚ :=
    if i ∈ I then 1 else 0
  have uSum (I : Finset (Sum (Fin 7) Bool)) (f : Sum (Fin 7) Bool → ℚ) :
      (∑ i, u I i * f i) = ∑ i ∈ I, f i := by
    simp only [u, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  have u01 (I : Finset (Sum (Fin 7) Bool)) (i : Sum (Fin 7) Bool) :
      u I i = 0 ∨ u I i = 1 := by
    by_cases hi : i ∈ I
    · exact Or.inr (if_pos hi)
    · exact Or.inl (if_neg hi)
  constructor
  · intro I hm
    have he := hcuts (u I)
        (fun i => by rcases u01 I i with hi | hi <;> simp [hi])
        (fun i _ _ => Or.inl (u01 I i))
        (by simpa only [mul_comm (m _), uSum] using hm)
    simpa only [mul_assoc, ← Finset.mul_sum, uSum] using he
  · intro I k hk hmk hlo hhi
    let r : ℚ := (h - ∑ i ∈ I, m i) / m k
    have hr0 : 0 ≤ r := div_nonneg (sub_nonneg.mpr hlo) hmk.le
    have hr1 : r ≤ 1 := (div_le_one hmk).2 (by linarith)
    have hrm : r * m k = h - ∑ i ∈ I, m i := div_mul_cancel₀ _ hmk.ne'
    let w (i : Sum (Fin 7) Bool) : ℚ := u I i + if i = k then r else 0
    have wSum (f : Sum (Fin 7) Bool → ℚ) :
        (∑ i, w i * f i) = (∑ i ∈ I, f i) + r * f k := by
      simp only [w, add_mul, Finset.sum_add_distrib, uSum, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true]
    have wk : w k = r := by simp [w,u,hk]
    have wn (i : Sum (Fin 7) Bool) (hi : i ≠ k) : w i = u I i := by simp [w,hi]
    have box (i : Sum (Fin 7) Bool) : 0 ≤ w i ∧ w i ≤ 1 := by
      by_cases hi : i = k
      · simpa [hi, wk] using And.intro hr0 hr1
      · rw [wn i hi]
        rcases u01 I i with he | he <;> simp [he]
    have vertices (i j : Sum (Fin 7) Bool) (hij : i ≠ j) :
        (w i = 0 ∨ w i = 1) ∨ (w j = 0 ∨ w j = 1) := by
      by_cases hi : i = k
      · exact Or.inr (by rw [wn j (hi ▸ hij.symm)]; exact u01 I j)
      · exact Or.inl (by rw [wn i hi]; exact u01 I i)
    have mass : (∑ i, m i * w i) = h := by
      simp only [mul_comm (m _), wSum, hrm]
      ring
    have cutWeight :
        (∑ i, ∑ j, w i * w j * q i j) =
          (∑ i ∈ I, ∑ j ∈ I, q i j) + 2 * r * (∑ i ∈ I, q i k) := by
      simp only [mul_assoc, ← Finset.mul_sum, wSum, Finset.sum_add_distrib,
        hsym k, hd, mul_zero, add_zero]
      ring
    have he := hcuts w box vertices mass.ge
    rw [cutWeight] at he
    have hp := mul_lt_mul_of_pos_left he hmk
    calc
      m k = m k * 1 := by ring
      _ < m k * (25 * ((∑ i ∈ I, ∑ j ∈ I, q i j) + 2 * r * (∑ i ∈ I, q i k))) := hp
      _ = _ := by rw [← hrm]; ring
