import OMAStatements.S_mo_412327_c2
import Mathlib

namespace MK412
open Matrix OMA.S_mo_412327_c2
open scoped ComplexOrder

variable {n : ℕ}

theorem proj_trace_nonneg {H S : M n} (hH : Hᴴ = H) (hHH : H * H = H) (hS : S.PosSemidef) :
    0 ≤ (H * S).trace := by
  have h1 : (H * S).trace = (Hᴴ * S * H).trace := by
    rw [hH, Matrix.trace_mul_cycle, hHH]
  rw [h1]
  exact (hS.conjTranspose_mul_mul_same H).trace_nonneg

theorem proj_trace_pos {H : M n} (hH0 : H ≠ 0) (hH : Hᴴ = H) (hHH : H * H = H) :
    0 < H.trace := by
  have h1 : H.trace = (Hᴴ * H).trace := by rw [hH, hHH]
  have h2 : 0 ≤ (Hᴴ * H).trace := (posSemidef_conjTranspose_mul_self H).trace_nonneg
  have h3 : (Hᴴ * H).trace ≠ 0 := fun h => hH0 (trace_conjTranspose_mul_self_eq_zero_iff.mp h)
  rw [h1]
  exact lt_of_le_of_ne h2 (Ne.symm h3)

theorem cmplx_div_unit {z w : ℂ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≠ 0) :
    0 ≤ z / w ∧ z / w ≤ 1 := by
  rw [Complex.nonneg_iff] at hz
  rw [Complex.le_def] at hzw
  have hwre : w = (w.re : ℂ) := Complex.ext rfl (by simp; linarith [hz.2, hzw.2])
  have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp; linarith [hz.2])
  have hwpos : 0 < w.re := by
    rcases lt_or_eq_of_le (le_trans hz.1 hzw.1) with h | h
    · exact h
    · exfalso; apply hw; rw [hwre, ← h]; simp
  rw [hzre, hwre, ← Complex.ofReal_div]
  refine ⟨Complex.zero_le_real.mpr (div_nonneg hz.1 hwpos.le), ?_⟩
  rw [← Complex.ofReal_one, Complex.real_le_real, div_le_one hwpos]
  exact hzw.1

/-- Born's rule and the sandwiched rule give probability distributions. -/
theorem born {m : ℕ} {P : Fin m → M n} (hP : spectral P) {S : M n} (hS : state S) :
    (∀ i, 0 ≤ prob (P i) S) ∧ ∑ i, prob (P i) S = 1 := by
  obtain ⟨hP1, _, hP3⟩ := hP
  refine ⟨fun i => proj_trace_nonneg (hP1 i).2.1 (hP1 i).2.2 hS.1, ?_⟩
  simp only [prob]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hP3, Matrix.one_mul, hS.2]

theorem sandwich_num (A B S : M n) : (A * B * A * S).trace = (B * (A * S * A)).trace := by
  calc (A * B * A * S).trace = (S * (A * B * A)).trace := Matrix.trace_mul_comm _ _
    _ = (S * A * B * A).trace := by simp only [Matrix.mul_assoc]
    _ = (A * (S * A * B)).trace := Matrix.trace_mul_comm _ _
    _ = (A * S * A * B).trace := by simp only [Matrix.mul_assoc]
    _ = (B * (A * S * A)).trace := Matrix.trace_mul_comm _ _

theorem sandwiched {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) {S : M n} {i : Fin m} (hS : state S) (hi : prob (P i) S ≠ 0) :
    (∀ j, 0 ≤ condProb (P i) (Q j) S ∧ condProb (P i) (Q j) S ≤ 1) ∧
      ∑ j, condProb (P i) (Q j) S = 1 := by
  obtain ⟨hP1, _, _⟩ := hP
  obtain ⟨hQ1, _, hQ3⟩ := hQ
  have hA := (hP1 i).2.1
  have hAA := (hP1 i).2.2
  have hnum : ∀ j, (P i * Q j * P i * S).trace = (Q j * ((P i)ᴴ * S * P i)).trace := by
    intro j
    rw [hA]
    exact sandwich_num _ _ _
  have hsum : ∑ j, (P i * Q j * P i * S).trace = prob (P i) S := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hQ3,
      Matrix.mul_one, hAA]
    rfl
  have hnn : ∀ j, 0 ≤ (P i * Q j * P i * S).trace := fun j => by
    rw [hnum]
    exact proj_trace_nonneg (hQ1 j).2.1 (hQ1 j).2.2 (hS.1.conjTranspose_mul_mul_same (P i))
  refine ⟨fun j => cmplx_div_unit (hnn j) ?_ hi, ?_⟩
  · rw [← hsum]
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ j)
  · simp only [condProb]
    rw [← Finset.sum_div, hsum, div_self hi]

/-- Commuting families: the data determine the `Y` marginal and the reverse conditionals. -/
theorem commuting {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) (hc : ∀ i j, P i * Q j = Q j * P i) {S T : M n}
    (hS : admissible P S) (hT : admissible P T) (hST : agrees P Q S T) :
    (∀ i j, (P i * Q j * S).trace = (P i * Q j * T).trace) ∧
      (∀ j, prob (Q j) S = prob (Q j) T) ∧
      ∀ i j, condProb (Q j) (P i) S = condProb (Q j) (P i) T := by
  obtain ⟨hP1, _, hP3⟩ := hP
  obtain ⟨hQ1, _, _⟩ := hQ
  have hPQP : ∀ i j, P i * Q j * P i = P i * Q j := fun i j => by
    rw [Matrix.mul_assoc, ← hc, ← Matrix.mul_assoc, (hP1 i).2.2]
  have hQPQ : ∀ i j, Q j * P i * Q j = P i * Q j := fun i j => by
    rw [← hc, Matrix.mul_assoc, (hQ1 j).2.2]
  have hJ : ∀ i j, (P i * Q j * S).trace = (P i * Q j * T).trace := by
    intro i j
    have h1 := hST.2 i j
    have h2 := hST.1 i
    simp only [condProb, hPQP] at h1
    have hS0 := hS.2 i
    have hT0 := hT.2 i
    rw [div_eq_div_iff hS0 hT0, h2] at h1
    exact mul_right_cancel₀ hT0 h1
  have hY : ∀ j, prob (Q j) S = prob (Q j) T := by
    intro j
    have e : ∀ U : M n, prob (Q j) U = ∑ i, (P i * Q j * U).trace := fun U => by
      simp only [prob]
      rw [← Matrix.trace_sum, ← Finset.sum_mul, ← Finset.sum_mul, hP3, Matrix.one_mul]
    rw [e, e]
    exact Finset.sum_congr rfl fun i _ => hJ i j
  refine ⟨hJ, hY, fun i j => ?_⟩
  simp only [condProb, hQPQ]
  rw [hJ i j, hY j]

/-- The reflection `2A - 1` of a projection in a spectral family. -/
theorem refl_mul {m : ℕ} {P : Fin m → M n} (hP : spectral P) (r i : Fin m) :
    (P r + P r - 1) * P i = (if i = r then (1 : ℂ) else -1) • P i ∧
      P i * (P r + P r - 1) = (if i = r then (1 : ℂ) else -1) • P i := by
  obtain ⟨hP1, hP2, _⟩ := hP
  by_cases h : i = r
  · subst h
    simp only [if_true, one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, (hP1 i).2.2, Matrix.one_mul, Matrix.mul_one]
    constructor <;> abel
  · have h1 := hP2 r i (Ne.symm h)
    have h2 := hP2 i r h
    simp only [if_neg h, neg_smul, one_smul, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
      Matrix.mul_sub, h1, h2, Matrix.one_mul, Matrix.mul_one]
    constructor <;> abel

theorem sign_sq (b : Prop) [Decidable b] :
    (if b then (1 : ℂ) else -1) * (if b then (1 : ℂ) else -1) = 1 := by
  split_ifs <;> norm_num

/-- A noncommuting pair gives two states with the same data and different `Y` marginal. -/
theorem noncommuting {m k : ℕ} {P : Fin m → M n} {Q : Fin k → M n} (hP : spectral P)
    (hQ : spectral Q) {r : Fin m} {s : Fin k} (hrs : P r * Q s ≠ Q s * P r) :
    ∃ S T : M n, admissible P S ∧ admissible P T ∧ admissible Q S ∧ admissible Q T ∧
      agrees P Q S T ∧ prob (Q s) S ≠ prob (Q s) T := by
  obtain ⟨hP1, hP2, hP3⟩ := hP
  obtain ⟨hQ1, hQ2, hQ3⟩ := hQ
  have hPs : spectral P := ⟨hP1, hP2, hP3⟩
  have hQs : spectral Q := ⟨hQ1, hQ2, hQ3⟩
  set A := P r with hAdef
  set B := Q s with hBdef
  have hA : Aᴴ = A := (hP1 r).2.1
  have hAA : A * A = A := (hP1 r).2.2
  have hB0 : B ≠ 0 := (hQ1 s).1
  have hB : Bᴴ = B := (hQ1 s).2.1
  have hBB : B * B = B := (hQ1 s).2.2
  set W : M n := A + A - 1 with hWdef
  have hWW : W * W = 1 := by
    simp only [hWdef, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, hAA,
      Matrix.one_mul, Matrix.mul_one]
    abel
  have hWh : Wᴴ = W := by
    simp only [hWdef, conjTranspose_sub, conjTranspose_add, conjTranspose_one, hA]
  set C : M n := W * B * W with hCdef
  have hC : Cᴴ = C := by
    simp only [hCdef, conjTranspose_mul, hWh, hB, Matrix.mul_assoc]
  have hCC : C * C = C := by
    calc C * C = W * B * (W * W) * B * W := by simp only [hCdef, Matrix.mul_assoc]
      _ = W * (B * B) * W := by rw [hWW, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = C := by rw [hBB]
  have hBpsd : B.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self B
    rwa [hB, hBB] at this
  have hCpsd : C.PosSemidef := by
    have := posSemidef_conjTranspose_mul_self C
    rwa [hC, hCC] at this
  have htrC : C.trace = B.trace := by
    rw [hCdef, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hWW, Matrix.one_mul]
  have hBpos := proj_trace_pos hB0 hB hBB
  have hBre : B.trace = ((B.trace.re : ℝ) : ℂ) := by
    obtain ⟨h1, h2⟩ := Complex.pos_iff.mp hBpos
    exact Complex.ext rfl (by simp [← h2])
  have hBre0 : 0 < B.trace.re := (Complex.pos_iff.mp hBpos).1
  set t : ℝ := (n : ℝ) + B.trace.re with htdef
  have htpos : 0 < t := by positivity
  set c : ℂ := ((t⁻¹ : ℝ) : ℂ) with hcdef
  have hcpos : 0 < c := Complex.zero_lt_real.mpr (inv_pos.mpr htpos)
  have hc0 : c ≠ 0 := hcpos.ne'
  have htr1 : ∀ X : M n, X.trace = B.trace → (c • (1 + X)).trace = 1 := by
    intro X hX
    rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin, hX, hBre,
      smul_eq_mul, hcdef]
    have : ((n : ℂ) + ((B.trace.re : ℝ) : ℂ)) = ((t : ℝ) : ℂ) := by rw [htdef]; push_cast; ring
    rw [this, ← Complex.ofReal_mul, inv_mul_cancel₀ htpos.ne', Complex.ofReal_one]
  have hpsd : ∀ X : M n, X.PosSemidef → (c • (1 + X)).PosSemidef := fun X hX =>
    (PosSemidef.one.add hX).smul hcpos.le
  have hpos : ∀ X H : M n, X.PosSemidef → H ≠ 0 → Hᴴ = H → H * H = H →
      prob H (c • (1 + X)) ≠ 0 := by
    intro X H hX hH0 hH hHH
    have e : prob H (c • (1 + X)) = c * (H.trace + (H * X).trace) := by
      simp only [prob, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul]
    rw [e]
    have h1 := proj_trace_pos hH0 hH hHH
    have h2 := proj_trace_nonneg hH hHH hX
    exact (mul_pos hcpos (add_pos_of_pos_of_nonneg h1 h2)).ne'
  set S : M n := c • (1 + B) with hSdef
  set T : M n := c • (1 + C) with hTdef
  have hstS : state S := ⟨hpsd B hBpsd, htr1 B rfl⟩
  have hstT : state T := ⟨hpsd C hCpsd, htr1 C htrC⟩
  have hTW : T = W * S * W := by
    simp only [hTdef, hSdef, hCdef, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_one, hWW]
  have hconj : ∀ D : M n, W * D * W = D → (D * T).trace = (D * S).trace := by
    intro D hD
    rw [hTW]
    calc (D * (W * S * W)).trace = (W * (D * W * S)).trace := by
          rw [show D * (W * S * W) = (D * W * S) * W by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]
      _ = ((W * D * W) * S).trace := by simp only [Matrix.mul_assoc]
      _ = (D * S).trace := by rw [hD]
  have hsand : ∀ (i : Fin m) (X : M n), W * (P i * X * P i) * W = P i * X * P i := by
    intro i X
    have h1 := (refl_mul hPs r i).1
    have h2 := (refl_mul hPs r i).2
    calc W * (P i * X * P i) * W = (W * P i) * X * (P i * W) := by
          simp only [Matrix.mul_assoc]
      _ = P i * X * P i := by
          rw [h1, h2, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, sign_sq,
            one_smul]
  have hprobP : ∀ i, prob (P i) T = prob (P i) S := by
    intro i
    have := hconj (P i * 1 * P i) (hsand i 1)
    simpa only [prob, Matrix.mul_one, (hP1 i).2.2] using this
  refine ⟨S, T, ⟨hstS, fun i => hpos B (P i) hBpsd (hP1 i).1 (hP1 i).2.1 (hP1 i).2.2⟩,
    ⟨hstT, fun i => hpos C (P i) hCpsd (hP1 i).1 (hP1 i).2.1 (hP1 i).2.2⟩,
    ⟨hstS, fun j => hpos B (Q j) hBpsd (hQ1 j).1 (hQ1 j).2.1 (hQ1 j).2.2⟩,
    ⟨hstT, fun j => hpos C (Q j) hCpsd (hQ1 j).1 (hQ1 j).2.1 (hQ1 j).2.2⟩,
    ⟨fun i => (hprobP i).symm, fun i j => ?_⟩, ?_⟩
  · simp only [condProb]
    rw [hprobP i, hconj _ (hsand i (Q j))]
  · intro heq
    have e1 : prob B S = c * (B.trace + (B * B).trace) := by
      simp only [prob, hSdef, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul]
    have e2 : prob B T = c * (B.trace + (B * C).trace) := by
      simp only [prob, hTdef, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.trace_smul,
        Matrix.trace_add, smul_eq_mul]
    rw [e1, e2, hBB] at heq
    have h3 : B.trace = (B * C).trace := by
      have := mul_left_cancel₀ hc0 heq
      linear_combination this
    have h4 : ((B - C)ᴴ * (B - C)).trace = 0 := by
      rw [conjTranspose_sub, hB, hC]
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, hBB, hCC]
      rw [Matrix.trace_mul_comm C B, htrC, ← h3]
      ring
    have h5 : B = C := sub_eq_zero.mp (trace_conjTranspose_mul_self_eq_zero_iff.mp h4)
    apply hrs
    have h6 : W * B = B * W := by
      calc W * B = W * C := by rw [← h5]
        _ = (W * W) * B * W := by simp only [hCdef, Matrix.mul_assoc]
        _ = B * W := by rw [hWW, Matrix.one_mul]
    simp only [hWdef, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one] at h6
    have h7 : (2 : ℂ) • (A * B) = (2 : ℂ) • (B * A) := by
      rw [two_smul, two_smul]
      have := congrArg (· + B) h6
      simpa only [sub_add_cancel] using this
    exact smul_right_injective _ (two_ne_zero) h7

theorem final_thm :
    (∀ (n m k : ℕ) (P : Fin m → M n) (Q : Fin k → M n), spectral P → spectral Q →
      ((determines P Q ↔ ∀ i j, P i * Q j = Q j * P i) ∧
        (determines P Q → ∀ S T, admissible P S → admissible P T → agrees P Q S T →
          ∀ i j, prob (Q j) S ≠ 0 → condProb (Q j) (P i) S = condProb (Q j) (P i) T) ∧
        (∀ S, state S → (∀ i, 0 ≤ prob (P i) S) ∧ ∑ i, prob (P i) S = 1) ∧
        (∀ S i, state S → prob (P i) S ≠ 0 →
          (∀ j, 0 ≤ condProb (P i) (Q j) S ∧ condProb (P i) (Q j) S ≤ 1) ∧
            ∑ j, condProb (P i) (Q j) S = 1))) ∧
    (∃ P Q : Fin 2 → M 2, spectral P ∧ spectral Q ∧
      (∃ S T : M 2, admissible P S ∧ admissible P T ∧ admissible Q S ∧ admissible Q T ∧
        agrees P Q S T ∧ prob (Q 0) S ≠ prob (Q 0) T) ∧
      (∃ R : M 2, admissible P R ∧ (naiveCond (P 0) (Q 0) R).im ≠ 0)) := by
  refine ⟨fun n m k P Q hP hQ => ?_, ?_⟩
  · have hiff : determines P Q ↔ ∀ i j, P i * Q j = Q j * P i := by
      constructor
      · intro hdet i j
        by_contra h
        obtain ⟨S, T, hS, hT, _, _, hag, hne⟩ := noncommuting hP hQ h
        exact hne (hdet S T hS hT hag j)
      · intro hc S T hS hT hag j
        exact (commuting hP hQ hc hS hT hag).2.1 j
    refine ⟨hiff, ?_, fun S hS => born hP hS, fun S i hS hi => sandwiched hP hQ hS hi⟩
    intro hdet S T hS hT hag i j _
    exact (commuting hP hQ (hiff.mp hdet) hS hT hag).2.2 i j
  · let P : Fin 2 → M 2 := ![!![1, 0; 0, 0], !![0, 0; 0, 1]]
    let Q : Fin 2 → M 2 := ![!![1 / 2, 1 / 2; 1 / 2, 1 / 2], !![1 / 2, -1 / 2; -1 / 2, 1 / 2]]
    have hP : spectral P := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · refine ⟨fun h => ?_, ?_, ?_⟩
          · have := congrFun (congrFun h 0) 0
            simp [P] at this
          · ext a b; fin_cases a <;> fin_cases b <;> simp [P, conjTranspose_apply]
          · ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        · refine ⟨fun h => ?_, ?_, ?_⟩
          · have := congrFun (congrFun h 1) 1
            simp [P] at this
          · ext a b; fin_cases a <;> fin_cases b <;> simp [P, conjTranspose_apply]
          · ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        · ext a b; fin_cases a <;> fin_cases b <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]
        · exact absurd rfl hij
      · ext a b; fin_cases a <;> fin_cases b <;> simp [P, Fin.sum_univ_two]
    have hQ : spectral Q := by
      refine ⟨?_, ?_, ?_⟩
      · intro i
        fin_cases i
        · refine ⟨fun h => ?_, ?_, ?_⟩
          · have := congrFun (congrFun h 0) 0
            simp [Q] at this
          · ext a b; fin_cases a <;> fin_cases b <;> simp [Q, conjTranspose_apply]
          · ext a b; fin_cases a <;> fin_cases b <;>
              simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        · refine ⟨fun h => ?_, ?_, ?_⟩
          · have := congrFun (congrFun h 0) 0
            simp [Q] at this
          · ext a b; fin_cases a <;> fin_cases b <;> simp [Q, conjTranspose_apply]
          · ext a b; fin_cases a <;> fin_cases b <;>
              simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
      · intro i j hij
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · ext a b; fin_cases a <;> fin_cases b <;>
            simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        · ext a b; fin_cases a <;> fin_cases b <;>
            simp [Q, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
        · exact absurd rfl hij
      · ext a b; fin_cases a <;> fin_cases b <;> simp [Q, Fin.sum_univ_two] <;> norm_num
    have hnc : P 0 * Q 0 ≠ Q 0 * P 0 := by
      intro h
      have := congrFun (congrFun h 0) 1
      simp [P, Q, Matrix.mul_apply, Fin.sum_univ_two] at this
    refine ⟨P, Q, hP, hQ, noncommuting hP hQ hnc, ?_⟩
    let R : M 2 := !![1 / 2, -Complex.I / 2; Complex.I / 2, 1 / 2]
    have hRh : Rᴴ = R := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [R, conjTranspose_apply] <;> ring
    have hRR : R * R = R := by
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [R, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> ring
    have hRpsd : R.PosSemidef := by
      have := posSemidef_conjTranspose_mul_self R
      rwa [hRh, hRR] at this
    have hRtr : R.trace = 1 := by
      simp [R, Matrix.trace_fin_two]; norm_num
    have hp0 : prob (P 0) R = 1 / 2 := by
      simp [prob, P, R, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    have hp1 : prob (P 1) R = 1 / 2 := by
      simp [prob, P, R, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨R, ⟨⟨hRpsd, hRtr⟩, fun i => ?_⟩, ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta]; rw [hp0]; norm_num
      · simp only [Fin.mk_one]; rw [hp1]; norm_num
    · have hnum : (Q 0 * P 0 * R).trace = (1 - Complex.I) / 4 := by
        simp [P, Q, R, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
        ring
      simp only [naiveCond]
      rw [hnum, hp0, show (1 - Complex.I) / 4 / (1 / 2) = 1 / 2 - (1 / 2) * Complex.I by ring]
      simp

end MK412

theorem OMA.solution : type_of% @OMA.S_mo_412327_c2.main := MK412.final_thm
