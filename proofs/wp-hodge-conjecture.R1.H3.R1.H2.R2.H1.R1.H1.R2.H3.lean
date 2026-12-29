import OMAReductions.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2
import Mathlib

-- Credit: @jmillertasirio
/-!
Expand the product by choosing either a Taylor monomial or the error in each
factor. Charge each error degree T. Below degree T the resulting terms are
genuine monomials, indexed by the chart and their combined exponent vector.
This gives the rank bound, while all other terms have a common small bound.
-/

open Finset

namespace TruncatedProduct

-- A separate rank lemma so the analytic estimates need no matrix arithmetic.
private lemma rank_bound {I A E S : Type} [Fintype I] [Fintype A] [Fintype E]
    [Fintype S] (h : I → A) (e : S → E) (f : I → E → ℂ)
    (g : A → S → I → ℂ) (B : Matrix I I ℂ)
    (hb : ∀ i j, B i j = ∑ s, f i (e s) * g (h i) s j) :
    B.rank ≤ Fintype.card A * Fintype.card E := by
  classical
  let U : Matrix I (A × E) ℂ :=
    Matrix.of fun i ab => if h i = ab.1 then f i ab.2 else 0
  let V : Matrix (A × E) I ℂ :=
    Matrix.of fun ab j => ∑ s, if e s = ab.2 then g ab.1 s j else 0
  have heq : B = U * V := by
    ext i j
    rw [hb, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [sum_comm (s := (univ : Finset A))]
    simp only [U, V, Matrix.of_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    simp only [mul_sum, mul_ite, mul_zero]
    rw [sum_comm (s := (univ : Finset E))]
    simp
  rw [heq, ← Fintype.card_prod]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_card_width U)

private lemma sum_estimate {S : Type} [Fintype S] {H R : ℝ} (hc : (Fintype.card S : ℝ) ≤ H)
    (hR : 0 ≤ R) (v : S → ℂ) (hv : ∀ s, ‖v s‖ ≤ R) :
    ‖∑ s, v s‖ ≤ H * R := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : S, R := sum_le_sum fun s _ => hv s
    _ = (Fintype.card S : ℝ) * R := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hR

private lemma tail_bound {H : ℝ} (hH : 1 < H) (m : ℕ) :
    H * (H ^ m * (H⁻¹) ^ (10 * (m+1))) ≤ (H⁻¹) ^ (7 * (m+1)) := by
  have hp : 0 < H := by linarith
  rw [← mul_assoc, ← pow_succ', show 10 * (m+1) = (m+1) + 9 * (m+1) by omega,
    pow_add H⁻¹ (m+1) (9*(m+1)), ← mul_assoc, inv_pow H (m+1), mul_inv_cancel₀ (by positivity), one_mul]
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hH.le) (by omega)

end TruncatedProduct

open TruncatedProduct

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_wp_hodge_conjecture_R1_H3_R1_H2_R2_H1_R1_H1_R2.H3 := by
  classical
  intro k n m L J H
  intro T hH size y h t P ht hP hy p
  have hp : 0 < H := by linarith
  have hsmall : H⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hH.le
  let E := Fin k → Fin T
  let S := Fin m → Option E
  let mon (i : Fin L) (b : E) := ∏ q, t i q ^ (b q).val
  let atom (i : Fin L) (r : Fin (n+1)) : Option E → ℂ
    | none => y i r - ∑ b : E, P (h i) b r * mon i b
    | some b => P (h i) b r * mon i b
  let wt : Option E → ℕ
    | none => T
    | some b => ∑ q, (b q).val
  let deg (s : S) := ∑ l, wt (s l)
  let term (i j : Fin L) (s : S) := ∏ l, atom i (p j l) (s l)
  have expand (i j : Fin L) : (∏ l, y i (p j l)) = ∑ s : S, term i j s := by
    unfold term
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => Option E)
      (fun l u => atom i (p j l) u)]
    apply prod_congr rfl
    intro l _
    rw [Fintype.sum_option]
    simp [atom]
  have hterm (i j : Fin L) (s : S) :
      ‖term i j s‖ ≤ H ^ m * (H⁻¹) ^ deg s := by
    unfold term
    rw [norm_prod]
    calc
      _ ≤ ∏ l, H * (H⁻¹) ^ wt (s l) := by
        apply prod_le_prod (fun _ _ => norm_nonneg _)
        intro l _
        cases s l with
        | none =>
          exact (hy i (p j l)).trans (le_mul_of_one_le_left (by positivity) hH.le)
        | some b =>
          change ‖P (h i) b (p j l) * mon i b‖ ≤ H * (H⁻¹) ^ (∑ q, (b q).val)
          unfold mon
          rw [norm_mul, norm_prod, ← prod_pow_eq_pow_sum]
          apply mul_le_mul (hP _ _ _) _ (by positivity) hp.le
          apply prod_le_prod (fun _ _ => norm_nonneg _)
          intro q _
          rw [norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (ht i q) _
      _ = _ := by rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin,
                        prod_pow_eq_pow_sum]
  let B : Matrix (Fin L) (Fin L) ℂ :=
    Matrix.of fun i j => ∑ s : S, if deg s < T then term i j s else 0
  refine ⟨B, ?_, ?_⟩
  · -- No remainder occurs below degree T, and each exponent fits into Fin T.
    have hT : 0 < T := by unfold T; omega
    let expn (s : S) (q : Fin k) := ∑ l, ((s l).getD (fun _ => ⟨0,hT⟩) q).val
    let code (s : S) : E := fun q => ⟨expn s q % T, Nat.mod_lt _ hT⟩
    let coeff (a : Fin J) (s : S) (j : Fin L) : ℂ :=
      if deg s < T then ∏ l, P a ((s l).getD (fun _ => ⟨0,hT⟩)) (p j l) else 0
    have card : Fintype.card (Fin J) * Fintype.card E = J * T^k := by
      simp [E]
    rw [← card]
    apply rank_bound h code mon coeff
    intro i j
    apply sum_congr rfl
    intro s _
    by_cases hs : deg s < T
    · have someAt (l : Fin m) : s l ≠ none := by
        intro he
        have hle : wt (s l) ≤ deg s :=
          single_le_sum (f := fun r => wt (s r)) (fun _ _ => Nat.zero_le _) (mem_univ l)
        rw [he] at hle
        exact hs.not_ge hle
      let b (l : Fin m) : E := (s l).getD (fun _ => ⟨0,hT⟩)
      have sb (l : Fin m) : s l = some (b l) := by
        unfold b
        cases he : s l with
        | none => exact (someAt l he).elim
        | some v => rfl
      have val (q : Fin k) : (code s q).val = ∑ l, (b l q).val := by
        apply Nat.mod_eq_of_lt
        refine lt_of_le_of_lt ?_ hs
        apply sum_le_sum
        intro l _
        change (b l q).val ≤ wt (s l)
        rw [sb l]
        exact single_le_sum (f := fun r => (b l r).val) (fun _ _ => Nat.zero_le _) (mem_univ q)
      simp only [if_pos hs, coeff]
      change term i j s = mon i (code s) * ∏ l, P (h i) (b l) (p j l)
      unfold term
      simp only [sb, atom, prod_mul_distrib]
      rw [mul_comm]
      congr 1
      unfold mon
      rw [prod_comm]
      simp only [prod_pow_eq_pow_sum, val]
    · simp [coeff, hs]
  · have count : (Fintype.card S : ℝ) ≤ H := by
      simpa [S, E, Fintype.card_fun] using size.le
    intro i j
    constructor
    · rw [pow_succ']
      apply sum_estimate count (by positivity : 0 ≤ H ^ m)
      intro s
      split
      · exact (hterm i j s).trans
          (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) hsmall))
      · simp [show 0 ≤ H ^ m by positivity]
    · rw [expand]
      simp only [B, Matrix.of_apply, ← sum_sub_distrib]
      refine le_trans ?_ (tail_bound hH m)
      apply sum_estimate count (by positivity : 0 ≤ H^m * (H⁻¹)^T)
      intro s
      by_cases hs : deg s < T
      · simp only [if_pos hs, sub_self, norm_zero]
        positivity
      · rw [if_neg hs, sub_zero]
        exact (hterm i j s).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one (by positivity) hsmall (le_of_not_gt hs)) (by positivity))
