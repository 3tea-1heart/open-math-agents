import OMAStatements.S_oeis_a208138
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open OMA.S_oeis_a208138 PowerSeries

-- Track all nine row counts together as in the original transfer argument.
def R : List ℕ := [0, 4, 5, 8, 10, 12, 13, 14, 15]

lemma tails_len (rs : List ℕ) (h r : ℕ) :
    (tails rs (h + 1) r).length = ((below rs r).map fun s => (tails rs h s).length).sum := by
  simp [tails, List.length_flatMap]

def v (h r : ℕ) : ℤ := (tails R h r).length

lemma key (h : ℕ) :
    v h 0 = 1 ∧
    v h 4 = (h : ℤ) + 1 ∧
    v h 8 = (h : ℤ) + 1 ∧
    2 * v h 5 = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    2 * v h 10 = ((h : ℤ) + 1) * ((h : ℤ) + 2) ∧
    v h 12 = ((h : ℤ) + 1) ^ 2 ∧
    2 * v h 13 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    2 * v h 14 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ∧
    4 * v h 15 = ((h : ℤ) + 1) ^ 2 * ((h : ℤ) + 2) ^ 2 := by
  unfold v
  induction h with
  | zero => norm_num [tails]
  | succ h ih =>
    simp only [tails_len, show below R 0 = [0] ∧ below R 4 = [0, 4] ∧ below R 5 = [0, 4, 5] ∧
      below R 8 = [0, 8] ∧ below R 10 = [0, 8, 10] ∧ below R 12 = [0, 4, 8, 12] ∧
      below R 13 = [0, 4, 5, 8, 12, 13] ∧ below R 14 = [0, 4, 8, 10, 12, 14] ∧
      below R 15 = [0, 4, 5, 8, 10, 12, 13, 14, 15] by decide +kernel]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    push_cast
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

lemma a_formula (n : ℕ) : 4 * a n = 9 * (n : ℤ) ^ 2 * (1 + (n : ℤ)) ^ 2 := by
  cases n with
  | zero => rfl
  | succ h =>
    have e := (key h).2.2.2.2.2.2.2.2
    unfold v at e
    simp only [a, gridCount, show rows 4 1 3 = R by decide +kernel, List.length_flatMap,
      List.length_map, List.map_const', List.sum_replicate, smul_eq_mul]
    rw [show R.length = 9 from rfl]; push_cast; linarith

theorem OMA.solution : type_of% @OMA.S_oeis_a208138.main := by
  refine ⟨?_,a_formula⟩
  let F := mk a
  change F * _ = _
  rw [show F*(1-X)^5=F-5*(F*X^1)+10*(F*X^2)-10*(F*X^3)+5*(F*X^4)-F*X^5 by ring,
    show (9*X*(1+4*X+X^2):ℤ⟦X⟧)=C 9*X^1+C 36*X^2+C 9*X^3 by simp only [map_ofNat]; ring]
  ext n
  simp only [map_add,map_sub,coeff_C_mul_X_pow]
  simp only [← map_ofNat (C : ℤ →+* _),coeff_C_mul,
    coeff_mul_X_pow',F,coeff_mk]
  have := a_formula 0; have := a_formula 1; have := a_formula 2; have := a_formula 3
  have := a_formula 4
  rcases n with _ | _ | _ | _ | _ | m <;> norm_num at * <;> try linarith
  have := a_formula m; have := a_formula (m + 1); have := a_formula (m + 2)
  have := a_formula (m + 3); have := a_formula (m + 4); have := a_formula (m + 5)
  push_cast at *
  linarith
