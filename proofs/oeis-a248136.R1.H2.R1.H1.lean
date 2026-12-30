import OMAReductions.R_oeis_a248136_R1_H2_R1
import Mathlib

/-!
For the initial interval in @walterreade's reduction, divide the
sum of consecutive central Delannoy numbers by its gcd with (n!)².
In every required case this leaves a nontrivial integer coprime to n!.
This certifies the existence of a large prime divisor without asking
the kernel to compute that divisor.
-/

open OMA.S_oeis_a248136

namespace DelannoyInterval

private def term (n k : ℕ) : ℕ := n.choose k * (n+k).choose k

private def advance (n k x : ℕ) : ℕ :=
  x * (n-k) * (n+k+1) / ((k+1)*(k+1))

private theorem step (n k : ℕ) : advance n k (term n k) = term n (k+1) := by
  have prod : term n k * (n-k) * (n+k+1) = term n (k+1) * ((k+1)*(k+1)) := by
    unfold term
    rw [← Nat.add_assoc n k 1]
    calc
      _ = (n.choose k * (n-k)) * ((n+k+1) * (n+k).choose k) := by ring
      _ = _ := by
        rw [← Nat.choose_succ_right_eq n k, Nat.add_one_mul_choose_eq (n+k) k]
        ring
  unfold advance
  rw [prod, Nat.mul_div_cancel _ (by positivity)]

private def row (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1,1)
  | k+1 =>
    let p := row n k
    let y := advance n k p.1
    (y, p.2 + y)

private theorem row_spec (n k : ℕ) :
    row n k = (term n k, ∑ j ∈ Finset.range (k+1), term n j) := by
  induction k with
  | zero => simp [row, term]
  | succ k ih =>
    rw [row, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    simp only [step]

private theorem computes (n : ℕ) : (row n n).2 = D n := by
  rw [row_spec]
  rfl

private def part (n x : ℕ) : ℕ := x / Nat.gcd x (n.factorial^2)

private def ready (n : ℕ) : Bool :=
  let z := part n ((row (n-1) (n-1)).2 + (row n n).2)
  decide (n = 2 ∨ n = 4 ∨ (z ≠ 1 ∧ z.gcd n.factorial = 1))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice1 : ∀ i : Fin 25, ready (1 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice26 : ∀ i : Fin 25, ready (26 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice51 : ∀ i : Fin 25, ready (51 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice76 : ∀ i : Fin 25, ready (76 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice101 : ∀ i : Fin 25, ready (101 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice126 : ∀ i : Fin 25, ready (126 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice151 : ∀ i : Fin 25, ready (151 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice176 : ∀ i : Fin 25, ready (176 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice201 : ∀ i : Fin 25, ready (201 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice226 : ∀ i : Fin 25, ready (226 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice251 : ∀ i : Fin 25, ready (251 + i.val) = true := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
private theorem slice276 : ∀ i : Fin 25, ready (276 + i.val) = true := by
  decide +kernel

private theorem verified (n : ℕ) (pos : 0 < n) (bound : n ≤ 300) : ready n = true := by
  have block (a : ℕ) (h : ∀ i : Fin 25, ready (a+i.val) = true)
      (lo : a ≤ n) (hi : n < a+25) : ready n = true := by
    have H := h ⟨n-a, by omega⟩
    change ready (a+(n-a)) = true at H
    rwa [Nat.add_sub_of_le lo] at H
  by_cases h1 : n < 26
  · exact block 1 slice1 (by omega) h1
  by_cases h26 : n < 51
  · exact block 26 slice26 (by omega) h26
  by_cases h51 : n < 76
  · exact block 51 slice51 (by omega) h51
  by_cases h76 : n < 101
  · exact block 76 slice76 (by omega) h76
  by_cases h101 : n < 126
  · exact block 101 slice101 (by omega) h101
  by_cases h126 : n < 151
  · exact block 126 slice126 (by omega) h126
  by_cases h151 : n < 176
  · exact block 151 slice151 (by omega) h151
  by_cases h176 : n < 201
  · exact block 176 slice176 (by omega) h176
  by_cases h201 : n < 226
  · exact block 201 slice201 (by omega) h201
  by_cases h226 : n < 251
  · exact block 226 slice226 (by omega) h226
  by_cases h251 : n < 276
  · exact block 251 slice251 (by omega) h251
  exact block 276 slice276 (by omega) (by omega)

private theorem large (n x : ℕ) (ne : part n x ≠ 1)
    (co : (part n x).gcd n.factorial = 1) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ∣ x := by
  have cop : (part n x).Coprime n.factorial := co
  have divides : part n x ∣ x :=
    Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x (n.factorial^2))
  exact ⟨(part n x).minFac, Nat.minFac_prime ne,
    (Nat.coprime_factorial_iff ne).mp cop, (Nat.minFac_dvd _).trans divides⟩

end DelannoyInterval

theorem OMA.solution : OMA.R_oeis_a248136_R1_H2_R1.H1 := by
  intro n pos bound two four
  have h := DelannoyInterval.verified n pos bound
  simp only [DelannoyInterval.ready, DelannoyInterval.computes, decide_eq_true_eq] at h
  obtain ⟨ne, co⟩ := (h.resolve_left two).resolve_left four
  exact DelannoyInterval.large n _ ne co
