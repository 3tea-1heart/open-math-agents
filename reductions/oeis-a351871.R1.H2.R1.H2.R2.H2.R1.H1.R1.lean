import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H1.R1 of step oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H1
-- Credit: @neurofoo

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H1_R1

-- Source: https://oeis.org/A351871
/-!
The parent uses a period P, a positive word g, a primitive slope sequence u,
and a nonzero integer sequence z. Here only P and g are inputs.

Let D i be the product of the first i letters and A i, B i the columns
of the corresponding product of matrices ((0,g), (1,1)). Its action on
the initial slopes gives D i times the current pair. At i = P it has
eigenvalue D P and determinant (-1)^P * D P. Its trace is therefore
D P + (-1)^P. The first row and coprimality recover the unique initial
pair by taking the gcd k. Both entries are at most D P.

The last recurrence gives D i * z i = (-1)^i * z 0 + W i. In particular
W P must be divisible by D P - (-1)^P. Even the nonvanishing tests
below use only g. All tests access just the first P letters of g.
-/

/-- Even periods require trace D+1 and divisibility by D-1. -/
def H1 : Prop :=
  ∀ (P : ℕ) (g : ℕ → ℕ), 4 ≤ P → (-1 : ℤ)^P = 1 →
    (∀ i < P, 0 < g i ∧ (2 ∣ g i ∨ g i = 1)) →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    let D : ℕ → ℕ := fun n =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun i d => d * g i) n
    let col : ℕ → ℕ → ℕ → ℕ × ℕ := fun r s n =>
      Nat.rec (motive := fun _ => ℕ × ℕ) (r,s) (fun i v => (g i * v.2, v.1 + v.2)) n
    let A := col 1 0
    let B := col 0 1
    let k := Nat.gcd (B P).1 (D P - (A P).1)
    let x := (B P).1 / k
    let y := (D P - (A P).1) / k
    let v : ℕ → ℕ := fun i => ((A i).1 * x + (B i).1 * y) / D i
    let W : ℕ → ℤ := fun n =>
      Nat.rec (motive := fun _ => ℤ) 0
        (fun i w => (D i : ℤ) * (g i : ℤ)^2 * (v (i+1) : ℤ) - w) n
    let L : ℤ := (D P : ℤ) - 1
    3 ≤ D P → 0 < k →
    ((A P).1 : ℤ) + (B P).2 = (D P : ℤ) + 1 →
    x ≤ D P → y ≤ D P → v 0 = x → v 1 = y → v P = x →
    (∀ i < P, 0 < v i ∧ (v i).Coprime (v (i+1)) ∧
      D i * v i = (A i).1*x + (B i).1*y ∧
      D i * v (i+1) = (A i).2*x + (B i).2*y ∧
      (2 ∣ g i ↔ (v i % 2 = 1 ∧ v (i+1) % 2 = 1))) →
    W P ≠ 0 → (∀ i < P, (-1 : ℤ)^i * W P + L * W i ≠ 0) →
    ¬ L ∣ W P

/-- Odd periods require trace D-1 and divisibility by D+1. -/
def H2 : Prop :=
  ∀ (P : ℕ) (g : ℕ → ℕ), 4 ≤ P → (-1 : ℤ)^P = -1 →
    (∀ i < P, 0 < g i ∧ (2 ∣ g i ∨ g i = 1)) →
    (∃ i < P, g i = 1) → (∃ i < P, 3 ≤ g i) →
    let D : ℕ → ℕ := fun n =>
      Nat.rec (motive := fun _ => ℕ) 1 (fun i d => d * g i) n
    let col : ℕ → ℕ → ℕ → ℕ × ℕ := fun r s n =>
      Nat.rec (motive := fun _ => ℕ × ℕ) (r,s) (fun i v => (g i * v.2, v.1 + v.2)) n
    let A := col 1 0
    let B := col 0 1
    let k := Nat.gcd (B P).1 (D P - (A P).1)
    let x := (B P).1 / k
    let y := (D P - (A P).1) / k
    let v : ℕ → ℕ := fun i => ((A i).1 * x + (B i).1 * y) / D i
    let W : ℕ → ℤ := fun n =>
      Nat.rec (motive := fun _ => ℤ) 0
        (fun i w => (D i : ℤ) * (g i : ℤ)^2 * (v (i+1) : ℤ) - w) n
    let L : ℤ := (D P : ℤ) + 1
    3 ≤ D P → 0 < k →
    ((A P).1 : ℤ) + (B P).2 = (D P : ℤ) - 1 →
    x ≤ D P → y ≤ D P → v 0 = x → v 1 = y → v P = x →
    (∀ i < P, 0 < v i ∧ (v i).Coprime (v (i+1)) ∧
      D i * v i = (A i).1*x + (B i).1*y ∧
      D i * v (i+1) = (A i).2*x + (B i).2*y ∧
      (2 ∣ g i ↔ (v i % 2 = 1 ∧ v (i+1) % 2 = 1))) →
    W P ≠ 0 → (∀ i < P, (-1 : ℤ)^i * W P + L * W i ≠ 0) →
    ¬ L ∣ W P

lemma recover {D a b x y : ℕ} (hx : 0 < x) (hb : 0 < b)
    (cop : x.Coprime y) (row : D*x = a*x + b*y) :
    let k := Nat.gcd b (D-a)
    0 < k ∧ b / k = x ∧ (D-a) / k = y ∧ y ≤ D := by
  have rel : (D-a)*x = b*y := by
    rw [Nat.sub_mul, row, Nat.add_sub_cancel_left]
  have dv : x ∣ b := by
    apply cop.dvd_of_dvd_mul_right
    rw [← rel]
    exact dvd_mul_left _ _
  obtain ⟨j,hj⟩ := dv
  have pj : 0 < j := by
    by_contra! bad
    rw [show j = 0 by omega, mul_zero] at hj
    omega
  have diff : D-a = j*y := by
    apply Nat.eq_of_mul_eq_mul_right hx
    rw [rel, hj]
    ring
  have bj : b = j*x := by rw [hj, mul_comm]
  have key : Nat.gcd b (D-a) = j := by
    rw [bj, diff, Nat.gcd_mul_left, show Nat.gcd x y = 1 from cop, mul_one]
  dsimp only
  rw [key]
  refine ⟨pj, ?_, ?_, ?_⟩
  · apply Nat.eq_of_mul_eq_mul_left pj
    rw [Nat.mul_div_cancel' (show j ∣ b from ⟨x,bj⟩)]
    exact bj
  · apply Nat.eq_of_mul_eq_mul_left pj
    rw [Nat.mul_div_cancel' (show j ∣ D-a from ⟨y,diff⟩)]
    exact diff
  · have h := Nat.mul_le_mul_right y (show 1 ≤ j from pj)
    rw [one_mul] at h
    omega

lemma trace_eq {D a b c d x y : ℕ} {s : ℤ} (pd : 0 < D) (px : 0 < x)
    (row₁ : D*x = a*x + b*y) (row₂ : D*y = c*x + d*y)
    (det : (a : ℤ)*d - (b : ℤ)*c = s*D) :
    (a : ℤ) + d = (D : ℤ) + s := by
  have h₁ : (D : ℤ)*x = (a : ℤ)*x + (b : ℤ)*y := by exact_mod_cast row₁
  have h₂ : (D : ℤ)*y = (c : ℤ)*x + (d : ℤ)*y := by exact_mod_cast row₂
  apply mul_right_cancel₀ (show (x : ℤ) ≠ 0 by positivity)
  apply mul_left_cancel₀ (show (D : ℤ) ≠ 0 by positivity)
  linear_combination ((d : ℤ) - D) * h₁ - (b : ℤ) * h₂ + (x : ℤ) * det

lemma columns (P : ℕ) (g D u : ℕ → ℕ) (A B : ℕ → ℕ × ℕ)
    (a0 : A 0 = (1,0)) (b0 : B 0 = (0,1)) (d0 : D 0 = 1)
    (asuc : ∀ i, A (i+1) = (g i * (A i).2, (A i).1 + (A i).2))
    (bsuc : ∀ i, B (i+1) = (g i * (B i).2, (B i).1 + (B i).2))
    (dsuc : ∀ i, D (i+1) = D i * g i)
    (slopes : ∀ i < P, g i * u (i+2) = u i + u (i+1)) :
    ∀ i ≤ P,
      D i * u i = (A i).1 * u 0 + (B i).1 * u 1 ∧
      D i * u (i+1) = (A i).2 * u 0 + (B i).2 * u 1 ∧
      ((A i).1 : ℤ) * (B i).2 - ((B i).1 : ℤ) * (A i).2 =
        (-1 : ℤ)^i * D i := by
  intro i
  induction i with
  | zero => intro h; simp [a0,b0,d0]
  | succ i ih =>
    intro hi
    obtain ⟨r,s,det⟩ := ih (by omega)
    rw [asuc i, bsuc i, dsuc i]
    dsimp only
    refine ⟨?_,?_,?_⟩
    · calc
        D i * g i * u (i+1) = g i * (D i * u (i+1)) := by ring
        _ = _ := by rw [s]; ring
    · calc
        D i * g i * u (i+2) = D i * (g i * u (i+2)) := mul_assoc _ _ _
        _ = _ := by rw [slopes i (by omega), mul_add, r, s]; ring
    · rw [pow_succ]
      push_cast
      linear_combination -(g i : ℤ) * det

lemma positive_columns (P : ℕ) (g : ℕ → ℕ) (A B : ℕ → ℕ × ℕ)
    (pos : 0 < P) (letters : ∀ i < P, 0 < g i)
    (a0 : A 0 = (1,0)) (b0 : B 0 = (0,1))
    (asuc : ∀ i, A (i+1) = (g i * (A i).2, (A i).1 + (A i).2))
    (bsuc : ∀ i, B (i+1) = (g i * (B i).2, (B i).1 + (B i).2)) :
    0 < (B P).1 ∧ 0 < (A P).2 := by
  have b (i : ℕ) : 0 < (B i).2 := by
    induction i with
    | zero => simp [b0]
    | succ i ih => rw [bsuc i]; exact lt_of_lt_of_le ih (Nat.le_add_left _ _)
  have a (i : ℕ) : 0 < (A (i+1)).2 := by
    induction i with
    | zero => rw [asuc 0, a0]; exact Nat.zero_lt_one
    | succ i ih => rw [asuc (i+1)]; exact lt_of_lt_of_le ih (Nat.le_add_left _ _)
  obtain ⟨j,rfl⟩ : ∃ j, P = j+1 := ⟨P-1, by omega⟩
  refine ⟨?_, a j⟩
  rw [bsuc]
  exact Nat.mul_pos (letters j (by omega)) (b j)

lemma product_bound (P : ℕ) (g D : ℕ → ℕ)
    (pos : ∀ i < P, 0 < g i) (d0 : D 0 = 1)
    (step : ∀ i, D (i+1) = D i * g i) :
    ∀ i ≤ P, 0 < D i ∧ ∀ j < i, g j ≤ D i := by
  intro i
  induction i with
  | zero => simp [d0]
  | succ i ih =>
    intro hi
    obtain ⟨pd,lower⟩ := ih (by omega)
    have pg := pos i (by omega)
    rw [step i]
    refine ⟨Nat.mul_pos pd pg, ?_⟩
    intro j hj
    by_cases e : j = i
    · rw [e]
      simpa using Nat.mul_le_mul_right (g i) (show 1 ≤ D i from pd)
    exact le_trans (lower j (by omega))
      (by simpa using Nat.mul_le_mul_left (D i) (show 1 ≤ g i from pg))

lemma unwind (P : ℕ) (g D u : ℕ → ℕ) (W z : ℕ → ℤ)
    (d0 : D 0 = 1) (w0 : W 0 = 0)
    (dsuc : ∀ i, D (i+1) = D i * g i)
    (wsuc : ∀ i < P, W (i+1) = (D i : ℤ)*(g i : ℤ)^2 * (u (i+1) : ℤ) - W i)
    (update : ∀ i < P, z i + (g i : ℤ)*z (i+1) = (g i : ℤ)^2 * (u (i+1) : ℤ)) :
    ∀ i ≤ P, (D i : ℤ)*z i = (-1 : ℤ)^i * z 0 + W i := by
  intro i
  induction i with
  | zero => simp [d0,w0]
  | succ i ih =>
    intro hi
    have old := ih (by omega)
    have nextZ := update i (by omega)
    rw [dsuc i, wsuc i (by omega), pow_succ]
    push_cast
    linear_combination (D i : ℤ) * nextZ - old

lemma eliminate (P : ℕ) (D : ℕ → ℕ) (W z : ℕ → ℤ) (L : ℤ)
    (pos : 0 < P) (pd : ∀ i ≤ P, 0 < D i)
    (wrap : z P = z 0) (nz : ∀ i < P, z i ≠ 0)
    (word : ∀ i ≤ P, (D i : ℤ)*z i = (-1 : ℤ)^i * z 0 + W i)
    (value : L = (D P : ℤ) - (-1 : ℤ)^P) (nl : L ≠ 0) :
    W P ≠ 0 ∧ (∀ i < P, (-1 : ℤ)^i * W P + L * W i ≠ 0) ∧ L ∣ W P := by
  have finalEq : W P = L * z 0 := by
    have e := word P le_rfl
    rw [wrap] at e
    rw [value]
    linear_combination -e
  refine ⟨?_,?_,⟨z 0,finalEq⟩⟩
  · rw [finalEq]
    exact mul_ne_zero nl (nz 0 pos)
  intro i hi
  have nd : (D i : ℤ) ≠ 0 := by
    have h := pd i hi.le
    positivity
  have id : (-1 : ℤ)^i * W P + L * W i = L * ((D i : ℤ)*z i) := by
    rw [word i hi.le, finalEq]
    ring
  rw [id]
  exact mul_ne_zero nl (mul_ne_zero nd (nz i hi))

lemma signs (P : ℕ) : (-1 : ℤ)^P = 1 ∨ (-1 : ℤ)^P = -1 := by
  induction P with
  | zero => simp
  | succ i ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rw [h] <;> norm_num

set_option maxHeartbeats 1600000 in
theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1.H1 := by
  intro evenCase oddCase P u g z hp pu uP uS zP ones big data parity opts
  let D : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 1 (fun i d => d * g i) n
  let col : ℕ → ℕ → ℕ → ℕ × ℕ := fun r s n =>
    Nat.rec (motive := fun _ => ℕ × ℕ) (r,s) (fun i v => (g i * v.2, v.1 + v.2)) n
  let A := col 1 0
  let B := col 0 1
  let k := Nat.gcd (B P).1 (D P - (A P).1)
  let x := (B P).1 / k
  let y := (D P - (A P).1) / k
  let v : ℕ → ℕ := fun i => ((A i).1 * x + (B i).1 * y) / D i
  let W : ℕ → ℤ := fun n =>
    Nat.rec (motive := fun _ => ℤ) 0
      (fun i w => (D i : ℤ) * (g i : ℤ)^2 * (v (i+1) : ℤ) - w) n
  have dsuc (i : ℕ) : D (i+1) = D i * g i := rfl
  have asuc (i : ℕ) : A (i+1) = (g i * (A i).2, (A i).1 + (A i).2) := rfl
  have bsuc (i : ℕ) : B (i+1) = (g i * (B i).2, (B i).1 + (B i).2) := rfl
  have pg : ∀ i < P, 0 < g i := fun i h => (data i h).1
  have allowed : ∀ i < P, 0 < g i ∧ (2 ∣ g i ∨ g i = 1) :=
    fun i h => ⟨pg i h, opts i h⟩
  have pos : 0 < P := by omega
  have dp := product_bound P g D pg rfl dsuc
  have pd : ∀ i ≤ P, 0 < D i := fun i h => (dp i h).1
  have lower : 3 ≤ D P := by
    obtain ⟨i,hi,hg⟩ := big
    exact le_trans hg ((dp P le_rfl).2 i hi)
  have allRows := columns P g D u A B rfl rfl rfl asuc bsuc dsuc
    (fun i h => (data i h).2.2.1)
  obtain ⟨row₁,row₂,det⟩ := allRows P le_rfl
  rw [uP] at row₁
  rw [uS] at row₂
  have p0 := pu 0 (by omega)
  have p1 := pu 1 (by omega)
  have cop : (u 0).Coprime (u 1) := (data 0 pos).2.1
  have trace := trace_eq (pd P le_rfl) p0 row₁ row₂ det
  obtain ⟨pb,pa⟩ := positive_columns P g A B pos pg rfl rfl asuc bsuc
  have start : 0 < k ∧ x = u 0 ∧ y = u 1 ∧ u 1 ≤ D P :=
    recover p0 pb cop row₁
  obtain ⟨pk,ex,ey,byBound⟩ := start
  have bx : x ≤ D P := by
    rw [ex]
    rw [add_comm] at row₂
    exact (recover p1 pa cop.symm row₂).2.2.2
  have boundY : y ≤ D P := by rw [ey]; exact byBound
  have eqv (i : ℕ) (hi : i ≤ P) : v i = u i := by
    have pdv := pd i hi
    have ev : (A i).1*x + (B i).1*y = D i * u i := by
      rw [ex, ey]
      exact (allRows i hi).1.symm
    change ((A i).1*x + (B i).1*y) / D i = u i
    apply Nat.eq_of_mul_eq_mul_left pdv
    rw [Nat.mul_div_cancel' (show D i ∣ (A i).1*x + (B i).1*y from ⟨u i,ev⟩)]
    exact ev
  have vx : v 0 = x := (eqv 0 (by omega)).trans ex.symm
  have vy : v 1 = y := (eqv 1 (by omega)).trans ey.symm
  have last : v P = x := (eqv P le_rfl).trans (uP.trans ex.symm)
  have tests : ∀ i < P, 0 < v i ∧ (v i).Coprime (v (i+1)) ∧
      D i * v i = (A i).1*x + (B i).1*y ∧
      D i * v (i+1) = (A i).2*x + (B i).2*y ∧
      (2 ∣ g i ↔ (v i % 2 = 1 ∧ v (i+1) % 2 = 1)) := by
    intro i hi
    rw [eqv i hi.le, eqv (i+1) (by omega), ex, ey]
    exact ⟨pu i (by omega), (data i hi).2.1, (allRows i hi.le).1,
      (allRows i hi.le).2.1, parity i hi⟩
  have wsuc (i : ℕ) (hi : i < P) :
      W (i+1) = (D i : ℤ)*(g i : ℤ)^2 * (u (i+1) : ℤ) - W i := by
    change (D i : ℤ)*(g i : ℤ)^2 * (v (i+1) : ℤ) - W i = _
    rw [eqv (i+1) (by omega)]
  have unfolded := unwind P g D u W z rfl rfl dsuc wsuc
    (fun i hi => (data i hi).2.2.2.2)
  have testZ := eliminate P D W z ((D P : ℤ) - (-1 : ℤ)^P) pos pd zP
    (fun i hi => (data i hi).2.2.2.1) unfolded rfl
  rcases signs P with ep|op
  · rw [ep] at trace testZ
    obtain ⟨nw,ni,dv⟩ := testZ (by omega)
    exact evenCase P g hp ep allowed ones big lower pk trace bx boundY vx vy last tests nw ni dv
  rw [op, ← sub_eq_add_neg] at trace
  rw [op, sub_neg_eq_add] at testZ
  obtain ⟨nw,ni,dv⟩ := testZ (by omega)
  exact oddCase P g hp op allowed ones big lower pk trace bx boundY vx vy last tests nw ni dv

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H1_R1
