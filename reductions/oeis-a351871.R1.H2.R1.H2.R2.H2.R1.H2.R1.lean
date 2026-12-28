import OMAReductions.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1
import Mathlib

-- Reduction oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H2.R1 of step oeis-a351871.R1.H2.R1.H2.R2.H2.R1.H2
-- Credit: @neurofoo

namespace OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H2_R1

-- Source: https://oeis.org/A351871
/-!
For the branch containing an odd letter greater than one, we obtain a
finite test at each period. Put C = 2·2^P+1 and D = ∏ g. We prove

  g i ≤ C · ∏_{g j < g i} g j,     C · D ≤ C^(2^P).

Thus the letter search itself is bounded. To prove this, at each letter
at least T delete the bottom row of the transfer matrix. The clipped
trace is divisible by the entire product H of these large letters.
The trace drops by at least two, so it is strictly below D, hence at
most D-H. The column estimates give T H ≤ C D. Taking T = g i yields
the first inequality. Removing a largest letter proves the second.

The reconstruction below adapts my work on the other branch in
PR 391408. Only the merged parent is required.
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
    (∀ i < P, 0 < g i) → (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) →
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
    (2*2^P+1)*D P ≤ (2*2^P+1)^(2^P) →
    (∀ i < P, g i ≤ (2*2^P+1)^(2^P)) →
    (∀ i < P, g i ≤ (2*2^P+1) *
      ∏ j ∈ (Finset.range P).filter (fun j => g j < g i), g j) →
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
    (∀ i < P, 0 < g i) → (∃ i < P, ¬ 2 ∣ g i ∧ g i ≠ 1) →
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
    (2*2^P+1)*D P ≤ (2*2^P+1)^(2^P) →
    (∀ i < P, g i ≤ (2*2^P+1)^(2^P)) →
    (∀ i < P, g i ≤ (2*2^P+1) *
      ∏ j ∈ (Finset.range P).filter (fun j => g j < g i), g j) →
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

open Finset

/-- Separate the product of the letters at least T from the rest. -/
lemma factor_at (g D H : ℕ → ℕ) (T : ℕ)
    (d0 : D 0 = 1) (h0 : H 0 = 1)
    (ds : ∀ i, D (i+1) = D i * g i)
    (hs : ∀ i, H (i+1) = if T ≤ g i then H i * g i else H i)
    (n : ℕ) : D n = H n * (∏ j ∈ (range n).filter (fun j => g j < T), g j) := by
  rw [Finset.prod_filter]
  induction n with
  | zero => simp [d0,h0]
  | succ i ih =>
    rw [ds i, hs i, ih, prod_range_succ]
    by_cases large : T ≤ g i
    · rw [if_pos large, if_neg (not_lt_of_ge large)]
      ring
    rw [if_neg large, if_pos (lt_of_not_ge large)]
    ring

set_option maxHeartbeats 600000 in
/-- In a clipped column, once any bottom row has been deleted, the
bottom entry stays strictly smaller. Both entries retain the large product. -/
lemma clipped (P T : ℕ) (g H : ℕ → ℕ) (F U : ℕ → ℕ × ℕ)
    (h0 : H 0 = 1) (f0 : (F 0).1 + (F 0).2 = 1) (u0 : U 0 = F 0)
    (hs : ∀ i, H (i+1) = if T ≤ g i then H i * g i else H i)
    (fs : ∀ i, F (i+1) = (g i * (F i).2, (F i).1 + (F i).2))
    (us : ∀ i, U (i+1) = (g i * (U i).2,
      if T ≤ g i then 0 else (U i).1 + (U i).2)) :
    ∀ i ≤ P, H i ∣ (U i).1 ∧ H i ∣ (U i).2 ∧
      (U i).1 ≤ (F i).1 ∧ (U i).2 ≤ (F i).2 ∧ 0 < (F i).1 + (F i).2 ∧
      (∀ j < i, T ≤ g j → (U i).2 < (F i).2) := by
  intro i
  induction i with
  | zero =>
    intro hi
    simp [h0,u0,f0]
  | succ i ih =>
    intro hi
    obtain ⟨da,db,la,lb,p,strict⟩ := ih (by omega)
    rw [hs i, fs i, us i]
    dsimp only
    have top := Nat.mul_le_mul_left (g i) lb
    by_cases large : T ≤ g i
    · simp only [if_pos large]
      refine ⟨?_,dvd_zero _,top,Nat.zero_le _,by omega,fun _ _ _ => p⟩
      rw [mul_comm (H i)]
      exact mul_dvd_mul (dvd_refl _) db
    simp only [if_neg large]
    refine ⟨dvd_mul_of_dvd_right db _, dvd_add da db, top, by omega, by omega, ?_⟩
    intro j hj h
    have diff : j ≠ i := by
      intro e
      exact large (e ▸ h)
    have := strict j (by omega) h
    omega

set_option maxHeartbeats 600000 in
/-- The clipping error, multiplied by T, is bounded by the ordinary
column-sum bound, uniformly over all thresholds. -/
lemma weighted (P T : ℕ) (g D : ℕ → ℕ) (F U : ℕ → ℕ × ℕ)
    (pg : ∀ i < P, 0 < g i) (d0 : D 0 = 1)
    (f0 : (F 0).1 + (F 0).2 = 1) (u0 : U 0 = F 0)
    (ds : ∀ i, D (i+1) = D i * g i)
    (fs : ∀ i, F (i+1) = (g i * (F i).2, (F i).1 + (F i).2))
    (us : ∀ i, U (i+1) = (g i * (U i).2,
      if T ≤ g i then 0 else (U i).1 + (U i).2)) :
    ∀ i ≤ P, (F i).1 + (F i).2 ≤ 2^i * D i ∧
      T*(F i).1 ≤ T*(U i).1 + 2^i * D i ∧ T*(F i).2 ≤ T*(U i).2 + 2^i * D i := by
  intro i
  induction i with
  | zero =>
    intro hi
    rw [d0,u0,f0,pow_zero] <;> omega
  | succ i ih =>
    intro hi
    obtain ⟨size,ta,tb⟩ := ih (by omega)
    have pos := pg i (by omega)
    let K := 2^i * D i
    have le : K ≤ g i * K := by
      simpa using Nat.mul_le_mul_right K (show 1 ≤ g i from pos)
    have nextK : 2^(i+1) * D (i+1) = g i*K + g i*K := by
      dsimp only [K]
      rw [ds i, pow_succ]
      ring
    rw [fs i, us i, nextK]
    dsimp only
    have sum : (F i).1 + (F i).2 ≤ K := size
    refine ⟨?_,?_,?_⟩
    · have h := Nat.mul_le_mul_left (g i) (show (F i).2 ≤ K by omega)
      omega
    · calc
        T*(g i*(F i).2) = g i*(T*(F i).2) := by ring
        _ ≤ g i*(T*(U i).2 + K) := Nat.mul_le_mul_left _ tb
        _ = T*(g i*(U i).2) + g i*K := by ring
        _ ≤ _ := by omega
    by_cases large : T ≤ g i
    · rw [if_pos large]
      have h := Nat.mul_le_mul large sum
      omega
    rw [if_neg large, mul_add T (F i).1, mul_add T (U i).1]
    change T*(F i).1 ≤ T*(U i).1 + K at ta
    change T*(F i).2 ≤ T*(U i).2 + K at tb
    omega

lemma trace_cost {T D H R s w K : ℕ} (hp : 0 < H)
    (factor : D = H*R) (hits : T ≤ D) (dw : H ∣ w)
    (loss : w+2 ≤ s) (upper : s ≤ D+1) (lower : D ≤ s+1)
    (error : T*s ≤ T*w + K*D + K*D) : T ≤ (2*K+1)*R := by
  have less : w < D := by omega
  have jumped : w+H ≤ D := by
    obtain ⟨n,hn⟩ := dw
    rw [hn, factor] at less ⊢
    have lt : n < R := by
      by_contra! bad
      exact (not_le_of_gt less) (Nat.mul_le_mul_left H bad)
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left H lt
  have floor := Nat.mul_le_mul_left T jumped
  rw [mul_add] at floor
  have bound := Nat.mul_le_mul_left T lower
  rw [mul_add, mul_one] at bound
  have l : T*H ≤ ((2*K+1)*R)*H := by
    calc
      T*H ≤ K*D + K*D + D := by omega
      _ = ((2*K+1)*R)*H := by rw [factor]; ring
  by_contra! bad
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right bad hp)) l

set_option maxHeartbeats 1200000 in
/-- Every threshold attained by a letter is controlled by the product
of letters strictly below it. Equal letters never enter that product. -/
theorem threshold (P : ℕ) (g D : ℕ → ℕ) (A B : ℕ → ℕ × ℕ)
    (p2 : 2 ≤ P) (pg : ∀ i < P, 0 < g i)
    (d0 : D 0 = 1) (a0 : A 0 = (1,0)) (b0 : B 0 = (0,1))
    (ds : ∀ i, D (i+1) = D i * g i)
    (asuc : ∀ i, A (i+1) = (g i * (A i).2, (A i).1 + (A i).2))
    (bsuc : ∀ i, B (i+1) = (g i * (B i).2, (B i).1 + (B i).2))
    (upper : (A P).1 + (B P).2 ≤ D P + 1)
    (lower : D P ≤ (A P).1 + (B P).2 + 1)
    (j : ℕ) (hj : j < P) :
    g j ≤ (2*2^P+1) * ∏ l ∈ (range P).filter (fun l => g l < g j), g l := by
  let T := g j
  let H : ℕ → ℕ := fun n =>
    Nat.rec (motive := fun _ => ℕ) 1 (fun i h => if T ≤ g i then h*g i else h) n
  let clip : ℕ × ℕ → ℕ → ℕ × ℕ := fun init n =>
    Nat.rec (motive := fun _ => ℕ × ℕ) init
      (fun i t => (g i*t.2, if T ≤ g i then 0 else t.1+t.2)) n
  let U := clip (A 0)
  let V := clip (B 0)
  have hs (i : ℕ) : H (i+1) = if T ≤ g i then H i*g i else H i := rfl
  have us (i : ℕ) :
      U (i+1) = (g i*(U i).2, if T ≤ g i then 0 else (U i).1+(U i).2) := rfl
  have vs (i : ℕ) :
      V (i+1) = (g i*(V i).2, if T ≤ g i then 0 else (V i).1+(V i).2) := rfl
  have fa : (A 0).1 + (A 0).2 = 1 := by simp [a0]
  have fb : (B 0).1 + (B 0).2 = 1 := by simp [b0]
  have leftC := clipped P T g H A U rfl fa rfl hs asuc us
  have rightC := clipped P T g H B V rfl fb rfl hs bsuc vs
  obtain ⟨da,_,la,_,_,_⟩ := leftC P le_rfl
  obtain ⟨_,db,_,_,_,strict⟩ := rightC P le_rfl
  have jump : (U P).1 + (V P).2 + 2 ≤ (A P).1 + (B P).2 := by
    have lost := strict j hj le_rfl
    let i := P-1
    have ip : i < P := by dsimp only [i]; omega
    have endEq : P = i+1 := by dsimp only [i]; omega
    by_cases last : T ≤ g i
    · have zero : (V P).2 = 0 := by
        rw [endEq, vs i]
        dsimp only
        rw [if_pos last]
      have posB (m : ℕ) : 0 < (B m).2 := by
        induction m with
        | zero => simp [b0]
        | succ m ih => rw [bsuc m]; exact lt_of_lt_of_le ih (Nat.le_add_left _ _)
      have posTop : 0 < (B i).1 := by
        have e : i = (i-1)+1 := by omega
        rw [e, bsuc (i-1)]
        exact Nat.mul_pos (pg (i-1) (by omega)) (posB (i-1))
      have two : 2 ≤ (B P).2 := by
        rw [endEq, bsuc i]
        exact Nat.add_le_add (show 1 ≤ (B i).1 from posTop) (show 1 ≤ (B i).2 from posB i)
      omega
    have ji : j < i := by
      have ne : j ≠ i := by
        intro e
        apply last
        exact le_of_eq (congrArg g e)
      omega
    have cut := (leftC i ip.le).2.2.2.2.2 j ji le_rfl
    have down : (U P).1 < (A P).1 := by
      rw [endEq, us i, asuc i]
      exact Nat.mul_lt_mul_of_pos_left cut (pg i ip)
    omega
  have dp := product_bound P g D pg d0 ds P le_rfl
  have fact := factor_at g D H T d0 rfl ds hs P
  have hpos : 0 < H P := by
    by_contra! bad
    rw [show H P = 0 by omega, zero_mul] at fact
    exact dp.1.ne' fact
  have wa := (weighted P T g D A U pg d0 fa rfl ds asuc us P le_rfl).2.1
  have wb := (weighted P T g D B V pg d0 fb rfl ds bsuc vs P le_rfl).2.2
  apply trace_cost (T := T) (K := 2^P) hpos fact (dp.2 j hj) (dvd_add da db) jump upper lower
  rw [mul_add T (A P).1, mul_add T (U P).1]
  omega

set_option maxHeartbeats 600000 in
/-- Peel a largest letter. The bound for C times the product of the
remaining letters squares at most once when this letter is restored. -/
lemma product_growth (P C : ℕ) (g : ℕ → ℕ) (pg : ∀ i < P, 0 < g i)
    (bound : ∀ i < P, g i ≤ C * ∏ j ∈ (range P).filter (fun j => g j < g i), g j) :
    C * (∏ i ∈ range P, g i) ≤ C^(2^P) := by
  have growth : ∀ S : Finset ℕ, S ⊆ range P →
      (∀ i ∈ S, ∀ j ∈ range P, g j < g i → j ∈ S) →
      C * (∏ i ∈ S, g i) ≤ C^(2^S.card) := by
    intro S
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      intro sub closed
      rcases S.eq_empty_or_nonempty with empty|ne
      · simp [empty]
      obtain ⟨m,hm,top⟩ := Finset.exists_max_image S g ne
      have subt : S.erase m ⊆ range P := fun _ h => sub (mem_erase.mp h).2
      have small (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ range P)
          (lt : g j < g i) : j ∈ S.erase m := by
        refine mem_erase.mpr ⟨?_,closed i hi j hj lt⟩
        intro eq
        rw [eq] at lt
        exact (not_lt_of_ge (top i hi)) lt
      have prev := ih (S.erase m) (erase_ssubset hm) subt
        (fun i hi => small i (mem_erase.mp hi).2)
      have incl : (range P).filter (fun j => g j < g m) ⊆ S.erase m := by
        intro j hj
        exact small m hm j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      have pos : 0 < ∏ j ∈ S.erase m, g j :=
        Finset.prod_pos (fun j hj => pg j (mem_range.mp (subt hj)))
      have le := Nat.le_of_dvd pos (prod_dvd_prod_of_subset _ (S.erase m) g incl)
      have gm := (bound m (mem_range.mp (sub hm))).trans (Nat.mul_le_mul_left C le)
      have card : S.card = (S.erase m).card + 1 := by
        rw [card_erase_of_mem hm]
        have := ne.card_pos
        omega
      calc
        C * (∏ i ∈ S, g i) = g m * (C * (∏ i ∈ S.erase m, g i)) := by
          rw [← Finset.mul_prod_erase S g hm, mul_left_comm]
        _ ≤ C^(2^(S.erase m).card) * C^(2^(S.erase m).card) :=
          Nat.mul_le_mul (gm.trans prev) prev
        _ = C^(2^S.card) := by rw [card, pow_succ 2, pow_mul, pow_two]
  simpa only [card_range] using growth (range P) (fun _ h => h)
    (fun _ _ _ h _ => h)

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1.H2 := by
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
  have band : (A P).1 + (B P).2 ≤ D P + 1 ∧ D P ≤ (A P).1 + (B P).2 + 1 := by
    rcases signs P with h|h <;> rw [h] at trace <;> constructor <;> omega
  have costs := threshold P g D A B (by omega) pg rfl rfl rfl dsuc asuc bsuc
    band.1 band.2
  have prodD (i : ℕ) : D i = ∏ j ∈ range i, g j := by
    induction i with
    | zero => simp [D]
    | succ i ih => rw [dsuc i, ih, prod_range_succ]
  have bounded : (2*2^P+1)*D P ≤ (2*2^P+1)^(2^P) := by
    rw [prodD P]
    exact product_growth P _ g pg costs
  have letterCap (i : ℕ) (hi : i < P) : g i ≤ (2*2^P+1)^(2^P) := by
    have le : D P ≤ (2*2^P+1)*D P := by
      simpa using Nat.mul_le_mul_right (D P) (show 1 ≤ 2*2^P+1 by omega)
    exact ((dp P le_rfl).2 i hi).trans (le.trans bounded)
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
    exact evenCase P g hp ep pg opts ones big bounded letterCap costs lower pk trace bx boundY vx vy last tests nw ni dv
  rw [op, ← sub_eq_add_neg] at trace
  rw [op, sub_neg_eq_add] at testZ
  obtain ⟨nw,ni,dv⟩ := testZ (by omega)
  exact oddCase P g hp op pg opts ones big bounded letterCap costs lower pk trace bx boundY vx vy last tests nw ni dv

end OMA.R_oeis_a351871_R1_H2_R1_H2_R2_H2_R1_H2_R1
