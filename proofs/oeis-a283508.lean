import OMAStatements.S_oeis_a283508
import Mathlib

-- Credit: @ddanila

open OMA.S_oeis_a283508

def Far (r x y : ℤ) : Prop := r < x.natAbs ∨ r < y.natAbs
def p1 : Grid := fun x y => decide (x.natAbs + y.natAbs ≠ 1)
def p2 : Grid := fun x y => decide (1 < x.natAbs ∨ 1 < y.natAbs ∨ (x = 0 ∧ y = 0))

lemma step_eq (g g' : Grid) (b b' : Bool)
    (hg : ∀ x y, Far 1 x y → g x y = b)
    (hg' : ∀ x y, Far 1 x y → g' x y = b')
    (bg : rule b (4 * bit b) = b')
    (win : ∀ i j : Fin 5, step g ((i : ℤ) - 2) ((j : ℤ) - 2) = g' ((i : ℤ) - 2) ((j : ℤ) - 2)) :
    step g = g' := by
  funext x y
  by_cases h : Far 2 x y
  · have h0 := hg x y (by unfold Far at *; omega)
    have h1 := hg (x + 1) y (by unfold Far at *; omega)
    have h2 := hg (x - 1) y (by unfold Far at *; omega)
    have h3 := hg x (y + 1) (by unfold Far at *; omega)
    have h4 := hg x (y - 1) (by unfold Far at *; omega)
    rw [hg' x y (by unfold Far at *; omega), step, neighbors, h0, h1, h2, h3, h4]
    exact (congrArg (rule b) (by omega)).trans bg
  · unfold Far at h
    have hi : ((x + 2).toNat : ℤ) - 2 = x := by omega
    have hj : ((y + 2).toNat : ℤ) - 2 = y := by omega
    simpa only [hi, hj] using win ⟨(x + 2).toNat, by omega⟩ ⟨(y + 2).toNat, by omega⟩

lemma fp1 (x y : ℤ) (h : Far 1 x y) : p1 x y = true := by
  unfold Far at h; simp [p1]; omega

lemma fp2 (x y : ℤ) (h : Far 1 x y) : p2 x y = true := by
  unfold Far at h; simp [p2]; omega

lemma s01 : step initial = p1 :=
  step_eq initial p1 false true (fun _ _ h => by unfold Far at h; simp [initial]; omega)
    fp1 (by decide) (by decide)

lemma s12 : step p1 = p2 := step_eq p1 p2 true true fp1 fp2 (by decide) (by decide)
lemma s22 : step p2 = p2 := step_eq p2 p2 true true fp2 fp2 (by decide) (by decide)

lemma st2 (n : ℕ) : state (n + 2) = p2 := by
  induction n with
  | zero => exact (congrArg step s01).trans s12
  | succ n ih => change step (state (n + 2)) = p2; rw [ih, s22]

lemma a_succ {n : ℕ} (hn : 0 < n) : a (n + 1) = 10 * a n + 1 := by
  match n with
  | 1 => decide
  | k + 2 =>
    unfold a
    rw [st2 (k + 1), st2 k, encode, show p2 ↑(k + 3) 0 = true by simp [p2]; omega]
    simp [bit]

lemma closed_aux (k : ℕ) : 90 * a (k + 1) + 10 = 91 * 10 ^ (k + 1) := by
  induction k with
  | zero => decide
  | succ k ih => rw [a_succ (by omega), pow_succ]; omega

lemma closed (n : ℕ) (hn : 0 < n) : a n = (91 * 10 ^ n - 10) / 90 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have := closed_aux k; omega

lemma rec_eq (n : ℕ) (hn : 2 < n) : (a n : ℤ) = 11 * (a (n - 1) : ℤ) - 10 * (a (n - 2) : ℤ) := by
  have h1 := a_succ (n := n - 1) (by omega)
  have h2 := a_succ (n := n - 2) (by omega)
  rw [show n - 1 + 1 = n by omega] at h1
  rw [show n - 2 + 1 = n - 1 by omega] at h2
  omega

lemma gf : series * ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X)) =
    1 - PowerSeries.X + PowerSeries.X ^ 2 := by
  have hex : series * ((1 - PowerSeries.X) * (1 - 10 * PowerSeries.X)) =
      series - PowerSeries.C 11 * (series * PowerSeries.X ^ 1) +
        PowerSeries.C 10 * (series * PowerSeries.X ^ 2) := by
    simp only [map_ofNat, pow_one]; ring
  rw [hex]; ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    series, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | n
  · simp [show a 0 = 1 by decide]
  · simp [show a 0 = 1 by decide, show a 1 = 10 by decide]
  · simp [show a 0 = 1 by decide, show a 1 = 10 by decide, show a 2 = 101 by decide,
      PowerSeries.coeff_X]
  · have h := rec_eq (n + 1 + 1 + 1) (by omega)
    simp only [show n + 1 + 1 + 1 - 1 = n + 1 + 1 by omega,
      show n + 1 + 1 + 1 - 2 = n + 1 by omega] at h
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    omega

lemma r187_rule (l c r : Bool) : A267623.rule l c r = (!c || r) := by
  cases l <;> cases c <;> cases r <;> decide

lemma r187 (n : ℕ) (x : ℤ) : A267623.state (n + 1) x = decide (x ≠ -(n : ℤ)) := by
  induction n generalizing x with
  | zero => simp [A267623.state, A267623.step, A267623.initial, r187_rule]; omega
  | succ n ih =>
    change A267623.step (A267623.state (n + 1)) x = decide (x ≠ -↑(n + 1))
    simp only [A267623.step, r187_rule, ih]
    by_cases h : x = -↑(n + 1)
    · simp [h]
    · simp [show x + 1 ≠ -↑n by omega]; omega

lemma a_eq (n : ℕ) : a n = A267623.a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => decide
    | succ n => rw [a_succ (by omega), A267623.a, r187, ← ih]; simp [bit]; omega

theorem OMA.solution : type_of% @OMA.S_oeis_a283508.main := ⟨gf, closed, rec_eq, a_eq⟩
