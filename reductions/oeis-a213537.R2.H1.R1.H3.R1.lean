import OMAReductions.R_oeis_a213537_R2_H1_R1

/-!
For a collision at an odd index, the preceding jump must be 3, 5 or 15.
A unit jump would propagate a linear formula backwards for six steps,
contradicting divisibility by three. We obtain three exact tests at even
indices, including the exceptional residue classes where the jump is too big.
-/

namespace OMA.R_oeis_a213537_R2_H1_R1_H3_R1

open OMA.S_oeis_a213537

private lemma jump (j : ℕ) :
    d j = Nat.gcd (if j % 2 = 0 then j+7 else j+3) (b j) := by
  simp [d, b]
  split <;> simp_all

private lemma step (j : ℕ) : b (j+1) = b j + d j := by
  have : b j ≤ b (j+1) := by rw [b]; omega
  unfold d
  omega

private lemma parity (j : ℕ) : b j % 2 = j % 2 := by
  induction j with
  | zero => decide
  | succ j ih =>
    have odd : d j % 2 = 1 := by
      by_contra h
      have hd : 2 ∣ d j := by omega
      rw [jump] at hd
      obtain ⟨ha,hb⟩ := Nat.dvd_gcd_iff.mp hd
      split at ha <;> omega
    rw [step]
    omega

private lemma data {j a : ℕ} (ha : (j % 2 = 0 ∧ a = j+7) ∨ (j % 2 = 1 ∧ a = j+3)) :
    d j ∣ a ∧ d j ∣ b j ∧ d j ∣ 2*b (j+1) ∧
    (∀ p : ℕ, p ∣ a → p ∣ b j → p ∣ d j) ∧ d j % 2 = 1 := by
  have he : d j = Nat.gcd a (b j) := by
    rw [jump, show (if j % 2 = 0 then j+7 else j+3) = a by split <;> omega]
  have x : d j ∣ a := by rw [he]; exact Nat.gcd_dvd_left _ _
  have y : d j ∣ b j := by rw [he]; exact Nat.gcd_dvd_right _ _
  have z : d j ∣ b (j+1) := by rw [step]; exact dvd_add y (dvd_refl _)
  refine ⟨x, y, dvd_mul_of_dvd_right z 2, fun p hp hq => ?_, ?_⟩
  · rw [he]
    exact Nat.dvd_gcd hp hq
  · have := parity (j+1)
    rw [step] at this
    have hp := parity j
    omega

private lemma delta {q a y c : ℕ} (ha : q ∣ a) (hy : q ∣ y)
    (eq : 5*a = y+c ∨ y = 5*a+c) : q ∣ c := by
  have ht := dvd_mul_of_dvd_right ha 5
  rcases eq with eq | eq
  · rw [eq] at ht
    exact (Nat.dvd_add_right hy).mp ht
  · rw [eq] at hy
    exact (Nat.dvd_add_right ht).mp hy

/-- Only the odd divisors of the small offsets in the backward calculation matter. -/
private lemma small (q : ℕ) (odd : q % 2 = 1) :
    (q ∣ 15 → q = 1 ∨ q = 3 ∨ q = 5 ∨ q = 15) ∧
    (q ∣ 8 → q = 1) ∧ (q ∣ 9 → q = 1 ∨ 3 ∣ q) ∧
    (q ∣ 14 → q = 1 ∨ q = 7) ∧ (q ∣ 3 → q = 1 ∨ q = 3) ∧
    (q ∣ 20 → q = 1 ∨ q = 5) := by
  by_cases le : q ≤ 20
  · have test : ∀ i : Fin 21, i.val % 2 = 1 →
        (i.val ∣ 15 → i.val = 1 ∨ i.val = 3 ∨ i.val = 5 ∨ i.val = 15) ∧
        (i.val ∣ 8 → i.val = 1) ∧ (i.val ∣ 9 → i.val = 1 ∨ 3 ∣ i.val) ∧
        (i.val ∣ 14 → i.val = 1 ∨ i.val = 7) ∧ (i.val ∣ 3 → i.val = 1 ∨ i.val = 3) ∧
        (i.val ∣ 20 → i.val = 1 ∨ i.val = 5) := by decide
    exact test ⟨q, by omega⟩ odd
  · repeat' first | constructor | (intro h; have := Nat.le_of_dvd (by decide) h; omega)

private lemma no_unit {j : ℕ} (lo : 11 ≤ j) (odd : j % 2 = 1)
    (hit : 2*b (j+6) = 5*(j+9)) (unit : d (j+5) = 1) : False := by
  have s₁ : b (j+6) = b (j+5) + d (j+5) := step _
  obtain ⟨a₂, _, c₂, g₂, o₂⟩ := data (j := j+4) (a := j+7) (by omega)
  change d (j+4) ∣ 2*b (j+5) at c₂
  have e₂ := (small _ o₂).2.1 (delta (c := 8) a₂ c₂ (by omega))
  have s₂ : b (j+5) = b (j+4) + d (j+4) := step _
  have r₂ : j % 3 ≠ 2 := by
    intro h
    have := g₂ 3 (by omega) (by omega)
    omega
  obtain ⟨a₃, _, c₃, _, o₃⟩ := data (j := j+3) (a := j+10) (by omega)
  change d (j+3) ∣ 2*b (j+4) at c₃
  have e₃ : d (j+3) = 1 := by
    rcases (small _ o₃).2.2.1 (delta (c := 9) a₃ c₃ (by omega)) with h | h
    · exact h
    · have := h.trans a₃
      omega
  have s₃ : b (j+4) = b (j+3) + d (j+3) := step _
  obtain ⟨a₄, _, c₄, g₄, o₄⟩ := data (j := j+2) (a := j+5) (by omega)
  have s₄ : b (j+3) = b (j+2) + d (j+2) := step _
  change d (j+2) ∣ 2*b (j+3) at c₄
  have e₄ : d (j+2) = 1 := by
    rcases (small _ o₄).2.2.2.1 (delta (c := 14) a₄ c₄ (by omega)) with h | h
    · exact h
    · let u := (j+5)/2
      have dv := g₄ u ⟨2, by dsimp [u]; omega⟩ ⟨5, by dsimp [u]; omega⟩
      have := Nat.le_of_dvd (by omega : 0 < d (j+2)) dv
      dsimp [u] at this
      omega
  have r₄ : j % 3 ≠ 1 := by
    intro h
    have := g₄ 3 (by omega) (by omega)
    omega
  obtain ⟨a₅, _, c₅, g₅, o₅⟩ := data (j := j+1) (a := j+8) (by omega)
  change d (j+1) ∣ 2*b (j+2) at c₅
  have e₅ : d (j+1) = 1 := by
    rcases (small _ o₅).2.2.2.2.1 (delta (c := 3) a₅ c₅ (by omega)) with h | h
    · exact h
    · rw [h] at a₅
      omega
  have s₅ : b (j+2) = b (j+1) + d (j+1) := step _
  obtain ⟨a₆, _, c₆, g₆, o₆⟩ := data (j := j) (a := j+3) (by omega)
  have s₆ := step j
  rcases (small _ o₆).2.2.2.2.2 (delta (c := 20) a₆ c₆ (by omega)) with h | h
  · have e : 2*b j = 5*j+33 := by omega
    have := g₆ 3 (by omega) ((by decide : Nat.Coprime 3 2).dvd_of_dvd_mul_left (by rw [e]; omega))
    omega
  · rw [h] at a₆
    have e : 2*b (j+1) = 5*(j+7) := by omega
    have := g₅ 5 (by omega) ((by decide : Nat.Coprime 5 2).dvd_of_dvd_mul_left ⟨_, e⟩)
    omega

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n % 7 ≠ 1 → b (12*n+2) ≠ 30*n+12

def H2 : Prop := ∀ n : ℕ, n % 5 ≠ 0 → b (20*n+18) ≠ 50*n+50

def H3 : Prop := ∀ n : ℕ, n % 3 ≠ 0 → b (60*n+38) ≠ 150*n+90

/-- Conversely each forbidden value gives the original collision one step later. -/
theorem necessary : OMA.R_oeis_a213537_R2_H1_R1.H3 → H1 ∧ H2 ∧ H3 := by
  intro h
  refine ⟨?_, ?_, ?_⟩
  · intro n hn hr eq
    obtain ⟨a, y, _, g, _⟩ := data (j := 12*n+2) (a := 12*n+9) (by omega)
    have m := g 3 (by omega) (by omega)
    have dv : d (12*n+2) ∣ 21 := delta a (dvd_mul_of_dvd_right y 2) (by omega)
    have test : ∀ i : Fin 22, i.val ∣ 21 → 3 ∣ i.val → i.val = 3 ∨ i.val = 21 := by decide
    have le := Nat.le_of_dvd (by decide : 0 < 21) dv
    have ed : d (12*n+2) = 3 := by
      rcases test ⟨d (12*n+2), by omega⟩ dv m with e | e
      · exact e
      · change d (12*n+2) = 21 at e
        rw [e] at a
        omega
    apply h (12*n+2+1) (by omega) (by omega)
    rw [step]
    omega
  · intro n hr eq
    obtain ⟨a, y, _, g, _⟩ := data (j := 20*n+18) (a := 20*n+25) (by omega)
    have m := g 5 (by omega) (by omega)
    have dv : d (20*n+18) ∣ 25 := delta a (dvd_mul_of_dvd_right y 2) (by omega)
    have test : ∀ i : Fin 26, i.val ∣ 25 → 5 ∣ i.val → i.val = 5 ∨ i.val = 25 := by decide
    have le := Nat.le_of_dvd (by decide : 0 < 25) dv
    have ed : d (20*n+18) = 5 := by
      rcases test ⟨d (20*n+18), by omega⟩ dv m with e | e
      · exact e
      · change d (20*n+18) = 25 at e
        rw [e] at a
        omega
    apply h (20*n+18+1) (by omega) (by omega)
    rw [step]
    omega
  · intro n hr eq
    obtain ⟨a, y, _, g, _⟩ := data (j := 60*n+38) (a := 60*n+45) (by omega)
    have m := g 15 (by omega) (by omega)
    have dv : d (60*n+38) ∣ 45 := delta a (dvd_mul_of_dvd_right y 2) (by omega)
    have test : ∀ i : Fin 46, i.val ∣ 45 → 15 ∣ i.val → i.val = 15 ∨ i.val = 45 := by decide
    have le := Nat.le_of_dvd (by decide : 0 < 45) dv
    have ed : d (60*n+38) = 15 := by
      rcases test ⟨d (60*n+38), by omega⟩ dv m with e | e
      · exact e
      · change d (60*n+38) = 45 at e
        rw [e] at a
        omega
    apply h (60*n+38+1) (by omega) (by omega)
    rw [step]
    omega

private lemma phase₁ {j y : ℕ} (hj : 11 ≤ j) (hy : y % 2 = 0)
    (a : 3 ∣ j+12) (eq : 2*(y+3) = 5*(j+9))
    (avoid : 7 ∣ j+12 → 7 ∣ y → False) :
    ∃ n : ℕ, 1 ≤ n ∧ n % 7 ≠ 1 ∧ j+5 = 12*n+2 ∧ y = 30*n+12 := by
  let n := (j+3)/12
  have e : j+5 = 12*n+2 := by dsimp [n]; omega
  have f : y = 30*n+12 := by omega
  refine ⟨n, by omega, ?_, e, f⟩
  intro h
  exact avoid (by omega) (by omega)

private lemma phase₂ {j y : ℕ} (hy : y % 2 = 0)
    (a : 5 ∣ j+12) (eq : 2*(y+5) = 5*(j+9))
    (avoid : 25 ∣ j+12 → 25 ∣ y → False) :
    ∃ n : ℕ, n % 5 ≠ 0 ∧ j+5 = 20*n+18 ∧ y = 50*n+50 := by
  let n := (j-13)/20
  have e : j+5 = 20*n+18 := by dsimp [n]; omega
  have f : y = 50*n+50 := by omega
  refine ⟨n, ?_, e, f⟩
  intro h
  exact avoid (by omega) (by omega)

private lemma phase₃ {j y : ℕ} (hy : y % 2 = 0)
    (a : 15 ∣ j+12) (eq : 2*(y+15) = 5*(j+9))
    (avoid : 45 ∣ j+12 → 45 ∣ y → False) :
    ∃ n : ℕ, n % 3 ≠ 0 ∧ j+5 = 60*n+38 ∧ y = 150*n+90 := by
  let n := (j-33)/60
  have e : j+5 = 60*n+38 := by dsimp [n]; omega
  have f : y = 150*n+90 := by omega
  refine ⟨n, ?_, e, f⟩
  intro h
  exact avoid (by omega) (by omega)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a213537_R2_H1_R1.H3 := by
  intro h₁ h₂ h₃ k lo odd hit
  by_cases hk : k < 17
  · have e : k = 15 := by omega
    subst k
    exact absurd hit (by decide +kernel)
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, k = j+6 := ⟨k-6, by omega⟩
  have he : 2*b (j+6) = 5*(j+9) := hit
  obtain ⟨a, _, c, g, o⟩ := data (j := j+5) (a := j+12) (by omega)
  change d (j+5) ∣ 2*b (j+6) at c
  have st : b (j+6) = b (j+5) + d (j+5) := step _
  have par := parity (j+5)
  rcases (small _ o).1 (delta (c := 15) a c (by omega)) with u | u | u | u
  · exact no_unit (by omega : 11 ≤ j) (by omega) he u
  · rw [u] at a
    obtain ⟨n, hn, hr, ej, eb⟩ := phase₁ (j := j) (y := b (j+5))
      (by omega) (by omega) a (by omega) (fun ha hb => by have := g 7 ha hb; omega)
    rw [ej] at eb
    exact h₁ n hn hr eb
  · rw [u] at a
    obtain ⟨n, hr, ej, eb⟩ := phase₂ (j := j) (y := b (j+5))
      (by omega) a (by omega) (fun ha hb => by have := g 25 ha hb; omega)
    rw [ej] at eb
    exact h₂ n hr eb
  · rw [u] at a
    obtain ⟨n, hr, ej, eb⟩ := phase₃ (j := j) (y := b (j+5))
      (by omega) a (by omega) (fun ha hb => by have := g 45 ha hb; omega)
    rw [ej] at eb
    exact h₃ n hr eb

end OMA.R_oeis_a213537_R2_H1_R1_H3_R1
