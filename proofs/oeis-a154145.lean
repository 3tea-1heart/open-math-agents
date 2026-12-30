import OMAStatements.S_oeis_a154145

open OMA.S_oeis_a154145 PowerSeries

-- Interleave the four orbits of the Pell transformation, working
-- directly with the triangular index k instead of the odd number 2k+1.
def sol : ℕ → ℕ × ℕ
  | 0 => (1, 4)
  | 1 => (4, 5)
  | 2 => (6, 6)
  | 3 => (11, 9)
  | i+4 => (3*(sol i).1+4*(sol i).2+1, 2*(sol i).1+3*(sol i).2+1)

lemma pell : ∀ i, (sol i).1*((sol i).1+1)+30 = 2*(sol i).2^2
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | i+4 => by simp only [sol]; nlinarith [pell i]

lemma mono : ∀ i, (sol i).1 < (sol (i+1)).1 ∧ (sol i).2 < (sol (i+1)).2
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | i+4 => by have := mono i; simp only [sol]; omega

set_option synthInstance.maxSize 512 in
lemma complete (m : ℕ) : ∀ k : ℕ, k*(k+1)+30 = 2*m^2 → ∃ i, sol i = (k,m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k h
    rcases Nat.lt_or_ge m 12 with hm | hm
    · have tab : ∀ y < 12, ∀ x < 24, x*(x+1)+30 = 2*y^2 →
          sol 0 = (x,y) ∨ sol 1 = (x,y) ∨ sol 2 = (x,y) ∨ sol 3 = (x,y) := by decide +kernel
      rcases tab m hm k (by nlinarith) h with e | e | e | e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
      · exact ⟨2,e⟩
      · exact ⟨3,e⟩
    · have h1 : 4*m ≤ 3*k+1 := by
        by_contra! bad
        have b : 3*(2*k+1) ≤ 8*m := by omega
        nlinarith [Nat.mul_le_mul b b]
      have h2 : 2*m < 2*k+1 := by nlinarith
      have h3 : 2*k+1 ≤ 3*m := by nlinarith
      have e : (3*k+1-4*m)*(3*k+1-4*m+1)+30 = 2*(3*m-(2*k+1))^2 := by
        zify [h1,h3]; nlinarith [h]
      obtain ⟨j,hj⟩ := ih (3*m-(2*k+1)) (by omega) _ e
      exact ⟨j+4, by rw [sol,hj]; simp only [Prod.mk.injEq]; omega⟩

def f (i : ℕ) := (sol i).1

lemma nth : Nat.nth P = f := by
  have hs : StrictMono f := strictMono_nat_of_lt_succ fun i => (mono i).1
  have he : Set.ofPred P = Set.range f := by
    ext k
    change (∃ m : ℕ, 15 + k*(k+1)/2 = m^2) ↔ _
    have e := Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
    constructor
    · rintro ⟨m,h⟩
      obtain ⟨i,hi⟩ := complete m k (by omega)
      exact ⟨i,congrArg Prod.fst hi⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(sol i).2,by unfold f at *; have := pell i; omega⟩
  have hi : (Set.ofPred P).Infinite := by rw [he]; exact Set.infinite_range_of_injective hs.injective
  exact ((Nat.nth_strictMono hi).range_inj hs).mp ((Nat.range_nth_of_infinite hi).trans he)

set_option maxHeartbeats 1500000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a154145.main := by
  let A := PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)
  let D : ℚ⟦X⟧ := ((X - 1) * (X ^ 4 + 2 * X ^ 2 - 1) * (X ^ 4 - 2 * X ^ 2 - 1))
  have g : A * D = X * (-1 - 3 * X - 2 * X ^ 2 - 5 * X ^ 3 - 3 * X ^ 4 + 5 * X ^ 5 + 2 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8) := by
    rw [show D = X-1+6*X^4-6*X^5-X^8+X^9 by unfold D; ring]
    ext (_|_|_|_|_|_|_|_|_|_|m) <;>
      simp [A, pow_succ, mul_add, mul_sub, ← mul_assoc, coeff_succ_mul_X,
        coeff_X, coeff_mul_C, ← map_ofNat C, a, nth, f, sol] <;> ring
  refine ⟨?_,g,?_⟩
  · rintro (_|_|_|_|_|_|_|_|_|_|m) h <;> try omega
    simp [a,nth,f,sol]; omega
  · have hd : D ≠ 0 := fun h => by have := congrArg constantCoeff h; simp [D] at this
    apply mul_right_cancel₀ hd
    rw [g]
    let c : ℚ⟦X⟧ := C (1/2 : ℚ)
    have half : c*2 = 1 := by
      unfold c
      rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm, ← map_mul]
      norm_num
    let z : ℚ⟦X⟧ := X-1
    let p : ℚ⟦X⟧ := X^4+2*X^2-1
    let t : ℚ⟦X⟧ := X^4-2*X^2-1
    have iz := PowerSeries.inv_mul_cancel z (by simp [z])
    have ip := PowerSeries.inv_mul_cancel p (by simp [p])
    have it := PowerSeries.inv_mul_cancel t (by simp [t])
    unfold D
    linear_combination -(X * (-1 - 3 * X - 2 * X ^ 2 - 5 * X ^ 3 - 3 * X ^ 4 + 5 * X ^ 5 + 2 * X ^ 6 + 3 * X ^ 7 + 2 * X ^ 8))*half -
      c*p*t*iz - c*(-4-7*X-3*X^2-2*X^3)*z*t*ip - c*(7+4*X+16*X^2+11*X^3)*z*p*it
