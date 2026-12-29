import OMAStatements.S_oeis_a154142

open OMA.S_oeis_a154142 PowerSeries

-- Interleave the two orbits of the Pell transformation, working
-- directly with the triangular index k instead of the odd number 2k+1.
def sol : ℕ → ℕ × ℕ
  | 0 => (0, 3)
  | 1 => (10, 8)
  | i+2 => (3*(sol i).1+4*(sol i).2+1, 2*(sol i).1+3*(sol i).2+1)

lemma pell : ∀ i, (sol i).1*((sol i).1+1)+18 = 2*(sol i).2^2
  | 0 => rfl
  | 1 => rfl
  | i+2 => by simp only [sol]; nlinarith [pell i]

lemma mono : ∀ i, (sol i).1 < (sol (i+1)).1 ∧ (sol i).2 < (sol (i+1)).2
  | 0 => by decide
  | 1 => by decide
  | i+2 => by have := mono i; simp only [sol]; omega

lemma complete (m : ℕ) : ∀ k : ℕ, k*(k+1)+18 = 2*m^2 → ∃ i, sol i = (k,m) := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k h
    rcases Nat.lt_or_ge m 9 with hm | hm
    · have tab : ∀ y < 9, ∀ x < 24, x*(x+1)+18 = 2*y^2 →
          sol 0 = (x,y) ∨ sol 1 = (x,y) := by decide +kernel
      rcases tab m hm k (by nlinarith) h with e | e
      · exact ⟨0,e⟩
      · exact ⟨1,e⟩
    · have h1 : 4*m ≤ 3*k+1 := by
        by_contra! bad
        have b : 3*(2*k+1) ≤ 8*m := by omega
        nlinarith [Nat.mul_le_mul b b]
      have h2 : 2*m < 2*k+1 := by nlinarith
      have h3 : 2*k+1 ≤ 3*m := by nlinarith
      have e : (3*k+1-4*m)*(3*k+1-4*m+1)+18 = 2*(3*m-(2*k+1))^2 := by
        zify [h1,h3]; nlinarith [h]
      obtain ⟨j,hj⟩ := ih (3*m-(2*k+1)) (by omega) _ e
      exact ⟨j+2, by rw [sol,hj]; simp only [Prod.mk.injEq]; omega⟩

def f (i : ℕ) := (sol i).1

def P (k : ℕ) := IsSquare (9 + k*(k+1)/2)

lemma nth : Nat.nth (fun k => IsSquare (9+k*(k+1)/2)) = f := by
  have hs : StrictMono f := strictMono_nat_of_lt_succ fun i => (mono i).1
  have he : Set.ofPred P = Set.range f := by
    ext k
    change P k ↔ _
    simp only [P, isSquare_iff_exists_sq]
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
theorem OMA.solution : type_of% @OMA.S_oeis_a154142.main := by
  let A := PowerSeries.mk fun n => (a n : ℤ)
  let D : ℤ⟦X⟧ := ((1 - X) * (X ^ 2 - 2 * X - 1) * (X ^ 2 + 2 * X - 1))
  have g : D * A = X^2 * (10+3*X-10*X^2-X^3) := by
    rw [show D*A = A-X^1*A-C 6*(X^2*A)+C 6*(X^3*A)+X^4*A-X^5*A by
          unfold D; simp only [map_ofNat]; ring,
        show (X^2*(10+3*X-10*X^2-X^3) : ℤ⟦X⟧) =
          C 10*X^2+C 3*X^3-C 10*X^4-X^5 by simp only [map_ofNat]; ring]
    ext (_|_|_|_|_|_|m) <;>
      simp only [A,map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_X_pow,coeff_mk] <;>
      simp [a,nth,f,sol]; ring
  refine ⟨?_,g⟩
  rintro (_|_|_|_|_|_|m) h <;> try omega
  simp [a,nth,f,sol]; omega
