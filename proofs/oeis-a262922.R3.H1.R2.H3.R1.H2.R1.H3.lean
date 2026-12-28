import OMAReductions.R_oeis_a262922_R3_H1_R2_H3_R1_H2_R1

/-!
# A262922. A parity obstruction to the mixed odd-period word

Credit: @mjkang-estrella

Ctibor O. Zizka, https://oeis.org/A262922 .
The atom formulation is from
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.lean .
The split and the observation that an even addition forces the next even
index to divide are due to @Deathtr0yer, see
https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a262922.R3.H1.R2.H3.R1.H2.R1.lean .

At pair k odd, the even modulus is a multiple of four. A division by
exactly two leaves an odd quotient. Thus an addition at an even pair
index forces R odd, and thereafter every even pair index adds and
every odd pair index divides. A false atom with odd period forces
additions at pair indices of both parities arbitrarily far along.
-/

namespace Alternating

open OMA.S_oeis_a262922

variable {R u M : ℕ}

def AddAt (R u k : ℕ) := (sequence R u (2*k)).gcd (2*k+2) = 1

lemma stepParity
    (ha : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)
    (k : ℕ) (hk : M ≤ k) :
    (AddAt R u k ↔ sequence R u (2*k) % 2 = 1) ∧
    (AddAt R u k → ¬ AddAt R u (k+1)) ∧
    (k % 2 = 1 → ¬ AddAt R u k → (AddAt R u (k+1) ↔ R % 2 = 1)) := by
  have par (j : ℕ) (hj : M ≤ j) : AddAt R u j ↔ sequence R u (2*j) % 2 = 1 := by
    unfold AddAt
    have gl := Nat.gcd_dvd_left (sequence R u (2*j)) (2*j+2)
    have gp := Nat.gcd_pos_of_pos_right (sequence R u (2*j)) (show 0 < 2*j+2 by omega)
    have gg := hb j hj
    constructor
    · intro eq
      by_contra p
      have d := Nat.dvd_gcd (show 2 ∣ sequence R u (2*j) by omega)
        (show 2 ∣ 2*j+2 by omega)
      omega
    · intro h
      by_contra bad
      rw [show (sequence R u (2*j)).gcd (2*j+2) = 2 by omega] at gl
      omega
  have s : sequence R u (2*(k+1)) = sequence R u (2*k+1) + (2*k+3) + R := by
    rw [show 2*(k+1) = 2*k+1+1 by omega,OMA.S_oeis_a262922.sequence.eq_2]
    simp only [show 2*k+1+2 = 2*k+3 by omega, ha k hk, if_true]
  have b := par k hk
  refine ⟨b, ?_, ?_⟩
  · intro t z
    have a := b.mp t
    have c := (par (k+1) (by omega)).mp z
    unfold AddAt at t
    have g : sequence R u (2*k+1) = sequence R u (2*k) + (2*k+2) + R := by
      rw [OMA.S_oeis_a262922.sequence.eq_2,if_pos t]
    omega
  · intro p h
    unfold AddAt at h
    have gg := hb k hk
    have gp := Nat.gcd_pos_of_pos_right (sequence R u (2*k)) (show 0 < 2*k+2 by omega)
    have e : (sequence R u (2*k)).gcd (2*k+2) = 2 := by omega
    have d := Nat.gcd_dvd_left (sequence R u (2*k)) (2*k+2)
    rw [e] at d
    have h4 : ¬ 4 ∣ sequence R u (2*k) := by
      intro z
      have t := Nat.dvd_gcd z (show 4 ∣ 2*k+2 by omega)
      omega
    have g : sequence R u (2*k+1) = sequence R u (2*k) / 2 := by
      rw [OMA.S_oeis_a262922.sequence.eq_2,if_neg h,e]
    rw [par _ (by omega)]
    omega


lemma pair (ha : ∀ k ≥ M, (sequence R u (2*k+1)).gcd (2*k+3) = 1)
    (hb : ∀ k ≥ M, (sequence R u (2*k)).gcd (2*k+2) ≤ 2)
    (k : ℕ) (hk : M < k) (ek : k % 2 = 0) (t : AddAt R u k) :
    R % 2 = 1 ∧ ∀ i, AddAt R u (k+2*i) := by
  have h := stepParity ha hb (k-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
  have ro := (h.2.2 (by omega) (fun b => h.2.1 b t)).mp t
  refine ⟨ro,fun i => ?_⟩
  induction i with
  | zero => simpa using t
  | succ i ih =>
    have m := (stepParity ha hb (k+2*i) (by omega)).2.1 ih
    rw [show k+2*(i+1) = k+2*i+1+1 by omega]
    exact ((stepParity ha hb _ (by omega : M ≤ k+2*i+1)).2.2 (by omega) m).mpr ro

end Alternating

open Alternating OMA.S_oeis_a262922

theorem OMA.solution : OMA.R_oeis_a262922_R3_H1_R2_H3_R1_H2_R1.H3 := by
  intro R u T N M _ _ hT odd _ per _ bad ha hb _ _ _
  obtain ⟨j,_,hj⟩ := bad
  let P := fun n => (sequence R u n).gcd (n+2) ≠ 1 ∨
      sequence R u (n+1+T) ≤ sequence R u (n+1)
  have no (i : ℕ) : ¬ P (N+j+T*i) := by
    induction i with
    | zero => simpa [P] using hj
    | succ i ih =>
      rw [Nat.mul_succ,← add_assoc]
      exact fun h => ih ((per _ (by omega : N ≤ N+j+T*i)).mp h)
  have e : ∃ i k, N+j+T*i = 4*k := by
    obtain ⟨t,ht⟩ := odd
    have q : T%4 = 1 ∨ T%4 = 3 := by omega
    rcases q with q|q
    · refine ⟨3*(N+j),(N+j)*(1+3*(T/4)),?_⟩
      conv_lhs => rhs; lhs; rw [show T = 1+4*(T/4) by omega]
      ring
    · refine ⟨N+j,(N+j)*(1+T/4),?_⟩
      conv_lhs => rhs; lhs; rw [show T = 3+4*(T/4) by omega]
      ring
  obtain ⟨i,k,h⟩ := e
  let s := 2*k+2*(T*(M+1))
  have lo : M < s := by
    have := Nat.le_mul_of_pos_left (M+1) (by omega : 0 < T)
    unfold s
    omega
  have one : AddAt R u s := by
    have f := no (i+4*(M+1))
    rw [show N+j+T*(i+4*(M+1)) = 2*s by unfold s; linear_combination h] at f
    exact not_not.mp (fun t => f (Or.inl t))
  have two : AddAt R u (s+T) := by
    have f := no (i+4*(M+1)+2)
    rw [show N+j+T*(i+4*(M+1)+2) = 2*(s+T) by unfold s; linear_combination h] at f
    exact not_not.mp (fun t => f (Or.inl t))
  obtain ⟨r,hr⟩ := odd
  have g := (pair ha hb s lo (by unfold s; omega) one).2 r
  rw [show s+T = s+2*r+1 by omega] at two
  exact (stepParity ha hb _ (by omega : M ≤ s+2*r)).2.1 g two
