import OMAReductions.R_oeis_a215486_R3
import Mathlib

-- Reduction oeis-a215486.R3.H2.R1
-- Credit: @TheBeems
-- Use @teamwong111's telescope and multiple_three from parent PR 377775.
-- After removing 3 and 5, advance the weights by ten on each of the
-- three admissible classes in a block of thirty, including across blocks.

namespace OMA.R_oeis_a215486_R3_H2_R1
open Finset OMA.R_oeis_a215486_R3

private theorem tenth (p w : ℕ) (hp : 17 ≤ p) (hw : w ≤ p - 6) :
    w * p^10 ≤ (w+10) * (p-1)^10 := by
  have sharp : (p-6) * p^10 ≤ (p-6+10) * (p-1)^10 := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hp
    rw [show 17+x-6 = x+11 by omega, show 17+x-1 = x+16 by omega]
    ring_nf
    omega
  obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hw
  have mono := Nat.mul_le_mul_left t (Nat.pow_le_pow_left (show p-1 ≤ p by omega) 10)
  rw [ht, show w+t+10 = w+10+t by omega, add_mul, add_mul (w+10)] at sharp
  omega

private theorem sizes (S : Finset ℕ) (k : ℕ) (hk : 4 ≤ k)
    (pr : ∀ p ∈ S, p.Prime ∧ 3 ≤ p) (h3 : 3 ∈ S)
    (eqn : (∏ p ∈ S, p) = k * (∏ p ∈ S, (p-1)) + 1) :
    (5 ∉ S ∧ 420 ≤ S.card) ∨ (5 ∈ S ∧ 588 ≤ S.card) := by
  have shape := (multiple_three S pr k eqn h3).2
  have eq := eqn
  rw [← prod_erase_mul S (fun x => x) h3,
      ← prod_erase_mul S (fun x => x-1) h3] at eq
  have c3 := card_erase_add_one h3
  by_cases h5 : 5 ∈ S
  · right
    refine ⟨h5, ?_⟩
    have h5' : 5 ∈ S.erase 3 := mem_erase.mpr ⟨by decide, h5⟩
    rw [← prod_erase_mul _ (fun x => x) h5',
        ← prod_erase_mul _ (fun x => x-1) h5'] at eq
    let R := (S.erase 3).erase 5
    have c5 : R.card + 1 = (S.erase 3).card := card_erase_add_one h5'
    have res (p : ℕ) (hp : p ∈ R) : p % 30 = 17 ∨ p % 30 = 23 ∨ p % 30 = 29 := by
      obtain ⟨ne5, hp'⟩ := mem_erase.mp hp
      obtain ⟨ne3, mem⟩ := mem_erase.mp hp'
      have h := shape p mem
      have n0 : ¬5 ∣ p := by
        intro div
        rcases (Nat.dvd_prime (pr p mem).1).mp div with H | H <;> omega
      have n1 : ¬5 ∣ p-1 := by
        intro div
        have l : 5 ∣ ∏ x ∈ S, x := dvd_prod_of_mem (fun x => x) h5
        have r := dvd_mul_of_dvd_right (div.trans (dvd_prod_of_mem (fun x => x-1) mem)) k
        omega
      have sieve : ∀ r : Fin 30, r.val % 6 = 5 → r.val % 5 ≠ 0 → r.val % 5 ≠ 1 →
          r.val = 17 ∨ r.val = 23 ∨ r.val = 29 := by decide
      apply sieve ⟨p % 30, Nat.mod_lt _ (by decide)⟩
      · change p % 30 % 6 = 5
        rw [Nat.mod_mod_of_dvd p (by decide : 6 ∣ 30)]
        omega
      · change p % 30 % 5 ≠ 0
        rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)]
        omega
      · change p % 30 % 5 ≠ 1
        rw [Nat.mod_mod_of_dvd p (by decide : 5 ∣ 30)]
        omega
    let w := fun p : ℕ => 30*(p/30) + if p%30 = 17 then 3 else if p%30 = 23 then 13 else 23
    have bound (p : ℕ) (hp : p ∈ R) : 17 ≤ p ∧ 3 ≤ w p ∧ w p ≤ p-6 := by
      have := res p hp
      dsimp only [w]
      split_ifs <;> omega
    have gap (p : ℕ) (hp : p ∈ R) (r : ℕ) (hr : r ∈ R) (lt : p < r) :
        w p + 10 ≤ w r := by
      have a := res p hp
      have b := res r hr
      dsimp only [w]
      split_ifs <;> omega
    have tel := telescope R w 10
      (fun p hp => tenth p (w p) (bound p hp).1 (bound p hp).2.2) gap 3
      (fun p hp => (bound p hp).2.1)
    change (∏ p ∈ R, p) * 5 * 3 = k * ((∏ p ∈ R, (p-1)) * 4 * 2) + 1 at eq
    have low := Nat.mul_le_mul_right ((∏ p ∈ R, (p-1)) * 4 * 2) hk
    have gt : 32 * (∏ p ∈ R, (p-1)) < 15 * (∏ p ∈ R, p) := by omega
    have high : (32 * (∏ p ∈ R, (p-1)))^10 < (15 * (∏ p ∈ R, p))^10 :=
      Nat.pow_lt_pow_left gt (by decide)
    rw [mul_pow, mul_pow] at high
    by_contra! small
    have up := Nat.mul_le_mul_right ((∏ p ∈ R, (p-1))^10)
      (show 3+10*R.card ≤ 5853 by omega)
    norm_num at high
    omega
  · left
    refine ⟨h5, ?_⟩
    let R := S.erase 3
    have res (p : ℕ) (hp : p ∈ R) : 11 ≤ p ∧ p%6 = 5 := by
      obtain ⟨ne3, mem⟩ := mem_erase.mp hp
      have ne5 : p ≠ 5 := by rintro rfl; exact h5 mem
      have := shape p mem
      omega
    have tel := telescope R (fun p => p-4) 6
      (fun p hp => sixth_factor p (by have := res p hp; omega))
      (fun p hp r hr lt => by have a := res p hp; have b := res r hr; omega)
      7 (fun p hp => by have := res p hp; omega)
    change (∏ p ∈ R, p) * 3 = k * ((∏ p ∈ R, (p-1)) * 2) + 1 at eq
    have low := Nat.mul_le_mul_right ((∏ p ∈ R, (p-1)) * 2) hk
    have gt : 8 * (∏ p ∈ R, (p-1)) < 3 * (∏ p ∈ R, p) := by omega
    have high : (8 * (∏ p ∈ R, (p-1)))^6 < (3 * (∏ p ∈ R, p))^6 :=
      Nat.pow_lt_pow_left gt (by decide)
    rw [mul_pow, mul_pow] at high
    change R.card + 1 = S.card at c3
    by_contra! small
    have up := Nat.mul_le_mul_right ((∏ p ∈ R, (p-1))^6)
      (show 7+6*R.card ≤ 2515 by omega)
    norm_num at high
    omega

def H1 : Prop :=
  ∀ P : Finset ℕ, 3 ∈ P → (∀ p ∈ P, p.Prime ∧ (p = 3 ∨ p % 6 = 5)) →
    let B := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    let k := B/T + 1
    let D := k*T - B
    let s := 1 + (B-1)/D
    4 ≤ k → k % 3 = 1 → 5 ≤ D → D < T → D ∣ B-1 →
    B.Coprime (k*T) → (∀ p ∈ P, p < s) →
    (∀ U ⊆ P, 3 ∈ U → ∀ q ∈ P \ U, (∀ p ∈ P \ U, q ≤ p) →
      let A := ∏ p ∈ U, p
      let V := k * ∏ p ∈ U, (p-1)
      q ≤ (P.card+1-U.card)*A ∧
      A*q < V*(q-1) ∧ (q-4)*V^6 < (q-4 + 6*(P.card+1-U.card))*A^6) →
    5 ∉ insert s P → 419 ≤ P.card → ¬ s.Prime

def H2 : Prop :=
  ∀ P : Finset ℕ, 3 ∈ P → (∀ p ∈ P, p.Prime ∧ (p = 3 ∨ p % 6 = 5)) →
    let B := ∏ p ∈ P, p
    let T := ∏ p ∈ P, (p-1)
    let k := B/T + 1
    let D := k*T - B
    let s := 1 + (B-1)/D
    4 ≤ k → k % 3 = 1 → 5 ≤ D → D < T → D ∣ B-1 →
    B.Coprime (k*T) → (∀ p ∈ P, p < s) →
    (∀ U ⊆ P, 3 ∈ U → ∀ q ∈ P \ U, (∀ p ∈ P \ U, q ≤ p) →
      let A := ∏ p ∈ U, p
      let V := k * ∏ p ∈ U, (p-1)
      q ≤ (P.card+1-U.card)*A ∧
      A*q < V*(q-1) ∧ (q-4)*V^6 < (q-4 + 6*(P.card+1-U.card))*A^6) →
    5 ∈ insert s P → 587 ≤ P.card → ¬ s.Prime

theorem main : H1 → H2 → OMA.R_oeis_a215486_R3.H2 := by
  intro a b P h3 pr B T k D s hk km d5 dt div cop large windows prime
  have sn : s ∉ P := fun h => lt_irrefl _ (large s h)
  have full : ∀ p ∈ insert s P, p.Prime ∧ 3 ≤ p := by
    intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact ⟨prime, (large 3 h3).le⟩
    · obtain ⟨pp, shape⟩ := pr p h
      exact ⟨pp, by omega⟩
  have bpos : 0 < B := prod_pos (fun p hp => (pr p hp).1.pos)
  have back : B + D = k*T := by
    have h : D = k*T - B := rfl
    omega
  have step : D * (s-1) = B-1 := by
    rw [show s-1 = (B-1)/D by simp [s]]
    exact Nat.mul_div_cancel' div
  have eqn : (∏ p ∈ insert s P, p) = k * (∏ p ∈ insert s P, (p-1)) + 1 := by
    rw [prod_insert sn, prod_insert sn]
    change s * B = k * ((s-1)*T) + 1
    rw [show k * ((s-1)*T) = k*T*(s-1) by ring, ← back, add_mul B D (s-1), step,
        Nat.mul_sub B s 1, mul_one, mul_comm s B]
    have h := large 3 h3
    have hle := Nat.mul_le_mul_left B (show 1 ≤ s by omega)
    omega
  have count := card_insert_of_notMem sn
  rcases sizes (insert s P) k hk full (mem_insert_of_mem h3) eqn with h | h
  · exact a P h3 pr hk km d5 dt div cop large windows h.1 (by omega) prime
  · exact b P h3 pr hk km d5 dt div cop large windows h.1 (by omega) prime

end OMA.R_oeis_a215486_R3_H2_R1
