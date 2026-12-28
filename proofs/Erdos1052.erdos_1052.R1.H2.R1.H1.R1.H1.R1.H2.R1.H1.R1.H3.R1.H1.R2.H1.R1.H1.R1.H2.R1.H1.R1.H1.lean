import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1

-- Source: https://www.erdosproblems.com/1052
-- Credit: @PythonProgrammer77
open Finset

-- Every prime greater than three dividing the right side must occur in R.
private theorem forced {R : Finset ℕ} {a p : ℕ} (hr : ∀ r ∈ R, Nat.Prime r)
    (hp : p.Prime) (h2 : ¬ p ∣ 2) (h3 : ¬ p ∣ 3)
    (h : p ∣ 2^(a+1) * 3^6 * (∏ r ∈ R, r)) : p ∈ R := by
  have hd := (hp.dvd_mul.mp h).resolve_left (fun h0 =>
    (hp.dvd_mul.mp h0).elim (fun h' => h2 (hp.dvd_of_dvd_pow h'))
      (fun h' => h3 (hp.dvd_of_dvd_pow h')))
  obtain ⟨r, hrR, hpr⟩ :=
    ((Nat.prime_iff.mp hp).dvd_finsetProd_iff (fun t : ℕ => t)).mp hd
  have e := ((Nat.dvd_prime (hr r hrR)).mp hpr).resolve_left hp.ne_one
  exact e.symm ▸ hrR

-- A divisor of C forces a prime p into R, so every prime q > 3
-- dividing p+1 is forced in turn.
private theorem successorPrime {a C p q : ℕ} {R : Finset ℕ}
    (hr : ∀ r ∈ R, Nat.Prime r) (hc : C * 257 = 2^a + 1)
    (he : C * 2^18 * (∏ r ∈ R, (r+1)) = 2^(a+1) * 3^6 * (∏ r ∈ R, r))
    (hp : p.Prime) (h23 : ¬ p ∣ 2 ∧ ¬ p ∣ 3 ∧ ¬ p ∣ 257)
    (hd : p ∣ 2 ^ a + 1) (hq : q.Prime) (hq23 : ¬ q ∣ 2 ∧ ¬ q ∣ 3)
    (hs : q ∣ p + 1) : q ∈ R := by
  rw [← hc] at hd
  have hpC := (hp.dvd_mul.mp hd).resolve_right h23.2.2
  have hpR : p ∈ R := by
    apply forced (a := a) hr hp h23.1 h23.2.1
    rw [← he]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpC _) _
  apply forced (a := a) hr hq hq23.1 hq23.2
  rw [← he]
  exact dvd_mul_of_dvd_right (dvd_trans hs (dvd_prod_of_mem (fun r => r + 1) hpR)) _

private theorem possible (a : ℕ) (lo : 262 ≤ a) (hi : a ≤ 300) (hd : 257 ∣ 2^a + 1) :
    a = 264 ∨ a = 280 ∨ a = 296 := by
  have sieve : ∀ t ∈ List.range' 262 39, 257 ∣ 2^t + 1 →
      t = 264 ∨ t = 280 ∨ t = 296 := by decide +kernel
  exact sieve a (List.mem_range'.mpr ⟨a-262, by omega, by omega⟩) hd

private theorem checkedPrime (p : ℕ) (hp : 2 ≤ p)
    (h : ∀ m ∈ List.range (Nat.sqrt p + 1), 2 ≤ m → ¬m ∣ p) : p.Prime :=
  Nat.prime_def_le_sqrt.mpr ⟨hp, fun m hm hle =>
    h m (List.mem_range.mpr (Nat.lt_succ_of_le hle)) hm⟩

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R2_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro a C hi R lo hyp
  obtain ⟨pr, disj, _, hc, he, _⟩ := hyp
  have hr : ∀ r ∈ R, Nat.Prime r := fun r h => (pr r h).1
  have nd : 257 ∣ 2^a + 1 := by rw [← hc]; exact dvd_mul_left _ _
  exfalso
  rcases possible a lo hi nd with rfl | rfl | rfl
  · have h := successorPrime (p := 97) (q := 7) hr hc he
      (by decide) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    exact Finset.disjoint_left.mp disj h (by decide)
  · have h := successorPrime (p := 4481) (q := 83) hr hc he
      (checkedPrime 4481 (by decide) (by decide +kernel)) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    exact Finset.disjoint_left.mp disj h (by decide)
  · have h := successorPrime (p := 80513) (q := 7) hr hc he
      (checkedPrime 80513 (by decide) (by decide +kernel)) (by decide) (by decide +kernel) (by decide) (by decide) (by decide)
    exact Finset.disjoint_left.mp disj h (by decide)
