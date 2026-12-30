import OMAReductions.R_mo_368866_R3
import Mathlib

namespace OMA.R_mo_368866_R3_H2_R1

open OMA.R_mo_368866_R3

-- The four-block bound comes from the parent. At exponent zero use two blocks.
private theorem exact_square {p z : ℕ} (hz : 21 < z) (hp : p.Prime) (hs : 2*p ≤ z) :
    (p ^ ((z / 4).factorial.factorization p + 1)) ^ 2 ∣ z.factorial := by
  let v := (z / 4).factorial.factorization p
  change (p ^ (v+1)) ^ 2 ∣ z.factorial
  by_cases h : v = 0
  · rw [h, zero_add, pow_one]
    have hpp : p ∣ p.factorial := hp.dvd_factorial.mpr (le_refl p)
    refine (pow_dvd_pow_of_dvd hpp 2).trans (dvd_trans ?_ (Nat.factorial_dvd_factorial hs))
    refine ⟨(2*p).choose p, ?_⟩
    rw [two_mul, sq, mul_comm _ ((p+p).choose p), ← mul_assoc,
      Nat.add_choose_mul_factorial_mul_factorial]
  have hm : p ^ v ∣ (z / 4).factorial := Nat.ordProj_dvd _ _
  have ht := (pow_dvd_pow_of_dvd hm 4).trans
    ((dvd_mul_left _ 4).trans (four_blocks (z := z) (by omega)))
  rw [← pow_mul] at ht ⊢
  exact (pow_dvd_pow _ (by omega)).trans ht

/-- The entire cube base cancels, leaving a shifted square. -/
def H1 : Prop := ∀ z y t : ℕ, 21 < z → 0 < y → ¬ y ∣ (z / 4).factorial →
    y ^ 2 ∣ z.factorial → t ^ 2 + y ≠ z.factorial / y ^ 2

/-- All powers of one prime have been removed from the square coordinate.
The remaining factorial quotient is a unit square modulo q^(k+3). -/
def H2 : Prop := ∀ z q k A B : ℕ, 21 < z → q.Prime → 0 < k → 0 < B →
    ¬ q ∣ A → (∀ r : ℕ, r.Prime → r ∣ B → r ≤ z) →
    (q ^ k) ^ 2 ∣ z.factorial → ¬ q ∣ z.factorial / (q ^ k) ^ 2 →
    A ^ 2 + q ^ (k+3) * B ^ 3 ≠ z.factorial / (q ^ k) ^ 2

theorem main : H1 → H2 → OMA.R_mo_368866_R3.H2 := by
  intro full partialCase z p a b hz hp hs hb smooth
  let d := p ^ ((z / 4).factorial.factorization p + 1)
  change a ^ 2 + d * b ^ 3 ≠ z.factorial / d ^ 2
  intro he
  let x := d*a
  let y := d*b
  have hy : 0 < y := Nat.mul_pos (pow_pos hp.pos _) hb
  have eq : x ^ 2 + y ^ 3 = z.factorial := by
    calc
      _ = (a ^ 2 + d * b ^ 3) * d ^ 2 := by dsimp [x,y]; ring
      _ = _ := by rw [he, Nat.div_mul_cancel (exact_square hz hp hs)]
  by_cases h : y ∣ x
  · obtain ⟨t, ht⟩ := h
    have e : z.factorial = (t ^ 2 + y) * y ^ 2 := by rw [← eq, ht]; ring
    apply full z y t hz hy (factorial_exclusion (by omega) eq) (by rw [e]; exact dvd_mul_left _ _)
    rw [e, Nat.mul_div_cancel _ (pow_pos hy 2)]
  have nx : x ≠ 0 := fun e => h (e.symm ▸ dvd_zero y)
  rw [Nat.dvd_iff_prime_pow_dvd_dvd] at h
  push Not at h
  obtain ⟨q, j, hq, hj, bad⟩ := h
  let k := x.factorization q
  rw [hq.pow_dvd_iff_le_factorization nx] at bad
  have hky : q ^ (k+1) ∣ y := (pow_dvd_pow q (show k+1 ≤ j by unfold k; omega)).trans hj
  have sy : ∀ r : ℕ, r.Prime → r ∣ y → r ≤ z := by
    intro r hr hrY
    change r ∣ p ^ ((z / 4).factorial.factorization p + 1) * b at hrY
    rcases hr.dvd_mul.mp hrY with rd | rb
    · have rp : r ∣ p := hr.dvd_of_dvd_pow rd
      exact (Nat.le_of_dvd hp.pos rp).trans (by omega)
    · exact smooth r hr rb
  have qy := (dvd_pow_self q (Nat.succ_ne_zero k)).trans hky
  have qeq : q ∣ x ^ 2 + y ^ 3 := eq.symm ▸ hq.dvd_factorial.mpr (sy q hq qy)
  have qx := hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left (dvd_pow qy (by decide : 3 ≠ 0))).mpr qeq)
  have hk : 0 < k := (hq.pow_dvd_iff_le_factorization nx).mp (by simpa using qx : q ^ 1 ∣ x)
  obtain ⟨A, ha⟩ := (show q ^ k ∣ x from Nat.ordProj_dvd _ _)
  obtain ⟨B, hB⟩ := hky
  have posB : 0 < B := Nat.pos_of_ne_zero fun e => by rw [hB,e,mul_zero] at hy; omega
  have unitA : ¬ q ∣ A := by
    intro qa
    have next : q ^ (k+1) ∣ x := by rw [ha, pow_succ]; exact mul_dvd_mul_left _ qa
    have hle : k+1 ≤ k := (hq.pow_dvd_iff_le_factorization nx).mp next
    omega
  have fact : z.factorial = (A ^ 2 + q ^ (k+3) * B ^ 3) * (q ^ k) ^ 2 := by
    rw [← eq, ha, hB, pow_succ q k, pow_add q k 3]
    ring
  have reduced : A ^ 2 + q ^ (k+3) * B ^ 3 = z.factorial / (q ^ k) ^ 2 := by
    rw [fact, Nat.mul_div_cancel _ (pow_pos (pow_pos hq.pos _) 2)]
  refine partialCase z q k A B hz hq hk posB unitA
    (fun r hr rb => sy r hr (by rw [hB]; exact dvd_mul_of_dvd_right rb _))
    (by rw [fact]; exact dvd_mul_left _ _) ?_ reduced
  rw [← reduced]
  intro hd
  have qt : q ∣ q ^ (k+3) * B ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  exact unitA (hq.dvd_of_dvd_pow ((Nat.dvd_add_iff_left qt).mpr hd))

end OMA.R_mo_368866_R3_H2_R1
