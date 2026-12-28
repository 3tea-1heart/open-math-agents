import OMAReductions.R_mse_3206134_R1_H1_R1_H2_R1

/-!
For six to nine odd terms, the unique multiple of five lies in every
five-term window. With nine terms it must be the middle term.
After dividing that term by five, the residues modulo twenty give
the first two digits required of a palindromic product.

Source: https://math.stackexchange.com/questions/3206134
Uses five_hit, two_terms and leading_two from bigdegenenergy's reduction.
-/

namespace OMA.R_mse_3206134_R1_H1_R1_H2_R1_H1_R1

open Finset OMA.S_mse_3206134 OMA.R_mse_3206134_R1_H1_R1

def H1 : Prop :=
  ∀ n a d j : ℕ, 6 ≤ n → n ≤ 8 → n ≤ j + 5 → j < 5 →
    1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → d % 5 ≠ 0 →
    5 ∣ a + j * d → ¬ 25 ∣ a + j * d →
    let P := ∏ i ∈ range n, (a + i * d)
    let q := ((a + j * d) / 5 % 20 * ∏ i ∈ (range n).erase j, (a + i * d) % 20) % 20
    (Even (Nat.digits 10 P).length → ∃ i < n, 11 ∣ a + i * d) →
    (∃ k, (50 + q / 2) * 10 ^ k ≤ P ∧ P < (51 + q / 2) * 10 ^ k) →
    ¬ IsPalindrome P

def H2 : Prop :=
  ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a % 2 = 1 → d % 2 = 0 → d % 5 ≠ 0 →
    5 ∣ a + 4 * d → ¬ 25 ∣ a + 4 * d →
    let P := ∏ i ∈ range 9, (a + i * d)
    let q := ((a + 4 * d) / 5 % 20 * ∏ i ∈ (range 9).erase 4, (a + i * d) % 20) % 20
    (Even (Nat.digits 10 P).length → ∃ i < 9, 11 ∣ a + i * d) →
    (∃ k, (50 + q / 2) * 10 ^ k ≤ P ∧ P < (51 + q / 2) * 10 ^ k) →
    ¬ IsPalindrome P

theorem window {n a d : ℕ} (hn : 6 ≤ n) (hd : d % 5 ≠ 0)
    (h25 : ¬ 25 ∣ ∏ i ∈ range n, (a + i * d)) :
    ∃ j, n ≤ j + 5 ∧ j < 5 ∧ 5 ∣ a + j * d ∧ ¬ 25 ∣ a + j * d := by
  obtain ⟨j, hj, hj5⟩ := five_hit a d hd
  have hjn : j < n := by omega
  refine ⟨j, ?_, hj, hj5, fun h => h25 (h.trans
    (dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr hjn)))⟩
  by_contra! h
  apply h25
  apply two_terms (by omega : j ≠ j + 5) hjn h hj5
  rw [add_mul, ← add_assoc]
  exact dvd_add hj5 (dvd_mul_right 5 d)

theorem product_mod (s : Finset ℕ) (f : ℕ → ℕ) :
    (∏ i ∈ s, f i) % 20 = (∏ i ∈ s, f i % 20) % 20 := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi, Nat.mul_mod, ih]
    simpa only [Nat.mod_mod] using (Nat.mul_mod (f i % 20) (∏ i ∈ s, f i % 20) 20).symm

theorem prefix_test {n a d j : ℕ} (hj : j < n) (hj5 : 5 ∣ a + j * d)
    (h10 : (∏ i ∈ range n, (a + i * d)) % 10 = 5)
    (hsize : 10 ≤ ∏ i ∈ range n, (a + i * d))
    (hpal : IsPalindrome (∏ i ∈ range n, (a + i * d))) :
    let P := ∏ i ∈ range n, (a + i * d)
    let q := ((a + j * d) / 5 % 20 * ∏ i ∈ (range n).erase j, (a + i * d) % 20) % 20
    ∃ k, (50 + q / 2) * 10 ^ k ≤ P ∧ P < (51 + q / 2) * 10 ^ k := by
  let t := (a + j * d) / 5
  let s := (range n).erase j
  have hprod : (∏ i ∈ range n, (a + i * d)) = 5 * (t * ∏ i ∈ s, (a + i * d)) := by
    rw [← mul_assoc, show 5 * t = a + j * d from Nat.mul_div_cancel' hj5]
    exact (mul_prod_erase _ (fun i => a + i * d) (mem_range.mpr hj)).symm
  have he : (t * ∏ i ∈ s, (a + i * d)) % 20 =
      (t % 20 * ∏ i ∈ s, (a + i * d) % 20) % 20 := by
    rw [Nat.mul_mod, product_mod s (fun i => a + i * d)]
    simpa only [Nat.mod_mod] using
      (Nat.mul_mod (t % 20) (∏ i ∈ s, (a + i * d) % 20) 20).symm
  have ht : (∏ i ∈ range n, (a + i * d)) / 10 % 10 =
      (t % 20 * ∏ i ∈ s, (a + i * d) % 20) % 20 / 2 := by
    rw [← he, hprod]
    omega
  obtain ⟨k, hlo, hhi⟩ := leading_two hsize hpal
  rw [h10, ht, show 10 * 5 = 50 by rfl] at hlo hhi
  rw [show ∀ x : ℕ, 50 + x + 1 = 51 + x by intro x; omega] at hhi
  exact ⟨k, hlo, hhi⟩

theorem main : H1 → H2 → OMA.R_mse_3206134_R1_H1_R1_H2_R1.H1 := by
  intro short nine n a d _ hn hn9 ha hd ha2 hd2 hd5 h10 h25 _ h11 hpal
  obtain ⟨j, hjn, hj, hj5, hj25⟩ := window hn hd5 h25
  have hsize : 10 ≤ ∏ i ∈ range n, (a + i * d) := by
    have hs := dvd_prod_of_mem (fun i => a + i * d) (mem_range.mpr (by omega : 5 < n))
    have := Nat.le_of_dvd (by omega : 0 < ∏ i ∈ range n, (a + i * d)) hs
    omega
  have hp := prefix_test (by omega : j < n) hj5 h10 hsize hpal
  rw [min_eq_left (by omega : n ≤ 11)] at h11
  by_cases h : n ≤ 8
  · exact short n a d j hn h hjn hj ha hd ha2 hd2 hd5 hj5 hj25 h11 hp hpal
  · have hn' : n = 9 := by omega
    have hj' : j = 4 := by omega
    subst n
    subst j
    exact nine a d ha hd ha2 hd2 hd5 hj5 hj25 h11 hp hpal

end OMA.R_mse_3206134_R1_H1_R1_H2_R1_H1_R1
