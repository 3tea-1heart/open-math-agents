import OMAReductions.R_mo_250504_R1

namespace OMA.R_mo_250504_R1_H1_R1

open Finset

/-- Initial integers `12 ≤ n ≤ 14`: `12 = 3 + 9`, `13` is prime, and `14 = 3 + 11` with `3 ≤ √n`. -/
def H1 : Prop :=
  ∀ n : ℕ, 12 ≤ n → n ≤ 14 → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p ≤ n.sqrt → ¬OMA.S_mo_250504.IsPalindrome (n - p)) →
    let A := (Finset.range (n - 1)).filter
      (fun q => (Nat.digits 10 q).reverse = Nat.digits 10 q);
    let S := (Finset.range (n.sqrt + 1)).filter Nat.Prime;
    -(99 / 100 : ℝ) * (A.card : ℝ) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤
      ∑ J ∈ S.powerset, (-1 : ℝ)^J.card *
        (((A.filter fun q => ∀ p ∈ J, p ∣ n - q).card : ℝ) -
          (A.card : ℝ) * ∏ p ∈ J, (p : ℝ)⁻¹)

/-- Remaining integers `15 ≤ n`. -/
def H2 : Prop :=
  ∀ n : ℕ, 15 ≤ n → ¬n.Prime →
    (∀ p : ℕ, p.Prime → p ≤ n.sqrt → ¬OMA.S_mo_250504.IsPalindrome (n - p)) →
    let A := (Finset.range (n - 1)).filter
      (fun q => (Nat.digits 10 q).reverse = Nat.digits 10 q);
    let S := (Finset.range (n.sqrt + 1)).filter Nat.Prime;
    -(99 / 100 : ℝ) * (A.card : ℝ) * (∏ p ∈ S, (1 - (p : ℝ)⁻¹)) ≤
      ∑ J ∈ S.powerset, (-1 : ℝ)^J.card *
        (((A.filter fun q => ∀ p ∈ J, p ∣ n - q).card : ℝ) -
          (A.card : ℝ) * ∏ p ∈ J, (p : ℝ)⁻¹)

theorem main : H1 → H2 → OMA.R_mo_250504_R1.H1 := by
  intro h1 h2 n h12 hnp hno
  by_cases hle : n ≤ 14
  · exact h1 n h12 hle hnp hno
  · exact h2 n (by omega) hnp hno

end OMA.R_mo_250504_R1_H1_R1
