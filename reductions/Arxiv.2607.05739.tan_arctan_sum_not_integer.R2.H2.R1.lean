import OMAReductions.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2

namespace OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1

open Arxiv.«2607.05739» Finset

def H1 : Prop :=
  ∀ j : ℕ, 32≤j →
    let N := 4^j
    let C := (Ico N (4*N)).filter (fun n : ℕ => 8*(n:ℤ)*|A n| ≤ |B n|)
    ∀ hC : C.Nonempty,
      let n := C.max' hC
      A n = 0 →
      ∀ m : ℤ, 2^(n/8) ≤ m.natAbs →
        (∀ (p e d : ℕ) (u : ℤ), p.Prime → 0<d → (p:ℤ)^(e+d) ∣ 1+u^2 →
          (p:ℤ)^(e+d) ∣ (∏ k ∈ Icc 1 n, (1+u*(k:ℤ))) →
          (¬ (p:ℤ)^(e+1) ∣ (∏ k ∈ Icc 1 n, (1-u*(k:ℤ)))) → (p:ℤ)^d ∣ m-u) →
        B n ≠ A n*m

def H2 : Prop :=
  ∀ j : ℕ, 32≤j →
    let N := 4^j
    let C := (Ico N (4*N)).filter (fun n : ℕ => 8*(n:ℤ)*|A n| ≤ |B n|)
    ∀ hC : C.Nonempty,
      let n := C.max' hC
      A n ≠ 0 →
      ∀ m : ℤ, 2^(n/8) ≤ m.natAbs →
        (∀ (p e d : ℕ) (u : ℤ), p.Prime → 0<d → (p:ℤ)^(e+d) ∣ 1+u^2 →
          (p:ℤ)^(e+d) ∣ (∏ k ∈ Icc 1 n, (1+u*(k:ℤ))) →
          (¬ (p:ℤ)^(e+1) ∣ (∏ k ∈ Icc 1 n, (1-u*(k:ℤ)))) → (p:ℤ)^d ∣ m-u) →
        B n ≠ A n*m

theorem main :
    H1 → H2 → OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2.H2 := by
  intro h1 h2 j hj
  dsimp only
  intro hC
  by_cases hA :
      A (((Ico (4^j) (4 * 4^j)).filter (fun n : ℕ => 8*(n:ℤ)*|A n| ≤ |B n|)).max' hC) = 0
  · exact h1 j hj hC hA
  · exact h2 j hj hC hA

end OMA.R_Arxiv_2607_05739_tan_arctan_sum_not_integer_R2_H2_R1
