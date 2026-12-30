import OMAReductions.R_mse_4549942_R1

-- Credit: @GusEllerm

namespace OMA.P_mse_4549942_R1_H1

open Finset OMA.S_mse_4549942

private lemma proof_body :
    ∀ n : ℕ, 2 ≤ n → 1 < kummer n ∧
      ∀ q : ℕ, q.Prime → q ∣ kummer n → Nat.nth Nat.Prime (n - 1) < q := by
  intro n hn
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hprime : ∀ i, (Nat.nth Nat.Prime i).Prime := fun i =>
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
  let P := ∏ i ∈ range n, Nat.nth Nat.Prime i
  have hP_ge : 6 ≤ P := by
    have h0 : 0 ∈ range n := mem_range.mpr (by omega)
    have h1 : 1 ∈ range n := mem_range.mpr (by omega)
    have hsub : ({0, 1} : Finset ℕ) ⊆ range n := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have hp0 : 2 ≤ Nat.nth Nat.Prime 0 := (hprime 0).two_le
    have hp1 : 3 ≤ Nat.nth Nat.Prime 1 := by
      have := hmono (show (0 : ℕ) < 1 by decide)
      omega
    have hprod2 : 6 ≤ ∏ i ∈ ({0, 1} : Finset ℕ), Nat.nth Nat.Prime i := by
      rw [prod_pair (by decide : (0 : ℕ) ≠ 1)]
      nlinarith
    have hpos : ∀ i ∈ range n, 1 ≤ Nat.nth Nat.Prime i := fun i _ => (hprime i).one_le
    calc 6 ≤ ∏ i ∈ ({0, 1} : Finset ℕ), Nat.nth Nat.Prime i := hprod2
      _ ≤ ∏ i ∈ range n, Nat.nth Nat.Prime i := by
        rw [← prod_sdiff hsub]
        have hrest : 1 ≤ ∏ i ∈ range n \ {0, 1}, Nat.nth Nat.Prime i :=
          one_le_prod' fun i hi => hpos i (mem_sdiff.mp hi).1
        nlinarith
  have hk_gt : 1 < kummer n := by
    change 1 < P - 1
    omega
  refine ⟨hk_gt, fun q hq hqdvd => ?_⟩
  by_contra hle
  push Not at hle
  let i := Nat.count Nat.Prime q
  have hqi : Nat.nth Nat.Prime i = q := Nat.nth_count hq
  have hi_le : i ≤ n - 1 := by
    by_contra hgt
    push Not at hgt
    have := hmono hgt
    omega
  have hi_mem : i ∈ range n := mem_range.mpr (by omega)
  have hqP : q ∣ P := by
    rw [← hqi]
    exact dvd_prod_of_mem (Nat.nth Nat.Prime) hi_mem
  have hq1 : q ∣ 1 := by
    have hsub_eq : P - (P - 1) = 1 := by omega
    rw [← hsub_eq]
    exact Nat.dvd_sub hqP hqdvd
  exact hq.not_dvd_one hq1

end OMA.P_mse_4549942_R1_H1

theorem OMA.solution : OMA.R_mse_4549942_R1.H1 :=
  OMA.P_mse_4549942_R1_H1.proof_body
