import OMAReductions.R_mse_5094186_R1
import Mathlib

namespace OMA.P_mse_5094186_R1_H2

noncomputable def g (n : ℕ) : ℕ := Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n

lemma mono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime

lemma unbounded (B : ℕ) : ∃ n, B < g n := by
  by_contra h
  push_neg at h
  classical
  have hNpos : 0 < (B + 2).factorial := Nat.factorial_pos _
  have hex : ∃ k, (B + 2).factorial + 2 ≤ Nat.nth Nat.Prime k :=
    ⟨(B + 2).factorial + 2, mono.id_le _⟩
  obtain ⟨k, hk, hmin⟩ : ∃ k, (B + 2).factorial + 2 ≤ Nat.nth Nat.Prime k ∧
      ∀ m < k, ¬ (B + 2).factorial + 2 ≤ Nat.nth Nat.Prime m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hk0 : k ≠ 0 := by
    intro h0
    subst h0
    rw [Nat.nth_prime_zero_eq_two] at hk
    omega
  have hlt := hmin (k - 1) (by omega)
  have hg := h (k - 1)
  have hk1 : k - 1 + 1 = k := by omega
  simp only [g, hk1] at hg
  have hp : (Nat.nth Nat.Prime k).Prime := Nat.prime_nth_prime k
  obtain ⟨j, hj⟩ : ∃ j, Nat.nth Nat.Prime k = (B + 2).factorial + j :=
    ⟨Nat.nth Nat.Prime k - (B + 2).factorial, by omega⟩
  have hj2 : 2 ≤ j := by omega
  have hjB : j ≤ B + 2 := by omega
  have hdvdN : j ∣ (B + 2).factorial := Nat.dvd_factorial (by omega) hjB
  have hdvd : j ∣ Nat.nth Nat.Prime k := by
    rw [hj]; exact Nat.dvd_add hdvdN dvd_rfl
  rcases (Nat.dvd_prime hp).1 hdvd with h1 | h1 <;> omega

end OMA.P_mse_5094186_R1_H2

open OMA.P_mse_5094186_R1_H2 in
-- Target step: mse-5094186.R1.H2 (OMA.R_mse_5094186_R1.H2)
theorem OMA.solution : OMA.R_mse_5094186_R1.H2 := by
  unfold OMA.R_mse_5094186_R1.H2
  simp only [OMA.S_mse_5094186.IsRecord, OMA.S_mse_5094186.recordSize, OMA.S_mse_5094186.primeGap]
  show {n : ℕ | ∀ m < n, g m < g n}.Infinite
  apply Set.infinite_of_forall_exists_gt
  intro a
  classical
  obtain ⟨K, hK⟩ : ∃ K, ∀ m ≤ a, g m ≤ K :=
    ⟨(Finset.range (a + 1)).sup g, fun m hm => Finset.le_sup (f := g) (Finset.mem_range.2 (by omega))⟩
  have hex := unbounded K
  obtain ⟨n, hn, hmin⟩ : ∃ n, K < g n ∧ ∀ m < n, ¬ K < g m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  refine ⟨n, ?_, ?_⟩
  · show ∀ m < n, g m < g n
    intro m hm
    have := hmin m hm
    omega
  · by_contra hle
    push_neg at hle
    have := hK n hle
    omega
