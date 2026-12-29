import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1_H2_R1

-- Step Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1.H2.R1
-- Credit: @benfavre
-- H1 := ∀ n k : ℕ, 300 < n → n ≤ 600 → 8 ≤ k → k ≤ Nat.log 2 n → 256 ≤ n → 4 ≤ Nat.primeCounting k →     n ≤ (Finset.Ico 1 k).lcm id →     (∃ j : Fin k, (n + j) ∣ (Finset.Ico 1 k).lcm id) →     (∀ i : Fin k, (n + i).Composite) →     (Finset.univ.filter (fun j : Fin k => (n + j) ∈ Nat.smoothNumbers (k + 1))).card ≤       Nat.primeCounting k

private lemma no_prime_in_range {n k : ℕ} (hcomp : ∀ i : Fin k, (n + (i : ℕ)).Composite)
    (p : ℕ) (hp : p.Prime) (hlo : n ≤ p) (hhi : p < n + k) : False := by
  let j : Fin k := ⟨p - n, by omega⟩
  have he : n + (j : ℕ) = p := by change n + (p - n) = p; omega
  exact (hcomp j).2 (he ▸ hp)

theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n k hlo hhi hk8 hlogk _ _ _ hdiv hcomp
  exfalso
  have hlog_le : Nat.log 2 n ≤ Nat.log 2 600 := Nat.log_mono_right hhi
  have hlog600 : Nat.log 2 600 = 9 := by decide
  have hk_cases : k = 8 ∨ k = 9 := by omega
  rcases hk_cases with rfl | rfl
  · have hlcm : (Finset.Ico 1 8).lcm id = 420 := by decide
    obtain ⟨j, hd⟩ := hdiv
    rw [hlcm] at hd
    have hj : (j : ℕ) < 8 := j.isLt
    obtain ⟨m, hm⟩ := hd
    have h420 : n + (j : ℕ) = 420 := by
      rcases m with _ | _ | m <;> nlinarith
    by_cases hn419 : n ≤ 419
    · exact no_prime_in_range hcomp 419 (by norm_num) (by omega) (by omega)
    · exact no_prime_in_range hcomp 421 (by norm_num) (by omega) (by omega)
  · have h512 : 2 ^ 9 ≤ n :=
      (Nat.le_log_iff_pow_le (by omega) (by omega)).mp hlogk
    have hlcm : (Finset.Ico 1 9).lcm id = 840 := by decide
    obtain ⟨j, hd⟩ := hdiv
    rw [hlcm] at hd
    have hj : (j : ℕ) < 9 := j.isLt
    obtain ⟨m, hm⟩ := hd
    rcases m with _ | _ | m <;> nlinarith

