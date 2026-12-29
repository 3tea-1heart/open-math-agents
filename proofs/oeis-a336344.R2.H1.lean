import OMAReductions.R_oeis_a336344_R2

-- Credit: @pankajarm. The statement is due to @JeremyDevs and the reduction
-- to @MacChan1203, using @chuyeow's terminal and prepend lemmas.
-- Source: https://oeis.org/A336344

section
open OMA.S_oeis_a336344 OMA.R_oeis_a336344_R2

/-- Numerator and denominator of the continued fraction with quotients `q + 1` (for `q` in
    the list) followed by the terminal quotient `z + 2`. -/
private def pairCF (z : ℕ) : List ℕ → ℕ × ℕ
  | [] => (z + 2, 1)
  | q :: qs => ((q + 1) * (pairCF z qs).1 + (pairCF z qs).2, (pairCF z qs).1)

private theorem certifyCF (z : ℕ) (qs : List ℕ) :
    0 < (pairCF z qs).2 ∧ (pairCF z qs).2 < (pairCF z qs).1 ∧
    Nat.gcd (pairCF z qs).1 (pairCF z qs).2 = 1 ∧
    cfLen (pairCF z qs).1 (pairCF z qs).2 = qs.length + 1 := by
  induction qs with
  | nil => exact terminal (z + 2) (by omega)
  | cons q qs ih => exact prepend _ q.succ_pos ih

/-- A chain `u` for `n / k` and a chain `v` for `n ^ 2 / k ^ 2` of twice the length give `k`. -/
private theorem fromChains {n : ℕ} (a b : ℕ) (u v : List ℕ)
    (h : (pairCF a u).1 = n ∧ pairCF b v = (n ^ 2, (pairCF a u).2 ^ 2) ∧
      v.length = 2 * u.length + 1 := by simp [pairCF] <;> ring_nf <;> simp) :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ Nat.gcd n k = 1 ∧ cfLen (n ^ 2) (k ^ 2) = 2 * cfLen n k := by
  obtain ⟨rfl, hs, hl⟩ := h
  have h1 := certifyCF a u
  have h2 := certifyCF b v
  rw [hs] at h2
  exact ⟨_, h1.1, h1.2.1.le, h1.2.2.1, by rw [h1.2.2.2, h2.2.2.2]; omega⟩

theorem OMA.solution : OMA.R_oeis_a336344_R2.H1 := by
  rintro n hn (_ | _ | _ | _ | _ | _ | _)
  · by_cases h : n = 126
    · subst n; exact fromChains 0 0 [1,0,1,6] [6,4,1,0,5,0,0,1,0]
    · obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+234 := ⟨n/108-2, by omega⟩
      exact fromChains 1 1 [0,0,0,12*t+24] [1,2,0,t,1,0,0,8,9*t+18]
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+80 := ⟨n/54-1, by omega⟩
    exact fromChains 0 25 [0,18*t+24,0] [0,9*t+11,0,0,1,1,t]
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+120 := ⟨n/54-2, by omega⟩
    exact fromChains 0 6 [1,0,6*t+11,0] [7,0,t,2,2,0,1,t,0]
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+90 := ⟨n/54-1, by omega⟩
    exact fromChains 0 1 [2,6*t+8,0] [8,t,0,0,1,1,9*t+13]
  · obtain ⟨t, rfl⟩ : ∃ t, n = 54*t+114 := ⟨n/54-2, by omega⟩
    exact fromChains 1 7 [2,6*t+11] [8,t+1,34,0,t]
  · by_cases h : n = 138
    · subst n; exact fromChains 5 16 [3,0,2] [21,0,0,0,3,1,0]
    · obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+246 := ⟨n/108-2, by omega⟩
      exact fromChains 0 0 [0,0,0,12*t+25,0] [1,2,0,t,0,0,34,1,t,0,2]
  · by_cases h : n = 102
    · subst n; exact fromChains 12 11 [2,0,0] [11,1,0,1,2,0,0]
    · obtain ⟨t, rfl⟩ : ∃ t, n = 108*t+210 := ⟨n/108-1, by omega⟩
      exact fromChains 0 0 [0,0,0,12*t+21,0] [1,2,0,t,4,0,2,5,t,0,2]

end
