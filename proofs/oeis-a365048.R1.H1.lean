import OMAReductions.R_oeis_a365048_R1

open OMA.S_oeis_a365048

private lemma nextPrime_eq {m p₀ : ℕ} (hp₀ : p₀.Prime ∧ m ≤ p₀)
    (hno : ∀ q : ℕ, m ≤ q → q < p₀ → ¬ q.Prime) : nextPrime m = p₀ := by
  unfold nextPrime
  apply le_antisymm (Nat.sInf_le hp₀)
  refine le_csInf ⟨p₀, hp₀⟩ (fun q ⟨hq, hge⟩ => ?_)
  by_contra hlt
  exact hno q hge (by omega) hq

private lemma prevPrime_eq {m q₀ : ℕ} (hq₀ : q₀.Prime ∧ q₀ ≤ m)
    (hno : ∀ q : ℕ, q₀ < q → q ≤ m → ¬ q.Prime) : prevPrime m = q₀ := by
  unfold prevPrime
  apply le_antisymm
  · refine csSup_le ⟨q₀, hq₀⟩ (fun q ⟨hq, hle⟩ => ?_)
    by_contra hgt
    exact hno q (by omega) hle hq
  · exact le_csSup ⟨m, fun q hq => hq.2⟩ hq₀

private lemma step7_eq : step 7 = 3 := by
  unfold step
  rw [if_neg (by decide)]
  change prevPrime 4 = 3
  refine prevPrime_eq ⟨by norm_num, by omega⟩ (fun q h1 h2 => ?_)
  have hq4 : q = 4 := by omega
  subst hq4; norm_num

private lemma step5_eq : step 5 = 7 := by
  unfold step
  rw [if_pos (by decide)]
  change nextPrime 7 = 7
  exact nextPrime_eq ⟨by norm_num, le_rfl⟩ (fun q h1 h2 => by omega)

private lemma step13_eq : step 13 = 7 := by
  unfold step
  rw [if_neg (by decide)]
  change prevPrime 7 = 7
  exact prevPrime_eq ⟨by norm_num, le_rfl⟩ (fun q h1 h2 => by omega)

theorem OMA.solution : OMA.R_oeis_a365048_R1.H1 := by
  intro p hp hne2 hcase
  have hp2 : 2 ≤ p := hp.two_le
  have hc : p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 ∨ p = 10 ∨ p = 13 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · norm_num at hp
  · refine ⟨2, ?_⟩
    simp [Function.iterate_succ_apply, step5_eq, step7_eq]
  · norm_num at hp
  · exact ⟨1, step7_eq⟩
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · refine ⟨2, ?_⟩
    simp [Function.iterate_succ_apply, step13_eq, step7_eq]
