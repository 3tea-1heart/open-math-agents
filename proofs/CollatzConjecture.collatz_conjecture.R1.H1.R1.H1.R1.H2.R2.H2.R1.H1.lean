import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2_H2_R1

/-!
Finite stopping-time verification for all n in [10000, 11000] with n mod 1024 in the survivor list.
-/

namespace OMA.Collatz10000

open CollatzConjecture

def step (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else 3 * x + 1

lemma step_eq (x : ℕ) : step x = collatzStep x := by
  unfold step collatzStep
  by_cases h : Even x
  · have hm : x % 2 = 0 := Nat.even_iff.mp h
    simp [h, hm]
  · have hm : x % 2 ≠ 0 := fun he => h (Nat.even_iff.mpr he)
    simp [h, hm]

def dropsAux (n : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < n)
  | f + 1, x => if x < n then true else dropsAux n f (step x)

lemma dropsAux_sound (n : ℕ) :
    ∀ f x, dropsAux n f x = true → ∃ t, step^[t] x < n
  | 0, x, h => ⟨0, by simpa [dropsAux] using h⟩
  | f + 1, x, h => by
    unfold dropsAux at h
    split at h
    · exact ⟨0, by simpa⟩
    · obtain ⟨t, ht⟩ := dropsAux_sound n f (step x) h
      exact ⟨t + 1, by simpa [Function.iterate_succ_apply] using ht⟩

def resList : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207,
   223, 231, 239, 251, 255, 283, 303, 319, 327, 359, 383, 411, 415, 447, 463, 479,
   487, 495, 511, 539, 543, 559, 603, 615, 623, 639, 667, 671, 679, 703, 719, 743,
   751, 763, 767, 795, 799, 831, 839, 859, 871, 879, 895, 927, 935, 959, 991, 1007,
   1019, 1023]

def checkOne (q r : ℕ) : Bool :=
  let n := 1024 * q + r
  if 10000 ≤ n ∧ n ≤ 11000 then dropsAux n 180 n else true

lemma checkList_ok :
    resList.all (fun r => checkOne 9 r && checkOne 10 r) = true := by
  decide

lemma drops_of_mem {n : ℕ} (hlo : 10000 ≤ n) (hhi : n ≤ 11000) (hmem : n % 1024 ∈ resList) :
    dropsAux n 180 n = true := by
  have hall := List.all_eq_true.mp checkList_ok (n % 1024) hmem
  rw [Bool.and_eq_true] at hall
  have hq : n / 1024 = 9 ∨ n / 1024 = 10 := by omega
  have hdiv : 1024 * (n / 1024) + n % 1024 = n := Nat.div_add_mod n 1024
  rcases hq with h9 | h10
  · have hn : 1024 * 9 + n % 1024 = n := by omega
    have h1 := hall.1
    unfold checkOne at h1
    rw [hn] at h1
    simpa [hlo, hhi] using h1
  · have hn : 1024 * 10 + n % 1024 = n := by omega
    have h2 := hall.2
    unfold checkOne at h2
    rw [hn] at h2
    simpa [hlo, hhi] using h2

lemma step_iter_eq (t n : ℕ) : step^[t] n = collatzStep^[t] n := by
  induction t generalizing n with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply, step_eq, ih]

end OMA.Collatz10000

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro n hlo hhi hmem hmin _ _ _
  have hd := OMA.Collatz10000.drops_of_mem hlo hhi hmem
  obtain ⟨t, ht⟩ := OMA.Collatz10000.dropsAux_sound n 180 n hd
  rw [OMA.Collatz10000.step_iter_eq] at ht
  exact absurd (hmin t) (not_le_of_gt ht)
