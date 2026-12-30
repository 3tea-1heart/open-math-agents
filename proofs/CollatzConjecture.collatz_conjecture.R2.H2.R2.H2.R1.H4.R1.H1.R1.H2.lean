import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1

open CollatzConjecture

private lemma collatz_1023 :
    27 * 29 ≤ 44 * ((Finset.range 29).filter (fun i => collatzStep^[i] 1023 % 2 = 0)).card := by
  decide

private lemma collatz_1255 :
    27 * 32 ≤ 44 * ((Finset.range 32).filter (fun i => collatzStep^[i] 1255 % 2 = 0)).card := by
  decide

private lemma collatz_1263 :
    27 * 42 ≤ 44 * ((Finset.range 42).filter (fun i => collatzStep^[i] 1263 % 2 = 0)).card := by
  decide

private lemma collatz_1275 :
    27 * 24 ≤ 44 * ((Finset.range 24).filter (fun i => collatzStep^[i] 1275 % 2 = 0)).card := by
  decide

private lemma collatz_1279 :
    27 * 37 ≤ 44 * ((Finset.range 37).filter (fun i => collatzStep^[i] 1279 % 2 = 0)).card := by
  decide

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R2_H2_R1_H4_R1_H1_R1.H2 := by
  intro n _ hlo hhi hmem _ h3
  have hcases : n = 1023 ∨ n = 1255 ∨ n = 1263 ∨ n = 1275 ∨ n = 1279 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · exact ⟨29, by omega, collatz_1023⟩
  · exact ⟨32, by omega, collatz_1255⟩
  · exact ⟨42, by omega, collatz_1263⟩
  · exact ⟨24, by omega, collatz_1275⟩
  · exact ⟨37, by omega, collatz_1279⟩
