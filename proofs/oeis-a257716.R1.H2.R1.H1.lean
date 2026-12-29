import OMAReductions.R_oeis_a257716_R1_H2_R1

open OMA.S_oeis_a257716

private lemma build_suffix (r a b : ℕ) :
    ∀ n : ℕ, ∃ pref : List ℕ, build r a b n = pref ++ [b, a]
  | 0 => ⟨[], rfl⟩
  | n + 1 => by
    obtain ⟨pref, hpref⟩ := build_suffix r a b n
    unfold build
    rw [hpref]
    cases pref with
    | nil =>
      exact ⟨[_], rfl⟩
    | cons u rest =>
      cases rest with
      | nil =>
        exact ⟨[_, u], rfl⟩
      | cons v tail =>
        exact ⟨_ :: u :: v :: tail, rfl⟩

private lemma term_one (r a b : ℕ) : term r a b 1 = a := by
  obtain ⟨pref, hpref⟩ := build_suffix r a b 1
  unfold term
  rw [hpref, List.reverse_append]
  rfl

private lemma term_two (r a b : ℕ) : term r a b 2 = b := by
  obtain ⟨pref, hpref⟩ := build_suffix r a b 2
  unfold term
  rw [hpref, List.reverse_append]
  rfl

theorem OMA.solution : OMA.R_oeis_a257716_R1_H2_R1.H1 := by
  have hA1 : A 1 = 3 := term_one 0 3 7
  have hA2 : A 2 = 7 := term_two 0 3 7
  have hB1 : B 1 = 5 := term_one 1 5 11
  have hB2 : B 2 = 11 := term_two 1 5 11
  refine ⟨hA1, hA2, hB1, hB2, fun n hn1 hn2 => ?_⟩
  have h12 : n = 1 ∨ n = 2 := by omega
  rcases h12 with rfl | rfl
  · rw [hA1, hB1]; norm_num
  · rw [hA2, hB2]; norm_num
