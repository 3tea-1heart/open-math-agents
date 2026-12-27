import OMAStatements.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

namespace OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

private lemma senteWins_iff_not_goteAvoidsLoss (G : FiniteGame) :
    ∀ (n : Nat) (s : G.State) (turn : Bool),
      SenteWins G n s turn ↔ ¬ GoteAvoidsLoss G n s turn
  | 0, s, _ => by
      simp [SenteWins, GoteAvoidsLoss]
  | n + 1, s, turn => by
      simp only [SenteWins, GoteAvoidsLoss]
      cases G.terminal s with
      | some o => simp
      | none =>
          cases turn with
          | true =>
              simp only [↓reduceIte, not_forall, exists_prop]
              exact exists_congr fun s' =>
                and_congr_right fun _ => senteWins_iff_not_goteAvoidsLoss G n s' false
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, not_exists, not_and]
              exact forall_congr' fun s' =>
                imp_congr_right fun _ => senteWins_iff_not_goteAvoidsLoss G n s' true

private lemma goteWins_iff_not_senteAvoidsLoss (G : FiniteGame) :
    ∀ (n : Nat) (s : G.State) (turn : Bool),
      GoteWins G n s turn ↔ ¬ SenteAvoidsLoss G n s turn
  | 0, s, _ => by
      simp [GoteWins, SenteAvoidsLoss]
  | n + 1, s, turn => by
      simp only [GoteWins, SenteAvoidsLoss]
      cases G.terminal s with
      | some o => simp
      | none =>
          cases turn with
          | true =>
              simp only [↓reduceIte, not_exists, not_and]
              exact forall_congr' fun s' =>
                imp_congr_right fun _ => goteWins_iff_not_senteAvoidsLoss G n s' false
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, not_forall, exists_prop]
              exact exists_congr fun s' =>
                and_congr_right fun _ => goteWins_iff_not_senteAvoidsLoss G n s' true

private lemma senteWins_implies_senteAvoidsLoss (G : FiniteGame) :
    ∀ (n : Nat) (s : G.State) (turn : Bool),
      SenteWins G n s turn → SenteAvoidsLoss G n s turn
  | 0, s, _, h => by
      simp only [SenteWins, SenteAvoidsLoss] at h ⊢
      rw [h]; decide
  | n + 1, s, turn, h => by
      simp only [SenteWins, SenteAvoidsLoss] at h ⊢
      cases ht : G.terminal s with
      | some o =>
          rw [ht] at h; dsimp at h ⊢; subst h; decide
      | none =>
          rw [ht] at h
          cases turn with
          | true =>
              simp only [↓reduceIte] at h ⊢
              rcases h with ⟨s', hmem, hw⟩
              exact ⟨s', hmem, senteWins_implies_senteAvoidsLoss G n s' false hw⟩
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              intro s' hmem
              exact senteWins_implies_senteAvoidsLoss G n s' true (h s' hmem)

private lemma totalScore_eq (ps : List NonKingPiece) :
    totalScore ps = 4 * majorCount ps + ps.length := by
  induction ps with
  | nil => simp [totalScore, majorCount]
  | cons p rest ih =>
      cases p <;> simp [totalScore, majorCount, pieceScore] at ih ⊢ <;> omega

end OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036

theorem OMA.solution : type_of% @OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036.main := by
  open OMA.S_outcome_of_perfectly_played_standard_shogi_under_the_wcsc36_p_0036 in
  refine ⟨?_, totalScore_eq, ?_⟩
  · intro G s₀
    have hsw := senteWins_iff_not_goteAvoidsLoss G 320 s₀ true
    have hgw := goteWins_iff_not_senteAvoidsLoss G 320 s₀ true
    have hinc := senteWins_implies_senteAvoidsLoss G 320 s₀ true
    refine ⟨?_, ?_, hsw.mp, hgw.mp⟩
    · by_cases hs : SenteWins G 320 s₀ true
      · exact Or.inl hs
      · by_cases hg : GoteWins G 320 s₀ true
        · exact Or.inr (Or.inl hg)
        · exact Or.inr (Or.inr ⟨by by_contra h; exact hg (hgw.mpr h),
                                 by by_contra h; exact hs (hsw.mpr h)⟩)
    · rintro ⟨hs, hg⟩
      exact hgw.mp hg (hinc hs)
  · intro ps hlen hmaj
    have := totalScore_eq ps
    omega
