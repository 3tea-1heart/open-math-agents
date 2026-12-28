import OMAStatements.S_mo_33396

open OMA.S_mo_33396

private theorem filter_length_mono {α : Type} (S : List α) (P Q : α → Bool)
    (hPQ : ∀ x, P x = true → Q x = true) :
    (S.filter P).length ≤ (S.filter Q).length := by
  induction S with
  | nil => exact Nat.le_refl 0
  | cons a t ih =>
    simp only [List.filter_cons]
    cases hP : P a with
    | false =>
      cases Q a with
      | false => exact ih
      | true => exact Nat.le_trans ih (Nat.le_succ _)
    | true =>
      have hQ : Q a = true := hPQ a hP
      simp only [hQ]
      exact Nat.succ_le_succ ih

theorem OMA.solution : type_of% @OMA.S_mo_33396.main := by
  intro α S P Q num den hPQ hLarge
  exact Nat.le_trans hLarge (Nat.mul_le_mul_left den (filter_length_mono S P Q hPQ))
