import OMAStatements.S_mcfl_meets_indexed

open OMA.S_mcfl_meets_indexed

private lemma nodup_get_inj {α : Type} {l : List α} (h : l.Nodup) {i j : Fin l.length}
    (heq : l.get i = l.get j) : i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons a t ih =>
    simp only [List.nodup_cons] at h
    rcases h with ⟨ha, ht⟩
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => rfl
      | succ j' =>
        simp at heq
        exact absurd (heq ▸ List.getElem_mem j'.isLt) ha
    | succ i' =>
      cases j using Fin.cases with
      | zero =>
        simp at heq
        exact absurd (heq.symm ▸ List.getElem_mem i'.isLt) ha
      | succ j' =>
        simp at heq
        have := ih ht (by simpa [List.get_eq_getElem] using heq)
        exact congrArg Fin.succ this

private lemma wellNested_of_prefix {a b : List Nat} (h : IsWellNestedSeq (a ++ b)) :
    IsWellNestedSeq a := by
  intro a₁ b₁ a₂ b₂ h1 h2 h3 heq1 heq2
  have len_le : a.length ≤ (a ++ b).length := by simp
  let a₁' : Fin (a ++ b).length := ⟨a₁.val, Nat.lt_of_lt_of_le a₁.isLt len_le⟩
  let b₁' : Fin (a ++ b).length := ⟨b₁.val, Nat.lt_of_lt_of_le b₁.isLt len_le⟩
  let a₂' : Fin (a ++ b).length := ⟨a₂.val, Nat.lt_of_lt_of_le a₂.isLt len_le⟩
  let b₂' : Fin (a ++ b).length := ⟨b₂.val, Nat.lt_of_lt_of_le b₂.isLt len_le⟩
  have hg : ∀ (x : Fin a.length),
      (a ++ b).get ⟨x.val, Nat.lt_of_lt_of_le x.isLt len_le⟩ = a.get x := by
    intro x
    simp [List.get_eq_getElem, List.getElem_append_left x.isLt]
  have res := h a₁' b₁' a₂' b₂' h1 h2 h3 (by rw [hg a₁, hg a₂, heq1]) (by rw [hg b₁, hg b₂, heq2])
  rw [hg a₁, hg b₁] at res
  exact res

theorem OMA.solution : type_of% @OMA.S_mcfl_meets_indexed.main := by
  intro α ν r
  refine ⟨?_, ?_, ?_⟩
  · intro hnd a₁ b₁ a₂ b₂ h1 h2 h3 heq1 _
    have hinj := nodup_get_inj hnd heq1
    have hval : a₁.val = a₂.val := congrArg Fin.val hinj
    omega
  · intro seq hseq sub hsub
    subst hsub
    exact hseq
  · intro xs ys hwn
    have heq : (xs ++ ys).flatMap varBodies = xs.flatMap varBodies ++ ys.flatMap varBodies := by
      simp [List.flatMap_append]
    rw [heq] at hwn
    exact wellNested_of_prefix hwn
