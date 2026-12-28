import OMAStatements.S_mo_417072

theorem OMA.solution : type_of% @OMA.S_mo_417072.main := by
  refine ⟨?_, ?_⟩
  · intro G g F n m hnm
    induction hnm with
    | refl => intro x hx; exact hx
    | step _ ih =>
      intro x hx
      exact ih x (F.desc _ x hx)
  · intro G g F
    exact ⟨fun n => (F.is_normal n).1,
      fun a b ha hb n => (F.is_normal n).2.1 a b (ha n) (hb n),
      fun a ha n => (F.is_normal n).2.2.1 a (ha n),
      fun x a ha n => (F.is_normal n).2.2.2 x a (ha n)⟩
