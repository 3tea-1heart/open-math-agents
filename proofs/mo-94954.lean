import OMAStatements.S_mo_94954

theorem OMA.solution : type_of% @OMA.S_mo_94954.main := by
  intro l hl n
  have hlen : ∀ k, (OMA.S_mo_94954.antipodePrefix l k).length = k + 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [OMA.S_mo_94954.antipodePrefix, ih]
  have hconv : ∀ (xs ys : List Int) (x y : Int), xs.length = ys.length →
      OMA.S_mo_94954.convPair (xs ++ [x]) (ys ++ [y]) = OMA.S_mo_94954.convPair xs ys + x * y := by
    intro xs
    induction xs with
    | nil =>
      intro ys x y h
      cases ys with
      | nil => simp [OMA.S_mo_94954.convPair]
      | cons _ _ => simp at h
    | cons a as ih =>
      intro ys x y h
      cases ys with
      | nil => simp at h
      | cons b bs =>
        simp only [List.cons_append, OMA.S_mo_94954.convPair, List.length_cons, Nat.succ.injEq] at h ⊢
        rw [ih bs x y h]
        omega
  cases n with
  | zero =>
    simp [OMA.S_mo_94954.antipodePrefix, OMA.S_mo_94954.convPair, hl]
  | succ m =>
    have hrange : (List.range (m + 2)).map (fun k => l (m + 1 - k)) =
        (List.range (m + 1)).map (fun k => l (m + 1 - k)) ++ [l 0] := by
      rw [List.range_succ, List.map_append]
      simp
    simp only [Nat.add_one_ne_zero, ↓reduceIte, OMA.S_mo_94954.antipodePrefix]
    rw [hrange]
    have hlen2 : (OMA.S_mo_94954.antipodePrefix l m).length =
        ((List.range (m + 1)).map (fun k => l (m + 1 - k))).length := by
      simp [hlen m]
    rw [hconv _ _ _ _ hlen2, hl]
    omega
