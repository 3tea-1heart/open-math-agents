import OMAStatements.S_mo_69726

theorem OMA.solution : type_of% @OMA.S_mo_69726.main := by
  intro Obj le refl trans
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨{
      covers := fun U S => S.mem U
      maximal := fun U => refl U
      stability := fun S hVU hU => ⟨refl _, S.downward hVU hU⟩
      transitivity := fun S R hS hR => (hR _ (refl _) hS).2
    }, fun _ _ => Iff.rfl⟩
  · refine ⟨{
      covers := fun U S => ∀ V, le V U → S.mem V
      maximal := fun _ _ h => h
      stability := fun S hVU hS W hWV => ⟨hWV, hS W (trans hWV hVU)⟩
      transitivity := fun S R hS hR V hVU => (hR V hVU (hS V hVU) V (refl V)).2
    }, fun _ _ => Iff.rfl⟩
  · intro T U S R hS hSR
    refine T.transitivity S R hS ?_
    intro V hVU hSV
    have hpull : T.covers V (OMA.S_mo_69726.pullbackSieve (Obj := Obj) (le := le) trans R hVU) := by
      have hmax : OMA.S_mo_69726.pullbackSieve (Obj := Obj) (le := le) trans R hVU =
          ⟨fun W => le W V, fun h => h, fun hXW hWV => trans hXW hWV⟩ := by
        cases R
        simp [OMA.S_mo_69726.pullbackSieve]
        funext W
        apply propext
        constructor
        · intro h; exact h.1
        · intro hWV
          exact ⟨hWV, hSR W (S.downward hWV hSV)⟩
      rw [hmax]
      exact T.maximal V
    exact hpull
