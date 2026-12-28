import OMAStatements.S_mo_497534

open OMA.S_mo_497534 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_497534.main := by
  refine fun C _ n X f => ⟨fun hface S l₁ l₂ h hp hnd hdis => ?_, fun hpath S i j hi hj hij => ?_⟩
  · suffices (⟨_, pathComp X f S l₁⟩ : Σ T, X S ⟶ X T) = ⟨_, pathComp X f S l₂⟩ from
      eq_of_heq ((comp_eqToHom_heq _ _).trans (Sigma.mk.inj this).2)
    clear h
    induction hp generalizing S with
    | nil => rfl
    | cons x _ ih =>
      exact congrArg (fun p => (⟨p.1, f S x ≫ p.2⟩ : Σ T, X S ⟶ X T)) (ih (insert x S) hnd.of_cons (by grind))
    | swap x y l =>
      have key : ∀ {A B} (e : A = B) {u : X S ⟶ X A} {v}, u ≫ eqToHom (congrArg X e) = v →
          (⟨_, u ≫ pathComp X f A l⟩ : Σ T, X S ⟶ X T) = ⟨_, v ≫ pathComp X f B l⟩ := by
        rintro A _ rfl u v rfl
        simp
      simpa [pathComp, pathEnd] using key (Finset.insert_comm x y S)
        ((Category.assoc _ _ _).trans (hface S y x (by grind) (by grind) (by grind)))
    | trans p _ ih₁ ih₂ => exact (ih₁ S hnd hdis).trans (ih₂ S (by grind) (by grind))
  · simpa [pathComp, pathEnd] using
      hpath S [i, j] [j, i] (Finset.insert_comm j i S) (.swap j i []) (by simpa) (by simp [*])
