import OMAStatements.S_arxiv_2302_04976
import Mathlib

def OMA.Syn (n : ℕ) : Type := Fin n

instance (n : ℕ) : Fintype (OMA.Syn n) := inferInstanceAs (Fintype (Fin n))
instance (n : ℕ) : DecidableEq (OMA.Syn n) := inferInstanceAs (DecidableEq (Fin n))

theorem OMA.solution : type_of% @OMA.S_arxiv_2302_04976.main := by
  intro n R P hR hP hasym htot hRP
  obtain ⟨hRirr, hRtr⟩ := hR
  obtain ⟨hPirr, hPtr⟩ := hP
  let r : Fin n → Fin n → Prop := fun i j => i = j ∨ (P i j ∧ (¬ P j i ∨ R i j))
  have hRfull : ∀ ⦃i j k⦄, R i j → R j k → R i k := by
    intro i j k h1 h2
    by_cases hik : i = k
    · subst hik; exact absurd h1 (fun h => hasym h2 h)
    · exact hRtr hik h1 h2
  haveI : IsPartialOrder (Fin n) r :=
    { refl := fun i => Or.inl rfl
      trans := by
        intro i j k h1 h2
        rcases h1 with rfl | ⟨pij, h1⟩
        · exact h2
        rcases h2 with rfl | ⟨pjk, h2⟩
        · exact Or.inr ⟨pij, h1⟩
        by_cases hik : i = k
        · exact Or.inl hik
        have pik : P i k := hPtr hik pij pjk
        right
        refine ⟨pik, ?_⟩
        by_cases pki : P k i
        · right
          have pji : P j i := by
            by_cases hji : j = i
            · subst hji; exact absurd pij (hPirr _)
            · exact hPtr hji pjk pki
          have pkj : P k j := by
            by_cases hkj : k = j
            · subst hkj; exact absurd pjk (hPirr _)
            · exact hPtr hkj pki pij
          have a1 : R i j := h1.resolve_left (not_not.mpr pji)
          have a2 : R j k := h2.resolve_left (not_not.mpr pkj)
          exact hRfull a1 a2
        · exact Or.inl pki
      antisymm := by
        intro i j h1 h2
        rcases h1 with h | ⟨pij, h1⟩
        · exact h
        rcases h2 with h | ⟨pji, h2⟩
        · exact h.symm
        have a1 : R i j := h1.resolve_left (not_not.mpr pji)
        have a2 : R j i := h2.resolve_left (not_not.mpr pij)
        exact absurd a2 (hasym a1) }
  obtain ⟨s, hs, hrs⟩ := extend_partialOrder r
  let L : LinearOrder (OMA.Syn n) :=
    { le := fun a b => s a b
      le_refl := fun a => hs.refl a
      le_trans := fun a b c => hs.trans a b c
      le_antisymm := fun a b => hs.antisymm a b
      le_total := fun a b => hs.total a b
      toDecidableLE := Classical.decRel _ }
  have e := @Fintype.orderIsoFinOfCardEq (OMA.Syn n) L _ n (by show Fintype.card (Fin n) = n; simp)
  let w : Equiv.Perm (Fin n) :=
    (show Fin n ≃ OMA.Syn n from Equiv.refl _).trans e.symm.toEquiv
  have hlt : ∀ i j : Fin n, w i < w j ↔ (s i j ∧ ¬ s j i) := by
    intro i j
    have h := @OrderIso.lt_iff_lt _ _ _ _ e.symm (i : OMA.Syn n) (j : OMA.Syn n)
    rw [show w i = e.symm (i : OMA.Syn n) from rfl, show w j = e.symm (j : OMA.Syn n) from rfl, h]
    exact lt_iff_le_not_ge
  refine ⟨w, ?_, ?_⟩
  · intro i j hij
    rw [hlt]
    have hrij : r i j := Or.inr ⟨hRP hij, Or.inr hij⟩
    refine ⟨hrs i j hrij, fun hji => ?_⟩
    have : i = j := hs.antisymm i j (hrs i j hrij) hji
    subst this
    exact hRirr i hij
  · intro i j hij
    rw [hlt] at hij
    obtain ⟨hsij, hsji⟩ := hij
    by_contra hnP
    have hne : i ≠ j := by
      rintro rfl; exact hsji hsij
    have pji : P j i := (htot hne).resolve_left hnP
    have : r j i := Or.inr ⟨pji, Or.inl hnP⟩
    exact hsji (hrs j i this)
