import OMAStatements.S_mo_380336_c2
import Mathlib

namespace OMA.P_mo_380336_c2

open Cardinal OMA.S_mo_380336_c2

theorem key (α : Type) (a b : ℕ → α) (hab : ∀ n, a n ≠ b n) (e : Set ℕ) (he : e.Infinite) :
    ∃ e' : Set ℕ, e'.Infinite ∧ ∀ g : ℕ → Fin 2, (¬ ∃ c, ∀ n ∈ e', g n = c) →
      ¬ ∃ c, ∀ n ∈ e, (if g n = 0 then a n else b n) = c := by
  classical
  have star : ∀ x, ({n ∈ e | a n = x}.Infinite ∨ {n ∈ e | b n = x}.Infinite) →
      ∃ e' : Set ℕ, e'.Infinite ∧ ∀ g : ℕ → Fin 2, (¬ ∃ c, ∀ n ∈ e', g n = c) →
      ¬ ∃ c, ∀ n ∈ e, (if g n = 0 then a n else b n) = c := by
    rintro x (h | h)
    all_goals
      refine ⟨_, h, fun g hg ⟨c, hc⟩ => hg ?_⟩
      by_cases hx : c = x
    · refine ⟨0, fun n hn => ?_⟩
      have h1 := hc n hn.1; have h2 := hab n; have h3 := hn.2
      by_contra h0; simp only [h0, if_false] at h1; exact h2 (h3.trans (hx.symm.trans h1.symm))
    · refine ⟨1, fun n hn => ?_⟩
      have h1 := hc n hn.1; have h3 := hn.2
      by_contra h0
      have h0' : g n = 0 := by omega
      simp only [h0', if_true] at h1; exact hx (h1.symm.trans h3)
    · refine ⟨1, fun n hn => ?_⟩
      have h1 := hc n hn.1; have h2 := hab n; have h3 := hn.2
      by_contra h0
      have h0' : g n = 0 := by omega
      simp only [h0', if_true] at h1; exact h2 (h1.trans (hx.trans h3.symm))
    · refine ⟨0, fun n hn => ?_⟩
      have h1 := hc n hn.1; have h3 := hn.2
      by_contra h0; simp only [h0, if_false] at h1; exact hx (h1.symm.trans h3)
  by_cases hd : ∃ n ∈ e, ∃ m ∈ e, a n ≠ a m ∧ a n ≠ b m ∧ b n ≠ a m ∧ b n ≠ b m
  · obtain ⟨n, hn, m, hm, h1, h2, h3, h4⟩ := hd
    refine ⟨e, he, fun g _ ⟨c, hc⟩ => ?_⟩
    have p := hc n hn; have q := hc m hm
    split_ifs at p q <;> grind
  · push Not at hd
    obtain ⟨n, hn⟩ := he.nonempty
    by_contra hno
    have f1 : ∀ x, ¬ ({n ∈ e | a n = x}.Infinite ∨ {n ∈ e | b n = x}.Infinite) := fun x h => hno (star x h)
    have f2 := f1 (a n); have f3 := f1 (b n)
    rw [not_or, Set.not_infinite, Set.not_infinite] at f2 f3
    refine he (((f2.1.union f2.2).union (f3.1.union f3.2)).subset fun m hm => ?_)
    have h := hd n hn m hm
    have h' : (a m = a n ∨ b m = a n) ∨ (a m = b n ∨ b m = b n) := by grind
    rcases h' with (h' | h') | (h' | h')
    · exact Or.inl (Or.inl ⟨hm, h'⟩)
    · exact Or.inl (Or.inr ⟨hm, h'⟩)
    · exact Or.inr (Or.inl ⟨hm, h'⟩)
    · exact Or.inr (Or.inr ⟨hm, h'⟩)


theorem not_two (E : Set (Set ℕ)) (h : ¬ TwoColorable E) : ¬ TwoListColorable E := by
  intro hl
  obtain ⟨f, _, hf⟩ := hl (Fin 2) (fun _ => Set.univ) (fun _ => by simp [Set.ncard_univ])
  exact h ⟨f, hf⟩

theorem all_not : ¬ TwoColorable {e : Set ℕ | e.Infinite} := by
  rintro ⟨f, hf⟩
  obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
  exact hf (f ⁻¹' {c}) (Set.infinite_coe_iff.mp hc) ⟨c, fun n hn => hn⟩

theorem list_of_lt (E : Set (Set ℕ)) (hE : ∀ e ∈ E, e.Infinite) (hlt : #E < reapingNumber) :
    TwoListColorable E := by
  intro α L hL
  choose a b hab hLab using fun n => Set.ncard_eq_two.mp (hL n)
  choose e' he' hkey using fun e : E => key α a b hab e.1 (hE e.1 e.2)
  have hcol : TwoColorable (Set.range e') := by
    by_contra hn
    refine notMem_of_lt_csInf' (lt_of_le_of_lt (mk_range_le (f := e')) hlt) ⟨Set.range e', ?_, hn, rfl⟩
    rintro _ ⟨e, rfl⟩
    exact he' e
  obtain ⟨g, hg⟩ := hcol
  refine ⟨fun n => if g n = 0 then a n else b n, fun n => ?_, fun e he => ?_⟩
  · rw [hLab n]; dsimp only; split_ifs <;> simp
  · exact hkey ⟨e, he⟩ g (hg _ ⟨_, rfl⟩)

end OMA.P_mo_380336_c2

open Cardinal OMA.S_mo_380336_c2 OMA.P_mo_380336_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_380336_c2.main := by
  apply le_antisymm
  · refine csInf_le_csInf' ⟨_, _, fun e he => he, all_not, rfl⟩ ?_
    rintro κ ⟨E, h1, h2, h3⟩
    exact ⟨E, h1, not_two E h2, h3⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hne : {κ : Cardinal.{0} | ∃ E : Set (Set ℕ), (∀ e ∈ E, e.Infinite) ∧
        ¬ TwoListColorable E ∧ #E = κ}.Nonempty :=
      ⟨_, _, fun e he => he, not_two _ all_not, rfl⟩
    obtain ⟨E, h1, h2, h3⟩ := csInf_mem hne
    exact h2 (list_of_lt E h1 (h3.trans_lt hlt))
