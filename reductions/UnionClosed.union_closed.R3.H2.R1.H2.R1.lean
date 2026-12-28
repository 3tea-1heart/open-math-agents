import OMAReductions.R_UnionClosed_union_closed_R3_H2_R1

-- Credit: @qixingyiguan
namespace OMA.R_UnionClosed_union_closed_R3_H2_R1_H2_R1
open Finset

/-- A singleton is allowed by taking i = j. The map from sets missing i
to sets containing j records in bit i whether the pair was adjoined. -/
private theorem pair_bound {m : ℕ} (A : Finset (Finset (Fin m)))
    (hu : UnionClosed.IsUnionClosed A) (i j : Fin m) (hp : {i,j} ∈ A) :
    ∃ k : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter fun X => k ∈ X).card := by
  let f := fun X : Finset (Fin m) => if j ∈ X then X else X ∪ {i,j}
  let g := fun Y : Finset (Fin m) => if i ∈ Y then (Y.erase i).erase j else Y
  have left (X : Finset (Fin m)) (hi : i ∉ X) : g (f X) = X := by
    by_cases hj : j ∈ X
    · simp [f, g, hj, hi]
    · simp only [f, if_neg hj, g, if_pos (show i ∈ X ∪ ({i,j} : Finset _) by simp)]
      ext k
      by_cases ki : k = i
      · subst k; simp [hi]
      by_cases kj : k = j
      · subst k; simp [hj]
      simp [ki, kj]
  have le : (A.filter fun X => i ∉ X).card ≤ (A.filter fun X => j ∈ X).card := by
    apply card_le_card_of_injOn f
    · intro X hx
      have ha := (mem_filter.mp hx).1
      by_cases hj : j ∈ X
      · exact mem_filter.mpr (by simp [f, hj, ha])
      · rw [show f X = X ∪ {i,j} from if_neg hj]
        exact mem_filter.mpr ⟨hu X ha _ hp, by simp⟩
    · intro X hx Y hy he
      exact (left X (mem_filter.mp hx).2).symm.trans
        ((congrArg g he).trans (left Y (mem_filter.mp hy).2))
  have tot := A.card_filter_add_card_filter_not (fun X => i ∈ X)
  obtain ⟨k,hk⟩ : ∃ k : Fin m, A.card ≤ 2 * (A.filter fun X => k ∈ X).card := by
    by_cases h : A.card ≤ 2 * (A.filter fun X => i ∈ X).card
    · exact ⟨i,h⟩
    · exact ⟨j, by omega⟩
  have hq : (A.card : ℚ) ≤ 2 * ((A.filter fun X => k ∈ X).card : ℚ) := by exact_mod_cast hk
  exact ⟨k, by linarith⟩

/-- Minimum nonempty size three. -/
def H1 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (A : Finset (Finset (Fin m))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X.card = 3) → (∀ X ∈ A, X ≠ ∅ → 3 ≤ X.card) →
    (∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    (∀ i ∈ A.sup id, ¬ (A : Set (Finset (Fin m))).InjOn (fun X => X.erase i)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

/-- Every nonempty member has at least four elements. -/
def H2 : Prop :=
  ∀ (m : ℕ), 4 ≤ m → ∀ (A : Finset (Finset (Fin m))), UnionClosed.IsUnionClosed A →
    ∅ ∈ A → (∃ X ∈ A, X ≠ ∅) → (∀ X ∈ A, X ≠ ∅ → 4 ≤ X.card) →
    (∀ i j : Fin m, ∃ X ∈ A, X ≠ ∅ ∧ i ∉ X ∧ j ∉ X) →
    (∀ i ∈ A.sup id, ¬ (A : Set (Finset (Fin m))).InjOn (fun X => X.erase i)) →
    ∃ i : Fin m, (1 / 2 : ℚ) * A.card ≤ (A.filter (fun X => i ∈ X)).card

theorem main : H1 → H2 → OMA.R_UnionClosed_union_closed_R3_H2_R1.H2 := by
  intro h1 h2 m hm A hu he hn ht hd
  by_cases hp : ∃ i j : Fin m, ({i,j} : Finset (Fin m)) ∈ A
  · obtain ⟨i,j,h⟩ := hp
    exact pair_bound A hu i j h
  have bound (X) (hx : X ∈ A) (hne : X ≠ ∅) : 3 ≤ X.card := by
    have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
    by_contra h
    apply hp
    rcases (show X.card = 1 ∨ X.card = 2 by omega) with h | h
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      exact ⟨i,i,by simpa using hx⟩
    · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp h
      exact ⟨i,j,hx⟩
  by_cases h3 : ∃ X ∈ A, X.card = 3
  · exact h1 m hm A hu he h3 bound ht hd
  · refine h2 m hm A hu he hn ?_ ht hd
    intro X hx hne
    have := bound X hx hne
    have hne3 : X.card ≠ 3 := fun h => h3 ⟨X,hx,h⟩
    omega

end OMA.R_UnionClosed_union_closed_R3_H2_R1_H2_R1
