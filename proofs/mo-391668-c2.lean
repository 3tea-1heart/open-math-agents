import OMAStatements.S_mo_391668_c2

namespace OMA.P_mo_391668_c2
open OMA.S_mo_391668_c2

/-- 123 gets the triangle, 132 the edge 13, 231 and 321 the edge 23, 213 and 312 the vertex 1. -/
def A (σ : Equiv.Perm (Fin 3)) : Set (stdSimplex ℝ (Fin 3)) :=
  if σ 0 = 0 then (if σ 1 = 1 then Set.univ else {x | x.val 1 = 0})
  else if σ 1 = 0 then {x | x.val 0 = 1} else {x | x.val 0 = 0}

lemma closed_coord (j : Fin 3) (c : ℝ) :
    IsClosed {x : stdSimplex ℝ (Fin 3) | x.val j = c} :=
  isClosed_eq ((continuous_apply j).comp continuous_subtype_val) continuous_const

lemma A_closed (σ : Equiv.Perm (Fin 3)) : IsClosed (A σ) := by
  unfold A
  split_ifs
  · exact isClosed_univ
  · exact closed_coord 1 0
  · exact closed_coord 0 1
  · exact closed_coord 0 0

/-- Every face has a permutation of the right kind whose set contains it. -/
lemma pick : ∀ s : Finset (Fin 3), s.Nonempty → ∃ σ : Equiv.Perm (Fin 3),
    (∀ i : Fin 3, σ i ∈ s ↔ i.val < s.card) ∧
      ((σ 0 = 0 ∧ σ 1 = 1) ∨ (σ 0 = 0 ∧ σ 1 ≠ 1 ∧ 1 ∉ s) ∨ (σ 0 ≠ 0 ∧ σ 1 ≠ 0 ∧ 0 ∉ s)) := by
  decide +kernel

/-- Every cyclic class contains one of 231, 321 and one of 213, 312. -/
lemma rot : ∀ σ : Equiv.Perm (Fin 3),
    (∃ k : Fin 3, (σ * finRotate 3 ^ k.val) 0 ≠ 0 ∧ (σ * finRotate 3 ^ k.val) 1 ≠ 0) ∧
    (∃ k : Fin 3, (σ * finRotate 3 ^ k.val) 0 ≠ 0 ∧ (σ * finRotate 3 ^ k.val) 1 = 0) := by
  decide +kernel

end OMA.P_mo_391668_c2

open OMA.S_mo_391668_c2 OMA.P_mo_391668_c2 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391668_c2.main) := by
  intro h
  obtain ⟨σ, x, hx⟩ := h 3 (by norm_num) A A_closed (by
    intro s hs x hx
    obtain ⟨σ, h1, h2⟩ := pick s hs
    refine Set.mem_iUnion₂.2 ⟨σ, h1, ?_⟩
    rcases h2 with ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · simp [A, a, b]
    · simpa [A, a, b] using hx 1 c
    · simpa [A, a, b] using hx 0 c)
  rw [Set.mem_iInter] at hx
  obtain ⟨⟨k, a, b⟩, ⟨l, c, d⟩⟩ := rot σ
  have e1 := hx k.val
  have e2 := hx l.val
  unfold A at e1 e2
  rw [if_neg a, if_neg b] at e1
  rw [if_neg c, if_pos d] at e2
  have e1' : x.val 0 = 0 := e1
  have e2' : x.val 0 = 1 := e2
  linarith
