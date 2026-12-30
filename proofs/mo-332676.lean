import OMAStatements.S_mo_332676
import Mathlib

open OMA.S_mo_332676

theorem OMA.solution : type_of% @OMA.S_mo_332676.main := by
  have hB : ∀ x y : V, q (x+y) - q x -
      q y = x 0 * y 1 + x 1 * y 0 - 2 * x 2 * y 2 := by
    intro x y; simp only [q, Pi.add_apply]; ring
  have hhyp : ∀ h v : V, hyper h v =
      h 0 * v 0 + h 1 * v 1 + h 2 * v 2 + h 3 * v 3 + h 4 * v 4 := by
    intro h v; simp [hyper, Fin.sum_univ_five]
  have hrad {W : Set V} {x : V} (hn : x ≠ 0) (hw : x ∈ W)
      (h0 : x 0 = 0 := by rfl) (h1 : x 1 = 0 := by rfl) (h2 : x 2 = 0 := by rfl) :
      singularOn W x := by simp [singularOn, q, hn, hw, h0, h1, h2]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    constructor
    · rintro ⟨hx, -, -, hy⟩
      have e0 := hy ![0, 1, 0, 0, 0] trivial
      have e1 := hy ![1, 0, 0, 0, 0] trivial
      have e2 := hy ![0, 0, 1, 0, 0] trivial
      rw [hB] at e0 e1 e2
      simp at e0 e1 e2
      exact ⟨hx, e0, e1, e2⟩
    · rintro ⟨hx, h0, h1, h2⟩
      exact hrad hx trivial h0 h1 h2
  · intro h _
    by_cases h34 : h 3 = 0 ∧ h 4 = 0
    · refine ⟨![0, 0, 0, 1, 0], hrad ?_ ?_⟩
      · intro e; have := congrFun e 3; simp at this
      · show hyper h _ = 0
        rw [hhyp]; simp [h34.1]
    · refine ⟨![0, 0, 0, h 4, -h 3], hrad ?_ ?_⟩
      · intro e
        apply h34
        have e3 := congrFun e 3
        have e4 := congrFun e 4
        simp at e3 e4
        exact ⟨e4, e3⟩
      · show hyper h _ = 0
        rw [hhyp]; simp; ring
  · intro h h4
    refine ⟨![0, 0, 0, h 4, -h 3], ?_, ?_⟩
    · intro e; have := congrFun e 3; simp at this; exact h4 this
    · intro x
      constructor
      · rintro ⟨hx, hxW, -, hy⟩
        have hxW' : hyper h x = 0 := hxW
        rw [hhyp] at hxW'
        have aux (a b c : ℂ) := hy ![a,b,c,0,-((h 0*a + h 1*b + h 2*c)/h 4)]
          (by change hyper h _ = 0; rw [hhyp]; simp; field_simp; ring)
        simp only [hB] at aux
        have e0 : x 0 = 0 := by simpa using aux 0 1 0
        have e1 : x 1 = 0 := by simpa using aux 1 0 0
        have e2 : x 2 = 0 := by simpa using aux 0 0 1
        rw [e0, e1, e2] at hxW'
        have hx4 : x 4 = -(h 3 * x 3) / h 4 := by
          field_simp; linear_combination hxW'
        have he : x = (x 3 / h 4) • ![0, 0, 0, h 4, -h 3] := by
          funext i
          fin_cases i <;> simp [e0, e1, e2, hx4] <;> field_simp <;> ring
        exact ⟨_, fun h => hx (he.trans (by rw [h, zero_smul])), he⟩
      · rintro ⟨c, hc, rfl⟩
        refine hrad ?_ ?_ (by simp) (by simp) (by simp)
        · intro e; have := congrFun e 3; simp at this; tauto
        · show hyper h _ = 0
          rw [hhyp]; simp; ring
