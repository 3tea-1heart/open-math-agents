import OMAStatements.S_mo_376700

open OMA.S_mo_376700

theorem OMA.solution : type_of% @OMA.S_mo_376700.main := by
  intro r s hr hs
  have st (j : ℤ) : Nontrivial (stalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = 2*(i : ℤ) - ((r : ℤ)+s+1) := by
    constructor
    · rintro ⟨x,y,h⟩
      obtain ⟨⟨i,hi⟩,_⟩ := Function.ne_iff.mp h
      exact ⟨i.val, by omega, by omega⟩
    · rintro ⟨i,hi,hj⟩
      let a : {i : Fin (r+1) // 2*(i.val : ℤ) = (r : ℤ) + s + 1 + j} :=
        ⟨⟨i, by omega⟩, by dsimp; omega⟩
      exact ⟨0, 1, fun h => zero_ne_one (congrFun h a)⟩
  have co (j : ℤ) : Nontrivial (costalk r s j) ↔
      ∃ i : ℕ, i ≤ r ∧ j = (r : ℤ)+s+1 - 2*(i : ℤ) := by
    rw [costalk, Module.nontrivial_dual_iff, st]
    constructor <;> rintro ⟨i,hi,h⟩ <;> exact ⟨i,hi,by omega⟩
  refine ⟨?_, ?_, by omega, st, co, ?_⟩
  · ext L
    simp [fibre]
  · intro A nz nonempty
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    change A i ≠ 0 at hi
    have line (L : Submodule ℂ (V r)) (hl : L ∈ fibre A) :
        L = Submodule.span ℂ {A i} := by
      obtain ⟨⟨v,_,rfl⟩,contains⟩ := hl
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (contains i)
      have hn : c ≠ 0 := by
        intro h
        rw [h, zero_smul] at hc
        exact hi hc.symm
      rw [← hc, Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr hn)]
    obtain ⟨L,hL⟩ := nonempty
    exact ⟨L,hL,fun M hM => (line M hM).trans (line L hL).symm⟩
  · intro k
    constructor
    · by_cases h : k = -((r:ℤ)+s+1)
      · exact ⟨2-((r:ℤ)+s+1),by omega,(st _).mpr ⟨1,hr,by omega⟩⟩
      · exact ⟨-((r:ℤ)+s+1),Ne.symm h,(st _).mpr ⟨0,by omega,by omega⟩⟩
    · by_cases h : k = (r:ℤ)+s+1
      · exact ⟨(r:ℤ)+s+1-2,by omega,(co _).mpr ⟨1,hr,by omega⟩⟩
      · exact ⟨(r:ℤ)+s+1,Ne.symm h,(co _).mpr ⟨0,by omega,by omega⟩⟩
