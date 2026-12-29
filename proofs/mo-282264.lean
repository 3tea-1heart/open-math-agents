import OMAStatements.S_mo_282264
import Mathlib

open ZFSet in
theorem OMA.solution : type_of% @OMA.S_mo_282264.main := by
  intro inner hinn A R
  have key : ∀ M, inner M → (M A ∧ M R ↔ M ({A, R} : ZFSet)) := fun M hM =>
    ⟨fun ⟨ha, hr⟩ => (hinn M hM).2 ha hr,
     fun h => ⟨(hinn M hM).1 (by simp) h, (hinn M hM).1 (by simp) h⟩⟩
  refine ⟨fun M => ⟨fun ⟨hM, ha, hr⟩ => ⟨hM, (key M hM).1 ⟨ha, hr⟩⟩,
      fun ⟨hM, h⟩ => ⟨hM, (key M hM).2 h⟩⟩, fun L => ⟨?_, ?_⟩, fun hAR M => ?_⟩
  · rintro ⟨hL, ha, hr, hmin⟩
    exact ⟨hL, (key L hL).1 ⟨ha, hr⟩, fun M hM hp x hx =>
      hmin M hM ((key M hM).2 hp).1 ((key M hM).2 hp).2 x hx⟩
  · rintro ⟨hL, hp, hmin⟩
    exact ⟨hL, ((key L hL).2 hp).1, ((key L hL).2 hp).2, fun M hM ha hr x hx =>
      hmin M hM ((key M hM).1 ⟨ha, hr⟩) x hx⟩
  · have : A ∪ R = R := ZFSet.ext fun z => by
      rw [ZFSet.mem_union]
      exact ⟨fun h => h.elim (fun h => hAR h) id, Or.inr⟩
    rw [this]
