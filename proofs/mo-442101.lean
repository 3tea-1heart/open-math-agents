import OMAStatements.S_mo_442101

open OMA.S_mo_442101

theorem OMA.solution : type_of% @OMA.S_mo_442101.main := by
  intro C D L d₁ d₂
  have e : ∀ d d' : DualAdj L, ∀ B, D.comp (L.map (C.comp (d'.coev _) (d'.R.map (d.ev B)))) (d'.ev B) = d.ev B :=
    fun d d' B => by rw [L.map_comp, D.comp_assoc, d'.ev_nat, ← D.comp_assoc, d'.zig_left, D.id_comp]
  have u : ∀ d d' : DualAdj L, ∀ B θ, D.comp (L.map θ) (d'.ev B) = d.ev B →
      θ = C.comp (d'.coev _) (d'.R.map (d.ev B)) := by
    intro d d' B θ h
    rw [← h, d'.R.map_comp, ← C.comp_assoc, ← d'.coev_nat, C.comp_assoc, d'.zig_right, C.comp_id]
  refine ⟨_, fun B => C.comp (d₁.coev _) (d₁.R.map (d₂.ev B)), fun B => (u d₁ d₁ B _ ?_).trans (d₁.zig_right B),
    fun B => (u d₂ d₂ B _ ?_).trans (d₂.zig_right B), e d₁ d₂, fun A => ?_, u d₁ d₂⟩
  · rw [L.map_comp, D.comp_assoc, e, e]
  · rw [L.map_comp, D.comp_assoc, e, e]
  · rw [← C.comp_assoc, d₂.coev_nat, C.comp_assoc, ← d₂.R.map_comp, d₁.zig_left, d₂.R.map_id, C.comp_id]
