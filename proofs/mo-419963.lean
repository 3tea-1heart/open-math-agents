import OMAStatements.S_mo_419963

open OMA.S_mo_419963
open Ideal in

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have atom (z : A k) (hz : z.fst = 0) (hne : z ≠ 0) : IsAtom (Ideal.span {z}) := by
    refine ⟨by simpa using hne, λ I hI ↦ ?_⟩
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).1 hn
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 (hI.le hx)
    have h : a.fst ≠ 0 := λ h ↦ by
      apply hx0
      ext <;> simp [h, hz]
    apply hI.not_ge
    rw [span_singleton_le_iff_mem]
    have he : TrivSqZeroExt.inl a.fst⁻¹ * (a * z) = z := by
      ext <;> simp [hz, h, smul_smul]
    exact he ▸ I.mul_mem_left _ hx
  have huU : u k ∈ U k := subset_span rfl
  have hvV : v k ∈ V k := subset_span rfl
  refine ⟨atom _ rfl ?_, atom _ rfl ?_, ?_, ?_⟩
  · intro h
    simpa [u] using congrArg (λ z : A k => z.snd.1) h
  · intro h
    simpa [v] using congrArg (λ z : A k => z.snd.2) h
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := mem_span_singleton'.1 hx
    obtain ⟨b, h⟩ := mem_span_singleton'.1 hy
    have h1 := congrArg (λ z : A k => z.snd.1) h
    simp [u, v] at h1
    ext <;> simp [u, ← h1]
  · rintro ⟨e, he, h⟩
    have hv' : v k * e ∈ (U k : Set (A k)) := by
      rw [← h]
      exact ⟨v k, (le_sup_right : V k ≤ _) hvV, rfl⟩
    have ha : e.fst = 0 := by
      obtain ⟨a, ha⟩ := mem_span_singleton'.1 hv'
      simpa [u, v] using (congrArg (λ z : A k => z.snd.2) ha).symm
    have hm : e.snd = 0 := by
      rw [← he.eq, TrivSqZeroExt.snd_mul, ha]
      simp
    have hu' : u k ∈ (λ x : A k => x * e) ''
        ((U k ⊔ V k : Ideal (A k)) :
          Set (A k)) := by
      rw [h]
      exact huU
    obtain ⟨y, _, hy⟩ := hu'
    have h3 := congrArg (λ z : A k => z.snd.1) hy
    simp [u, hm, ha] at h3
