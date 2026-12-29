import OMAStatements.S_mo_419963
import Mathlib

open OMA.S_mo_419963

theorem OMA.solution : type_of% @OMA.S_mo_419963.main := by
  intro k _
  have atom (z : A k) (hz : z.fst = 0) (hne : z ≠ 0) : IsAtom (Ideal.span {z}) := by
    refine ⟨by simpa using hne, fun I hI => ?_⟩
    by_contra hn
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff I).1 hn
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hI.le hx)
    have h : a.fst ≠ 0 := by
      intro h
      apply hx0
      ext <;> simp [h, hz]
    apply hI.not_ge
    rw [Ideal.span_singleton_le_iff_mem]
    have he : TrivSqZeroExt.inl a.fst⁻¹ * (a * z) = z := by
      ext <;> simp [hz, h, smul_smul]
    exact he ▸ I.mul_mem_left _ hx
  have huU : u k ∈ U k := Ideal.subset_span (Set.mem_singleton _)
  have hvV : v k ∈ V k := Ideal.subset_span (Set.mem_singleton _)
  refine ⟨atom _ rfl ?_, atom _ rfl ?_, ?_, ?_⟩
  · intro h
    simpa [u] using congrArg (fun z : A k => z.snd.1) h
  · intro h
    simpa [v] using congrArg (fun z : A k => z.snd.2) h
  · rw [Submodule.disjoint_def]
    intro x hx hy
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    obtain ⟨b, h⟩ := Ideal.mem_span_singleton'.mp hy
    have h1 := congrArg (fun z : A k => z.snd.1) h
    simp [u, v] at h1
    ext <;> simp [u, ← h1]
  · rintro ⟨e, he, h⟩
    have hv' : v k * e ∈ (U k : Set (A k)) := by
      rw [← h]
      exact ⟨v k, (le_sup_right : V k ≤ _) hvV, rfl⟩
    have ha : e.fst = 0 := by
      obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hv'
      simpa [u, v] using (congrArg (fun z : A k => z.snd.2) ha).symm
    have hm : e.snd = 0 := by
      rw [← he.eq, TrivSqZeroExt.snd_mul, ha]
      simp
    have hu' : u k ∈ (fun x : A k => x * e) ''
        ((U k ⊔ V k : Ideal (A k)) :
          Set (A k)) := by
      rw [h]
      exact huU
    obtain ⟨y, _, hy⟩ := hu'
    have h3 := congrArg (fun z : A k => z.snd.1) hy
    simp [u, hm, ha] at h3
