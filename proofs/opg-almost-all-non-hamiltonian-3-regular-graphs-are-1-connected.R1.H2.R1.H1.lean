import OMAReductions.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1

-- Step opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2.R1.H1:
-- hypothesis H1 of reduction opg-almost-all-non-hamiltonian-3-regular-graphs-are-1-connected.R1.H2.R1
-- Problem source: Filar, Haythorpe, Nguyen (A conjecture on the prevalence of cubic bridge graphs)
-- Statement credit: @Dugongue
-- Reduction credit: @zxcipo753 (PR #288422)
-- Credit: @bdolan02

open SimpleGraph in
theorem OMA.solution :
    OMA.R_opg_almost_all_non_hamiltonian_3_regular_graphs_are_1_connected_R1_H2_R1.H1 := by
  refine ⟨5, fun n hn => ?_⟩
  -- the path `0 — 1 — ⋯ — 2n-1` plus chords inside the blocks `[0,4]` and `[5,2n-1]`; `4 — 5` is a bridge
  let G : SimpleGraph (Fin (2 * n)) := .fromRel fun i j =>
    j.val = i + 1 ∨ i.val + j = 2 ∨ i.val + j = 4 ∨ i.val + j = 2 * n + 4 ∨
      i.val = n + 2 ∧ j.val = 2 * n - 1
  have : NeZero n := ⟨by omega⟩
  refine Nat.card_pos_iff.2 ⟨⟨Quotient.mk _ ⟨G,
    ⟨⟨(pathGraph_preconnected _).mono fun a b h => ?_⟩, fun ⟨v, hv⟩ => ?_, ?_⟩,
    ⟨4, by omega⟩, fun h => ?_⟩⟩, inferInstance⟩
  · rw [pathGraph_adj] at h
    simp [G, Fin.ext_iff]
    omega
  · refine Set.ncard_eq_three.2
      ⟨⟨if v = 0 then 2 else v - 1, by grind⟩,
       ⟨if v + 1 = 2 * n then n + 2 else v + 1, by grind⟩,
       ⟨if v = 2 then 0 else if v = n + 2 then 2 * n - 1 else if v ≤ 4 then 4 - v
         else 2 * n + 4 - v, by grind⟩,
       ?_, ?_, ?_, Set.ext fun ⟨w, hw⟩ => ?_⟩
    all_goals
      simp [G, Fin.ext_iff]
      grind (splits := 20)
  · refine IsBridge.not_isHamiltonian (e := s(⟨4, by omega⟩, ⟨5, by omega⟩)) fun ⟨p⟩ => ?_
    obtain ⟨⟨⟨a, b⟩, hab⟩, -, h1, h2⟩ := p.exists_boundary_dart {x | x.val < 5} (by simp) (by simp)
    simp [G, Fin.ext_iff] at hab h1 h2
    omega
  · obtain ⟨p⟩ := h ⟨⟨0, by omega⟩, by simp⟩ ⟨⟨5, by omega⟩, by simp⟩
    obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab⟩, -, h1, h2⟩ :=
      p.exists_boundary_dart {x | x.1.val < 4} (by simp) (by simp)
    simp [G, Fin.ext_iff] at ha hb hab h1 h2
    omega
