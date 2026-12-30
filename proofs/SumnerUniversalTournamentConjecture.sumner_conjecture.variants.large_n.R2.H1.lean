import OMAReductions.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/317640 by @YevhenDiachenko0
-- Reuse the star embedding. If every out-degree were too small, every in-degree
-- would be strictly larger, whereas reversing the order of summation gives equal totals.

open Digraph SumnerUniversalTournamentConjecture Finset

private lemma exists_big {V : Type} [Fintype V] [DecidableEq V] (r : V → V → Prop)
    [DecidableRel r] (htour : ∀ u v, u ≠ v → (r u v ↔ ¬ r v u))
    (n : ℕ) (hn : 2 ≤ n) (hV : Fintype.card V = 2 * n - 2) :
    ∃ v : V, ∃ N : Finset V, (∀ w ∈ N, r v w) ∧ n - 1 ≤ N.card := by
  by_contra h
  push_neg at h
  have equal : ∑ v, (univ.filter (r v)).card =
      ∑ v, (univ.filter fun w => r w v).card := by
    simp only [card_filter]
    exact sum_comm
  have nonempty : (univ : Finset V).Nonempty := by
    rw [← card_pos, card_univ, hV]
    omega
  apply not_lt_of_ge equal.ge
  apply sum_lt_sum_of_nonempty nonempty
  intro v _
  have cover : univ.erase v ⊆ univ.filter (r v) ∪ univ.filter (fun w => r w v) := by
    intro w hw
    simp only [mem_union, mem_filter, mem_univ, true_and]
    by_cases hv : r v w
    · exact Or.inl hv
    exact Or.inr ((htour w v (mem_erase.mp hw).1).2 hv)
  have bound := (card_le_card cover).trans (card_union_le _ _)
  rw [card_erase_of_mem (mem_univ v), card_univ, hV] at bound
  have small := h v (univ.filter (r v)) (fun w hw => (mem_filter.mp hw).2)
  omega

theorem OMA.solution :
    OMA.R_SumnerUniversalTournamentConjecture_sumner_conjecture_variants_large_n_R2.H1 := by
  intro n hn W _ _ D _ hW _hD hc V _ _ G _ hV hG
  obtain ⟨c, hc⟩ := hc
  have hirr : ∀ v, ¬ G.Adj v v := hG.1
  have htour : ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u) := hG.2
  have hs : ((univ : Finset W).erase c).card = n - 1 := by
    rw [card_erase_of_mem (mem_univ c), card_univ, hW]
  -- an injective map sending `c` to `v` and every other vertex into `N`
  have build : ∀ (v : V) (N : Finset V), (∀ w ∈ N, w ≠ v) → n - 1 ≤ N.card →
      ∃ f : W → V, Function.Injective f ∧ f c = v ∧ ∀ x, x ≠ c → f x ∈ N := by
    intro v N hNv hcard
    have hne : Nonempty (((univ : Finset W).erase c) ↪ N) := by
      apply Function.Embedding.nonempty_of_card_le
      rw [Fintype.card_coe, Fintype.card_coe, hs]
      exact hcard
    obtain ⟨e⟩ := hne
    let f : W → V := fun x =>
      if h : x = c then v else (e ⟨x, mem_erase.2 ⟨h, mem_univ x⟩⟩ : V)
    have hfc : f c = v := by simp [f]
    have hfx : ∀ x (h : x ≠ c), f x = (e ⟨x, mem_erase.2 ⟨h, mem_univ x⟩⟩ : V) :=
      fun x h => by simp [f, h]
    refine ⟨f, ?_, hfc, fun x hx => by rw [hfx x hx]; exact (e _).2⟩
    intro x y hxy
    by_cases hx : x = c <;> by_cases hy : y = c
    · rw [hx, hy]
    · rw [hx, hfc, hfx y hy] at hxy
      exact absurd hxy.symm (hNv _ (e _).2)
    · rw [hy, hfc, hfx x hx] at hxy
      exact absurd hxy (hNv _ (e _).2)
    · rw [hfx x hx, hfx y hy] at hxy
      have := e.injective (Subtype.ext hxy)
      simpa using this
  rcases hc with hout | hin
  · -- out-star: the centre goes to a vertex of out-degree at least n - 1
    obtain ⟨v, N, hN, hv⟩ := exists_big G.Adj htour n hn hV
    obtain ⟨f, hf, hfc, hfN⟩ := build v N (fun w hw hwv => hirr v (hwv ▸ hN w hw)) hv
    refine ⟨{ toFun := f, map_adj' := ?_ }, hf⟩
    intro x y hxy
    obtain ⟨rfl, hy⟩ := (hout x y).1 hxy
    rw [hfc]
    exact hN _ (hfN y hy)
  · -- in-star: the centre goes to a vertex of in-degree at least n - 1
    obtain ⟨v, N, hN, hv⟩ := exists_big (fun a b => G.Adj b a)
      (fun u v h => htour v u (Ne.symm h)) n hn hV
    obtain ⟨f, hf, hfc, hfN⟩ := build v N (fun w hw hwv => hirr v (hwv ▸ hN w hw)) hv
    refine ⟨{ toFun := f, map_adj' := ?_ }, hf⟩
    intro x y hxy
    obtain ⟨hx, rfl⟩ := (hin x y).1 hxy
    rw [hfc]
    exact hN _ (hfN x hx)
