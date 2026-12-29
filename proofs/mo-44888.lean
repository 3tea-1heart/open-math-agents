import OMAStatements.S_mo_44888

open Finset OMA.S_mo_44888

theorem OMA.solution : type_of% @OMA.S_mo_44888.main := by
  intro U I _ _ _ s k p hp
  have G (S : Finset _) : S.gcd (row s p) = 1 ↔ ∀ x, ∃ i ∈ S, covers s i x := by
    simp only [Nat.eq_one_iff_not_exists_prime_dvd, Finset.dvd_gcd_iff, row]
    refine ⟨fun h x => ?_, fun h q hq g => ?_⟩
    · have := h _ (hp x)
      simp [(hp x).prime.dvd_finsetProd_iff, Nat.prime_dvd_prime_iff_eq, hp] at this
      grind
    · simp only [hq.prime.dvd_finsetProd_iff, Nat.prime_dvd_prime_iff_eq hq (hp _)] at g
      have ⟨i, m, _⟩ := h (Classical.arbitrary _)
      have ⟨x, _, e⟩ := g i m
      have := h x
      grind [p.injective.eq_iff]
  simp only [G]
  refine ⟨by simp [fallback], fun x => ⟨.inr x.2, by simp [fallback, covers]⟩, fun ⟨S, a, h⟩ => ?_, fun ⟨T, a, h⟩ => ⟨T.map .inl, by simpa, fun x => by simpa [covers] using h x.1⟩⟩
  have ⟨j, _, b⟩ := exists_mem_notMem_of_card_lt_card (s := S.toRight) (t := .univ) (by grind [card_fin,card_toRight_le])
  exact ⟨S.toLeft, card_toLeft_le.trans a, fun x => by have := h (x, j); simp_all [covers]⟩
