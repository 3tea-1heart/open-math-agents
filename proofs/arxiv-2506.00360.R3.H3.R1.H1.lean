import OMAReductions.R_arxiv_2506_00360_R3_H3_R1
import Mathlib

/-!
# Proof of `arxiv-2506.00360.R3.H3.R1.H1`

The transpositions `T` in `S_4` do not tile `S_4`.
Every transposition has sign `-1`, and `|T| ≤ 6`, whereas `S_4` contains at least `7` odd
permutations (all six transpositions together with a `4`-cycle). Consequently, if `T` tiled `S_4`
with complement `Y`, the set of even elements of `Y` could not be a subsingleton. Taking two
distinct even elements `y₁, y₂ ∈ Y`, the even permutation `y₂ * y₁⁻¹ ∈ A_4` is a product `t₁ * t₂`
of two transpositions in `T`, yielding `t₂ * y₁ = t₁ * y₂` and contradicting unique factorization.
-/

namespace OMA.P_arxiv_2506_00360_R3_H3_R1_H1

open OMA.S_arxiv_2506_00360 Finset

private lemma mem_transpositions_symm {i j : Fin 4} (h : i ≠ j) :
    Equiv.swap i j ∈ transpositions 4 :=
  ⟨i, j, h, rfl⟩

private lemma sign_of_mem_transpositions {t : SymmetricGroup 4} (ht : t ∈ transpositions 4) :
    Equiv.Perm.sign t = -1 := by
  rcases ht with ⟨i, j, hij, rfl⟩
  exact Equiv.Perm.sign_swap hij

private lemma mul_self_of_mem_transpositions {t : SymmetricGroup 4} (ht : t ∈ transpositions 4) :
    t * t = 1 := by
  rcases ht with ⟨i, j, _, rfl⟩
  exact Equiv.swap_mul_self i j

private lemma swap_eq_min_max (i j : Fin 4) :
    Equiv.swap i j = Equiv.swap (min i j) (max i j) := by
  rcases le_total i j with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Equiv.swap_comm]

private def orderedPairs : Finset (Fin 4 × Fin 4) :=
  univ.filter fun p => p.1 < p.2

private lemma card_orderedPairs : orderedPairs.card = 6 := by
  decide

private def sevenOdds : Finset (SymmetricGroup 4) :=
  {Equiv.swap (0 : Fin 4) 1, Equiv.swap 0 2, Equiv.swap 0 3,
   Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3}

private lemma card_sevenOdds : sevenOdds.card = 7 := by
  decide

private lemma sign_of_mem_sevenOdds {g : SymmetricGroup 4} (hg : g ∈ sevenOdds) :
    Equiv.Perm.sign g = -1 := by
  simp only [sevenOdds, mem_insert, mem_singleton] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Equiv.Perm.sign_swap (by decide)
  · exact Equiv.Perm.sign_swap (by decide)
  · exact Equiv.Perm.sign_swap (by decide)
  · exact Equiv.Perm.sign_swap (by decide)
  · exact Equiv.Perm.sign_swap (by decide)
  · exact Equiv.Perm.sign_swap (by decide)
  · rw [map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    decide

private lemma even_eq_mul_transpositions (σ : SymmetricGroup 4) (hσ : Equiv.Perm.sign σ = 1) :
    ∃ t₁ t₂ : SymmetricGroup 4,
      t₁ ∈ transpositions 4 ∧ t₂ ∈ transpositions 4 ∧ t₁ * t₂ = σ := by
  by_cases h1 : σ = 1
  · subst h1
    refine ⟨Equiv.swap 0 1, Equiv.swap 0 1,
      mem_transpositions_symm (by decide), mem_transpositions_symm (by decide), ?_⟩
    exact Equiv.swap_mul_self 0 1
  · by_cases hfix : ∃ a : Fin 4, σ a = a
    · obtain ⟨a, ha⟩ := hfix
      have hmove : ∃ b : Fin 4, σ b ≠ b := by
        by_contra h
        push Not at h
        exact h1 (Equiv.ext h)
      obtain ⟨b, hb⟩ := hmove
      have hba : b ≠ a := fun h => hb (by rw [h, ha])
      set c := σ b
      have hca : c ≠ a := fun h => hba (σ.injective (h.trans ha.symm))
      have hcb : c ≠ b := hb
      have hsc_ne_a : σ c ≠ a := fun h => hca (σ.injective (h.trans ha.symm))
      have hsc_ne_c : σ c ≠ c := fun h => hcb (σ.injective h)
      have hsc_ne_b : σ c ≠ b := by
        intro hsc
        have heq : σ = Equiv.swap b c := by
          apply Equiv.ext
          intro x
          have hx : x = a ∨ x = b ∨ x = c ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c) := by
            by_cases hxa : x = a
            · exact Or.inl hxa
            · by_cases hxb : x = b
              · exact Or.inr (Or.inl hxb)
              · by_cases hxc : x = c
                · exact Or.inr (Or.inr (Or.inl hxc))
                · exact Or.inr (Or.inr (Or.inr ⟨hxa, hxb, hxc⟩))
          rcases hx with rfl | rfl | rfl | ⟨hxa, hxb, hxc⟩
          · rw [ha, Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm]
          · rw [Equiv.swap_apply_left]
          · rw [hsc, Equiv.swap_apply_right]
          · have h1' : σ x ≠ a := fun h => hxa (σ.injective (h.trans ha.symm))
            have h2' : σ x ≠ c := fun h => hxb (σ.injective h)
            have h3' : σ x ≠ b := fun h => hxc (σ.injective (h.trans hsc.symm))
            have hcard : ({a, b, c, x} : Finset (Fin 4)).card = 4 := by
              rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
                card_singleton]
              · simp [hxc.symm]
              · simp [hcb.symm, hxb.symm]
              · simp [hba.symm, hca.symm, hxa.symm]
            have huniv : ({a, b, c, x} : Finset (Fin 4)) = univ :=
              eq_univ_of_card _ (by simpa using hcard)
            have hmem : σ x ∈ ({a, b, c, x} : Finset (Fin 4)) := by
              rw [huniv]; exact mem_univ _
            simp only [mem_insert, mem_singleton] at hmem
            have hsx : σ x = x := by tauto
            rw [hsx, Equiv.swap_apply_of_ne_of_ne hxb hxc]
        rw [heq, Equiv.Perm.sign_swap hcb.symm] at hσ
        exact absurd hσ (by decide)
      set d := σ c
      have hda : d ≠ a := hsc_ne_a
      have hdb : d ≠ b := hsc_ne_b
      have hdc : d ≠ c := hsc_ne_c
      have huniv : ({a, b, c, d} : Finset (Fin 4)) = univ := by
        apply eq_univ_of_card
        rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
        · simp
        · simp [hdc.symm]
        · simp [hcb.symm, hdb.symm]
        · simp [hba.symm, hca.symm, hda.symm]
      have hsd : σ d = b := by
        have hmem : σ d ∈ ({a, b, c, d} : Finset (Fin 4)) := by
          rw [huniv]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hmem
        have h1' : σ d ≠ a := fun h => hda (σ.injective (h.trans ha.symm))
        have h2' : σ d ≠ c := fun h => hdb (σ.injective h)
        have h3' : σ d ≠ d := fun h => hdc (σ.injective h)
        tauto
      refine ⟨Equiv.swap b d, Equiv.swap b c,
        mem_transpositions_symm hdb.symm, mem_transpositions_symm hcb.symm, ?_⟩
      apply Equiv.ext
      intro x
      have hmem : x ∈ ({a, b, c, d} : Finset (Fin 4)) := by
        rw [huniv]; exact mem_univ _
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hba.symm hca.symm,
          Equiv.swap_apply_of_ne_of_ne hba.symm hda.symm, ha]
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne hcb hdc.symm]
        rfl
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left]
        rfl
      · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hdb hdc,
          Equiv.swap_apply_right, hsd]
    · push Not at hfix
      set b := σ 0
      have hb0 : b ≠ 0 := hfix 0
      by_cases hsb : σ b = 0
      · have hex : ∃ c : Fin 4, c ≠ 0 ∧ c ≠ b := by
          by_contra h
          push Not at h
          have hsub : (univ : Finset (Fin 4)) ⊆ {0, b} := by
            intro x _
            simp only [mem_insert, mem_singleton]
            by_cases hx0 : x = 0
            · exact Or.inl hx0
            · exact Or.inr (h x hx0)
          have hle := card_le_card hsub
          have h2 : ({0, b} : Finset (Fin 4)).card ≤ 2 := card_le_two
          simp at hle
          omega
        obtain ⟨c, hc0, hcb⟩ := hex
        set d := σ c
        have hd0 : d ≠ 0 := fun h => hcb (σ.injective (h.trans hsb.symm))
        have hdb : d ≠ b := fun h => hc0 (σ.injective h)
        have hdc : d ≠ c := hfix c
        have huniv : ({0, b, c, d} : Finset (Fin 4)) = univ := by
          apply eq_univ_of_card
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp
          · simp [hdc.symm]
          · simp [hcb.symm, hdb.symm]
          · simp [hb0.symm, hc0.symm, hd0.symm]
        have hsd : σ d = c := by
          have hmem : σ d ∈ ({0, b, c, d} : Finset (Fin 4)) := by
            rw [huniv]; exact mem_univ _
          simp only [mem_insert, mem_singleton] at hmem
          have h1' : σ d ≠ 0 := fun h => hdb (σ.injective (h.trans hsb.symm))
          have h2' : σ d ≠ b := fun h => hd0 (σ.injective h)
          have h3' : σ d ≠ d := hfix d
          tauto
        refine ⟨Equiv.swap 0 b, Equiv.swap c d,
          mem_transpositions_symm hb0.symm, mem_transpositions_symm hdc.symm, ?_⟩
        apply Equiv.ext
        intro x
        have hmem : x ∈ ({0, b, c, d} : Finset (Fin 4)) := by
          rw [huniv]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc0.symm hd0.symm,
            Equiv.swap_apply_left]
          rfl
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hcb.symm hdb.symm,
            Equiv.swap_apply_right, hsb]
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hd0 hdb]
          rfl
        · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right,
            Equiv.swap_apply_of_ne_of_ne hc0 hcb, hsd]
      · set c := σ b
        have hc0 : c ≠ 0 := hsb
        have hcb : c ≠ b := hfix b
        set d := σ c
        have hd0 : d ≠ 0 := by
          intro h
          have hex : ∃ e : Fin 4, e ≠ 0 ∧ e ≠ b ∧ e ≠ c := by
            by_contra he
            push Not at he
            have hsub : (univ : Finset (Fin 4)) ⊆ {0, b, c} := by
              intro x _
              simp only [mem_insert, mem_singleton]
              by_cases hx0 : x = 0
              · exact Or.inl hx0
              · by_cases hxb : x = b
                · exact Or.inr (Or.inl hxb)
                · exact Or.inr (Or.inr (he x hx0 hxb))
            have hle := card_le_card hsub
            have h3 : ({0, b, c} : Finset (Fin 4)).card ≤ 3 := by
              calc ({0, b, c} : Finset (Fin 4)).card
                  ≤ ({b, c} : Finset (Fin 4)).card + 1 := card_insert_le _ _
                _ ≤ 2 + 1 := Nat.add_le_add_right card_le_two 1
            simp at hle
            omega
          obtain ⟨e, he0, heb, hec⟩ := hex
          have huniv : ({0, b, c, e} : Finset (Fin 4)) = univ := by
            apply eq_univ_of_card
            rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
              card_singleton]
            · simp
            · simp [hec.symm]
            · simp [hcb.symm, heb.symm]
            · simp [hb0.symm, hc0.symm, he0.symm]
          have hmem : σ e ∈ ({0, b, c, e} : Finset (Fin 4)) := by
            rw [huniv]; exact mem_univ _
          simp only [mem_insert, mem_singleton] at hmem
          have h1' : σ e ≠ 0 := fun h' => hec (σ.injective (h'.trans h.symm))
          have h2' : σ e ≠ b := fun h' => he0 (σ.injective h')
          have h3' : σ e ≠ c := fun h' => heb (σ.injective h')
          have h4' : σ e ≠ e := hfix e
          tauto
        have hdb : d ≠ b := fun h => hc0 (σ.injective h)
        have hdc : d ≠ c := hfix c
        have huniv : ({0, b, c, d} : Finset (Fin 4)) = univ := by
          apply eq_univ_of_card
          rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
          · simp
          · simp [hdc.symm]
          · simp [hcb.symm, hdb.symm]
          · simp [hb0.symm, hc0.symm, hd0.symm]
        have hsd : σ d = 0 := by
          have hmem : σ d ∈ ({0, b, c, d} : Finset (Fin 4)) := by
            rw [huniv]; exact mem_univ _
          simp only [mem_insert, mem_singleton] at hmem
          have h1' : σ d ≠ b := fun h => hd0 (σ.injective h)
          have h2' : σ d ≠ c := fun h => hdb (σ.injective h)
          have h3' : σ d ≠ d := hfix d
          tauto
        have heq : σ = Equiv.swap 0 d * Equiv.swap 0 c * Equiv.swap 0 b := by
          apply Equiv.ext
          intro x
          have hmem : x ∈ ({0, b, c, d} : Finset (Fin 4)) := by
            rw [huniv]; exact mem_univ _
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hb0 hcb.symm,
              Equiv.swap_apply_of_ne_of_ne hb0 hdb.symm]
            rfl
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne hc0 hdc.symm]
            rfl
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hc0 hcb,
              Equiv.swap_apply_right, Equiv.swap_apply_left]
            rfl
          · simp [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd0 hdb,
              Equiv.swap_apply_of_ne_of_ne hd0 hdc, Equiv.swap_apply_right, hsd]
        rw [heq, map_mul, map_mul,
          Equiv.Perm.sign_swap hd0.symm,
          Equiv.Perm.sign_swap hc0.symm,
          Equiv.Perm.sign_swap hb0.symm] at hσ
        exact absurd hσ (by decide)

theorem not_tiles_transpositions_four : ¬ Tiles (transpositions 4) := by
  classical
  rintro ⟨_, Y, _, hY⟩
  have htwo : ∃ y₁ y₂ : SymmetricGroup 4,
      y₁ ∈ Y ∧ y₂ ∈ Y ∧ Equiv.Perm.sign y₁ = 1 ∧ Equiv.Perm.sign y₂ = 1 ∧ y₁ ≠ y₂ := by
    by_contra hsub
    push Not at hsub
    have hpair : ∀ g ∈ sevenOdds,
        ∃ p ∈ orderedPairs, ∃ y ∈ Y, Equiv.Perm.sign y = 1 ∧ Equiv.swap p.1 p.2 * y = g := by
      intro g hg
      obtain ⟨⟨t, y⟩, ⟨ht, hy, hty⟩, _⟩ := hY g
      rcases ht with ⟨i, j, hij, rfl⟩
      have hsy : Equiv.Perm.sign y = 1 := by
        have h1 : Equiv.Perm.sign (Equiv.swap i j * y) = -1 := by
          rw [hty]; exact sign_of_mem_sevenOdds hg
        rw [map_mul, Equiv.Perm.sign_swap hij] at h1
        rcases Int.units_eq_one_or (Equiv.Perm.sign y) with h | h
        · exact h
        · rw [h] at h1; exact absurd h1 (by decide)
      refine ⟨(min i j, max i j), ?_, y, hy, hsy, ?_⟩
      · simp only [orderedPairs, mem_filter, mem_univ, true_and]
        exact min_lt_max.mpr hij
      · rw [← swap_eq_min_max]; exact hty
    choose pf hpf yf hyf hsyf hmul using hpair
    have hcard : sevenOdds.card ≤ orderedPairs.card := by
      apply Finset.card_le_card_of_injOn (fun g => if hg : g ∈ sevenOdds then pf g hg else (0, 1))
      · intro g hg
        have hg' : g ∈ sevenOdds := hg
        simpa [dif_pos hg'] using hpf g hg'
      · intro g₁ hg₁ g₂ hg₂ heq
        have hg₁' : g₁ ∈ sevenOdds := hg₁
        have hg₂' : g₂ ∈ sevenOdds := hg₂
        simp only [dif_pos hg₁', dif_pos hg₂'] at heq
        have hy_eq : yf g₁ hg₁' = yf g₂ hg₂' :=
          hsub (yf g₁ hg₁') (yf g₂ hg₂') (hyf g₁ hg₁') (hyf g₂ hg₂') (hsyf g₁ hg₁') (hsyf g₂ hg₂')
        rw [← hmul g₁ hg₁', ← hmul g₂ hg₂', heq, hy_eq]
    rw [card_sevenOdds, card_orderedPairs] at hcard
    omega
  obtain ⟨y₁, y₂, hy₁, hy₂, hsy₁, hsy₂, hne⟩ := htwo
  have hsign_prod : Equiv.Perm.sign (y₂ * y₁⁻¹) = 1 := by
    rw [map_mul, map_inv, hsy₂, hsy₁]
    decide
  obtain ⟨t₁, t₂, ht₁, ht₂, hprod⟩ := even_eq_mul_transpositions (y₂ * y₁⁻¹) hsign_prod
  have heq : t₂ * y₁ = t₁ * y₂ := by
    calc t₂ * y₁ = (t₁ * t₁) * t₂ * y₁ := by rw [mul_self_of_mem_transpositions ht₁, one_mul]
      _ = t₁ * (t₁ * t₂) * y₁ := by group
      _ = t₁ * (y₂ * y₁⁻¹) * y₁ := by rw [hprod]
      _ = t₁ * y₂ := by group
  obtain ⟨⟨t, y⟩, _, huniq⟩ := hY (t₂ * y₁)
  have h1 : (t₂, y₁) = (t, y) := huniq (t₂, y₁) ⟨ht₂, hy₁, rfl⟩
  have h2 : (t₁, y₂) = (t, y) := huniq (t₁, y₂) ⟨ht₁, hy₂, heq.symm⟩
  have h3 : (t₂, y₁) = (t₁, y₂) := h1.trans h2.symm
  exact hne (Prod.mk.inj h3).2

end OMA.P_arxiv_2506_00360_R3_H3_R1_H1

theorem OMA.solution : OMA.R_arxiv_2506_00360_R3_H3_R1.H1 := by
  intro n _ hn
  subst hn
  exact OMA.P_arxiv_2506_00360_R3_H3_R1_H1.not_tiles_transpositions_four
