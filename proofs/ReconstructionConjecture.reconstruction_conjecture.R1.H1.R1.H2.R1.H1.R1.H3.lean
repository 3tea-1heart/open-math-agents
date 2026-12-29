import OMAReductions.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1

-- Proof ReconstructionConjecture.reconstruction_conjecture.R1.H1.R1.H2.R1.H1.R1.H3:
-- Align one card G - v ≃g H - τ v by pulling H back along an extension π : Fin n ≃ Fin n
-- sending v ↦ τ v, obtaining K₀ ≃g H that agrees with G on G - v and admits a deck
-- permutation σ₀ fixing v. Among all graphs K ≃g H agreeing with G on G - v (and with a
-- deck permutation σ fixing v), choose K minimizing |symmDiff (G.neighborFinset v) (K.neighborFinset v)|.
-- If a ∈ N_G(v) \ N_K(v) and b ∈ N_K(v) \ N_G(v) were twins in G - v, swapping a ↔ b
-- in K preserves G - v, preserves σ v = v (conjugating σ by swap a b), preserves K ≃g H,
-- and strictly decreases the symmetric difference cardinality by 2, contradicting minimality.
-- Agent: Antigravity
-- Model: Gemini

namespace OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H3

open SimpleGraph Finset
open scoped Classical

private lemma iso_induce_compl_of_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (π : H ≃g G) (x : Fin n) :
    Nonempty (H.induce {x}ᶜ ≃g G.induce {π x}ᶜ) := by
  refine ⟨⟨{
    toFun := fun u => ⟨π u.val, fun h => u.property (π.injective h)⟩
    invFun := fun u => ⟨π.symm u.val, fun h => u.property (by
      have h1 : π.symm u.val = x := h
      exact Set.mem_singleton_iff.mpr (by simpa [h1] using (π.apply_symm_apply u.val).symm))⟩
    left_inv := fun u => Subtype.ext (π.symm_apply_apply u.val)
    right_inv := fun u => Subtype.ext (π.apply_symm_apply u.val)
  }, ?_⟩⟩
  intro a b
  exact π.map_rel_iff

private def comapIso {n : ℕ} (H : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    H.comap π ≃g H where
  toEquiv := π
  map_rel_iff' := Iff.rfl

private noncomputable def diffCard {n : ℕ} (G K : SimpleGraph (Fin n)) (v : Fin n) : ℕ :=
  (Finset.univ.filter fun u : Fin n => ¬ (G.Adj v u ↔ K.Adj v u)).card

end OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H3

open SimpleGraph Finset ReconstructionConjecture
open OMA.P_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1_H3
open scoped Classical in
theorem OMA.solution : OMA.R_ReconstructionConjecture_reconstruction_conjecture_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro n G H hhyp hni v
  obtain ⟨τ, hτ⟩ := hhyp
  obtain ⟨fv⟩ := hτ v
  -- Extend fv : G - v ≃g H - τ v to a permutation π : Fin n ≃ Fin n with π v = τ v
  let toF : Fin n → Fin n := fun u => if h : u = v then τ v else (fv ⟨u, h⟩).val
  let invF : Fin n → Fin n := fun w => if h : w = τ v then v else (fv.symm ⟨w, h⟩).val
  let π : Equiv.Perm (Fin n) := {
    toFun := toF
    invFun := invF
    left_inv := fun u => by
      dsimp only [toF, invF]
      by_cases hu : u = v
      · simp [hu]
      · simp only [dif_neg hu]
        have hne : (fv ⟨u, hu⟩).val ≠ τ v := (fv ⟨u, hu⟩).property
        simp [dif_neg hne]
    right_inv := fun w => by
      dsimp only [toF, invF]
      by_cases hw : w = τ v
      · simp [hw]
      · simp only [dif_neg hw]
        have hne : (fv.symm ⟨w, hw⟩).val ≠ v := (fv.symm ⟨w, hw⟩).property
        simp [dif_neg hne]
  }
  let K0 : SimpleGraph (Fin n) := H.comap π
  let σ0 : Equiv.Perm (Fin n) := τ.trans π.symm
  have hGood0 : ∃ K : SimpleGraph (Fin n),
      Nonempty (K ≃g H) ∧
      (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
      (∃ σ : Equiv.Perm (Fin n), σ v = v ∧ ∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ)) := by
    refine ⟨K0, ⟨comapIso H π⟩, ?_, σ0, ?_, ?_⟩
    · intro a b ha hb
      change G.Adj a b ↔ H.Adj (π a) (π b)
      have hpa : π a = (fv ⟨a, ha⟩).val := by simp [π, toF, ha]
      have hpb : π b = (fv ⟨b, hb⟩).val := by simp [π, toF, hb]
      rw [hpa, hpb]
      exact (fv.map_rel_iff (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)).symm
    · change π.symm (τ v) = v
      have htv : π v = τ v := by simp [π, toF]
      rw [← htv, π.symm_apply_apply]
    · intro x
      obtain ⟨gx⟩ := hτ x
      obtain ⟨hx⟩ := iso_induce_compl_of_iso (comapIso H π).symm (τ x)
      refine ⟨gx.trans ?_⟩
      have heq : (comapIso H π).symm (τ x) = σ0 x := rfl
      exact heq ▸ hx
  -- Minimize diffCard G K v over all good K
  let good : SimpleGraph (Fin n) → Prop := fun K =>
    Nonempty (K ≃g H) ∧
    (∀ a b, a ≠ v → b ≠ v → (G.Adj a b ↔ K.Adj a b)) ∧
    (∃ σ : Equiv.Perm (Fin n), σ v = v ∧ ∀ x, Nonempty (G.induce {x}ᶜ ≃g K.induce {σ x}ᶜ))
  have hex_min : ∃ K : SimpleGraph (Fin n), good K ∧ ∀ K' : SimpleGraph (Fin n), good K' → diffCard G K v ≤ diffCard G K' v := by
    let P : ℕ → Prop := fun m => ∃ K, good K ∧ diffCard G K v = m
    have hPne : ∃ m, P m := by
      obtain ⟨K0, hK0⟩ := hGood0
      exact ⟨diffCard G K0 v, K0, hK0, rfl⟩
    let m0 := Nat.find hPne
    obtain ⟨K, hKg, hKm⟩ := Nat.find_spec hPne
    refine ⟨K, hKg, fun K' hK' => ?_⟩
    rw [hKm]
    exact Nat.find_min' hPne ⟨K', hK', rfl⟩
  obtain ⟨K, ⟨⟨eKH⟩, hagree, σ, hσv, hσc⟩, hmin⟩ := hex_min
  refine ⟨K, σ, hagree, ?_, ?_, hσv, hσc⟩
  · intro a b hva hKva hGvb hKvb htwin
    have hav : a ≠ v := hva.ne'
    have hbv : b ≠ v := hKvb.ne'
    have hab : a ≠ b := fun h => by subst h; exact hKva hKvb
    let sw : Equiv.Perm (Fin n) := Equiv.swap a b
    let K' : SimpleGraph (Fin n) := K.comap sw
    have hsw_v : sw v = v := Equiv.swap_apply_of_ne_of_ne hav.symm hbv.symm
    have hK'_good : good K' := by
      refine ⟨⟨(comapIso K sw).trans eKH⟩, ?_, σ.trans sw, ?_, ?_⟩
      · intro x y hx hy
        rw [hagree x y hx hy]
        change K.Adj x y ↔ K.Adj (sw x) (sw y)
        have hxa : x ≠ v := hx; have hyb : y ≠ v := hy
        have hswap_adj : ∀ z, z ≠ v → z ≠ a → z ≠ b → (K.Adj a z ↔ K.Adj b z) := by
          intro z hzv hza hzb
          rw [← hagree a z hav hzv, ← hagree b z hbv hzv]
          exact htwin z hzv hza hzb
        by_cases hxa' : x = a
        · rw [hxa']
          by_cases hya' : y = a
          · rw [hya']; simp [sw]
          · by_cases hyb' : y = b
            · rw [hyb']; simp [sw, K.adj_comm]
            · rw [show sw a = b from Equiv.swap_apply_left a b,
                  show sw y = y from Equiv.swap_apply_of_ne_of_ne hya' hyb']
              exact hswap_adj y hy hya' hyb'
        · by_cases hxb' : x = b
          · rw [hxb']
            by_cases hya' : y = a
            · rw [hya']; simp [sw, K.adj_comm]
            · by_cases hyb' : y = b
              · rw [hyb']; simp [sw]
              · rw [show sw b = a from Equiv.swap_apply_right a b,
                    show sw y = y from Equiv.swap_apply_of_ne_of_ne hya' hyb']
                exact (hswap_adj y hy hya' hyb').symm
          · rw [show sw x = x from Equiv.swap_apply_of_ne_of_ne hxa' hxb']
            by_cases hya' : y = a
            · rw [hya', show sw a = b from Equiv.swap_apply_left a b, K.adj_comm, K.adj_comm (u := x) (v := b)]
              exact hswap_adj x hx hxa' hxb'
            · by_cases hyb' : y = b
              · rw [hyb', show sw b = a from Equiv.swap_apply_right a b, K.adj_comm, K.adj_comm (u := x) (v := a)]
                exact (hswap_adj x hx hxa' hxb').symm
              · rw [show sw y = y from Equiv.swap_apply_of_ne_of_ne hya' hyb']
      · change sw (σ v) = v
        rw [hσv, hsw_v]
      · intro x
        obtain ⟨fx⟩ := hσc x
        obtain ⟨hx⟩ := iso_induce_compl_of_iso (comapIso K sw).symm (σ x)
        exact ⟨fx.trans hx⟩
    have hlt : diffCard G K' v < diffCard G K v := by
      let S := Finset.univ.filter fun u : Fin n => ¬ (G.Adj v u ↔ K.Adj v u)
      let S' := Finset.univ.filter fun u : Fin n => ¬ (G.Adj v u ↔ K'.Adj v u)
      have hsub : S' ⊂ S := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro u hu
          simp only [S', S, mem_filter, mem_univ, true_and] at hu ⊢
          by_cases hua : u = a
          · subst hua; exact fun h => hKva (h.mp hva)
          · by_cases hub : u = b
            · subst hub; exact fun h => hGvb (h.mpr hKvb)
            · have hsw_u : sw u = u := Equiv.swap_apply_of_ne_of_ne hua hub
              change ¬ (G.Adj v u ↔ K.Adj (sw v) (sw u)) at hu
              rwa [hsw_v, hsw_u] at hu
        · intro heq
          have ha_in : a ∈ S := mem_filter.mpr ⟨mem_univ _, fun h => hKva (h.mp hva)⟩
          have ha_not : a ∉ S' := by
            simp only [S', mem_filter, mem_univ, true_and, not_not]
            change G.Adj v a ↔ K.Adj (sw v) (sw a)
            rw [hsw_v, Equiv.swap_apply_left]
            exact ⟨fun _ => hKvb, fun _ => hva⟩
          exact ha_not (heq ▸ ha_in)
      exact card_lt_card hsub
    exact absurd (hmin K' hK'_good) (not_le_of_gt hlt)
  · intro ⟨e⟩
    exact hni ⟨e.trans eKH⟩
