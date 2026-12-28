import OMAReductions.R_mo_210576_R1_H2_R1_H2_R1

-- Credit: @amp2600. Hall matching for the doubled centers of @bigdegenenergy.
-- Source: https://mathoverflow.net/questions/210576

open Finset

theorem OMA.solution : OMA.R_mo_210576_R1_H2_R1_H2_R1.H3 := by
  intro V _ _ G _ C hC hall
  classical
  let t (i : ↥C × Fin 2) := (univ : Finset {u : V // u ∉ C}).filter
    fun u => G.Adj u.val i.1.val
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hall
  have bij : Function.Bijective f := by
    refine (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, ?_⟩
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype_compl (· ∈ C)]
    simp only [Fintype.card_coe]
    omega
  let D (u v : V) := ∃ i, (f i).val = u ∧ i.1.val = v
  have spec {u v} (h : D u v) : u ∉ C ∧ v ∈ C ∧ G.Adj u v := by
    obtain ⟨i, rfl, rfl⟩ := h
    exact ⟨(f i).property, i.1.property, (mem_filter.mp (hf i)).2⟩
  let g (u v : V) : ZMod 3 := (if D u v then 1 else 0) - (if D v u then 1 else 0)
  have row (i : ↥C × Fin 2) (v : V) :
      g (f i).val v = if i.1.val = v then 1 else 0 := by
    have back : ¬ D v (f i).val := fun h => (f i).property (spec h).2.1
    have front : D (f i).val v ↔ i.1.val = v := by
      refine ⟨?_, fun h => ⟨i, rfl, h⟩⟩
      rintro ⟨j, hj, hv⟩
      exact hinj (Subtype.ext hj) ▸ hv
    simp [g, back, front]
  have skew (u v : V) : g v u = -g u v := by simp only [g, neg_sub]
  refine ⟨g, ⟨⟨?_, skew⟩, ?_⟩, ?_⟩
  · intro u v h
    by_contra hn
    simp [g, show ¬ D u v from fun h => hn (spec h).2.2,
      show ¬ D v u from fun h => hn (spec h).2.2.symm] at h
  · intro v
    by_cases hv : v ∈ C
    · let c : ↥C := ⟨v, hv⟩
      rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ C) (fun u => g u v)]
      have center (u : ↥C) : g u.val v = 0 := by
        simp [g, show ¬ D u.val v from fun h => (spec h).1 u.property,
          show ¬ D v u.val from fun h => (spec h).1 hv]
      simp only [center, sum_const_zero, zero_add]
      rw [← (Equiv.ofBijective f bij).sum_comp (fun u => g u.val v)]
      have pick (i : ↥C × Fin 2) :
          g (f i).val v = if i.1 = c then 1 else 0 := by
        simp [row, Subtype.ext_iff, c]
      change (∑ i, g (f i).val v) = 2
      simp only [pick, Fintype.sum_prod_type, Fin.sum_univ_two, sum_add_distrib]
      simp [one_add_one_eq_two]
    · obtain ⟨i, hi⟩ := bij.2 ⟨v, hv⟩
      rw [← show (f i).val = v from congrArg Subtype.val hi]
      simp_rw [skew (f i).val, row]
      rw [sum_neg_distrib]
      simp
      decide
  · have cost (v : V) : (univ.filter fun u => g v u = 1).card = if v ∉ C then 1 else 0 := by
      by_cases hv : v ∈ C
      · have no (u : V) : g v u ≠ 1 := by
          have hn : ¬ D v u := fun h => (spec h).1 hv
          by_cases h : D u v <;> simp [g, hn, h]
          decide
        simp [no, hv]
      · obtain ⟨i, hi⟩ := bij.2 ⟨v, hv⟩
        rw [if_pos hv, ← show (f i).val = v from congrArg Subtype.val hi]
        have e : (univ.filter fun u => g (f i).val u = 1) = {i.1.val} := by
          ext u
          by_cases h : i.1.val = u
          · subst u; simp [row]
          · simp [row, h, Ne.symm h]
        rw [e, card_singleton]
    simp_rw [cost]
    rw [sum_boole, ← Fintype.card_subtype, Fintype.card_subtype_compl (· ∈ C)]
    simp only [Fintype.card_coe, Nat.cast_id]
    omega
