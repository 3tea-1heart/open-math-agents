import OMAReductions.R_santa_claus_config_lp_gap_R1_H2_R1
import Mathlib.Algebra.BigOperators.Fin

-- Step santa-claus-config-lp-gap.R1.H2.R1.H1: hypothesis H1 of reduction santa-claus-config-lp-gap.R1.H2.R1
-- Credit: @chrisneeley

open Finset

/-- Give each player its own row at index zero and the group's shared
singletons at successor indices. The second coordinates of the singleton
owners miss some player in each group. Read the coloring from the first
coordinates of the original gifts' owners. -/
theorem OMA.solution : OMA.R_santa_claus_config_lp_gap_R1_H2_R1.H1 := by
  classical
  intro m n d T u C hm hd hi cap
  obtain _|d := d
  · omega
  let P := Fin m × Fin (d+1)
  let N := n+m*d
  let e : P ≃ Fin (m*(d+1)) := finProdFinEquiv
  let q : Fin n ⊕ (Fin m × Fin d) ≃ Fin N := Fintype.equivOfCardEq (by simp [N])
  let a := Function.Embedding.inl.trans q.toEmbedding
  let z (i : Fin m) (t : Fin d) := q (.inr (i,t))
  let v (j : Fin N) := Sum.elim u (fun _ => T) (q.symm j)
  let B (l : Fin (m*(d+1))) : Fin (d+1) → Finset (Fin N) :=
    Fin.cons ((C (e.symm l).1 (e.symm l).2).map a) (fun t => {z (e.symm l).1 t})
  refine ⟨_,_,v,B,rfl,rfl,?_,?_,?_⟩
  · intro l b
    cases b using Fin.cases
    · simpa [B,v,a] using hi (e.symm l).1 (e.symm l).2
    · simp [B,v,z]
  · intro j
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    simp only [card_filter, Fin.sum_univ_succ (n:=d)] at cap ⊢
    obtain ⟨j|⟨i,t⟩,rfl⟩ := q.surjective j
    · simpa [B,a,z,mem_map] using cap j
    · rw [sum_eq_single i]
      · simp [B,a,z,mem_map,add_comm]
      · intro l _ ne
        simp [B,a,z,mem_map,Ne.symm ne]
      · simp
  intro A sub dj
  have own (j : Fin N) : ∃ p : P, ∀ r, j ∈ A (e r) → p = r := by
    by_cases h : ∃ p, j ∈ A (e p)
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun r hr => by_contra fun ne =>
        disjoint_left.mp (dj _ _ (e.injective.ne ne)) hp hr⟩
    exact ⟨(⟨0,hm⟩,0),fun r hr => (h ⟨r,hr⟩).elim⟩
  choose g hg using own
  refine ⟨fun j => (g (a j)).1,fun i => ?_⟩
  obtain ⟨b,hb⟩ : ∃ b, ∀ t, (g (z i t)).2 ≠ b := by
    by_contra! h
    have := Fintype.card_le_of_surjective (fun t => (g (z i t)).2) h
    simp at this
  refine ⟨e (i,b),b,?_⟩
  let S := (C i b).filter (fun j => (g (a j)).1 = i)
  have incl : A (e (i,b)) ⊆ S.map a := by
    intro j hj
    obtain ⟨c,_,hc⟩ := mem_biUnion.mp (sub _ hj)
    have H := hg j (i,b) hj
    simp only [B,e.symm_apply_apply] at hc
    cases c using Fin.cases with
    | zero =>
      obtain ⟨l,hl,rfl⟩ := mem_map.mp hc
      exact mem_map.mpr ⟨l,mem_filter.mpr ⟨hl,congrArg Prod.fst H⟩,rfl⟩
    | succ t =>
      simp at hc
      exact (hb t (hc ▸ congrArg Prod.snd H)).elim
  simpa [S,v,a] using sum_le_sum_of_subset (f:=v) incl