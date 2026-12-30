import OMAReductions.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

-- Step Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos151.erdos_151.R3.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1
-- Credit: @bdolan02
-- Reduction by @ThatServerGuy (PR #392415); Formal Conjectures / Erdős Problem 151.

namespace OMA.P_Erdos151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

open Finset SimpleGraph

private lemma clique_eq_pair_of_unique_nbr {n : ℕ} {G : SimpleGraph (Fin n)}
    {W q : Finset (Fin n)} {v j : Fin n}
    (hq : G.IsBigMaximalClique q) (hvq : v ∈ q) (hqsub : q ⊆ insert v W)
    (huniq : ∀ z ∈ W, G.Adj v z → z = j) :
    q = {j, v} := by
  classical
  have hc := hq.2
  obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvq]; omega)
  obtain ⟨hz₀v, hz₀q⟩ := Finset.mem_erase.mp hz₀
  have hjq : j ∈ q := by
    have hz₀W : z₀ ∈ W := (Finset.mem_insert.mp (hqsub hz₀q)).resolve_left hz₀v
    have hzj : z₀ = j := huniq z₀ hz₀W (hq.1.1 hvq hz₀q (Ne.symm hz₀v))
    exact hzj ▸ hz₀q
  ext x
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hxq
    by_cases hxv : x = v
    · exact Or.inr hxv
    · have hxW : x ∈ W := (Finset.mem_insert.mp (hqsub hxq)).resolve_left hxv
      exact Or.inl (huniq x hxW (hq.1.1 hvq hxq (Ne.symm hxv)))
  · rintro (rfl | rfl)
    · exact hjq
    · exact hvq

end OMA.P_Erdos151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1.H1 := by
  classical
  intro n k G M hcov hbig U hUcard hUfree ok A₀ f₀ hok₀
  let Ext : Finset (Finset (Fin n)) :=
    U.powerset.filter fun A => ∃ f : Fin n → Fin n, ok A f ∧ A₀ ⊆ A ∧ ∀ i ∈ A₀, f i = f₀ i
  have hA₀Ext : A₀ ∈ Ext :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hok₀.1, f₀, hok₀, Finset.Subset.rfl, fun _ _ => rfl⟩
  obtain ⟨A, hAExt, hAmax⟩ := Finset.exists_max_image Ext Finset.card ⟨A₀, hA₀Ext⟩
  obtain ⟨_, f, hok, hA₀A, hagree⟩ := Finset.mem_filter.mp hAExt
  refine ⟨A, f, hok, hA₀A, hagree, ?_⟩
  intro v hvW j hjUA
  by_contra hno
  push Not at hno
  have hvU : v ∉ U := fun h => hvW (Finset.mem_union_left _ h)
  have hvImg : v ∉ A.image f := fun h => hvW (Finset.mem_union_right _ h)
  obtain ⟨hjU, hjA⟩ := Finset.mem_sdiff.mp hjUA
  have hScard : (insert v U).card = k := by
    rw [Finset.card_insert_of_notMem hvU]
    exact hUcard
  obtain ⟨t, htM, htU⟩ := hcov (insert v U) hScard
  have hvt : v ∈ t := by
    by_contra hvn
    apply hUfree t htM
    intro x hxt
    exact (Finset.mem_insert.mp (htU hxt)).resolve_left (fun h => hvn (h ▸ hxt))
  have ht_eq : t = {j, v} :=
    OMA.P_Erdos151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.clique_eq_pair_of_unique_nbr
      (hbig t htM) hvt htU (fun z hzU hvz => hno z (Finset.mem_union_left _ hzU) hvz)
  have hjvM : ({j, v} : Finset (Fin n)) ∈ M := ht_eq ▸ htM
  let A' : Finset (Fin n) := insert j A
  let f' : Fin n → Fin n := fun x => if x = j then v else f x
  have hf'_img : A'.image f' = insert v (A.image f) := by
    ext y
    simp only [A', f', Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨x, rfl | hxA, rfl⟩
      · exact Or.inl (by simp)
      · have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
        exact Or.inr ⟨x, hxA, by simp [hxj]⟩
    · rintro (rfl | ⟨x, hxA, rfl⟩)
      · exact ⟨j, Or.inl rfl, by simp⟩
      · have hxj : x ≠ j := fun h => hjA (h ▸ hxA)
        exact ⟨x, Or.inr hxA, by simp [hxj]⟩
  have hok' : ok A' f' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · exact Finset.insert_subset hjU hok.1
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with hxj | hxA <;> rcases hy with hyj | hyA
      · exact hxj.trans hyj.symm
      · have hyne : y ≠ j := fun h => hjA (h ▸ hyA)
        have hvfy : v = f y := by simpa [f', hxj, hyne] using hxy
        exact False.elim (hvImg (Finset.mem_image.mpr ⟨y, hyA, hvfy.symm⟩))
      · have hxne : x ≠ j := fun h => hjA (h ▸ hxA)
        have hfxv : f x = v := by simpa [f', hxne, hyj] using hxy
        exact False.elim (hvImg (Finset.mem_image.mpr ⟨x, hxA, hfxv⟩))
      · have hxne : x ≠ j := fun h => hjA (h ▸ hxA)
        have hyne : y ≠ j := fun h => hjA (h ▸ hyA)
        have hfxy : f x = f y := by simpa [f', hxne, hyne] using hxy
        exact hok.2.1 (Finset.mem_coe.mpr hxA) (Finset.mem_coe.mpr hyA) hfxy
    · rw [hf'_img, Finset.disjoint_insert_left]
      exact ⟨hvU, hok.2.2.1⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hiA
      · simpa [f'] using hjvM
      · have hij : i ≠ j := fun h => hjA (h ▸ hiA)
        simpa [f', hij] using hok.2.2.2.1 i hiA
    · intro q hqM hqsub
      rw [hf'_img, Finset.union_insert] at hqsub
      by_cases hvq : v ∈ q
      · have hq_eq : q = {j, v} :=
          OMA.P_Erdos151_R3_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1.clique_eq_pair_of_unique_nbr
            (hbig q hqM) hvq hqsub hno
        exact ⟨j, Finset.mem_insert_self j A, by simpa [f'] using hq_eq⟩
      · have hqW : q ⊆ U ∪ A.image f := fun x hxq =>
          (Finset.mem_insert.mp (hqsub hxq)).resolve_left (fun h => hvq (h ▸ hxq))
        obtain ⟨i, hiA, hqi⟩ := hok.2.2.2.2 q hqM hqW
        have hij : i ≠ j := fun h => hjA (h ▸ hiA)
        exact ⟨i, Finset.mem_insert_of_mem hiA, by simpa [f', hij] using hqi⟩
  have hA₀A' : A₀ ⊆ A' := hA₀A.trans (Finset.subset_insert j A)
  have hagree' : ∀ i ∈ A₀, f' i = f₀ i := by
    intro i hi
    have hij : i ≠ j := fun h => hjA (h ▸ hA₀A hi)
    simpa [f', hij] using hagree i hi
  have hA'Ext : A' ∈ Ext :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hok'.1, f', hok', hA₀A', hagree'⟩
  have hle : A'.card ≤ A.card := hAmax A' hA'Ext
  rw [Finset.card_insert_of_notMem hjA] at hle
  omega
