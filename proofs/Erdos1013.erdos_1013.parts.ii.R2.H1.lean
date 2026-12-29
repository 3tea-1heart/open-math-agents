import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2
import Mathlib

-- Credit: @Oceanswave, @MBimrose and @tharunekam for the ratio criterion proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/97025
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/109450
-- Source: https://github.com/lefttosolve2/open-math-agents/commit/65cf40cb267a7108ed56c555843ec41317e8415b
-- Credit: @ivillar and @PEELY350 for the witness, @bennybuoy for the last-color argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/5927
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/78506
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/277088
/-!
# The one-sided ratio criterion for triangle-free chromatic thresholds

The ratio argument and witness construction come from
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1013.erdos_1013.parts.ii.R2.H1.lean
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1013.erdos_1013.variants.lower.R1.H2.lean
The original proof also cited Erdos1013.erdos_1013.variants.lower.R1.H3
and Erdos1013.erdos_1013.variants.upper.R1.H2.
The last-color argument is adapted from
https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1013.erdos_1013.parts.ii.R2.H2.R2.H1.lean
Instead of reindexing the remaining vertices, isolate the last color class.
This preserves the vertex type and allows any cheaper coloring to be extended
to the original graph by restoring that class.
-/

namespace Erdos1013Ratio

open SimpleGraph

private def sizes (k : ℕ) : Set ℕ :=
  {n | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧ G.chromaticNumber = k}

private theorem exists_witness (k : ℕ) (hk : 1 ≤ k) : (sizes k).Nonempty := by
  rcases Nat.lt_or_ge k 2 with h | h
  · have hk1 : k = 1 := by omega
    subst hk1
    refine ⟨1, ⊥, SimpleGraph.cliqueFree_bot (by norm_num), ?_⟩
    exact_mod_cast (SimpleGraph.chromaticNumber_bot (V := Fin 1))
  · obtain ⟨n, G, hω, hχ⟩ := SimpleGraph.exists_cliqueNum_eq_two_chromaticNumber_eq k h
    refine ⟨n, G, ?_, hχ⟩
    intro s hs
    have h3 := hs.isClique.card_le_cliqueNum
    rw [hs.card_eq, hω] at h3
    omega

private theorem isolate_last {n k : ℕ} (hk : 1 ≤ k) (G : SimpleGraph (Fin n))
    (ht : G.CliqueFree 3) (hg : G.chromaticNumber = ↑(k + 1 : ℕ)) :
    Erdos1013.h3 k ≤ n := by
  obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hg.le
  let H : SimpleGraph (Fin n) :=
    { Adj := fun x y => G.Adj x y ∧ (c x).val < k ∧ (c y).val < k
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩ }
  have sub : H ≤ G := fun _ _ h => h.1
  apply Erdos1013.h3_le H (ht.anti sub)
  apply le_antisymm
  · apply chromaticNumber_le_iff_colorable.mpr
    refine ⟨Coloring.mk (fun x => if h : (c x).val < k then ⟨(c x).val, h⟩ else ⟨0, hk⟩) ?_⟩
    intro x y hxy
    obtain ⟨adj, hx, hy⟩ := hxy
    rw [dif_pos hx, dif_pos hy]
    exact fun he => c.valid adj (Fin.ext (congrArg (@Fin.val k) he))
  · apply le_chromaticNumber_iff_colorable.mpr
    rintro r ⟨d⟩
    have ha : G.Colorable (r + 1) := by
      refine ⟨Coloring.mk (fun x => if (c x).val < k then (d x).succ else 0) ?_⟩
      intro x y hxy
      split <;> split
      · rename_i hx hy
        exact fun he => d.valid (show H.Adj x y from ⟨hxy, hx, hy⟩) (Fin.succ_injective _ he)
      · exact Fin.succ_ne_zero _
      · exact Ne.symm (Fin.succ_ne_zero _)
      · exact False.elim (c.valid hxy (Fin.ext (by omega)))
    exact Nat.le_of_succ_le_succ (le_chromaticNumber_iff_colorable.mp hg.ge _ ha)

private theorem bounds (k : ℕ) (hk : 1 ≤ k) :
    k ≤ Erdos1013.h3 k ∧ Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1) := by
  constructor
  · obtain ⟨G, _, hχ⟩ := Nat.sInf_mem (exists_witness k hk)
    have h := G.chromaticNumber_le_card
    rw [hχ, Fintype.card_fin] at h
    exact_mod_cast h
  · obtain ⟨G, ht, hg⟩ := Nat.sInf_mem (exists_witness (k + 1) (by omega))
    exact isolate_last hk G ht hg

end Erdos1013Ratio

open Filter Erdos1013Ratio

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1 := by
  intro hbound
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (ε⁻¹)
  have hm_pos : (0 : ℝ) < m := lt_trans (inv_pos.mpr hε) hm
  have hm_nat_pos : 0 < m := by exact_mod_cast hm_pos
  have hεm : (1 : ℝ) < (m : ℝ) * ε := (div_lt_iff₀ hε).mp (by
    simpa only [one_div] using hm)
  obtain ⟨K, hK⟩ := hbound m (by omega)
  refine ⟨max K 1, ?_⟩
  intro k hk
  have hk₁ : 1 ≤ k := (le_max_right K 1).trans hk
  obtain ⟨hsize, hmono⟩ := bounds k hk₁
  have hden_nat : 0 < Erdos1013.h3 k := lt_of_lt_of_le Nat.zero_lt_one (hk₁.trans hsize)
  have hden : (0 : ℝ) < Erdos1013.h3 k := by exact_mod_cast hden_nat
  have hlower : (1 : ℝ) ≤ (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k := by
    apply (le_div_iff₀ hden).mpr
    rw [one_mul]
    exact_mod_cast hmono
  have hint := hK k ((le_max_left K 1).trans hk)
  have hreal : (m : ℝ) * Erdos1013.h3 (k + 1) ≤ ((m : ℝ) + 1) * Erdos1013.h3 k := by
    exact_mod_cast hint
  have hscaled : (m : ℝ) * ((Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) ≤ (m : ℝ) + 1 := by
    rw [← mul_div_assoc]
    exact (div_le_iff₀ hden).mpr hreal
  change dist ((Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) 1 < ε
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  by_contra! hlarge
  have hmul := mul_le_mul_of_nonneg_left hlarge hm_pos.le
  nlinarith only [hmul, hscaled, hεm]
