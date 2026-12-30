import OMAReductions.R_oeis_a357082_R1_H3_R1_H2_R1_H2_R1

/-!
# Coverage of small sums in the greedy binary sequence A357082

Credit: @Aranduil
Source: https://oeis.org/A357082 (S. R. Shannon), statement by @jarrettbranch.
The imported lemmas pastSum, transfer and current are due to @qtyan0721.

Take the last unused positive integer at most s-l. Its next unused
neighbour w lies beyond s-l and at most s-L. Hence s-w belongs to
the visited block, and w is smaller than the successor of s-w.
-/

open OMA.S_oeis_a357082
open OMA.R_oeis_a357082_R1_H3_R1_H2_R1
open OMA.R_oeis_a357082_R1_H3_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a357082_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro n L l hL hLl visits gaps s v hv unused lower upper
  let U := (Finset.Icc 1 (s - l)).filter fun t => t ∉ pre (n + 1)
  have nonempty : U.Nonempty := by
    refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hv, ?_⟩, unused⟩⟩
    omega
  let t := U.max' nonempty
  have ht : t ∈ U := U.max'_mem nonempty
  obtain ⟨tpos, tleft⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
  obtain ⟨w, tw, wbound, fresh⟩ :=
    gaps t tpos (by omega) (Finset.mem_filter.mp ht).2
  have right : s - l < w := by
    by_contra! h
    have mem : w ∈ U :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, h⟩, fresh⟩
    exact (not_le_of_gt tw) (U.le_max' w mem)
  have wsmall : w < L := by
    by_contra! ge
    obtain ⟨i, hi, eq, _⟩ := visits L le_rfl hLl
    have mem : a i ∈ pre (n + 1) := transfer hi.le (current i)
    rw [eq, show L = w by omega] at mem
    exact fresh mem
  obtain ⟨j, hj, hjval, successor⟩ := visits (s - w) (by omega) (by omega)
  have earlier : w ∉ pre (j + 1) := fun hw => fresh (transfer hj.le hw)
  have word := pastSum (i := j) (n := n) hj.le (by omega : 0 < w)
    (lt_of_lt_of_le wsmall successor) earlier
  rwa [hjval, Nat.sub_add_cancel (by omega : w ≤ s)] at word
