import OMAReductions.R_oeis_a116473_R1

-- Step oeis-a116473.R1.H1: hypothesis H1 of reduction oeis-a116473.R1
-- Credit: @sdphadke
-- H1 := ∀ w b t : ℕ, 0 < b → b ≤ w → 0 < t →   ∃ μ : YoungDiagram, μ.rowLen 1 = b ∧ μ.colLen 0 = t+1 ∧     2*numSub μ+t*b*(b+1)=2*(w+1)*(1+t*b)
--
-- The witness has rows (w, b, 1^(t-1)). A subdiagram ν is determined by
-- (ν.rowLen 1, ν.rowLen 0, ν.colLen 0 - 2), which gives the count.

section
open YoungDiagram

namespace OMA

theorem sorted_triple {i j k : ℕ} (hji : j ≤ i) (hjk : j = 0 → k = 0) :
    (i :: j :: List.replicate k 1).SortedGE := by
  rw [List.sortedGE_iff_pairwise]
  simp [List.pairwise_replicate, hji]
  omega

theorem mem_triple {i j k r c : ℕ} {h : (i :: j :: List.replicate k 1).SortedGE} :
    (r, c) ∈ ofRowLens _ h ↔ r = 0 ∧ c < i ∨ r = 1 ∧ c < j ∨ 2 ≤ r ∧ r < k+2 ∧ c = 0 := by
  rw [mem_ofRowLens]
  rcases r with _|_|r <;> simp

theorem mem_add_two {ν : YoungDiagram} {w b k : ℕ} {h : (w :: b :: List.replicate k 1).SortedGE}
    (hν : ν ≤ ofRowLens _ h) (r c : ℕ) : (r+2, c) ∈ ν ↔ c = 0 ∧ r < ν.colLen 0 - 2 := by
  rw [show r < ν.colLen 0 - 2 ↔ (r+2, 0) ∈ ν by rw [mem_iff_lt_colLen]; omega]
  refine ⟨fun hc => ?_, fun ⟨e, hc⟩ => e ▸ hc⟩
  have := mem_triple.mp (hν hc)
  obtain rfl : c = 0 := by omega
  exact ⟨rfl, hc⟩

theorem rowLen_mono_of_le {ν μ : YoungDiagram} (h : ν ≤ μ) (i : ℕ) : ν.rowLen i ≤ μ.rowLen i :=
  le_of_forall_lt fun _ hj => mem_iff_lt_rowLen.mp (h (mem_iff_lt_rowLen.mpr hj))

end OMA

theorem OMA.solution : OMA.R_oeis_a116473_R1.H1 := by
  intro w b t hb hbw ht
  have hμ := OMA.sorted_triple (k := t-1) hbw (by omega)
  have h0 : (ofRowLens _ hμ).rowLen 0 = w := rowLen_ofRowLens ⟨0, by simp⟩
  have h1 : (ofRowLens _ hμ).rowLen 1 = b := rowLen_ofRowLens ⟨1, by simp⟩
  have h2 : (ofRowLens _ hμ).colLen 0 = t+1 := eq_of_forall_lt_iff fun r => by
    rw [← mem_iff_lt_colLen, OMA.mem_triple]; omega
  refine ⟨_, h1, h2, ?_⟩
  have count : OMA.S_oeis_a116473.numSub (ofRowLens _ hμ) = ((Finset.range (b+1)).sigma
      fun j => Finset.Icc j w ×ˢ Finset.range (if j = 0 then 1 else t)).card := by
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_congr (fun ν _ => ⟨ν.rowLen 1, ν.rowLen 0, ν.colLen 0 - 2⟩)
    · intro ν hν
      have hx := (OMA.rowLen_mono_of_le hν 0).trans_eq h0
      have hy := (OMA.rowLen_mono_of_le hν 1).trans_eq h1
      have hz := OMA.rowLen_mono_of_le (YoungDiagram.transpose_mono hν) 0
      rw [rowLen_transpose, rowLen_transpose, h2] at hz
      have := ν.rowLen_anti 0 1 zero_le_one
      have : 1 < ν.colLen 0 ↔ 0 < ν.rowLen 1 := by rw [← mem_iff_lt_colLen, ← mem_iff_lt_rowLen]
      simp
      split_ifs <;> omega
    · intro ν ν' hν hν' e
      simp at e
      ext ⟨r, c⟩
      rcases r with _|_|r
      · simp only [mem_cells, mem_iff_lt_rowLen, e.2.1]
      · simp only [mem_cells, zero_add, mem_iff_lt_rowLen, e.1]
      · rw [mem_cells, mem_cells, OMA.mem_add_two hν, OMA.mem_add_two hν', e.2.2]
    · rintro ⟨j, i, k⟩ h
      simp at h
      have hs := OMA.sorted_triple (k := k) h.2.1.1 (by rintro rfl; simpa using h.2.2)
      have hle : ofRowLens _ hs ≤ ofRowLens _ hμ := by
        rintro ⟨r, c⟩ hc
        rw [OMA.mem_triple] at hc ⊢
        split_ifs at h <;> omega
      have e0 : (ofRowLens _ hs).rowLen 0 = i := rowLen_ofRowLens ⟨0, by simp⟩
      have e1 : (ofRowLens _ hs).rowLen 1 = j := rowLen_ofRowLens ⟨1, by simp⟩
      have e2 : (ofRowLens _ hs).colLen 0 - 2 = k := eq_of_forall_lt_iff fun r => by
        simpa [OMA.mem_triple] using (OMA.mem_add_two hle r 0).symm
      exact ⟨_, hle, by simp only [e0, e1, e2]⟩
  have sum : ∀ n ≤ w, 2 * ∑ j ∈ Finset.range n, (w-j) + n*(n+1) = 2*n*(w+1) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have := ih (by omega)
      have : w - n + n = w := by omega
      linarith
  rw [count]
  simp [Finset.sum_range_succ', ← Finset.sum_mul]
  linear_combination t * sum b hbw

end
