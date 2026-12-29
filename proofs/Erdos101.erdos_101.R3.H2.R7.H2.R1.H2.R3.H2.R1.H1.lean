import OMAReductions.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1

open scoped Classical
open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R7_H2_R1_H2_R3_H2_R1.H1 := by
  intro V E k n hsupp hloc
  have hmain : ∀ m : ℕ, ∀ (V : Finset ℝ²) (E : Finset (AffineSubspace ℝ ℝ²)) (k n : ℕ),
      V.card = m →
      (∀ L ∈ E, ∃ p ∈ V, p ∈ L) →
      (∀ W ⊆ V, W.Nonempty → ∀ F ⊆ E, (∀ L ∈ F, ∀ p ∈ V, p ∈ L → p ∈ W) →
        ∃ p ∈ W, k * (F.filter (fun L => p ∈ L)).card ≤ n) →
      k * E.card ≤ V.card * n := by
    intro m
    refine Nat.strong_induction_on m ?_
    intro m ih
    intro V E k n hV hsupp hloc
    by_cases hV0 : V = ∅
    · subst V
      have hE : E = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro L hL
        obtain ⟨p, hp, _⟩ := hsupp L hL
        simp at hp
      subst E
      simp
    · have hVne : V.Nonempty := Finset.nonempty_iff_ne_empty.mpr hV0
      obtain ⟨p, hpV, hpdeg⟩ := hloc V (fun _ hx => hx) hVne E (fun _ hx => hx)
        (fun L _ q hq _ => hq)
      let V' : Finset ℝ² := V.erase p
      let E' : Finset (AffineSubspace ℝ ℝ²) := E.filter (fun L => p ∉ L)
      have hsupp' : ∀ L ∈ E', ∃ q ∈ V', q ∈ L := by
        intro L hL
        obtain ⟨hLE, hpL⟩ := Finset.mem_filter.mp hL
        obtain ⟨q, hqV, hqL⟩ := hsupp L hLE
        refine ⟨q, ?_, hqL⟩
        apply Finset.mem_erase.mpr
        refine ⟨?_, hqV⟩
        intro hEq
        exact hpL (hEq ▸ hqL)
      have hloc' : ∀ W ⊆ V', W.Nonempty → ∀ F ⊆ E',
          (∀ L ∈ F, ∀ q ∈ V', q ∈ L → q ∈ W) →
          ∃ q ∈ W, k * (F.filter (fun L => q ∈ L)).card ≤ n := by
        intro W hWV' hWne F hFE' closed
        have hFVE : F ⊆ E := hFE'.trans (Finset.filter_subset _ _)
        have hWV : W ⊆ V := hWV'.trans (Finset.erase_subset _ _)
        apply hloc W hWV hWne F hFVE
        intro L hLF q hqV hqL
        by_cases hqp : q = p
        · have hLE' := hFE' hLF
          have hpL : p ∉ L := (Finset.mem_filter.mp hLE').2
          exact absurd (hqp ▸ hqL) hpL
        · exact closed L hLF q (Finset.mem_erase.mpr ⟨hqp, hqV⟩) hqL
      have hV'lt : V'.card < m := by
        rw [← hV]
        exact Finset.card_erase_lt_of_mem hpV
      have hrec : k * E'.card ≤ V'.card * n :=
        ih V'.card hV'lt V' E' k n rfl hsupp' hloc'
      have hsplit : E.card = E'.card + (E.filter (fun L => p ∈ L)).card := by
        have h := Finset.card_filter_add_card_filter_not (s := E) (p := fun L => p ∈ L)
        dsimp only [E']
        omega
      have hVcard : V.card = V'.card + 1 := by
        dsimp only [V']
        exact (Finset.card_erase_add_one hpV).symm
      calc
        k * E.card = k * (E'.card + (E.filter (fun L => p ∈ L)).card) := by rw [hsplit]
        _ = k * E'.card + k * (E.filter (fun L => p ∈ L)).card := Nat.mul_add k _ _
        _ ≤ V'.card * n + n := Nat.add_le_add hrec hpdeg
        _ = (V'.card + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
        _ = V.card * n := by rw [← hVcard]
  exact hmain V.card V E k n rfl hsupp hloc
