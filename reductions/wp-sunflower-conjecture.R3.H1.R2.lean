import OMAReductions.R_wp_sunflower_conjecture_R3
import Mathlib

-- Reduction wp-sunflower-conjecture.R3.H1.R2 of step wp-sunflower-conjecture.R3.H1
-- Credit: @killianribeiro

namespace OMA.R_wp_sunflower_conjecture_R3_H1_R2

/-! When `C` is large compared with `(r - 1) * k`, a `C`-spread `k`-uniform family with more
than `C ^ k` members contains `r` pairwise disjoint members (an `r`-sunflower with empty core),
by a greedy argument: the members meeting the union of `m ≤ r - 1` already chosen members
number at most `m * k * C ^ (k - 1) ≤ C ^ k`. -/

private lemma exists_disjoint_sunflower_of_spread_large (r C k n : ℕ) (hk : 1 ≤ k)
    (hCk : (r - 1) * k ≤ C) (F : Finset (Finset (Fin n))) (hunif : ∀ A ∈ F, A.card = k)
    (hcard : C ^ k < F.card)
    (hspread : ∀ S : Finset (Fin n), S.Nonempty →
      (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) :
    ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = ∅ := by
  have key : ∀ m : ℕ, m ≤ r → ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = m ∧
      ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = ∅ := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨∅, Finset.empty_subset _, Finset.card_empty, by simp⟩
    | succ m ih =>
      intro hm
      obtain ⟨G, hGF, hGm, hGpair⟩ := ih (Nat.le_of_succ_le hm)
      set U : Finset (Fin n) := G.biUnion id with hUdef
      have hU : U.card ≤ m * k := by
        calc U.card ≤ G.card * k :=
              Finset.card_biUnion_le_card_mul G id k
                (fun A hA => le_of_eq (hunif A (hGF hA)))
          _ = m * k := by rw [hGm]
      have hmk : m * k ≤ (r - 1) * k := Nat.mul_le_mul_right k (by omega)
      set bad : Finset (Finset (Fin n)) := F.filter (fun A => ¬ Disjoint A U) with hbaddef
      have hbadsub : bad ⊆ U.biUnion (fun x => F.filter (fun A => ({x} : Finset (Fin n)) ⊆ A)) := by
        intro A hA
        obtain ⟨hAF, hnd⟩ := Finset.mem_filter.mp hA
        obtain ⟨x, hxA, hxU⟩ := Finset.not_disjoint_iff.mp hnd
        exact Finset.mem_biUnion.mpr ⟨x, hxU,
          Finset.mem_filter.mpr ⟨hAF, Finset.singleton_subset_iff.mpr hxA⟩⟩
      have hbadcard : bad.card ≤ C ^ k := by
        calc bad.card
            ≤ (U.biUnion (fun x => F.filter (fun A => ({x} : Finset (Fin n)) ⊆ A))).card :=
              Finset.card_le_card hbadsub
          _ ≤ ∑ x ∈ U, (F.filter (fun A => ({x} : Finset (Fin n)) ⊆ A)).card :=
              Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ U, C ^ (k - 1) := by
              refine Finset.sum_le_sum fun x _ => ?_
              have := hspread {x} (Finset.singleton_nonempty x)
              simpa using this
          _ = U.card * C ^ (k - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (r - 1) * k * C ^ (k - 1) := Nat.mul_le_mul_right _ (hU.trans hmk)
          _ ≤ C * C ^ (k - 1) := Nat.mul_le_mul_right _ hCk
          _ = C ^ k := by rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hk]
      obtain ⟨A, hAF, hAbad⟩ :=
        Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hbadcard hcard)
      have hdisj : Disjoint A U := by
        by_contra hnd
        exact hAbad (Finset.mem_filter.mpr ⟨hAF, hnd⟩)
      have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hunif A hAF]; exact hk)
      have hAnotG : A ∉ G := by
        intro hAG
        obtain ⟨x, hx⟩ := hAne
        exact Finset.disjoint_left.mp hdisj hx (Finset.mem_biUnion.mpr ⟨A, hAG, hx⟩)
      refine ⟨insert A G, Finset.insert_subset hAF hGF, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hAnotG, hGm]
      · intro X hX Y hY hne
        rcases Finset.mem_insert.mp hX with rfl | hXG
        · rcases Finset.mem_insert.mp hY with rfl | hYG
          · exact absurd rfl hne
          · exact Finset.disjoint_iff_inter_eq_empty.mp
              (hdisj.mono_right fun y hy => Finset.mem_biUnion.mpr ⟨Y, hYG, hy⟩)
        · rcases Finset.mem_insert.mp hY with rfl | hYG
          · rw [Finset.inter_comm]
            exact Finset.disjoint_iff_inter_eq_empty.mp
              (hdisj.mono_right fun y hy => Finset.mem_biUnion.mpr ⟨X, hXG, hy⟩)
          · exact hGpair X hXG Y hYG hne
  exact key r le_rfl

/-- The `3`-sunflower statement for `C`-spread families in the regime `C < 2 * k`. -/
def H1 : Prop :=
  ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k → C < 2 * k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = 3 ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

/-- The `r`-sunflower statement, for `r ≥ 4`, for `C`-spread families in the regime
`C < (r - 1) * k`. -/
def H2 : Prop :=
  ∀ r : ℕ, 4 ≤ r → ∃ C₀ K : ℕ, ∀ C : ℕ, C₀ ≤ C → ∀ k n : ℕ, K ≤ k → C < (r - 1) * k →
    ∀ F : Finset (Finset (Fin n)), (∀ A ∈ F, A.card = k) → C ^ k < F.card →
      (∀ S : Finset (Fin n), S.Nonempty →
        (F.filter (fun A => S ⊆ A)).card ≤ C ^ (k - S.card)) →
        ∃ G : Finset (Finset (Fin n)), G ⊆ F ∧ G.card = r ∧
          ∃ Y : Finset (Fin n), ∀ A ∈ G, ∀ B ∈ G, A ≠ B → A ∩ B = Y

theorem main : H1 → H2 → OMA.R_wp_sunflower_conjecture_R3.H1 := by
  intro h1 h2 r hr
  by_cases hr3 : r = 3
  · subst hr3
    obtain ⟨C₀, K, hC⟩ := h1
    refine ⟨C₀, max K 1, ?_⟩
    intro C hC₀ k n hk F hunif hcard hspread
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : K ≤ k := le_trans (le_max_left K 1) hk
    by_cases hck : 2 * k ≤ C
    · obtain ⟨G, hGF, hGr, hGdisj⟩ :=
        exists_disjoint_sunflower_of_spread_large 3 C k n hk1 (by simpa using hck) F hunif
          hcard hspread
      exact ⟨G, hGF, hGr, ∅, hGdisj⟩
    · exact hC C hC₀ k n hkK (Nat.lt_of_not_ge hck) F hunif hcard hspread
  · have hr4 : 4 ≤ r := by omega
    obtain ⟨C₀, K, hC⟩ := h2 r hr4
    refine ⟨C₀, max K 1, ?_⟩
    intro C hC₀ k n hk F hunif hcard hspread
    have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
    have hkK : K ≤ k := le_trans (le_max_left K 1) hk
    by_cases hck : (r - 1) * k ≤ C
    · obtain ⟨G, hGF, hGr, hGdisj⟩ :=
        exists_disjoint_sunflower_of_spread_large r C k n hk1 hck F hunif hcard hspread
      exact ⟨G, hGF, hGr, ∅, hGdisj⟩
    · exact hC C hC₀ k n hkK (Nat.lt_of_not_ge hck) F hunif hcard hspread

end OMA.R_wp_sunflower_conjecture_R3_H1_R2
