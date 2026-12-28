import OMAReductions.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1

open OMA.S_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049
open Finset

private theorem keep_sum {N : ℕ} {A : Finset (Fin N)}
    (e : Fin A.card ≃ A) (f : Fin N → ℝ) (hz : ∀ j ∉ A, f j = 0) :
    (∑ j : Fin A.card, f (e j)) = ∑ j, f j := by
  calc
    _ = ∑ j : A, f j := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = ∑ j ∈ A, f j := Finset.sum_attach A f
    _ = _ := sum_subset (subset_univ _) (fun j _ hj => hz j hj)

private theorem restrict {N : ℕ} {s : Stack N} {F P : Fin N → Option (Fin N) → ℝ}
    (hv : IsValidPlacement s) (he : ((∀ i j, 0 ≤ F i j) ∧
    (∀ i j, F i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      P i j ∈ supportInterval s.x (some i) ∧ P i j ∈ supportInterval s.x j) ∧
    (∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i)) ∧
    (∀ i, ∑ j, F i j * P i j = s.x i + ∑ k, F k (some i) * P k (some i)))) {A : Finset (Fin N)}
    (hc : (∀ i ∈ A, ∀ j ∉ A, F i (some j) = 0 ∧ F j (some i) = 0)) (e : Fin A.card ≃ A) :
    let t : Stack A.card := ⟨fun i => s.x (e i), fun i => s.layer (e i)⟩
    let f : Fin A.card → Option (Fin A.card) → ℝ :=
      fun i j => F (e i) (j.map fun a => (e a).val)
    let p : Fin A.card → Option (Fin A.card) → ℝ :=
      fun i j => P (e i) (j.map fun a => (e a).val)
    IsValidPlacement t ∧ ((∀ i j, 0 ≤ f i j) ∧
    (∀ i j, f i j ≠ 0 → t.layer i = supportLayer t.layer j + 1 ∧
      p i j ∈ supportInterval t.x (some i) ∧ p i j ∈ supportInterval t.x j) ∧
    (∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i)) ∧
    (∀ i, ∑ j, f i j * p i j = t.x i + ∑ k, f k (some i) * p k (some i))) := by
  obtain ⟨nn, edge, force, moment⟩ := he
  have covered (k : ℕ) : ∀ i ∈ A, 1 ≤ k → k ≤ s.layer i → k ∈ A.image s.layer := by
    suffices ∀ d i, i ∈ A → k + d = s.layer i → 1 ≤ k → k ∈ A.image s.layer by
      intro i hi hk hi'
      exact this (s.layer i - k) i hi (by omega) hk
    intro d
    induction d with
    | zero =>
      intro i hi eq _
      exact mem_image.mpr ⟨i, hi, by omega⟩
    | succ d ih =>
      intro i hi eq hk
      have out : ∃ j, F i j ≠ 0 := by
        by_contra! z
        have hb := force i
        simp only [z, sum_const_zero] at hb
        have hn : 0 ≤ ∑ j, F j (some i) := sum_nonneg fun _ _ => nn _ _
        linarith
      obtain ⟨j, hj⟩ := out
      have hl := (edge i j hj).1
      cases j with
      | none =>
        change s.layer i = 0 + 1 at hl
        omega
      | some j =>
        change s.layer i = s.layer j + 1 at hl
        have hm : j ∈ A := by
          by_contra hz
          exact hj (hc i hi j hz).1
        exact ih j hm (by omega) hk
  intro t f p
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro i
    have hi := (hv.1 (e i)).1
    have sub : Icc 1 (s.layer (e i)) ⊆ A.image s.layer := fun k hk =>
      covered k (e i) (e i).property (mem_Icc.mp hk).1 (mem_Icc.mp hk).2
    have hcard := (card_le_card sub).trans (card_image_le (s := A) (f := s.layer))
    simpa [t, Nat.card_Icc] using And.intro hi hcard
  · intro i j hij same
    exact hv.2 (e i) (e j) (fun h => hij (e.injective (Subtype.ext h))) same
  · intro i j
    exact nn _ _
  · intro i j nz
    cases j with
    | none => exact edge _ _ nz
    | some j => exact edge _ _ nz
  · intro i
    simpa only [Fintype.sum_option, f, Option.map_none, Option.map_some,
      keep_sum e (fun j => F (e i) (some j)) (fun j hj => (hc (e i) (e i).property j hj).1),
      keep_sum e (fun j => F j (some (e i))) (fun j hj => (hc (e i) (e i).property j hj).2)]
      using force (e i)
  · intro i
    simpa only [Fintype.sum_option, f, p, t, Option.map_none, Option.map_some,
      keep_sum e (fun j => F (e i) (some j) * P (e i) (some j))
        (fun j hj => by rw [(hc (e i) (e i).property j hj).1, zero_mul]),
      keep_sum e (fun j => F j (some (e i)) * P j (some (e i)))
        (fun j hj => by rw [(hc (e i) (e i).property j hj).2, zero_mul])]
      using moment (e i)

private theorem extend (pad : ∀ (N : ℕ) (hN : 0 < N) (s : Stack N),
    IsBalanced s → HasSingleBase s →
    ∃ t : Stack (N + 1), IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s ≤ overhang (Nat.zero_lt_succ N) t) {M N : ℕ} (hM : 0 < M) (hN : 0 < N) (hle : M ≤ N)
    (s : Stack M) (hs : IsBalanced s) (hb : HasSingleBase s) :
    ∃ t : Stack N, IsBalanced t ∧ HasSingleBase t ∧ overhang hM s ≤ overhang hN t := by
  induction N, hle using Nat.le_induction with
  | base => exact ⟨s, hs, hb, le_rfl⟩
  | succ n h ih =>
    have hn : 0 < n := hM.trans_le h
    obtain ⟨r, hr, hbr, le⟩ := ih hn
    obtain ⟨t, ht, hbt, le'⟩ := pad n hn r hr hbr
    exact ⟨t, ht, hbt, le.trans le'⟩

private theorem cut_connected {N : ℕ} {F : Fin N → Option (Fin N) → ℝ}
    {A : Finset (Fin N)} (hc : (∀ i ∈ A, ∀ j ∉ A, F i (some j) = 0 ∧ F j (some i) = 0))
    (hmin : ∀ C : Finset (Fin N), C.Nonempty → C ⊆ A → (∀ i ∈ C, ∀ j ∉ C, F i (some j) = 0 ∧ F j (some i) = 0) → A.card ≤ C.card)
    (e : Fin A.card ≃ A) :
    let f : Fin A.card → Option (Fin A.card) → ℝ :=
      fun i j => F (e i) (j.map fun a => (e a).val)
    (∀ B : Finset _, B.Nonempty → (∀ i ∈ B, ∀ j ∉ B, f i (some j) = 0 ∧ f j (some i) = 0) → B = univ) := by
  intro f B hB closeB
  let emb : Fin A.card ↪ Fin N := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  let C := B.map emb
  have sub : C ⊆ A := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := mem_map.mp hi
    exact (e j).property
  have closed : (∀ i ∈ C, ∀ j ∉ C, F i (some j) = 0 ∧ F j (some i) = 0) := by
    intro i hi j hj
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hi
    by_cases hja : j ∈ A
    · let b := e.symm ⟨j, hja⟩
      have hb : emb b = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hja⟩)
      have nb : b ∉ B := fun h => hj (mem_map.mpr ⟨b, h, hb⟩)
      rw [← hb]
      exact closeB a ha b nb
    · exact hc _ (e a).property j hja
  have h := hmin C (hB.map (f := emb)) sub closed
  apply eq_of_subset_of_card_le (subset_univ _)
  simpa [C] using h

def H1 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N), IsBalanced s → HasSingleBase s →
    ∃ t : Stack (N + 1), IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s ≤ overhang (Nat.zero_lt_succ N) t

-- It suffices to study a single component of the positive contact forces.
-- This excludes arbitrary distant or inactive components. If the retained
-- component has a narrow base, at least one block was freed by the cut.
def H2 : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (s : Stack N) (F P : Fin N → Option (Fin N) → ℝ),
    let wide := ∃ i j, s.layer i = 1 ∧ s.layer j = 1 ∧ s.x i + 2 ≤ s.x j
    IsValidPlacement s → ((∀ i j, 0 ≤ F i j) ∧
    (∀ i j, F i j ≠ 0 → s.layer i = supportLayer s.layer j + 1 ∧
      P i j ∈ supportInterval s.x (some i) ∧ P i j ∈ supportInterval s.x j) ∧
    (∀ i, ∑ j, F i j = 1 + ∑ k, F k (some i)) ∧
    (∀ i, ∑ j, F i j * P i j = s.x i + ∑ k, F k (some i) * P k (some i))) →
    (∀ B : Finset _, B.Nonempty → (∀ i ∈ B, ∀ j ∉ B, F i (some j) = 0 ∧ F j (some i) = 0) → B = univ) → ¬HasSingleBase s →
    ∀ (k : ℕ), (k = 0 ∧ wide ∨ k = 1 ∧ ¬wide) →
    ∀ ε : ℝ, 0 < ε →
    ∃ t : Stack (N + k), IsBalanced t ∧ HasSingleBase t ∧
      overhang hN s - ε ≤ overhang (by omega : 0 < N + k) t

theorem main : H1 → H2 → OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3.H2 := by
  intro pad solve N hN s hs ⟨i, j, hi, hj, sep, _⟩ ε hε
  classical
  obtain ⟨valid, F, P, eq⟩ := hs
  have hsmax : ∃ u : Fin N, overhang hN s = s.x u + 1/2 := by
    obtain ⟨u, _, h⟩ := exists_mem_eq_sup' ⟨⟨0, hN⟩, mem_univ _⟩ (fun a : Fin N => s.x a + 1/2)
    exact ⟨u, h⟩
  obtain ⟨u, hu⟩ := hsmax
  let options := (univ : Finset (Finset (Fin N))).filter fun A => u ∈ A ∧ (∀ i ∈ A, ∀ j ∉ A, F i (some j) = 0 ∧ F j (some i) = 0)
  have opt : options.Nonempty := ⟨univ, mem_filter.mpr ⟨mem_univ _, mem_univ _, fun _ _ j hj => (hj (mem_univ j)).elim⟩⟩
  obtain ⟨A, hA, hminimal⟩ := exists_min_image options card opt
  obtain ⟨huA, hc⟩ := (mem_filter.mp hA).2
  have hcmin (C : Finset (Fin N)) (ne : C.Nonempty) (sub : C ⊆ A) (cl : (∀ i ∈ C, ∀ j ∉ C, F i (some j) = 0 ∧ F j (some i) = 0)) :
      A.card ≤ C.card := by
    by_cases hm : u ∈ C
    · exact hminimal C (mem_filter.mpr ⟨mem_univ _, hm, cl⟩)
    · have dc : (∀ i ∈ A \ C, ∀ j ∉ A \ C, F i (some j) = 0 ∧ F j (some i) = 0) := by
        intro a ha b hb
        have ha' := mem_sdiff.mp ha
        by_cases hbA : b ∈ A
        · have hbC : b ∈ C := by
            by_contra hn
            exact hb (mem_sdiff.mpr ⟨hbA, hn⟩)
          exact (cl b hbC a ha'.2).symm
        · exact hc a ha'.1 b hbA
      have hm' := hminimal (A \ C) (mem_filter.mpr ⟨mem_univ _, mem_sdiff.mpr ⟨huA, hm⟩, dc⟩)
      rw [card_sdiff_of_subset sub] at hm'
      have := ne.card_pos
      omega
  let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let t : Stack A.card := ⟨fun a => s.x (e a), fun a => s.layer (e a)⟩
  let f : Fin A.card → Option (Fin A.card) → ℝ :=
    fun a b => F (e a) (b.map fun c => (e c).val)
  let p : Fin A.card → Option (Fin A.card) → ℝ :=
    fun a b => P (e a) (b.map fun c => (e c).val)
  have hpos : 0 < A.card := card_pos.mpr ⟨u, huA⟩
  have hcard : A.card ≤ N := by simpa using card_le_card (subset_univ A)
  obtain ⟨vt, et⟩ : IsValidPlacement t ∧ ((∀ i j, 0 ≤ f i j) ∧
    (∀ i j, f i j ≠ 0 → t.layer i = supportLayer t.layer j + 1 ∧
      p i j ∈ supportInterval t.x (some i) ∧ p i j ∈ supportInterval t.x j) ∧
    (∀ i, ∑ j, f i j = 1 + ∑ k, f k (some i)) ∧
    (∀ i, ∑ j, f i j * p i j = t.x i + ∑ k, f k (some i) * p k (some i))) := restrict valid eq hc e
  have ht : IsBalanced t := ⟨vt, f, p, et⟩
  have conn : (∀ B : Finset _, B.Nonempty → (∀ i ∈ B, ∀ j ∉ B, f i (some j) = 0 ∧ f j (some i) = 0) → B = univ) := cut_connected hc hcmin e
  have reach : overhang hN s ≤ overhang hpos t := by
    rw [hu]
    have hr := le_sup' (fun a => t.x a + 1/2) (mem_univ (e.symm ⟨u, huA⟩))
    simpa [t, overhang] using hr
  by_cases hb : HasSingleBase t
  · obtain ⟨v, hv, hvb, up⟩ := extend pad hpos hN hcard t ht hb
    exact ⟨v, hv, hvb, by linarith⟩
  let wide := ∃ a b, t.layer a = 1 ∧ t.layer b = 1 ∧ t.x a + 2 ≤ t.x b
  have finish {k : ℕ} (hk : A.card + k ≤ N)
      (mode : k = 0 ∧ wide ∨ k = 1 ∧ ¬wide) :
      ∃ v : Stack N, IsBalanced v ∧ HasSingleBase v ∧ overhang hN s - ε ≤ overhang hN v := by
    obtain ⟨r, hr, hrb, le⟩ := solve _ hpos t f p vt et conn hb k mode ε hε
    obtain ⟨v, hv, hvb, up⟩ := extend pad (by omega) hN hk r hr hrb
    exact ⟨v, hv, hvb, by linarith⟩
  by_cases w : wide
  · exact finish (by simpa using hcard) (Or.inl ⟨rfl, w⟩)
  · have proper : A ≠ univ := by
      intro ea
      have ii : i ∈ A := by simp [ea]
      have ij : j ∈ A := by simp [ea]
      apply w
      refine ⟨e.symm ⟨i, ii⟩, e.symm ⟨j, ij⟩, ?_, ?_, ?_⟩
      · simpa [t] using hi
      · simpa [t] using hj
      · simpa [t] using sep
    have hc' := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ A, proper⟩)
    have : A.card < N := by simpa using hc'
    exact finish (by omega) (Or.inr ⟨rfl, w⟩)

end OMA.R_can_several_blocks_resting_on_a_table_give_a_greater_overhan_p_0049_R3_H2_R1
