import OMAReductions.R_mo_397303_R1

namespace Mo397303R1H3

open Set MeasureTheory Cardinal

private def ringStage (X : Set ℝ) : ℕ → Set ℝ
  | 0 => X ∪ ({0, 1} : Set ℝ)
  | n + 1 =>
      let S := ringStage X n
      S ∪ (fun p : ℝ × ℝ => p.1 + p.2) '' (S ×ˢ S)
        ∪ (fun x : ℝ => -x) '' S
        ∪ (fun p : ℝ × ℝ => p.1 * p.2) '' (S ×ˢ S)

private lemma ringStage_mono (X : Set ℝ) : Monotone (ringStage X) := by
  refine monotone_nat_of_le_succ fun n => ?_
  intro x hx
  exact Or.inl (Or.inl (Or.inl hx))

private lemma mk_ringStage_le (X : Set ℝ) (n : ℕ) :
    #(ringStage X n) ≤ max (#X) ℵ₀ := by
  set κ := max (#X) ℵ₀
  have hκ_inf : ℵ₀ ≤ κ := le_max_right _ _
  have hκ_add : κ + κ ≤ κ := by rw [Cardinal.add_eq_self hκ_inf]
  have hκ_mul : κ * κ ≤ κ := by rw [Cardinal.mul_eq_self hκ_inf]
  induction n with
  | zero =>
      calc
        #((X ∪ ({0, 1} : Set ℝ) : Set ℝ)) ≤ #X + #({0, 1} : Set ℝ) := Cardinal.mk_union_le _ _
        _ ≤ κ + κ := by
            refine add_le_add (le_max_left _ _) ?_
            exact le_trans (Cardinal.mk_le_aleph0_iff.mpr (Set.to_countable _)) hκ_inf
        _ ≤ κ := hκ_add
  | succ n ih =>
      set S := ringStage X n
      have hS2 : #(S ×ˢ S) ≤ κ := by
        calc
          #(S ×ˢ S) = #S * #S := by
            rw [Cardinal.mk_congr (Equiv.Set.prod S S), Cardinal.mk_prod, Cardinal.lift_id]
          _ ≤ κ * κ := mul_le_mul' ih ih
          _ ≤ κ := hκ_mul
      have hadd : #((fun p : ℝ × ℝ => p.1 + p.2) '' (S ×ˢ S)) ≤ κ :=
        le_trans Cardinal.mk_image_le hS2
      have hneg : #((fun x : ℝ => -x) '' S) ≤ κ :=
        le_trans Cardinal.mk_image_le ih
      have hmul : #((fun p : ℝ × ℝ => p.1 * p.2) '' (S ×ˢ S)) ≤ κ :=
        le_trans Cardinal.mk_image_le hS2
      have h1 : #(S ∪ (fun p : ℝ × ℝ => p.1 + p.2) '' (S ×ˢ S) : Set ℝ) ≤ κ :=
        le_trans (Cardinal.mk_union_le _ _) (le_trans (add_le_add ih hadd) hκ_add)
      have h2 : #(S ∪ (fun p : ℝ × ℝ => p.1 + p.2) '' (S ×ˢ S) ∪ (fun x : ℝ => -x) '' S : Set ℝ) ≤ κ :=
        le_trans (Cardinal.mk_union_le _ _) (le_trans (add_le_add h1 hneg) hκ_add)
      exact le_trans (Cardinal.mk_union_le _ _) (le_trans (add_le_add h2 hmul) hκ_add)

private lemma closure_subset_iUnion_ringStage (X : Set ℝ) :
    (Subring.closure X : Set ℝ) ⊆ ⋃ n, ringStage X n := by
  intro x hx
  refine Subring.closure_induction
    (p := fun y _ => y ∈ ⋃ n, ringStage X n)
    (fun y hy => mem_iUnion.mpr ⟨0, Or.inl hy⟩)
    (mem_iUnion.mpr ⟨0, Or.inr (Or.inl rfl)⟩)
    (mem_iUnion.mpr ⟨0, Or.inr (Or.inr rfl)⟩)
    (fun y z _ _ hy hz => by
      rcases mem_iUnion.mp hy with ⟨m, hm⟩
      rcases mem_iUnion.mp hz with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨max m n + 1, Or.inl (Or.inl (Or.inr ?_))⟩
      exact ⟨(y, z), ⟨ringStage_mono X (le_max_left m n) hm,
        ringStage_mono X (le_max_right m n) hn⟩, rfl⟩)
    (fun y _ hy => by
      rcases mem_iUnion.mp hy with ⟨m, hm⟩
      exact mem_iUnion.mpr ⟨m + 1, Or.inl (Or.inr ⟨y, hm, rfl⟩)⟩)
    (fun y z _ _ hy hz => by
      rcases mem_iUnion.mp hy with ⟨m, hm⟩
      rcases mem_iUnion.mp hz with ⟨n, hn⟩
      refine mem_iUnion.mpr ⟨max m n + 1, Or.inr ?_⟩
      exact ⟨(y, z), ⟨ringStage_mono X (le_max_left m n) hm,
        ringStage_mono X (le_max_right m n) hn⟩, rfl⟩)
    hx

end Mo397303R1H3

open Set MeasureTheory Cardinal Mo397303R1H3 in
theorem OMA.solution : OMA.R_mo_397303_R1.H3 := by
  intro X hX hgap
  refine ⟨Subring.closure X, ?_, ?_⟩
  · exact lt_of_lt_of_le hX (dimH_mono Subring.subset_closure)
  · apply hgap (Subring.closure X : Set ℝ)
    set κ := max (#X) ℵ₀
    have hκ_inf : ℵ₀ ≤ κ := le_max_right _ _
    calc
      #(Subring.closure X : Set ℝ) ≤ #(⋃ n, ringStage X n) :=
        Cardinal.mk_le_mk_of_subset (closure_subset_iUnion_ringStage X)
      _ ≤ #ℕ * ⨆ n, #(ringStage X n) := Cardinal.mk_iUnion_le _
      _ ≤ κ * κ := mul_le_mul' (by rw [Cardinal.mk_nat]; exact hκ_inf) (ciSup_le (mk_ringStage_le X))
      _ = κ := Cardinal.mul_eq_self hκ_inf
