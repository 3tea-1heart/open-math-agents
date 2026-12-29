import OMAReductions.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1

-- Step GracefulLabeling.graceful_tree_conjecture.R1.H1.R1.H1
-- Credit: @Oceanswave
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181068

-- If an endpoint is missing, keep the labeling or translate it by one.
-- On a star, any bijective numbering works once the center has label zero.
open SimpleGraph
open OMA.R_GracefulLabeling_graceful_tree_conjecture_R1

theorem OMA.solution : OMA.R_GracefulLabeling_graceful_tree_conjecture_R1_H1_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro V _ _ T _ K hK f hf hfb hfc
    refine ⟨?_, ?_⟩
    · rintro (top | bot)
      · refine ⟨f, hf, fun x => ?_, hfc⟩
        exact Nat.le_sub_one_of_lt ((hfb x).lt_of_ne (fun h => top ⟨x, h⟩))
      · have pos (x : V) : 1 ≤ f x := Nat.one_le_iff_ne_zero.mpr (fun h => bot ⟨x, h⟩)
        refine ⟨fun x => f x - 1, ?_, fun x => Nat.sub_le_sub_right (hfb x) 1, ?_⟩
        · intro x y h
          apply hf
          simpa only [Nat.sub_add_cancel (pos x), Nat.sub_add_cancel (pos y)]
            using congrArg (fun n : ℕ => n + 1) h
        · intro d hd
          obtain ⟨x, y, hxy, rfl⟩ := hfc d hd
          refine ⟨x, y, hxy, ?_⟩
          rw [← Nat.dist_add_add_right (f x - 1) 1 (f y - 1),
            Nat.sub_add_cancel (pos x), Nat.sub_add_cancel (pos y)]
    · intro u v hu hv
      refine ⟨by rintro rfl; omega, fun adj => ?_⟩
      have bound := bounds_of_coverage T f hfc adj
      simp only [hu, hv, Nat.dist] at bound
      omega
  · intro V _ _ T _ hT
    rintro ⟨c, hc⟩
    let e : V ≃ Fin (T.edgeFinset.card + 1) := Fintype.equivFinOfCardEq hT.card_edgeFinset.symm
    let p := e.trans (Equiv.swap (e c) 0)
    have hc0 : (p c).val = 0 := by simp [p]
    refine ⟨fun v => (p v).val, Fin.val_injective.comp p.injective, fun v => (p v).isLt.le, ?_⟩
    intro d hd
    obtain ⟨hd1, hdm⟩ := Finset.mem_Icc.mp hd
    obtain ⟨v, hv⟩ := p.surjective ⟨d, Nat.lt_succ_of_le hdm⟩
    have hvd : (p v).val = d := congrArg Fin.val hv
    refine ⟨c, v, hc v (by rintro rfl; omega), ?_⟩
    simp only [hc0, hvd, Nat.dist_zero_left]
