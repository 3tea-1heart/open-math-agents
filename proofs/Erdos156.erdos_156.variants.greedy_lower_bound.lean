import FormalConjectures.ErdosProblems.«156»

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/60665484bc192436a91dd85aa4a9d32f23a261c2/proofs/Erdos156.erdos_156.variants.greedy_lower_bound.lean (via LTS Wiki)
-- Source: https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sidoninfinito.pdf#page=1

/-
Adapted from @Brian-Otten and earlier contributors, including @Genbox.
Use a single triple cover and obtain constant one. If x is missing from
A + A - A, no greedy prefix can cross x: when all earlier entries are
smaller than x, the other obstruction 2x = a+b is impossible.
-/

open Finset Filter

theorem OMA.solution : type_of% @Erdos156.erdos_156.variants.greedy_lower_bound := by
  refine Asymptotics.IsBigO.of_bound 1 ((eventually_ge_atTop 1).mono fun N hN => ?_)
  let A := greedySidonBelow N
  have cov : Icc 1 N ⊆ (A ×ˢ A ×ˢ A).image (fun z => z.2.1 + z.2.2 - z.1) := by
    intro x hx
    obtain ⟨hx1, hxN⟩ := mem_Icc.mp hx
    by_contra miss
    simp only [mem_image, mem_product, not_exists, not_and] at miss
    have ho : x ∉ A := fun h => miss (x,x,x) ⟨h,h,h⟩ (by dsimp; omega)
    have inv (k : ℕ) :
        let S := (greedySidon.aux k).1.1
        S.filter (· ≤ N) ⊆ A → (∃ t ∈ S, k < t) ∧ ∀ y ∈ S, y < x := by
      induction k with
      | zero =>
        simp [greedySidon.aux]
        exact fun h => lt_of_le_of_ne hx1 fun e => ho (e ▸ h (by simp [hN]))
      | succ k ih =>
        dsimp only [greedySidon.aux]
        intro sub
        obtain ⟨⟨t, ht, ht'⟩, lt⟩ := ih ((filter_subset_filter _ subset_union_left).trans sub)
        let B := (greedySidon.aux k).1
        have hne : B.1.Nonempty := ⟨t, ht⟩
        rw [dif_pos hne] at sub ⊢
        let s := greedySidon.go B.1 B.2 (B.1.max' hne + 1)
        refine ⟨⟨s, mem_union_right _ (mem_singleton_self _),
          (Nat.succ_le_succ (ht'.trans_le (le_max' _ _ ht))).trans s.2.1⟩, ?_⟩
        have inA {z} (hz : z ∈ B.1) := sub (mem_filter.2 ⟨mem_union_left _ hz, (lt z hz).le.trans hxN⟩)
        have hs : IsSidon (↑(B.1 ∪ {x}) : Set ℕ) := by
          rw [coe_union, coe_singleton]
          refine (Set.IsSidon.insert B.2).2 (Or.inr fun a ha b hb => ⟨?_, fun c hc => ?_⟩)
          · change x+x ≠ a+b
            have := lt a ha; have := lt b hb; omega
          · intro eq
            exact miss (a,b,c) ⟨inA ha, inA hb, inA hc⟩ (by change x+a=b+c at eq; dsimp; omega)
        have sle : s.1 ≤ x := by
          dsimp only [s, greedySidon.go]
          rw [dif_pos hne]
          exact Nat.find_min' _ ⟨lt _ (max'_mem _ _), fun h => ho (inA h), hs⟩
        intro y hy
        rcases mem_union.mp hy with hy | hy
        · exact lt y hy
        · have e : y = s.1 := mem_singleton.mp hy
          exact lt_of_le_of_ne (e.trans_le sle) fun h => ho (sub (mem_filter.2
            ⟨h ▸ mem_union_right _ hy, hxN⟩))
    obtain ⟨⟨t, ht, gt⟩, h⟩ := inv N (Subset.refl _)
    exact (gt.trans (h t ht)).not_ge hxN
  have hc := (card_le_card cov).trans card_image_le
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul,
    one_div, Real.rpow_inv_le_iff_of_pos (by positivity) (by positivity) (by norm_num),
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
  exact_mod_cast (show N ≤ A.card ^ 3 by simpa [Nat.card_Icc, pow_succ, mul_assoc] using hc)
