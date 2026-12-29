import OMAReductions.R_arxiv_1810_12433_R1

namespace OMA.R_arxiv_1810_12433_R1_H1_R1
open Filter Finset
open scoped Topology Classical

/-- Lower tail for the minimum degree at logarithmic density. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → ∃ B : ℝ, ∀ C ≥ B,
    (∀ᶠ n : ℕ in atTop, C * Real.log n / n ∈ Set.Icc (0 : ℝ) 1) ∧
    Tendsto (fun n : ℕ =>
      let q := C * Real.log n / n
      ∑ G ∈ (univ : Finset (SimpleGraph (Fin n))).filter
        (fun G => ∃ v, ((G.neighborSet v).ncard : ℝ) < (1-e)*n*q),
        q ^ G.edgeSet.ncard * (1-q) ^ (n.choose 2 - G.edgeSet.ncard)) atTop (𝓝 0)

/-- A sparse degree sequence criterion on the surviving subgraph alone. -/
def H2 : Prop :=
  ∀ e M : ℝ, 0 < e → 0 < M → ∃ C : ℝ, M ≤ C ∧
    Tendsto (fun n : ℕ =>
      let q := C * Real.log n / n
      let bad := fun G : SimpleGraph (Fin n) =>
        ∃ F : SimpleGraph (Fin n), F ≤ G ∧ ¬ F.IsHamiltonian ∧
          ∀ i : Fin n, 2 * (i.val + 1) < n →
            let r : ℝ := (i.val + 1 : ℕ)
            let count := fun z : ℝ =>
              ((univ.filter fun v => ((F.neighborSet v).ncard:ℝ) < z).card : ℝ)
            count (r*q + e*n*q) < r ∨
            count (((n:ℝ)-r)*q + e*n*q) < (n:ℝ)-r-e*n
      ∑ G ∈ univ.filter bad, q ^ G.edgeSet.ncard * (1-q) ^ (n.choose 2 - G.edgeSet.ncard))
      atTop (𝓝 0)

lemma cover {X : Type} [Fintype X] {a b c : X → Prop}
    [DecidablePred a] [DecidablePred b] [DecidablePred c]
    (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h : ∀ x, a x → ¬ b x → c x) :
    (∑ x ∈ univ.filter a, w x) ≤
      (∑ x ∈ univ.filter b, w x) + ∑ x ∈ univ.filter c, w x := by
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_le_sum
  intro x _
  have := hw x
  specialize h x
  split_ifs <;> first | contradiction | linarith | tauto

theorem main : H1 → H2 → OMA.R_arxiv_1810_12433_R1.H1 := by
  intro tail sparse δ M hd hm
  have he : 0 < δ/2 := by positivity
  obtain ⟨B,hB⟩ := tail _ he
  obtain ⟨C,hC,lim⟩ := sparse _ (max M B) he (hm.trans_le (le_max_left _ _))
  obtain ⟨hq,low⟩ := hB C ((le_max_right _ _).trans hC)
  refine ⟨C,(le_max_left _ _).trans hC,?_⟩
  have upper := low.add lim
  rw [zero_add] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds upper ?_ ?_
  · filter_upwards [hq] with n hn
    exact sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hn.1 _)
      (pow_nonneg (sub_nonneg.mpr hn.2) _)
  filter_upwards [hq] with n hn
  let q := C * Real.log n / n
  refine cover _ (fun _ => mul_nonneg (pow_nonneg hn.1 _)
    (pow_nonneg (sub_nonneg.mpr hn.2) _)) ?_
  rintro G ⟨H,_,fail,test⟩ hG
  refine ⟨G \ H,sdiff_le,fail,?_⟩
  intro i hi
  have transfer (x y : ℝ) (hxy : x+y = (1-δ/2)*n*q) :
      (((univ.filter fun v => (((G \ H).neighborSet v).ncard:ℝ) < x).card):ℝ) ≤
      (((univ.filter fun v => y < ((H.neighborSet v).ncard:ℝ)).card):ℝ) := by
    apply Nat.cast_le.mpr
    apply card_le_card
    intro v hv
    have sub : G.neighborSet v ⊆ (G \ H).neighborSet v ∪ H.neighborSet v := by
      intro w hw
      by_cases hh : H.Adj v w
      · exact Or.inr hh
      exact Or.inl ⟨hw,hh⟩
    have hdeg := (Set.ncard_le_ncard sub).trans (Set.ncard_union_le _ _)
    have degree : ((G.neighborSet v).ncard:ℝ) ≤
        ((G \ H).neighborSet v).ncard + ((H.neighborSet v).ncard:ℝ) := by
      exact_mod_cast hdeg
    have lb : (1-δ/2)*n*q ≤ ((G.neighborSet v).ncard:ℝ) :=
      le_of_not_gt fun h => hG ⟨v,h⟩
    exact mem_filter.mpr ⟨mem_univ _,by linarith [(mem_filter.mp hv).2]⟩
  rcases test i hi with a | b
  · exact Or.inl (lt_of_le_of_lt (transfer _ _ (by unfold q; ring)) a)
  · refine Or.inr (lt_of_le_of_lt (transfer _ _ ?_) (lt_of_lt_of_le b ?_))
    · unfold q; ring
    · linarith [show 0 ≤ δ*n by positivity]

end OMA.R_arxiv_1810_12433_R1_H1_R1
