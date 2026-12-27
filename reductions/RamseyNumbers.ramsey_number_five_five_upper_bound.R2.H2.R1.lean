import OMAReductions.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2

-- Reduction RamseyNumbers.ramsey_number_five_five_upper_bound.R2.H2.R1
-- Credit: @czm111111

open Finset SimpleGraph

namespace OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1

/-
We count monochromatic triangles through a vertex twice, once at each incident edge.
The proof uses a local form of the excess count of Angeltveit and McKay,
R(5,5) ≤ 46, arXiv:2409.15709, Section 4. We keep the individual common-neighbour counts
and use a single quadratic threshold for all neighbourhood sizes.

If d is the degree and T the sum of common-neighbour counts at a vertex,
then 2T + 3d(45-d) - 20d has average 1530 over both colours and all vertices.
At a vertex reaching this average, either one edge is in twelve or more
triangles, or at least six edges are in eleven triangles each.
-/

section

variable {V : Type} [Fintype V] [DecidableEq V]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07e64ce3b1ea1531ebd4de9fc830b21326d80434/reductions/Erdos23.erdos_23.variants.n5.R2.H2.R3.H1.R2.H2.R2.lean#L996-L1007 (via LTS Wiki)
omit [DecidableEq V] in
lemma sum_nbhd_deg (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v, ∑ u ∈ G.neighborFinset v, G.degree u = ∑ u, G.degree u ^ 2 := by
  simp_rw [neighborFinset_eq_filter (G := G), Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
  congr 1
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  congr 1
  ext w
  simp [adj_comm]

/-- Split the neighbours of u into the centre, common neighbours and the opposite side. -/
lemma split_link (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (h : B = Gᶜ) {v u : V} (hu : G.Adj v u) :
    ((G.neighborFinset v).filter (G.Adj u)).card +
      ((B.neighborFinset v).filter (G.Adj u)).card + 1 = G.degree u := by
  have hp : (G.neighborFinset v).filter (G.Adj u) =
      (G.neighborFinset u).filter (G.Adj v) := by
    ext w
    simp [and_comm]
  have hq : (B.neighborFinset v).filter (G.Adj u) =
      ((G.neighborFinset u).filter fun w => ¬ G.Adj v w).erase v := by
    ext w
    simp only [mem_filter, mem_neighborFinset, mem_erase, h, compl_adj]
    grind
  rw [hp, hq, add_assoc, card_erase_add_one (by simp [hu.symm]),
    card_filter_add_card_filter_not, card_neighborFinset_eq_degree]

omit [DecidableEq V] in
/-- For fixed v, the two cross sums partition all pairs with one end on either side. -/
lemma cross_sum (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (h : B = Gᶜ) (v : V) :
    (∑ u ∈ G.neighborFinset v, ((B.neighborFinset v).filter (G.Adj u)).card) +
    (∑ w ∈ B.neighborFinset v, ((G.neighborFinset v).filter (B.Adj w)).card) =
      G.degree v * B.degree v := by
  have hsum (s : Finset V) (p : V → Prop) [DecidablePred p] :
      (s.filter p).card = ∑ w ∈ s, if p w then 1 else 0 := by simp
  simp_rw [hsum]
  rw [sum_comm (s := B.neighborFinset v), ← sum_add_distrib]
  have hp : (∑ _u ∈ G.neighborFinset v, ∑ _w ∈ B.neighborFinset v, (1 : ℕ)) =
      G.degree v * B.degree v := by simp
  refine Eq.trans ?_ hp
  apply sum_congr rfl
  intro u hu
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro w hw
  have hn : w ≠ u := by
    intro he
    subst w
    exact ((compl_adj G v u).mp (h ▸ ((B.mem_neighborFinset v u).mp hw : B.Adj v u))).2
      ((G.mem_neighborFinset v u).mp hu)
  have ht : B.Adj w u ↔ ¬ G.Adj u w := by rw [h, compl_adj, and_iff_right hn, adj_comm]
  split_ifs <;> simp_all only [not_true_eq_false, not_false_eq_true, Nat.zero_add, Nat.add_zero]

lemma row_split (G B : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (h : B = Gᶜ) (v : V) :
    (∑ u ∈ G.neighborFinset v, G.degree u) =
      (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) +
      (∑ u ∈ G.neighborFinset v, ((B.neighborFinset v).filter (G.Adj u)).card) +
      G.degree v := by
  have hc : (∑ _u ∈ G.neighborFinset v, (1 : ℕ)) = G.degree v := by simp
  rw [← hc]
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_congr rfl fun u hu => (split_link G B h ((G.mem_neighborFinset v u).mp hu)).symm
end

/-- The average surplus over both colours is zero. The two cross terms combine
to a single product of complementary degrees. -/
lemma pivot (G B : SimpleGraph (Fin 46)) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (h : B = Gᶜ) :
    (∃ v, 20 * G.degree v + 1530 ≤
        2 * (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) +
        3 * G.degree v * B.degree v) ∨
    (∃ v, 20 * B.degree v + 1530 ≤
        2 * (∑ u ∈ B.neighborFinset v, ((B.neighborFinset v).filter (B.Adj u)).card) +
        3 * B.degree v * G.degree v) := by
  by_contra! hn
  have hb : G = Bᶜ := by rw [h, compl_compl]
  have total : (∑ v, ((∑ u ∈ G.neighborFinset v, G.degree u) +
                       (∑ u ∈ B.neighborFinset v, B.degree u))) <
      ∑ v, (G.degree v ^ 2 + B.degree v ^ 2) := by
    refine sum_lt_sum_of_nonempty univ_nonempty ?_
    intro v _
    have hd : G.degree v + B.degree v = 45 := by
      have hd' := G.degree_lt_card_verts v
      have hc : B.degree v = 46 - 1 - G.degree v := by
        subst B
        simpa using G.degree_compl v
      simp only [Fintype.card_fin] at hd'
      omega
    rw [row_split G B h v, row_split B G hb v]
    nlinarith only [hn.1 v, hn.2 v, cross_sum G B h v,
      congrArg (fun x : ℕ => x ^ 2) hd, hd]
  rw [sum_add_distrib, sum_nbhd_deg, sum_nbhd_deg, ← sum_add_distrib] at total
  exact (lt_irrefl _ total)

/-- A dense neighbourhood with at least twelve common neighbours on one of
its incident edges. These common neighbours are automatically triangle-free. -/
def H1 : Prop :=
  ∀ (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj],
    G.CliqueFree 5 → Gᶜ.CliqueFree 5 →
    ∀ v, let d := G.degree v
         let C := fun u => ((G.neighborFinset v).filter (G.Adj u)).card
         20 * d + 1530 ≤ 2 * (∑ u ∈ G.neighborFinset v, C u) + 3 * d * (45 - d) →
         ∀ u ∈ G.neighborFinset v, 12 ≤ C u → False

/-- In the capped case at least six neighbours have degree exactly eleven
inside the neighbourhood. The lower bound on their number grows away from
degrees 22 and 23. -/
def H2 : Prop :=
  ∀ (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj],
    G.CliqueFree 5 → Gᶜ.CliqueFree 5 →
    ∀ v, let d := G.degree v
         let C := fun u => ((G.neighborFinset v).filter (G.Adj u)).card
         let m := ((G.neighborFinset v).filter fun u => C u = 11).card
         20 ≤ d → d ≤ 26 →
         (∀ u ∈ G.neighborFinset v, C u ≤ 11) →
         6 ≤ m → 1530 ≤ 2 * m + 3 * d * (45 - d) →
         20 * d + 1530 ≤ 2 * (∑ u ∈ G.neighborFinset v, C u) + 3 * d * (45 - d) →
         False

lemma cap_sum {V : Type} (s : Finset V) (C : V → ℕ)
    (hc : ∀ u ∈ s, C u ≤ 11) :
    ∑ u ∈ s, C u ≤ 10 * s.card + (s.filter fun u => C u = 11).card := by
  calc
    _ ≤ ∑ u ∈ s, (10 + if C u = 11 then 1 else 0) := by
      refine sum_le_sum fun u hu => ?_
      have := hc u hu
      split <;> omega
    _ = _ := by simp [sum_add_distrib, mul_comm]

lemma star_bounds (d m : ℕ) (hd : d ≤ 45) (hm : m ≤ d)
    (hw : 1530 ≤ 2 * m + 3 * d * (45 - d)) : 20 ≤ d ∧ d ≤ 26 ∧ 6 ≤ m := by
  have hx : 45 - d + d = 45 := by omega
  have hprod : d * (45 - d) + d ^ 2 = 45 * d := by
    nlinarith only [congrArg (fun x => x * d) hx]
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    have ha : d ≤ 19 := by omega
    nlinarith [Nat.mul_le_mul_left d ha]
  · by_contra! h
    nlinarith [show 27 ≤ d by omega]
  · rcases le_or_gt d 22 with h | h
    · nlinarith
    · nlinarith [show 23 ≤ d by omega]

lemma exclude_pivot (h₁ : H1) (h₂ : H2)
    (G B : SimpleGraph (Fin 46)) [DecidableRel G.Adj] [DecidableRel B.Adj]
    (h : B = Gᶜ) (hg : G.CliqueFree 5) (hb : B.CliqueFree 5)
    (v : Fin 46) (hv : 20 * G.degree v + 1530 ≤
        2 * (∑ u ∈ G.neighborFinset v, ((G.neighborFinset v).filter (G.Adj u)).card) +
        3 * G.degree v * B.degree v) : False := by
  have hbc : Gᶜ.CliqueFree 5 := h ▸ hb
  have he : B.degree v = 45 - G.degree v := by
    subst B
    simpa using G.degree_compl v
  rw [he] at hv
  let C := fun u => ((G.neighborFinset v).filter (G.Adj u)).card
  have hc : ∀ u ∈ G.neighborFinset v, C u ≤ 11 := by
    intro u hu
    exact Nat.le_of_not_gt (h₁ G hg hbc v hv u hu)
  let m := ((G.neighborFinset v).filter fun u => C u = 11).card
  have hs : (∑ u ∈ G.neighborFinset v, C u) ≤ 10 * G.degree v + m :=
    cap_sum _ _ hc
  have hw : 1530 ≤ 2 * m + 3 * G.degree v * (45 - G.degree v) := by
    change 20 * G.degree v + 1530 ≤ 2 * (∑ u ∈ G.neighborFinset v, C u) + _ at hv
    omega
  have hd := G.degree_lt_card_verts v
  rw [Fintype.card_fin] at hd
  obtain ⟨lo, hi, six⟩ := star_bounds (G.degree v) m (by omega) (card_filter_le _ _) hw
  exact h₂ G hg hbc v lo hi hc six hw hv

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2.H2 := by
  intro h₁ h₂ G _ _
  classical
  by_contra! hf
  rcases pivot G Gᶜ rfl with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact exclude_pivot h₁ h₂ G Gᶜ rfl hf.1 hf.2 v hv
  · exact exclude_pivot h₁ h₂ Gᶜ G (compl_compl G).symm hf.2 hf.1 v hv

end OMA.R_RamseyNumbers_ramsey_number_five_five_upper_bound_R2_H2_R1
