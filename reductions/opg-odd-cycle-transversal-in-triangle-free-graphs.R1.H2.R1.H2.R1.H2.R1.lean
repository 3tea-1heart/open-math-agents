import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1

-- Credit: @czm111111
-- Source: https://www.openproblemgarden.org/op/odd_cycle_transversal_in_triangle_free_graphs
-- Dense threshold: Balogh, Clemen and Lidický, arXiv:2103.14179, Theorem 2(b).
-- The uniform blow-up and integrality idea also appears in arXiv:2606.28041.
-- That paper is withdrawn. No certificate or estimate from it is used.

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1

/-!
Use the gap between consecutive integral costs to descend from estimates
with arbitrary positive relative error. First blow up each vertex into a
large independent set. Saturation can only increase the edge count and
the cost of a fixed cut, so we need the estimates only for edge-maximal
triangle-free graphs. The proof uses no upper density or degree assumptions.
-/

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] {t : ℕ} [NeZero t]

/-- Translate the coordinate at x by i and all other coordinates by j.
Summing translations first or assignments first gives the same total. -/
lemma sum_pair (x y : V) (h : x ≠ y) (F : Fin t → Fin t → ℕ) :
    ∑ f : V → Fin t, t ^ 2 * F (f x) (f y) =
    ∑ _f : V → Fin t, ∑ i, ∑ j, F i j := by
  let d (i j : Fin t) (v : V) := if v = x then i else j
  calc
    _ = ∑ i : Fin t, ∑ j : Fin t, ∑ f : V → Fin t, F (f x + i) (f y + j) := by
      have key (i j : Fin t) :
          ∑ f : V → Fin t, F (f x + i) (f y + j) =
          ∑ f : V → Fin t, F (f x) (f y) := by
        apply Fintype.sum_equiv (Equiv.addRight (d i j))
        intro f
        simp [d, h.symm]
      simp_rw [key]
      simp [sum_const, ← Finset.mul_sum, pow_two, mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm (s := (univ : Finset (Fin t))) (t := (univ : Finset (Fin t)))]
      simp_rw [Finset.sum_comm (s := (univ : Finset (Fin t)))
        (t := (univ : Finset (V → Fin t)))]
      refine sum_congr rfl fun f _ => ?_
      rw [Finset.sum_comm]
      apply Fintype.sum_equiv (Equiv.addLeft (f x))
      intro i
      exact Fintype.sum_equiv (Equiv.addLeft (f y)) _ _ (fun j => rfl)

/-- One simultaneous choice of representatives costs no more than the mean. -/
lemma round_sum (F : V → V → Fin t → Fin t → ℕ) (hd : ∀ x i j, F x x i j = 0) :
    ∃ f : V → Fin t, t ^ 2 * (∑ x, ∑ y, F x y (f x) (f y)) ≤
      ∑ x, ∑ y, ∑ i, ∑ j, F x y i j := by
  let score (f : V → Fin t) := t ^ 2 * (∑ x, ∑ y, F x y (f x) (f y))
  have total : ∑ f, score f = ∑ _f : V → Fin t, ∑ x, ∑ y, ∑ i, ∑ j, F x y i j := by
    unfold score
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (V → Fin t)))]
    refine sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset (V → Fin t)))]
    refine sum_congr rfl fun y _ => ?_
    by_cases e : x = y
    · subst y
      simp [hd]
    exact sum_pair x y e (F x y)
  by_contra! h
  exact (ne_of_lt (Finset.sum_lt_sum_of_nonempty univ_nonempty fun f _ => h f)) total.symm

lemma count_pairs (G : SimpleGraph V) :
    (∑ x, ∑ y, if G.Adj x y then 1 else 0) = 2 * G.edgeSet.ncard := by
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, G.two_mul_card_edgeFinset,
    Finset.card_filter, Fintype.sum_prod_type]

omit [NeZero t] in
lemma count_product (K : SimpleGraph (V × Fin t)) :
    (∑ x : V, ∑ y : V, ∑ i : Fin t, ∑ j : Fin t,
      if K.Adj (x,i) (y,j) then 1 else 0) = 2 * K.edgeSet.ncard := by
  rw [← count_pairs]
  simp_rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

lemma count_blowup (G : SimpleGraph V) (t : ℕ) :
    (G.comap (Prod.fst : V × Fin t → V)).edgeSet.ncard = t ^ 2 * G.edgeSet.ncard := by
  apply Nat.eq_of_mul_eq_mul_left zero_lt_two
  rw [← count_product, mul_left_comm, ← count_pairs]
  simp only [comap_adj, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    ← Finset.mul_sum, pow_two, mul_assoc]

omit [Fintype V] in
lemma mono_adj (G : SimpleGraph V) (c : V → Fin 2) (x y : V) :
    (G ⊓ fromRel (fun u v => c u = c v)).Adj x y ↔ G.Adj x y ∧ c x = c y := by
  rw [inf_adj, fromRel_adj]
  exact ⟨fun e => ⟨e.1, e.2.2.elim id Eq.symm⟩, fun e => ⟨e.1, e.1.ne, Or.inl e.2⟩⟩

/-- The uniform blow-up multiplies the optimal deletion cost by at least t²,
even when the colouring need not be constant on each fibre. -/
lemma round_cut (G : SimpleGraph V) (c : V × Fin t → Fin 2) :
    ∃ b : V → Fin 2,
      t ^ 2 * (G ⊓ fromRel (fun u v => b u = b v)).edgeSet.ncard ≤
      (G.comap Prod.fst ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard := by
  let K := G.comap Prod.fst ⊓ fromRel (fun u v => c u = c v)
  let F (x y : V) (i j : Fin t) :=
    @ite ℕ (K.Adj (x,i) (y,j)) (Classical.propDecidable _) 1 0
  have hd (x : V) (i j : Fin t) : F x x i j = 0 := by
    simp [F, K, comap_adj]
  obtain ⟨f, hf⟩ := round_sum F hd
  let b (u : V) := c (u, f u)
  let H := G ⊓ fromRel (fun u v => b u = b v)
  have hbase : (∑ x, ∑ y, F x y (f x) (f y)) = 2 * H.edgeSet.ncard := by
    rw [← count_pairs]
    simp only [F, K, H, mono_adj, comap_adj, b]
  rw [hbase, mul_left_comm] at hf
  have he : (∑ x, ∑ y, ∑ i, ∑ j, F x y i j) = 2 * K.edgeSet.ncard := count_product K
  rw [he] at hf
  exact ⟨b, Nat.le_of_mul_le_mul_left hf zero_lt_two⟩

lemma enlarge (G : SimpleGraph V) (hG : G.CliqueFree 3) (t : ℕ) :
    ∃ K : SimpleGraph (V × Fin t), G.comap Prod.fst ≤ K ∧ Maximal (fun H => H.CliqueFree 3) K := by
  apply Finite.exists_le_maximal (p := fun K : SimpleGraph (V × Fin t) => K.CliqueFree 3)
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp hs
  exact hG {x.1, y.1, z.1} (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)

/-- An asymptotic bound on the middle density band, only for edge-maximal
triangle-free graphs. The allowed additive error is n²/(25k). -/
def H1 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    13 * Fintype.card W ^ 2 < 100 * K.edgeSet.ncard →
    20000 * K.edgeSet.ncard < 3197 * Fintype.card W ^ 2 →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

/-- The dense range, including equality. Here the exact estimate in
Theorem 2(b) of Balogh, Clemen and Lidický would more than suffice. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ (W : Type) [Fintype W] (K : SimpleGraph W),
    N ≤ Fintype.card W → Maximal (fun H => H.CliqueFree 3) K →
    3197 * Fintype.card W ^ 2 ≤ 20000 * K.edgeSet.ncard →
    ∃ c : W → Fin 2, 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2

lemma integer_gap {n k m : ℕ} (hk : n ^ 2 < k) (h : 25 * k * m ≤ (k + 1) * n ^ 2) :
    25 * m ≤ n ^ 2 := by
  by_contra! hneg
  have he := Nat.mul_le_mul_left k (show n ^ 2 + 1 ≤ 25 * m from hneg)
  nlinarith only [hk, h, he]

lemma descend (G : SimpleGraph V) (hG : G.CliqueFree 3) (hV : 0 < Fintype.card V)
    (hE : 13 * Fintype.card V ^ 2 < 100 * G.edgeSet.ncard)
    (h₁ : H1) (h₂ : H2) :
    ∃ b : V → Fin 2, 25 * (G ⊓ fromRel (fun u v => b u = b v)).edgeSet.ncard ≤
      Fintype.card V ^ 2 := by
  let k := Fintype.card V ^ 2 + 1
  obtain ⟨N, hN⟩ := h₁ k (Nat.succ_pos _)
  obtain ⟨M, hM⟩ := h₂ k (Nat.succ_pos _)
  let t := N + M + 1
  have ht : 0 < t := Nat.succ_pos _
  let : NeZero t := ⟨ht.ne'⟩
  let W := V × Fin t
  obtain ⟨K, hK, hmax⟩ := enlarge G hG t
  have hcard : Fintype.card W = Fintype.card V * t := by simp [W]
  have hbig : t ≤ Fintype.card W := by
    rw [hcard]
    exact Nat.le_mul_of_pos_left _ hV
  have hlow : 13 * Fintype.card W ^ 2 < 100 * K.edgeSet.ncard := by
    calc
      _ = t ^ 2 * (13 * Fintype.card V ^ 2) := by rw [hcard]; ring
      _ < t ^ 2 * (100 * G.edgeSet.ncard) := Nat.mul_lt_mul_of_pos_left hE (by positivity)
      _ = 100 * (G.comap (Prod.fst : W → V)).edgeSet.ncard := by
        rw [count_blowup]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Set.ncard_le_ncard (edgeSet_mono hK))
  obtain ⟨c, hc⟩ : ∃ c : W → Fin 2,
      25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard ≤
      (k + 1) * Fintype.card W ^ 2 := by
    rcases lt_or_ge (20000 * K.edgeSet.ncard) (3197 * Fintype.card W ^ 2) with h | h
    · exact hN W K (by unfold t at hbig; omega) hmax hlow h
    · exact hM W K (by unfold t at hbig; omega) hmax h
  obtain ⟨b, hb⟩ := round_cut G c
  refine ⟨b, integer_gap (k := k) (Nat.lt_succ_self _) ?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < t ^ 2 by positivity)
  calc
    _ = 25 * k * (t ^ 2 * (G ⊓ fromRel (fun u v => b u = b v)).edgeSet.ncard) := by ring
    _ ≤ 25 * k * (K ⊓ fromRel (fun u v => c u = c v)).edgeSet.ncard := by
      apply Nat.mul_le_mul_left
      exact hb.trans (Set.ncard_le_ncard (edgeSet_mono (inf_le_inf_right _ hK)))
    _ ≤ _ := hc.trans (by rw [hcard]; exact le_of_eq (by ring))

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ V _ G hn ht hl _ _ _ _
  have he : 13 * Fintype.card V ^ 2 < 100 * G.edgeSet.ncard := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 100)).mp hl
    rw [mul_comm (G.edgeSet.ncard : ℝ)] at this
    exact_mod_cast this
  obtain ⟨b, hb⟩ := descend G ht (by omega) he h₁ h₂
  let D := G ⊓ fromRel (fun u v => b u = b v)
  refine ⟨D.edgeFinset, ?_, ?_⟩
  · change 25 * D.edgeSet.ncard ≤ Fintype.card V ^ 2 at hb
    rw [← D.coe_edgeFinset, Set.ncard_coe_finset, mul_comm] at hb
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 25)).mpr
    exact_mod_cast hb
  · have hcol : (G.deleteEdges (D.edgeFinset : Set (Sym2 V))).Colorable 2 := by
      refine ⟨Coloring.mk b ?_⟩
      intro x y h hxy
      obtain ⟨a, hnot⟩ := deleteEdges_adj.mp h
      exact hnot (D.mem_edgeFinset.mpr ((mono_adj G b x y).mpr ⟨a, hxy⟩))
    exact fun v w _ => two_colorable_iff_forall_loop_even.mp hcol v w

end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R1_H2_R1_H2_R1_H2_R1
