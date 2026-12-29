import OMAReductions.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1

open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

-- Each edge contributes in both directions.
private def entry (G : SimpleGraph V) (c : V → Bool) (i j : V) : ℝ :=
  if G.Adj i j ∧ c i = c j then 1 else 0

private def row (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, entry G c i j * w j

private def cost (G : SimpleGraph V) (c : V → Bool) (w : V → ℝ) : ℝ :=
  ∑ i, w i * row G c w i

private def best (G : SimpleGraph V) (w : V → ℝ) : ℝ :=
  univ.inf' univ_nonempty (fun c => cost G c w)

private lemma best_le (G : SimpleGraph V) (w : V → ℝ) (c : V → Bool) :
    best G w ≤ cost G c w :=
  inf'_le _ (mem_univ c)

private lemma attained (G : SimpleGraph V) (w : V → ℝ) :
    ∃ c, cost G c w = best G w := by
  obtain ⟨c, _, hc⟩ := exists_mem_eq_inf' univ_nonempty
    (fun c => cost G c w)
  exact ⟨c, hc.symm⟩

private def balanced (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (fun _ : V => best G w) ∈ convexHull ℝ
    ((fun c => row G c w) '' {c | cost G c w = best G w})

private def rigid (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  ∀ d : V → ℝ, d ≠ 0 → ∑ i, d i = 0 → 0 ≤ ∑ i, w i * d i →
    ∃ c, cost G c w = best G w ∧
      ((∑ i, d i * row G c w i) < 0 ∨
       (∑ i, d i * row G c w i) = 0 ∧ cost G c d < 0)

-- The first condition gives the weighted Hall inequality. Take f equal to
-- one on an independent set, minus one on its neighbors and zero elsewhere.
-- The other conditions bound density and the second moment of the degrees.
private def narrow (G : SimpleGraph V) (w : V → ℝ) : Prop :=
  (∀ f : V → ℝ, (∀ i j, G.Adj i j → f i + f j ≤ 0) → ∑ i, w i * f i ≤ 0) ∧
  cost G (fun _ => false) w < 2 / 5 ∧
  2 * (∑ i, w i * (row G (fun _ => false) w i) ^ 2) + 2 / 25 <
    cost G (fun _ => false) w

private def bad (G : SimpleGraph V) (c : V → Bool) : SimpleGraph V where
  Adj i j := G.Adj i j ∧ c i = c j
  symm := by constructor; rintro i j ⟨a,b⟩; exact ⟨a.symm,b.symm⟩
  loopless := by constructor; intro i hi; exact hi.1.ne rfl

private lemma count (G : SimpleGraph V) (c : V → Bool) (a : ℝ) :
    cost G c (fun _ => a) = 2 * ((bad G c).edgeFinset.card : ℝ) * a ^ 2 := by
  have he (i : V) : ∑ j, entry G c i j = ((bad G c).degree i : ℝ) := by
    rw [← card_neighborFinset_eq_degree]
    have h : (bad G c).neighborFinset i = univ.filter (fun j => G.Adj i j ∧ c i = c j) := by
      ext j
      simp only [mem_neighborFinset, mem_filter, mem_univ, true_and]; rfl
    rw [h]
    simp [entry, sum_boole]
  unfold cost row
  simp_rw [← sum_mul, he]
  rw [← mul_sum, ← sum_mul, ← Nat.cast_sum, sum_degrees_eq_twice_card_edges]
  push_cast
  ring

-- H1 selects an extremum, then maximizes the sum of squared weights among ties.
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.CliqueFree 3 →
    ∀ w ∈ stdSimplex ℝ V,
    ∃ (U : Type) (_ : Fintype U) (H : SimpleGraph U) (p : U → ℝ),
      Maximal (fun K : SimpleGraph U => K.CliqueFree 3) H ∧
      p ∈ stdSimplex ℝ U ∧ (∀ i, 0 < p i) ∧
      balanced H p ∧ rigid H p ∧ Function.Injective H.neighborSet ∧
      (∀ i, 2 * best H p ≤ row H (fun _ => false) p i) ∧
      (2 / 25 < best H p → narrow H p) ∧ best G w ≤ best H p

-- H2 only needs twin-free saturated graphs with strictly positive mass and a mixture
-- of optimal cuts giving identical mean monochromatic degree at every vertex.
-- Moreover, on each independent set the optimal degree vectors must distinguish
-- every zero-sum direction. Otherwise choose its sign with nonnegative dot
-- product with w. The quadratic cost on that direction vanishes for every cut,
-- contradicting rigidity. This excludes whole families with few optimal cuts.
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G →
    ∀ w ∈ stdSimplex ℝ V, (∀ i, 0 < w i) →
      balanced G w → rigid G w → Function.Injective G.neighborSet →
      (∀ i, 4 / 25 < row G (fun _ => false) w i) → narrow G w → best G w ≤ 2 / 25

theorem main : H1 → H2 → OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2.H2 := by
  intro h₁ h₂ V inst G hg hn
  let n : ℝ := Fintype.card V
  have hn' : 0 < n := by unfold n; exact_mod_cast (show 0 < Fintype.card V by omega)
  let w : V → ℝ := fun _ => n⁻¹
  have hw : w ∈ stdSimplex ℝ V := by
    refine ⟨fun _ => (inv_pos.mpr hn').le, ?_⟩
    simpa [w, nsmul_eq_mul, ← show n = (Fintype.card V : ℝ) from rfl] using
      mul_inv_cancel₀ hn'.ne'
  obtain ⟨U, f, H, p, hm, hp, hpos, hb, hr, ht, hd, hwnd, hle⟩ := h₁ V G hg w hw
  obtain ⟨c,hc⟩ := attained G w
  have hbound : best H p ≤ 2 / 25 := by
    by_contra! h
    exact h.not_ge (h₂ U H hm p hp hpos hb hr ht (fun i => by linarith [hd i]) (hwnd h))
  have bound := hc.le.trans (hle.trans hbound)
  refine ⟨(bad G c).edgeFinset, ?_, ?_⟩
  · change cost G c (fun _ => n⁻¹) ≤ 2 / 25 at bound
    rw [count, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at bound
    change _ ≤ n ^ 2 / 25
    linarith
  · have hcol : (G.deleteEdges ((bad G c).edgeFinset : Set (Sym2 V))).Colorable 2 := by
      refine ⟨⟨fun i => if c i then 0 else 1, ?_⟩⟩
      intro i j hij
      simp only [deleteEdges_adj, mem_coe, mem_edgeFinset] at hij
      have hne : c i ≠ c j := fun e => hij.2 ⟨hij.1,e⟩
      cases hi : c i <;> cases hj : c j <;> simp_all
    intro v walk _
    exact SimpleGraph.two_colorable_iff_forall_loop_even.mp hcol v walk

end
end OMA.R_opg_odd_cycle_transversal_in_triangle_free_graphs_R2_H2_R1
