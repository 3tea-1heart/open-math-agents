import OMAReductions.R_wp_conference_graph_R2

-- Credit: @qixingyiguan
/-!
Reduce to constructing signed cores for squarefree semiprimes and for
orders with more factors. No row balance hypothesis is needed: pairwise
correlations force it by summing the squares of the column sums.
-/
open SimpleGraph
open scoped Classical
namespace OMA.R_wp_conference_graph_R2_H1_R1

def H1 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → Squarefree v →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ v = p*q) →
    ∃ S : Fin v → Fin v → ℤ, (∀ x, S x x = 0) ∧ (∀ x y, S x y = S y x) ∧
      (∀ x y, x ≠ y → S x y = 1 ∨ S x y = -1) ∧
      ∀ x y, x ≠ y → (∑ j, S x j * S y j) = -1

def H2 : Prop :=
  ∀ v : ℕ, 1 < v → v % 4 = 1 → (∃ a b : ℕ, v = a ^ 2 + b ^ 2) →
    ¬ IsPrimePow v → Squarefree v →
    ¬ (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ v = p*q) →
    ∃ S : Fin v → Fin v → ℤ, (∀ x, S x x = 0) ∧ (∀ x y, S x y = S y x) ∧
      (∀ x y, x ≠ y → S x y = 1 ∨ S x y = -1) ∧
      ∀ x y, x ≠ y → (∑ j, S x j * S y j) = -1

lemma balance {v : ℕ} (S : Fin v → Fin v → ℤ) (diag : ∀ x, S x x = 0)
    (sym : ∀ x y, S x y = S y x)
    (sign : ∀ x y, x ≠ y → S x y = 1 ∨ S x y = -1)
    (dot : ∀ x y, x ≠ y → (∑ j, S x j * S y j) = -1) :
    ∀ x, ∑ j, S x j = 0 := by
  have corr (x y : Fin v) :
      (∑ j, S x j * S y j) = (if y = x then (v : ℤ) else 0) - 1 := by
    by_cases e : y = x
    · subst y
      have h (j) : S x j * S x j = 1 - (if j = x then 1 else 0) := by
        by_cases hj : j = x
        · simp [hj,diag]
        · rcases sign x j (Ne.symm hj) with h|h <;> simp [hj,h]
      simp_rw [h]
      simp [Finset.sum_sub_distrib]
    · simp [e,dot x y (Ne.symm e)]
  have total : ∑ j, (∑ x, S x j) * (∑ y, S y j) = 0 := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [Finset.sum_comm]
    simp_rw [corr]
    simp [Finset.sum_sub_distrib]
  intro x
  have eq := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp total
    x (Finset.mem_univ _)
  rw [Finset.sum_congr rfl (fun j _ => sym x j)]
  exact (mul_eq_zero.mp eq).elim id id

theorem main : H1 → H2 → OMA.R_wp_conference_graph_R2.H1 := by
  intro two more v hv hm sq np sf
  obtain ⟨S,diag,sym,sign,dot⟩ :=
    (Classical.byCases (two v hv hm sq np sf) (more v hv hm sq np sf))
  have bal := balance S diag sym sign dot
  let G : SimpleGraph (Fin v) := {
    Adj := fun x y => S x y = 1
    symm := ⟨fun x y h => (sym y x).trans h⟩
    loopless := ⟨fun x h => zero_ne_one ((diag x).symm.trans h)⟩ }
  let _ : DecidableRel G.Adj := fun x y => Classical.propDecidable _
  have row (x j : Fin v) :
      2 * (if G.Adj x j then (1 : ℤ) else 0) = 1 + S x j - (if j = x then 1 else 0) := by
    by_cases hj : j = x
    · simp [hj,G,diag]
    · rcases sign x j (Ne.symm hj) with h|h <;> norm_num [G,h,hj]
  have common (x y : Fin v) (ne : x ≠ y) :
      4 * (Fintype.card (G.commonNeighbors x y) : ℤ) = v - 3 - 2 * S x y := by
    have cnt : Fintype.card (G.commonNeighbors x y) =
        (Finset.univ.filter fun j => G.Adj x j ∧ G.Adj y j).card := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
      congr 1
      ext j
      simp [mem_commonNeighbors]
    have term (j : Fin v) :
        4 * (if G.Adj x j ∧ G.Adj y j then (1 : ℤ) else 0) =
        1 + S x j + S y j + S x j * S y j -
          (if j = x then 1 + S y x else 0) - (if j = y then 1 + S x y else 0) := by
      have mul : 4 * (if G.Adj x j ∧ G.Adj y j then (1 : ℤ) else 0) =
          (2 * (if G.Adj x j then (1 : ℤ) else 0)) *
          (2 * (if G.Adj y j then (1 : ℤ) else 0)) := by
        by_cases hx : G.Adj x j <;> by_cases hy : G.Adj y j <;> norm_num [hx,hy]
      rw [mul, row, row]
      by_cases e : j = x
      · subst j
        simp [diag,ne]
      by_cases f : j = y
      · subst j
        simp [diag,ne.symm]
      simp only [if_neg e,if_neg f]
      ring
    rw [cnt, ← Finset.sum_boole, Finset.mul_sum]
    simp_rw [term]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib, bal, bal, dot x y ne]
    simp [sym y x]
    <;> ring
  refine ⟨G, ?_⟩
  refine ⟨Fintype.card_fin v, ?_, ?_, ?_⟩
  · intro x
    have deg := Finset.sum_congr (show (Finset.univ : Finset (Fin v)) = Finset.univ from rfl) (fun j _ => row x j)
    rw [← Finset.mul_sum, Finset.sum_boole, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, bal] at deg
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Finset.sum_ite_eq',Finset.mem_univ,ite_true,mul_one,add_zero] at deg
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    omega
  · intro x y h
    have hc := common x y h.ne
    change S x y = 1 at h
    omega
  · intro x y ne h
    have hc := common x y ne
    have neg := (sign x y ne).resolve_left h
    omega

end OMA.R_wp_conference_graph_R2_H1_R1
