import OMAReductions.R_evans_lanoue_tree_from_random_subtree_lengths_R1

-- Reduction evans-lanoue-tree-from-random-subtree-lengths.R1.H2.R1 of step evans-lanoue-tree-from-random-subtree-lengths.R1.H2
-- Credit: @JasonZhu314

namespace OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1_H2_R1

open OMA.S_evans_lanoue_tree_from_random_subtree_lengths

-- Recover the rooted subset transform at a pair of original vertices.
-- In the balanced case either endpoint of the central edge can serve.
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
    IsReducedTree G ℓ → IsReducedTree G' ℓ' →
    (∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) →
    (∀ e ∈ G'.edgeSet, ∃ n : ℕ, ℓ' e = (n : ℝ)) →
    lengthLaw G ℓ = lengthLaw G' ℓ' →
    ∃ (o : V) (o' : V'), ∀ x t : ℝ,
      (∑ A ∈ (Finset.univ : Finset (Leaf G)).powerset,
        x ^ A.card * Real.exp (t * spanLength G ℓ
          (insert o ((fun a : Leaf G => a.val) '' (A : Set (Leaf G)))))) =
      ∑ A ∈ (Finset.univ : Finset (Leaf G')).powerset,
        x ^ A.card * Real.exp (t * spanLength G' ℓ'
          (insert o' ((fun a : Leaf G' => a.val) '' (A : Set (Leaf G')))))

-- Rooted reconstruction from subset marginals, cf. F. Lin, arXiv:2612.02091,
-- Lemma 2.2. A root that is a leaf is included among the sampled leaves.
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ℓ : Sym2 V → ℝ) {V' : Type} [Fintype V'] [DecidableEq V'] (G' : SimpleGraph V')
    [DecidableRel G'.Adj] (ℓ' : Sym2 V' → ℝ),
    IsReducedTree G ℓ → IsReducedTree G' ℓ' →
    (∀ e ∈ G.edgeSet, ∃ n : ℕ, ℓ e = (n : ℝ)) →
    (∀ e ∈ G'.edgeSet, ∃ n : ℕ, ℓ' e = (n : ℝ)) →
    ∀ (o : V) (o' : V'),
    (∀ (k : ℕ) (z : ℝ),
      (((Finset.univ : Finset (Leaf G)).powerset).filter fun (A : Finset (Leaf G)) =>
        A.card = k ∧ spanLength G ℓ
          (insert o ((fun a : Leaf G => a.val) '' (A : Set (Leaf G)))) = z).card =
      (((Finset.univ : Finset (Leaf G')).powerset).filter fun (A : Finset (Leaf G')) =>
        A.card = k ∧ spanLength G' ℓ'
          (insert o' ((fun a : Leaf G' => a.val) '' (A : Set (Leaf G')))) = z).card) →
    ∃ φ : G ≃g G', ∀ e ∈ G.edgeSet, ℓ' (Sym2.map φ e) = ℓ e

-- Multiplying by a polynomial in the observation preserves equality of
-- moments. Use a polynomial vanishing at every other observed value.
lemma fiber_sum {A B : Type} (s : Finset A) (t : Finset B)
    (f u : A → ℝ) (g v : B → ℝ)
    (h : ∀ n : ℕ, (∑ i ∈ s, f i ^ n * u i) = ∑ j ∈ t, g j ^ n * v j) (z : ℝ) :
    (∑ i ∈ s.filter (fun i => f i = z), u i) =
    ∑ j ∈ t.filter (fun j => g j = z), v j := by
  classical
  have aux (S : Finset ℝ) (n : ℕ) :
      (∑ i ∈ s, f i ^ n * u i * (∏ a ∈ S, (f i - a))) =
       ∑ j ∈ t, g j ^ n * v j * (∏ a ∈ S, (g j - a)) := by
    induction S using Finset.induction_on generalizing n with
    | empty => simpa using h n
    | @insert a S ha ih =>
      have E := congrArg₂ (fun x y : ℝ => x - a * y) (ih (n+1)) (ih n)
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib] at E
      refine Eq.trans ?_ (Eq.trans E ?_) <;> apply Finset.sum_congr rfl <;>
        intro i hi <;> rw [Finset.prod_insert ha, pow_succ] <;> ring
  let D := s.image f ∪ t.image g
  let S := D.erase z
  let c := ∏ a ∈ S, (z-a)
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a ha =>
    sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  have isol (y : ℝ) (hy : y ∈ D) (w : ℝ) :
      y ^ (0 : ℕ) * w * (∏ a ∈ S, (y-a)) = c * (if y = z then w else 0) := by
    by_cases e : y = z
    · subst y
      simp [c, mul_comm]
    · have hz : y ∈ S := Finset.mem_erase.mpr ⟨e,hy⟩
      have hd : (∏ a ∈ S, (y-a)) = 0 := Finset.prod_eq_zero hz (sub_self y)
      simp [hd,e]
  rw [Finset.sum_filter, Finset.sum_filter]
  apply mul_left_cancel₀ hc
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Eq.trans ?_ (Eq.trans (aux S 0) ?_)
  · exact Finset.sum_congr rfl fun i hi =>
      (isol (f i) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)) (u i)).symm
  · exact Finset.sum_congr rfl fun i hi =>
      isol (g i) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)) (v i)

-- Specialize the transform on an exponential grid. Isolate first a
-- subset size, then an individual rooted length within that size.
lemma recover {A B : Type} (s : Finset A) (t : Finset B)
    (p : A → ℕ) (q : B → ℕ) (f : A → ℝ) (g : B → ℝ)
    (h : ∀ x y : ℝ, (∑ i ∈ s, x ^ p i * Real.exp (y * f i)) =
        ∑ j ∈ t, x ^ q j * Real.exp (y * g j)) (k : ℕ) (z : ℝ) :
    (s.filter (fun i => p i = k ∧ f i = z)).card =
    (t.filter (fun j => q j = k ∧ g j = z)).card := by
  have grid (m n : ℕ) :
      (∑ i ∈ s, Real.exp (p i : ℝ) ^ m * Real.exp (f i) ^ n) =
      ∑ j ∈ t, Real.exp (q j : ℝ) ^ m * Real.exp (g j) ^ n := by
    simpa only [← Real.exp_nat_mul, mul_comm (m : ℝ)] using h (Real.exp (m : ℝ)) n
  have size (n : ℕ) := fiber_sum s t
    (fun i => Real.exp (p i : ℝ)) (fun i => Real.exp (f i) ^ n)
    (fun j => Real.exp (q j : ℝ)) (fun j => Real.exp (g j) ^ n)
    (fun m => grid m n) (Real.exp (k : ℝ))
  have count := fiber_sum (s.filter (fun i => p i = k)) (t.filter (fun j => q j = k))
    (fun i => Real.exp (f i)) (fun _ => 1) (fun j => Real.exp (g j)) (fun _ => 1)
    (fun n => by simpa only [mul_one, Real.exp_eq_exp, Nat.cast_inj] using size n)
    (Real.exp z)
  simpa [Real.exp_eq_exp, Finset.filter_filter] using count

theorem main : H1 → H2 → OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1.H2 := by
  intro h1 h2 V _ _ G _ ℓ V' _ _ G' _ ℓ' hg hg' hi hi' he
  obtain ⟨o, o', h⟩ := h1 G ℓ G' ℓ' hg hg' hi hi' he
  apply h2 G ℓ G' ℓ' hg hg' hi hi' o o'
  exact recover (Finset.univ : Finset (Leaf G)).powerset
    (Finset.univ : Finset (Leaf G')).powerset Finset.card Finset.card
    (fun A => spanLength G ℓ (insert o ((fun a : Leaf G => a.val) '' (A : Set (Leaf G)))))
    (fun A => spanLength G' ℓ' (insert o' ((fun a : Leaf G' => a.val) '' (A : Set (Leaf G')))))
    h

end OMA.R_evans_lanoue_tree_from_random_subtree_lengths_R1_H2_R1
