import OMAReductions.R_optimal_qutrit_projective_simulability_R2

/-!
The set of qutrit projective measurements is compact, and by Carathéodory's theorem its convex
hull is a finite union of continuous images of compact sets.
-/

namespace QutritHull

open Matrix Module

abbrev E (N : ℕ) := Fin N → Matrix (Fin 3) (Fin 3) ℂ

def S (N : ℕ) : Set (E N) :=
  {P : Fin N → Matrix (Fin 3) (Fin 3) ℂ |
    (∀ a, (P a)ᴴ = P a ∧ P a * P a = P a) ∧
    (∀ a b, a ≠ b → P a * P b = 0) ∧ ∑ a, P a = 1}

lemma closed_S (N : ℕ) : IsClosed (S N) := by
  have hP : ∀ a : Fin N, Continuous fun P : E N => P a := fun a => continuous_apply a
  have h1 : IsClosed {P : E N | ∀ a, (P a)ᴴ = P a ∧ P a * P a = P a} := by
    simp only [Set.ofPred_forall, Set.ofPred_and]
    exact isClosed_iInter fun a =>
      (isClosed_eq (hP a).matrix_conjTranspose (hP a)).inter
        (isClosed_eq ((hP a).matrix_mul (hP a)) (hP a))
  have h2 : IsClosed {P : E N | ∀ a b, a ≠ b → P a * P b = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_eq ((hP a).matrix_mul (hP b)) continuous_const
  have h3 : IsClosed {P : E N | ∑ a, P a = 1} :=
    isClosed_eq (continuous_finsetSum _ fun a _ => hP a) continuous_const
  exact h1.inter (h2.inter h3)

lemma entry_le {A : Matrix (Fin 3) (Fin 3) ℂ} (hH : Aᴴ = A) (hI : A * A = A) (i j : Fin 3) :
    ‖A i j‖ ≤ 1 := by
  have hsum : ∑ k, Complex.normSq (A k j) = (A j j).re := by
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => (M j j).re) hI
    rw [Matrix.mul_apply, Complex.re_sum] at h
    rw [← h]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : A j k = star (A k j) := by
      conv_lhs => rw [← hH]
      rfl
    rw [hk, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hle : ∀ k, Complex.normSq (A k j) ≤ ‖A j j‖ := fun k =>
    ((Finset.single_le_sum (f := fun k => Complex.normSq (A k j))
      (fun k _ => Complex.normSq_nonneg _) (Finset.mem_univ k)).trans hsum.le).trans
      (Complex.re_le_norm _)
  have hjj : ‖A j j‖ ≤ 1 := by
    have := hle j
    rw [Complex.normSq_eq_norm_sq] at this
    nlinarith [norm_nonneg (A j j)]
  have := (hle i).trans hjj
  rw [Complex.normSq_eq_norm_sq] at this
  nlinarith [norm_nonneg (A i j)]

lemma compact_S (N : ℕ) : IsCompact (S N) := by
  let B : Set (Fin N → Fin 3 → Fin 3 → ℂ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall 0 1
  have hB : IsCompact B := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine IsCompact.of_isClosed_subset (s := (B : Set (E N))) hB (closed_S N) ?_
  intro P hP a _ i _ j _
  simpa using entry_le (hP.1 a).1 (hP.1 a).2 i j

lemma compact_hull {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    {T : Set V} (hT : IsCompact T) : IsCompact (convexHull ℝ T) := by
  classical
  let D := finrank ℝ V + 1
  let F : (k : ℕ) → (Fin k → ℝ) × (Fin k → V) → V := fun k p => ∑ i, p.1 i • p.2 i
  let C : ℕ → Set V := fun k =>
    F k '' (stdSimplex ℝ (Fin k) ×ˢ Set.univ.pi fun _ => T)
  have hC : ∀ k, IsCompact (C k) := fun k =>
    ((isCompact_stdSimplex ℝ (Fin k)).prod (isCompact_univ_pi fun _ => hT)).image
      (continuous_finsetSum _ fun i _ =>
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd))
  have heq : convexHull ℝ T = ⋃ k : Fin (D + 1), C k := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      simp only [exists_prop, Set.mem_iUnion] at hx
      obtain ⟨t, hts, hind, hxt⟩ := hx
      have hcard : t.card ≤ D := by
        have h1 := hind.card_le_finrank_succ
        rw [Fintype.card_coe] at h1
        exact h1.trans (Nat.succ_le_succ (Submodule.finrank_le _))
      obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxt
      let e := t.equivFin.symm
      refine Set.mem_iUnion.mpr ⟨⟨t.card, Nat.lt_succ_of_le hcard⟩, ?_⟩
      refine ⟨(fun i => w (e i), fun i => (e i : V)), ⟨⟨fun i => hw0 _ (e i).2, ?_⟩,
        fun i _ => hts (e i).2⟩, ?_⟩
      · show ∑ i, w (e i) = 1
        rw [e.sum_comp (fun y : t => w y), Finset.sum_coe_sort t w, hw1]
      · show ∑ i, w (e i) • (e i : V) = _
        rw [e.sum_comp (fun y : t => w y • (y : V)), Finset.sum_coe_sort t (fun y => w y • y)]
    · refine Set.iUnion_subset fun k => ?_
      rintro _ ⟨⟨w, z⟩, ⟨⟨hw0, hw1⟩, hz⟩, rfl⟩
      exact mem_convexHull_of_exists_fintype w z hw0 hw1 (fun i => hz i (Set.mem_univ i)) rfl
  rw [heq]
  exact isCompact_iUnion fun k => hC k

end QutritHull

theorem OMA.solution : OMA.R_optimal_qutrit_projective_simulability_R2.H1 := by
  intro N _
  let : Module.Finite ℝ (Matrix (Fin 3) (Fin 3) ℂ) :=
    inferInstanceAs (Module.Finite ℝ (Fin 3 → Fin 3 → ℂ))
  exact (QutritHull.compact_hull (QutritHull.compact_S N)).isClosed
