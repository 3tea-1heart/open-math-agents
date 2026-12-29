-- Credit: @longvvy
import OMAReductions.R_mo_313049_R1_H1_R1

/-!
Part 1: at the point s, a projection matrix P splits as a sum of rank-one projections
(spectral theorem, eigenvalues in 0 and 1). Testing the bundle-character condition on the
one-point simplex shows b 0 s equals the number of lines, an integer.
Part 2: the trivial line bundle. Its cocycle is 1 in degree 0 and 0 in higher degrees,
with n = 1, P = 1 and generator a = 0 (the space of lines in C^1 is a point).
-/

namespace MoHelper

open OMA.S_mo_313049 Matrix

theorem cohom_symm {Z : Type} [TopologicalSpace Z] :
    ∀ {d : ℕ} (a b : Cochain Z ℚ d), Cohomologous a b → Cohomologous b a
  | 0, a, b, h => by
    change a = b at h
    exact h.symm
  | d + 1, a, b, h => by
    obtain ⟨g, hg⟩ := h
    show ∃ c : Cochain Z ℚ d, b - a = coboundary c
    refine ⟨-g, ?_⟩
    funext t
    have := congrFun hg t
    simp only [Pi.sub_apply, coboundary, Pi.neg_apply] at this ⊢
    rw [← neg_sub, this, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem cohom_pullback {Z W : Type} [TopologicalSpace Z] [TopologicalSpace W] (f : C(Z, W)) :
    ∀ {d : ℕ} (a b : Cochain W ℚ d), Cohomologous a b →
      Cohomologous (fun s : Simplex Z d => a (f.comp s)) (fun s => b (f.comp s))
  | 0, a, b, h => by
    change a = b at h
    subst h
    exact rfl
  | d + 1, a, b, h => by
    obtain ⟨g, hg⟩ := h
    show ∃ c : Cochain Z ℚ d, (fun s : Simplex Z (d + 1) => a (f.comp s)) -
      (fun s => b (f.comp s)) = coboundary c
    refine ⟨fun t => g (f.comp t), ?_⟩
    funext t
    have := congrFun hg (f.comp t)
    simp only [Pi.sub_apply, coboundary] at this ⊢
    rw [this]
    rfl

theorem cohom_empty {Z : Type} [TopologicalSpace Z] (hZ : ¬ Nonempty Z) :
    ∀ {d : ℕ} (a b : Cochain Z ℚ d), Cohomologous a b
  | 0, a, b => by
    change a = b
    funext t
    exact (hZ ⟨t (Classical.arbitrary _)⟩).elim
  | d + 1, a, b => by
    show ∃ c : Cochain Z ℚ d, a - b = coboundary c
    refine ⟨0, ?_⟩
    funext t
    exact (hZ ⟨t (Classical.arbitrary _)⟩).elim

theorem coboundary_unit {W : Type} [TopologicalSpace W] {R : Type} [CommRing R] (k : ℕ) :
    coboundary (Y := W) (R := R) (d := 2 * k) (fun _ => if k = 0 then (1 : R) else 0) = 0 := by
  funext t
  rcases k with _ | k
  · simp [coboundary, Fin.sum_univ_succ]
  · simp [coboundary]

theorem line_one_eq (p q : Line 1) : p = q := by
  have h : ∀ x : Line 1, x.val = 1 := by
    intro x
    have ht := x.2.2
    rw [Matrix.trace_fin_one] at ht
    ext i j
    fin_cases i
    fin_cases j
    simpa using ht
  exact Subtype.ext ((h p).trans (h q).symm)

theorem proj_one : IsProjection (1 : Mat 1) := ⟨by simp, by simp⟩

noncomputable def lineOne : Line 1 := ⟨1, proj_one, by simp⟩

theorem gen_zero : GeneratesH2 (0 : Cochain (Line 1) ℤ 2) := by
  refine ⟨?_, fun β _ => ⟨0, ?_⟩⟩
  · funext t
    simp [coboundary]
  · let σ0 : Simplex (Line 1) 2 := ContinuousMap.const _ lineOne
    show ∃ c : Cochain (Line 1) ℤ 1,
      β - (0 : ℤ) • (0 : Cochain (Line 1) ℤ 2) = coboundary c
    refine ⟨fun _ => β σ0, ?_⟩
    funext σ
    have hσ : σ = σ0 := ContinuousMap.ext fun x => line_one_eq _ _
    rw [hσ]
    simp [coboundary, Fin.sum_univ_succ]

theorem reindex_lines {n : ℕ} (p : Fin n → Prop) [DecidablePred p] (M : Fin n → Mat n)
    (hM : ∀ j, IsProjection (M j) ∧ (M j).trace = 1) (A : Mat n)
    (hA : A = ∑ j, if p j then M j else 0) :
    ∃ (r : ℕ) (L : Fin r → Line n), ∑ i, (L i).val = A := by
  refine ⟨Fintype.card {j // p j}, fun i => ⟨M ((Fintype.equivFin _).symm i).1, hM _⟩, ?_⟩
  calc ∑ i, M ((Fintype.equivFin {j // p j}).symm i).1
      = ∑ x : {j // p j}, M x.1 :=
        Equiv.sum_comp (Fintype.equivFin _).symm (fun x : {j // p j} => M x.1)
    _ = ∑ j ∈ Finset.univ.filter p, M j :=
        (Finset.sum_subtype _ (fun x => by simp) _).symm
    _ = ∑ j, if p j then M j else 0 := Finset.sum_filter _ _
    _ = A := hA.symm

theorem split_proj {n : ℕ} (A : Mat n) (hA : IsProjection A) :
    ∃ (r : ℕ) (L : Fin r → Line n), ∑ i, (L i).val = A := by
  classical
  have hH : A.IsHermitian := hA.1
  have hdot : ∀ j, star ⇑(hH.eigenvectorBasis j) ⬝ᵥ ⇑(hH.eigenvectorBasis j) = 1 := by
    intro j
    have h1 : ‖hH.eigenvectorBasis j‖ = 1 := hH.eigenvectorBasis.orthonormal.1 j
    have h2 : (inner ℂ (hH.eigenvectorBasis j) (hH.eigenvectorBasis j) : ℂ) = 1 := by
      rw [inner_self_eq_norm_sq_to_K, h1]
      simp
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h2
    exact h2
  let M : Fin n → Mat n := fun j =>
    vecMulVec ⇑(hH.eigenvectorBasis j) (star ⇑(hH.eigenvectorBasis j))
  have hM : ∀ j, IsProjection (M j) ∧ (M j).trace = 1 := by
    intro j
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext a b
      simp [M, vecMulVec, mul_comm]
    · simp only [M]
      rw [vecMulVec_mul_vecMulVec, hdot j, one_smul]
    · simp only [M]
      rw [trace_vecMulVec, dotProduct_comm]
      exact hdot j
  have hev : ∀ j, hH.eigenvalues j = 0 ∨ hH.eigenvalues j = 1 := by
    intro j
    have h1 := hH.mulVec_eigenvectorBasis j
    have h2 : A *ᵥ (A *ᵥ ⇑(hH.eigenvectorBasis j)) = A *ᵥ ⇑(hH.eigenvectorBasis j) := by
      rw [mulVec_mulVec, hA.2]
    rw [h1, mulVec_smul, h1, smul_smul] at h2
    have hne : (⇑(hH.eigenvectorBasis j) : Fin n → ℂ) ≠ 0 := by
      intro h
      have := hdot j
      rw [h] at this
      simp at this
    have h3 : (hH.eigenvalues j * hH.eigenvalues j - hH.eigenvalues j) •
        (⇑(hH.eigenvectorBasis j) : Fin n → ℂ) = 0 := by
      rw [sub_smul, h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · have h4 : hH.eigenvalues j * (hH.eigenvalues j - 1) = 0 := by linear_combination h
      rcases mul_eq_zero.mp h4 with h5 | h5
      · exact Or.inl h5
      · exact Or.inr (by linarith)
    · exact absurd h hne
  have hdecomp : A = ∑ j, (hH.eigenvalues j : ℂ) • M j := by
    conv_lhs => rw [hH.spectral_theorem]
    ext a b
    simp [M, Matrix.mul_apply, Matrix.sum_apply, vecMulVec, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum : A = ∑ j, if hH.eigenvalues j = 1 then M j else 0 := by
    refine hdecomp.trans (Finset.sum_congr rfl fun j _ => ?_)
    rcases hev j with h | h <;> simp [h]
  exact reindex_lines _ M hM A hsum

theorem solution_H1 : ∀ (Y : Type) [TopologicalSpace Y] (s : Simplex Y 0),
    (∀ b : EvenCochains Y, IsBundleCharacter b → ∃ z : ℤ, b 0 s = z) ∧
    ∃ c : EvenCochains Y, IsCocycle c ∧
      ∀ b : EvenCochains Y, IsCocycle b → (∀ k, Cohomologous (c k) (b k)) →
        IsIntegralClass b ∧ IsBundleCharacter b ∧ b 0 s = 1 := by
  intro Y _ s
  refine ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨-, n, P, a, hP, -, hsplit⟩ := hb
    let x0 : stdSimplex ℝ (Fin 1) := Classical.arbitrary _
    obtain ⟨r, L, hL⟩ := split_proj (P (s x0)) (hP (s x0))
    have h := hsplit (stdSimplex ℝ (Fin 1)) s r (fun i => ContinuousMap.const _ (L i))
      (fun z => by rw [Subsingleton.elim z x0]; simpa using hL) 0
    have h' : (fun t : Simplex (stdSimplex ℝ (Fin 1)) 0 => b 0 (s.comp t)) =
        (fun t => ∑ i, lineTerm a 0 ((ContinuousMap.const _ (L i)).comp t)) := h
    have h2 := congrFun h' (ContinuousMap.id _)
    simp only [ContinuousMap.comp_id, lineTerm] at h2
    refine ⟨r, ?_⟩
    rw [h2]
    simp
  · let c : EvenCochains Y := fun k _ => if k = 0 then 1 else 0
    have hc : IsCocycle c := by
      intro k
      exact coboundary_unit k
    refine ⟨c, hc, fun b hb hcb => ⟨?_, ?_, ?_⟩⟩
    · intro k
      refine ⟨fun _ => if k = 0 then 1 else 0, coboundary_unit k, ?_⟩
      have : (fun t : Simplex Y (2 * k) => (((if k = 0 then 1 else 0 : ℤ)) : ℚ)) = c k := by
        funext t
        simp only [c]
        split_ifs <;> simp
      rw [this]
      exact cohom_symm _ _ (hcb k)
    · refine ⟨hb, 1, ContinuousMap.const Y 1, 0, fun _ => proj_one, gen_zero, ?_⟩
      intro Z _ f r L hsum k
      by_cases hZ : Nonempty Z
      · obtain ⟨z0⟩ := hZ
        have hr : r = 1 := by
          have h1 := congrArg Matrix.trace (hsum z0)
          rw [Matrix.trace_sum] at h1
          have ht : ∀ i, (L i z0).val.trace = 1 := fun i => (L i z0).2.2
          simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            mul_one, ContinuousMap.const_apply, Matrix.trace_one] at h1
          exact_mod_cast h1
        subst hr
        have hR : (fun t : Simplex Z (2 * k) =>
            ∑ i, lineTerm (0 : Cochain (Line 1) ℤ 2) k ((L i).comp t)) =
            (fun t => c k (f.comp t)) := by
          funext t
          rcases k with _ | k
          · simp [lineTerm, c]
          · simp [lineTerm, c]
        rw [hR]
        exact cohom_pullback f _ _ (cohom_symm _ _ (hcb k))
      · exact cohom_empty hZ _ _
    · have h0 : c 0 = b 0 := hcb 0
      have := congrFun h0 s
      rw [← this]
      simp [c]

end MoHelper

theorem OMA.solution : OMA.R_mo_313049_R1_H1_R1.H1 := MoHelper.solution_H1
