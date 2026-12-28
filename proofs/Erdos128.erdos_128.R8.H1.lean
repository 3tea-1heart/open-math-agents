import OMAReductions.R_Erdos128_erdos_128_R8
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos128.erdos_128.R8.H1: hypothesis H1 of reduction Erdos128.erdos_128.R8
-- Credit: @prodypanda, @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R2.H3.R5.lean

namespace Erdos128R8H1

open Finset Matrix SimpleGraph QuadraticMap
open scoped Classical

section SpectralHelpers

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Verbatim from reductions/Erdos128.erdos_128.R2.H3.R5.lean (@damred)
private lemma qeval (A : Matrix V V ℝ) (x : V → ℝ) :
    A.toQuadraticForm' x = x ⬝ᵥ A *ᵥ x := by
  rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toLinearMap₂'_apply']

-- Verbatim from reductions/Erdos128.erdos_128.R2.H3.R5.lean (@damred)
private lemma negative_eigenvalue_count (A : Matrix V V ℝ) (h : A.IsHermitian) :
    sigNeg A.toQuadraticForm' = {i | h.eigenvalues i < 0}.ncard := by
  let U : Matrix V V ℝ := h.eigenvectorUnitary
  have starU : star U = U.transpose := Matrix.conjTranspose_eq_transpose_of_trivial U
  have inv1 : Uᵀ * U = 1 := by rw [← starU]; exact Unitary.coe_star_mul_self h.eigenvectorUnitary
  have inv2 : U * Uᵀ = 1 := by rw [← starU]; exact Unitary.coe_mul_star_self h.eigenvectorUnitary
  let isom : (V → ℝ) ≃ₗ[ℝ] (V → ℝ) := LinearEquiv.ofLinearMap U.mulVecLin Uᵀ.mulVecLin
    (by rw [← Matrix.mulVecLin_mul, inv2]; simp) (by rw [← Matrix.mulVecLin_mul, inv1]; simp)
  have diag : Uᵀ * A * U = diagonal h.eigenvalues := by
    have e := h.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at e
    simpa only [← starU, RCLike.ofReal_real_eq_id, Function.id_comp] using e
  let w := weightedSumSquares ℝ h.eigenvalues
  have ident : w.IsometryEquiv A.toQuadraticForm' :=
    { toLinearEquiv := isom
      map_app' := by
        intro x
        change A.toQuadraticForm' (U *ᵥ x) = w x
        rw [qeval, dotProduct_comm, ← dotProduct_transpose_mulVec U x (A *ᵥ (U *ᵥ x)),
          mulVec_mulVec, mulVec_mulVec, diag]
        unfold w; rw [weightedSumSquares_apply]; unfold dotProduct
        apply sum_congr rfl; intro i _
        simp only [Matrix.mulVec_diagonal, smul_eq_mul]; ring }
  exact QuadraticForm.sigNeg_of_equiv_weightedSumSquares ⟨ident.symm⟩

-- Verbatim from reductions/Erdos128.erdos_128.R2.H3.R5.lean (@damred)
private lemma countWitness {k : ℕ} (A : Matrix V V ℝ) (h : A.IsHermitian)
    (L : (Fin k → ℝ) →ₗ[ℝ] (V → ℝ))
    (hn : ∀ x : Fin k → ℝ, x ≠ 0 → A.toQuadraticForm' (L x) < 0) :
    k ≤ {i | h.eigenvalues i < 0}.ncard := by
  rw [← negative_eigenvalue_count]
  have inj : Function.Injective L := by
    intro x y he
    by_contra ne
    have n := hn (x - y) (sub_ne_zero.mpr ne)
    rw [map_sub, he, sub_self, map_zero] at n
    exact lt_irrefl _ n
  let B := LinearEquiv.ofInjective L inj
  have dim : Module.finrank ℝ (LinearMap.range L) = k := by
    rw [← B.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have ok : ((-A.toQuadraticForm').restrict (LinearMap.range L)).PosDef := by
    intro x hx; obtain ⟨z, hz⟩ := x.2
    have nz : z ≠ 0 := by
      intro e; rw [e, map_zero] at hz; exact hx (Subtype.ext hz.symm)
    change 0 < -A.toQuadraticForm' x.val
    rw [← hz]; exact neg_pos.mpr (hn z nz)
  rw [← dim]; exact le_sigNeg_of_negDef A.toQuadraticForm' ok

private lemma countUpper {k : ℕ} (A : Matrix V V ℝ) (h : A.IsHermitian)
    (D : (V → ℝ) →ₗ[ℝ] (Fin k → ℝ))
    (hnonneg : ∀ x : V → ℝ, D x = 0 → 0 ≤ A.toQuadraticForm' x) :
    {i | h.eigenvalues i < 0}.ncard ≤ k := by
  rw [← negative_eigenvalue_count A h]
  obtain ⟨S, hdim, hneg⟩ := exists_finrank_eq_sigNeg_and_negDef A.toQuadraticForm'
  by_contra hgt
  have hgt' : k < sigNeg A.toQuadraticForm' := Nat.lt_of_not_ge hgt
  let f : S →ₗ[ℝ] (Fin k → ℝ) := D.comp S.subtype
  have hker_ne : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp hbot
    let E := LinearEquiv.ofInjective f hinj
    have hle : Module.finrank ℝ S ≤ Module.finrank ℝ (Fin k → ℝ) := by
      rw [E.finrank_eq]
      exact Submodule.finrank_le (LinearMap.range f)
    rw [Module.finrank_pi, Fintype.card_fin, hdim] at hle
    omega
  obtain ⟨y, hy_ker, hy_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  have hy_neg : A.toQuadraticForm' y.val < 0 := by
    have hpos := hneg y hy_ne
    change 0 < -A.toQuadraticForm' y.val at hpos
    linarith
  have hy_nn : 0 ≤ A.toQuadraticForm' y.val := hnonneg y.val (LinearMap.mem_ker.mp hy_ker)
  linarith

private lemma adjMatrix_mulVec_apply (J : SimpleGraph V) [DecidableRel J.Adj]
    (x : V → ℝ) (u : V) :
    (J.adjMatrix ℝ *ᵥ x) u = ∑ v : V, if J.Adj u v then x v else 0 := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> simp

end SpectralHelpers

section Extension

variable {n N : ℕ}

private abbrev ExtV (n N : ℕ) := (Fin n × Fin N) ⊕ (Fin n ⊕ Fin n)

private def extAdj (G : SimpleGraph (Fin n)) : ExtV n N → ExtV n N → Prop
  | .inl (u, _), .inl (v, _) => G.Adj u v
  | .inl (u, _), .inr (.inl v) => G.Adj v u ∧ v < u
  | .inr (.inl v), .inl (u, _) => G.Adj v u ∧ v < u
  | .inl (u, _), .inr (.inr v) => u = v
  | .inr (.inr v), .inl (u, _) => u = v
  | .inr (.inl u), .inr (.inr v) => u = v
  | .inr (.inr v), .inr (.inl u) => u = v
  | .inr (.inl _), .inr (.inl _) => False
  | .inr (.inr _), .inr (.inr _) => False

private def extGraph (G : SimpleGraph (Fin n)) : SimpleGraph (ExtV n N) where
  Adj := extAdj G
  symm := by
    rintro (⟨u, i⟩ | u | u) (⟨v, j⟩ | v | v) h
    · exact G.symm h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
    · exact h
  loopless := by
    rintro (⟨u, i⟩ | u | u) h
    · exact G.loopless u h
    · exact h
    · exact h

private lemma extGraph_no_tri_B (G : SimpleGraph (Fin n)) (w : Fin n)
    {x y : ExtV n N} (hx : (extGraph G).Adj x (.inr (.inr w)))
    (hy : (extGraph G).Adj y (.inr (.inr w)))
    (hxy : (extGraph G).Adj x y) : False := by
  rcases x with ⟨u, i⟩ | u | u <;> rcases y with ⟨v, j⟩ | v | v
  · have hu : u = w := hx
    have hv : v = w := hy
    have hadj : G.Adj u v := hxy
    subst hu; subst hv
    exact G.loopless u hadj
  · have hu : u = w := hx
    have hv : v = w := hy
    have hlt : v < u := hxy.2
    subst hu; subst hv
    exact lt_irrefl u hlt
  · exact hy
  · have hu : u = w := hx
    have hv : v = w := hy
    have hlt : u < v := hxy.2
    subst hu; subst hv
    exact lt_irrefl u hlt
  · exact hxy
  · exact hy
  · exact hx
  · exact hx
  · exact hx

private lemma extGraph_no_tri_A (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) (w : Fin n)
    {x y : ExtV n N} (hx : (extGraph G).Adj x (.inr (.inl w)))
    (hy : (extGraph G).Adj y (.inr (.inl w)))
    (hxy : (extGraph G).Adj x y) : False := by
  rcases x with ⟨u, i⟩ | u | u <;> rcases y with ⟨v, j⟩ | v | v
  · exact hG {w, u, v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hx.1, hy.1, hxy⟩)
  · exact hy
  · have hv : w = v := hy
    have hu : u = v := hxy
    have hlt : w < u := hx.2
    subst hv; subst hu
    exact lt_irrefl u hlt
  · exact hx
  · exact hx
  · exact hx
  · have hu : w = u := hx
    have hv : v = u := hxy
    have hlt : w < v := hy.2
    subst hu; subst hv
    exact lt_irrefl v hlt
  · exact hy
  · exact hxy

private lemma extGraph_cliqueFree (G : SimpleGraph (Fin n)) (hG : G.CliqueFree 3) :
    (extGraph (N := N) G).CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := SimpleGraph.is3Clique_iff.mp ht
  rcases z with ⟨w, k⟩ | w | w
  · rcases y with ⟨v, j⟩ | v | v
    · rcases x with ⟨u, i⟩ | u | u
      · exact hG {u, v, w} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
      · exact extGraph_no_tri_A G hG u ((extGraph G).symm hxy) ((extGraph G).symm hxz) hyz
      · exact extGraph_no_tri_B G u ((extGraph G).symm hxy) ((extGraph G).symm hxz) hyz
    · exact extGraph_no_tri_A G hG v hxy ((extGraph G).symm hyz) hxz
    · exact extGraph_no_tri_B G v hxy ((extGraph G).symm hyz) hxz
  · exact extGraph_no_tri_A G hG w hxz hyz hxy
  · exact extGraph_no_tri_B G w hxz hyz hxy

private lemma sum_V (f : ExtV n N → ℝ) :
    (∑ z : ExtV n N, f z) =
      (∑ u : Fin n, ∑ i : Fin N, f (.inl (u, i))) +
      (∑ u : Fin n, f (.inr (.inl u))) +
      (∑ u : Fin n, f (.inr (.inr u))) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, ← add_assoc]

private def P_lin : (ExtV n N → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x u := x (.inr (.inl u)) + ∑ i : Fin N, x (.inl (u, i))
  map_add' x y := by
    funext u
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]
    ring

private noncomputable def Q_lin (G : SimpleGraph (Fin n)) :
    (ExtV n N → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x u :=
    x (.inr (.inr u)) +
      ∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, x (.inl (v, j)) else 0
  map_add' x y := by
    funext u
    simp only [Pi.add_apply]
    have hsum :
        (∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, (x (.inl (v, j)) + y (.inl (v, j))) else 0) =
        (∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, x (.inl (v, j)) else 0) +
        (∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, y (.inl (v, j)) else 0) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs
      · exact Finset.sum_add_distrib
      · simp
    rw [hsum]
    ring
  map_smul' r x := by
    funext u
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum :
        (∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, r * x (.inl (v, j)) else 0) =
        r * (∑ v : Fin n, if G.Adj u v ∧ u < v then ∑ j : Fin N, x (.inl (v, j)) else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro v _
      split_ifs
      · rw [Finset.mul_sum]
      · simp
    rw [hsum]
    ring

private lemma extGraph_quad_eq (G : SimpleGraph (Fin n))
    [DecidableRel (extGraph (N := N) G).Adj] (x : ExtV n N → ℝ) :
    ((extGraph (N := N) G).adjMatrix ℝ).toQuadraticForm' x =
      2 * ∑ u : Fin n, P_lin x u * Q_lin G x u := by
  let J := extGraph (N := N) G
  let sL : Fin n → ℝ := fun u => ∑ i : Fin N, x (.inl (u, i))
  let sQ : Fin n → ℝ := fun u => ∑ v : Fin n, if G.Adj u v ∧ u < v then sL v else 0
  have hmulB : ∀ u : Fin n, (J.adjMatrix ℝ *ᵥ x) (.inr (.inr u)) = x (.inr (.inl u)) + sL u := by
    intro u
    rw [adjMatrix_mulVec_apply, sum_V]
    have hL : (∑ v : Fin n, ∑ j : Fin N,
        if J.Adj (.inr (.inr u)) (.inl (v, j)) then x (.inl (v, j)) else 0) = sL u := by
      have h1 : ∀ v : Fin n,
          (∑ j : Fin N, if J.Adj (.inr (.inr u)) (.inl (v, j)) then x (.inl (v, j)) else 0) =
            if v = u then sL v else 0 := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          simp only [↓reduceIte, sL]
          apply Finset.sum_congr rfl; intro j _
          have hadj : J.Adj (.inr (.inr v)) (.inl (v, j)) := rfl
          simp only [hadj, ↓reduceIte]
        · simp only [hvu, ↓reduceIte]
          apply Finset.sum_eq_zero; intro j _
          have hnot : ¬ J.Adj (.inr (.inr u)) (.inl (v, j)) := hvu
          simp only [hnot, ↓reduceIte]
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hA : (∑ v : Fin n,
        if J.Adj (.inr (.inr u)) (.inr (.inl v)) then x (.inr (.inl v)) else 0) =
        x (.inr (.inl u)) := by
      have h1 : ∀ v : Fin n,
          (if J.Adj (.inr (.inr u)) (.inr (.inl v)) then x (.inr (.inl v)) else 0) =
            if v = u then x (.inr (.inl v)) else 0 := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          have hadj : J.Adj (.inr (.inr v)) (.inr (.inl v)) := rfl
          simp only [hadj, ↓reduceIte]
        · have hnot : ¬ J.Adj (.inr (.inr u)) (.inr (.inl v)) := hvu
          simp only [hnot, hvu, ↓reduceIte]
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hB : (∑ v : Fin n,
        if J.Adj (.inr (.inr u)) (.inr (.inr v)) then x (.inr (.inr v)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v _
      have hnot : ¬ J.Adj (.inr (.inr u)) (.inr (.inr v)) := id
      simp only [hnot, ↓reduceIte]
    rw [hL, hA, hB]
    ring
  have hmulA : ∀ u : Fin n, (J.adjMatrix ℝ *ᵥ x) (.inr (.inl u)) = x (.inr (.inr u)) + sQ u := by
    intro u
    rw [adjMatrix_mulVec_apply, sum_V]
    have hL : (∑ v : Fin n, ∑ j : Fin N,
        if J.Adj (.inr (.inl u)) (.inl (v, j)) then x (.inl (v, j)) else 0) = sQ u := by
      dsimp only [sQ]
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj u v ∧ u < v
      · simp only [h, ↓reduceIte, sL]
        apply Finset.sum_congr rfl; intro j _
        have hadj : J.Adj (.inr (.inl u)) (.inl (v, j)) := h
        simp only [hadj, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero; intro j _
        have hnot : ¬ J.Adj (.inr (.inl u)) (.inl (v, j)) := h
        simp only [hnot, ↓reduceIte]
    have hA : (∑ v : Fin n,
        if J.Adj (.inr (.inl u)) (.inr (.inl v)) then x (.inr (.inl v)) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro v _
      have hnot : ¬ J.Adj (.inr (.inl u)) (.inr (.inl v)) := id
      simp only [hnot, ↓reduceIte]
    have hB : (∑ v : Fin n,
        if J.Adj (.inr (.inl u)) (.inr (.inr v)) then x (.inr (.inr v)) else 0) =
        x (.inr (.inr u)) := by
      have h1 : ∀ v : Fin n,
          (if J.Adj (.inr (.inl u)) (.inr (.inr v)) then x (.inr (.inr v)) else 0) =
            if v = u then x (.inr (.inr v)) else 0 := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          have hadj : J.Adj (.inr (.inl v)) (.inr (.inr v)) := rfl
          simp only [hadj, ↓reduceIte]
        · have hnot : ¬ J.Adj (.inr (.inl u)) (.inr (.inr v)) := fun h => hvu h.symm
          simp only [hnot, hvu, ↓reduceIte]
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hA, hB]
    ring
  have hmulL : ∀ (u : Fin n) (i : Fin N),
      (J.adjMatrix ℝ *ᵥ x) (.inl (u, i)) =
        (∑ v : Fin n, if G.Adj u v then sL v else 0) +
        (∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0) +
        x (.inr (.inr u)) := by
    intro u i
    rw [adjMatrix_mulVec_apply, sum_V]
    have hL : (∑ v : Fin n, ∑ j : Fin N,
        if J.Adj (.inl (u, i)) (.inl (v, j)) then x (.inl (v, j)) else 0) =
        ∑ v : Fin n, if G.Adj u v then sL v else 0 := by
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj u v
      · simp only [h, ↓reduceIte, sL]
        apply Finset.sum_congr rfl; intro j _
        have hadj : J.Adj (.inl (u, i)) (.inl (v, j)) := h
        simp only [hadj, ↓reduceIte]
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero; intro j _
        have hnot : ¬ J.Adj (.inl (u, i)) (.inl (v, j)) := h
        simp only [hnot, ↓reduceIte]
    have hA : (∑ v : Fin n,
        if J.Adj (.inl (u, i)) (.inr (.inl v)) then x (.inr (.inl v)) else 0) =
        ∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0 := by
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj v u ∧ v < u
      · have hadj : J.Adj (.inl (u, i)) (.inr (.inl v)) := h
        simp only [h, hadj, ↓reduceIte]
      · have hnot : ¬ J.Adj (.inl (u, i)) (.inr (.inl v)) := h
        simp only [h, hnot, ↓reduceIte]
    have hB : (∑ v : Fin n,
        if J.Adj (.inl (u, i)) (.inr (.inr v)) then x (.inr (.inr v)) else 0) =
        x (.inr (.inr u)) := by
      have h1 : ∀ v : Fin n,
          (if J.Adj (.inl (u, i)) (.inr (.inr v)) then x (.inr (.inr v)) else 0) =
            if v = u then x (.inr (.inr v)) else 0 := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          have hadj : J.Adj (.inl (v, i)) (.inr (.inr v)) := rfl
          simp only [hadj, ↓reduceIte]
        · have hnot : ¬ J.Adj (.inl (u, i)) (.inr (.inr v)) := fun h => hvu h.symm
          simp only [hnot, hvu, ↓reduceIte]
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hL, hA, hB]
  have hswap_AL :
      (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0)) =
        ∑ u : Fin n, x (.inr (.inl u)) * sQ u := by
    dsimp only [sQ]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro u _
    apply Finset.sum_congr rfl; intro v _
    split_ifs <;> ring
  have hswap_LL :
      (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj u v then sL v else 0)) =
        2 * ∑ u : Fin n, sL u * sQ u := by
    have hlhs :
        (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj u v then sL v else 0)) =
          ∑ u : Fin n, ∑ v : Fin n, sL u * (if G.Adj u v then sL v else 0) := by
      simp_rw [Finset.mul_sum]
    have hrhs :
        (∑ u : Fin n, sL u * sQ u) =
          ∑ u : Fin n, ∑ v : Fin n, sL u * (if G.Adj u v ∧ u < v then sL v else 0) := by
      dsimp only [sQ]
      simp_rw [Finset.mul_sum]
    rw [hlhs, hrhs]
    have hsplit : ∀ u v : Fin n,
        sL u * (if G.Adj u v then sL v else 0) =
          (if G.Adj u v ∧ u < v then sL u * sL v else 0) +
          (if G.Adj u v ∧ v < u then sL u * sL v else 0) := by
      intro u v
      by_cases hG : G.Adj u v
      · have hne : u ≠ v := G.ne_of_adj hG
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hnot : ¬ v < u := not_lt_of_gt hlt
          simp [hG, hlt, hnot]
        · have hnot : ¬ u < v := not_lt_of_gt hgt
          simp [hG, hgt, hnot]
      · simp [hG]
    have hsum_split :
        (∑ u : Fin n, ∑ v : Fin n, sL u * (if G.Adj u v then sL v else 0)) =
          (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ u < v then sL u * sL v else 0) +
          (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ v < u then sL u * sL v else 0) := by
      simp_rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      exact hsplit u v
    have hsym :
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ v < u then sL u * sL v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ u < v then sL u * sL v else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      by_cases h : G.Adj u v ∧ u < v
      · have h' : G.Adj v u ∧ u < v := ⟨G.symm h.1, h.2⟩
        simp only [h, h', ↓reduceIte]
        ring
      · have h' : ¬ (G.Adj v u ∧ u < v) := fun ⟨ha, hb⟩ => h ⟨G.symm ha, hb⟩
        simp only [h, h', ↓reduceIte]
    have hpull :
        (∑ u : Fin n, ∑ v : Fin n, if G.Adj u v ∧ u < v then sL u * sL v else 0) =
          ∑ u : Fin n, ∑ v : Fin n, sL u * (if G.Adj u v ∧ u < v then sL v else 0) := by
      apply Finset.sum_congr rfl; intro u _
      apply Finset.sum_congr rfl; intro v _
      split_ifs <;> ring
    linarith
  have hLHS :
      ((extGraph (N := N) G).adjMatrix ℝ).toQuadraticForm' x =
        (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj u v then sL v else 0)) +
        (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0)) +
        (∑ u : Fin n, sL u * x (.inr (.inr u))) +
        (∑ u : Fin n, x (.inr (.inl u)) * x (.inr (.inr u))) +
        (∑ u : Fin n, x (.inr (.inl u)) * sQ u) +
        (∑ u : Fin n, x (.inr (.inr u)) * x (.inr (.inl u))) +
        (∑ u : Fin n, x (.inr (.inr u)) * sL u) := by
    rw [qeval]
    change (∑ z : ExtV n N, x z * (J.adjMatrix ℝ *ᵥ x) z) = _
    rw [sum_V]
    have hpartL :
        (∑ u : Fin n, ∑ i : Fin N, x (.inl (u, i)) * (J.adjMatrix ℝ *ᵥ x) (.inl (u, i))) =
          (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj u v then sL v else 0)) +
          (∑ u : Fin n, sL u * (∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0)) +
          (∑ u : Fin n, sL u * x (.inr (.inr u))) := by
      simp_rw [hmulL, ← Finset.sum_mul]
      change (∑ u : Fin n, sL u * ((∑ v : Fin n, if G.Adj u v then sL v else 0) +
        (∑ v : Fin n, if G.Adj v u ∧ v < u then x (.inr (.inl v)) else 0) + x (.inr (.inr u)))) = _
      simp_rw [mul_add, Finset.sum_add_distrib]
    have hpartA :
        (∑ u : Fin n, x (.inr (.inl u)) * (J.adjMatrix ℝ *ᵥ x) (.inr (.inl u))) =
          (∑ u : Fin n, x (.inr (.inl u)) * x (.inr (.inr u))) +
          (∑ u : Fin n, x (.inr (.inl u)) * sQ u) := by
      simp_rw [hmulA, mul_add, Finset.sum_add_distrib]
    have hpartB :
        (∑ u : Fin n, x (.inr (.inr u)) * (J.adjMatrix ℝ *ᵥ x) (.inr (.inr u))) =
          (∑ u : Fin n, x (.inr (.inr u)) * x (.inr (.inl u))) +
          (∑ u : Fin n, x (.inr (.inr u)) * sL u) := by
      simp_rw [hmulB, mul_add, Finset.sum_add_distrib]
    rw [hpartL, hpartA, hpartB]
    ring
  have hRHS :
      2 * ∑ u : Fin n, P_lin x u * Q_lin G x u =
        2 * (∑ u : Fin n, x (.inr (.inl u)) * x (.inr (.inr u))) +
        2 * (∑ u : Fin n, x (.inr (.inl u)) * sQ u) +
        2 * (∑ u : Fin n, sL u * x (.inr (.inr u))) +
        2 * (∑ u : Fin n, sL u * sQ u) := by
    have hterm : ∀ u : Fin n,
        P_lin x u * Q_lin G x u =
          x (.inr (.inl u)) * x (.inr (.inr u)) +
          x (.inr (.inl u)) * sQ u +
          sL u * x (.inr (.inr u)) +
          sL u * sQ u := by
      intro u
      change (x (.inr (.inl u)) + sL u) * (x (.inr (.inr u)) + sQ u) = _
      ring
    simp_rw [hterm, Finset.sum_add_distrib]
    ring
  have hcomm1 :
      (∑ u : Fin n, x (.inr (.inr u)) * x (.inr (.inl u))) =
        ∑ u : Fin n, x (.inr (.inl u)) * x (.inr (.inr u)) :=
    Finset.sum_congr rfl (fun u _ => mul_comm _ _)
  have hcomm2 :
      (∑ u : Fin n, x (.inr (.inr u)) * sL u) =
        ∑ u : Fin n, sL u * x (.inr (.inr u)) :=
    Finset.sum_congr rfl (fun u _ => mul_comm _ _)
  linarith

private lemma extGraph_inertia_eq (G : SimpleGraph (Fin n))
    [DecidableRel (extGraph (N := N) G).Adj] :
    {i | ((extGraph (N := N) G).isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard = n := by
  let J := extGraph (N := N) G
  have hle : {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard ≤ n := by
    let D : (ExtV n N → ℝ) →ₗ[ℝ] (Fin n → ℝ) := P_lin - Q_lin G
    apply countUpper (J.adjMatrix ℝ) (J.isHermitian_adjMatrix ℝ) D
    intro x hx
    dsimp only [J]
    rw [extGraph_quad_eq]
    have hpq : ∀ u : Fin n, P_lin x u = Q_lin G x u := by
      intro u
      have hu : D x u = 0 := congrFun hx u
      change P_lin x u - Q_lin G x u = 0 at hu
      linarith
    have hnn : 0 ≤ ∑ u : Fin n, P_lin x u * Q_lin G x u := by
      apply Finset.sum_nonneg
      intro u _
      rw [hpq u]
      exact mul_self_nonneg _
    linarith
  have hge : n ≤ {i | (J.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard := by
    let L : (Fin n → ℝ) →ₗ[ℝ] (ExtV n N → ℝ) :=
      { toFun := fun c z => match z with
          | .inl _ => 0
          | .inr (.inl u) => c u
          | .inr (.inr u) => -c u
        map_add' := fun c₁ c₂ => by
          funext z
          rcases z with ⟨u, i⟩ | u | u <;> simp [neg_add]
        map_smul' := fun r c => by
          funext z
          rcases z with ⟨u, i⟩ | u | u <;> simp [smul_eq_mul, mul_neg] }
    apply countWitness (J.adjMatrix ℝ) (J.isHermitian_adjMatrix ℝ) L
    intro c hc
    dsimp only [J]
    rw [extGraph_quad_eq]
    have hP : ∀ u : Fin n, P_lin (L c) u = c u := by
      intro u
      change c u + ∑ _i : Fin N, (0 : ℝ) = c u
      simp
    have hQ : ∀ u : Fin n, Q_lin G (L c) u = -c u := by
      intro u
      change -c u + ∑ v : Fin n, (if G.Adj u v ∧ u < v then ∑ _j : Fin N, (0 : ℝ) else 0) = -c u
      simp
    have hsum : (∑ u : Fin n, P_lin (L c) u * Q_lin G (L c) u) = -∑ u : Fin n, c u * c u := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro u _
      rw [hP u, hQ u]
      ring
    have hpos : 0 < ∑ u : Fin n, c u * c u := by
      have hex : ∃ u : Fin n, c u ≠ 0 := by
        by_contra h
        exact hc (funext fun u => Classical.byContradiction fun hu => h ⟨u, hu⟩)
      obtain ⟨u₀, hu₀⟩ := hex
      exact Finset.sum_pos' (fun u _ => mul_self_nonneg (c u))
        ⟨u₀, Finset.mem_univ u₀, mul_self_pos.mpr hu₀⟩
    linarith
  omega

private lemma extGraph_neighborSet_ncard (hN : 0 < N) (G : SimpleGraph (Fin n)) :
    (Set.range (extGraph (N := N) G).neighborSet).ncard ≤ 3 * n := by
  let J := extGraph (N := N) G
  let i0 : Fin N := ⟨0, hN⟩
  let f : (Fin n ⊕ (Fin n ⊕ Fin n)) → Set (ExtV n N)
    | .inl u => J.neighborSet (.inl (u, i0))
    | .inr q => J.neighborSet (.inr q)
  let F : Finset (Set (ExtV n N)) := Finset.univ.image f
  have hsub : Set.range J.neighborSet ⊆ (F : Set (Set (ExtV n N))) := by
    rintro _ ⟨z, rfl⟩
    rw [Finset.mem_coe]
    rcases z with ⟨u, i⟩ | q
    · have heq : J.neighborSet (.inl (u, i)) = f (.inl u) := by
        ext w
        rcases w with ⟨v, j⟩ | v | v <;> rfl
      rw [heq]
      exact Finset.mem_image_of_mem f (Finset.mem_univ (.inl u))
    · exact Finset.mem_image_of_mem f (Finset.mem_univ (.inr q))
  have h1 : (Set.range J.neighborSet).ncard ≤ (F : Set (Set (ExtV n N))).ncard :=
    Set.ncard_le_ncard hsub F.finite_toSet
  rw [Set.ncard_coe_finset] at h1
  have h2 : F.card ≤ (Finset.univ : Finset (Fin n ⊕ (Fin n ⊕ Fin n))).card :=
    Finset.card_image_le
  have h3 : (Finset.univ : Finset (Fin n ⊕ (Fin n ⊕ Fin n))).card = 3 * n := by
    simp [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega
  omega

end Extension

end Erdos128R8H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8.H1 := by
  dsimp only [OMA.R_Erdos128_erdos_128_R8.H1]
  intro n N hN G hG
  let J := Erdos128R8H1.extGraph (N := N) G
  let d : DecidableRel J.Adj := Classical.decRel J.Adj
  refine ⟨J, d, ?_, ?_, ?_, ?_, ?_⟩
  · exact Erdos128R8H1.extGraph_cliqueFree G hG
  · exact @Erdos128R8H1.extGraph_inertia_eq n N G d
  · exact Erdos128R8H1.extGraph_neighborSet_ncard hN G
  · intro i j
    rcases i with u | u <;> rcases j with v | v
    · simp [J, Erdos128R8H1.extGraph, Erdos128R8H1.extAdj]
    · simp [J, Erdos128R8H1.extGraph, Erdos128R8H1.extAdj]
    · simp [J, Erdos128R8H1.extGraph, Erdos128R8H1.extAdj]
      exact eq_comm
    · simp [J, Erdos128R8H1.extGraph, Erdos128R8H1.extAdj]
  · intro u v i j h
    exact h
