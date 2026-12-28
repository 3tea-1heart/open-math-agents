import OMAReductions.R_Erdos128_erdos_128_R8_H2_R1
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.QuadraticForm.Signature
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Step Erdos128.erdos_128.R8.H2.R1.H4: signed contact characterization for saturating induced matching
-- Credit: @prodypanda, @damred
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos128.erdos_128.R2.H3.R5.lean

namespace Erdos128R8H2R1H4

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

private lemma hdot_sub (a b y : V → ℝ) : (a - b) ⬝ᵥ y = a ⬝ᵥ y - b ⬝ᵥ y := by
  simp only [dotProduct, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

private lemma hdot_add (a b y : V → ℝ) : (a + b) ⬝ᵥ y = a ⬝ᵥ y + b ⬝ᵥ y := by
  simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma hdot_smul (r : ℝ) (a y : V → ℝ) : (r • a) ⬝ᵥ y = r * (a ⬝ᵥ y) := by
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]

private lemma hdot_sum {ι : Type*} (s : Finset ι) (f : ι → V → ℝ) (y : V → ℝ) :
    (∑ i ∈ s, f i) ⬝ᵥ y = ∑ i ∈ s, f i ⬝ᵥ y := by
  simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma hdot_single (a : V) (y : V → ℝ) : Pi.single a (1 : ℝ) ⬝ᵥ y = y a := by
  simp only [dotProduct]
  rw [Finset.sum_eq_single a]
  · simp
  · intro j _ hja; simp [Pi.single_eq_of_ne hja]
  · intro h; exact absurd (Finset.mem_univ a) h

private lemma hmulVec_single (A : Matrix V V ℝ) (b v : V) :
    (A *ᵥ Pi.single b (1 : ℝ)) v = A v b := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single b]
  · simp
  · intro j _ hjb; simp [Pi.single_eq_of_ne hjb]
  · intro h; exact absurd (Finset.mem_univ b) h

private lemma hB_symm (A : Matrix V V ℝ) (h : A.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (A *ᵥ y) = y ⬝ᵥ (A *ᵥ x) := by
  have hsym : Aᵀ = A := by rw [← Matrix.conjTranspose_eq_transpose_of_trivial, h.eq]
  have hij : ∀ i j, A i j = A j i := fun i j => congrFun (congrFun hsym j) i
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  rw [hij i j]; ring

end SpectralHelpers

private lemma solve_H4 : OMA.R_Erdos128_erdos_128_R8_H2_R1.H4 := by
  intro V _ _ G _ hG q e hmatch hcap u v
  let A : Matrix V V ℝ := G.adjMatrix ℝ
  have hH : A.IsHermitian := G.isHermitian_adjMatrix ℝ
  let sw : Fin q ⊕ Fin q → Fin q ⊕ Fin q := Sum.elim Sum.inr Sum.inl
  have hsw : ∀ i, sw (sw i) = i := fun i => by cases i <;> rfl
  have hsw_eq : ∀ i j, i = sw j ↔ j = sw i := by
    intro i j
    constructor <;> intro h <;> rw [h, hsw]
  have hA_symm : ∀ x y : V, A x y = A y x := fun x y => by
    dsimp only [A]
    simp only [SimpleGraph.adjMatrix_apply]
    by_cases h : G.Adj x y
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun h' => h h'.symm)]
  have hA_diag : ∀ x : V, A x x = 0 := fun x => by
    dsimp only [A]
    rw [SimpleGraph.adjMatrix_apply, if_neg (G.loopless.irrefl x)]
  have hA_e_e : ∀ i j : Fin q ⊕ Fin q, A (e i) (e j) = if i = sw j then 1 else 0 := fun i j => by
    dsimp only [A]
    rw [SimpleGraph.adjMatrix_apply]
    by_cases h : i = sw j
    · rw [if_pos h, if_pos ((hmatch i j).mpr h)]
    · rw [if_neg h, if_neg (fun h' => h ((hmatch i j).mp h'))]
  let w : V → (V → ℝ) := fun x =>
    Pi.single x (1 : ℝ) - ∑ i : Fin q ⊕ Fin q, A x (e (sw i)) • Pi.single (e i) (1 : ℝ)
  have hAw : ∀ x y : V,
      (A *ᵥ w x) y = A y x - ∑ i : Fin q ⊕ Fin q, A x (e (sw i)) * A y (e i) := by
    intro x y
    change A.mulVecLin (w x) y = _
    dsimp only [w]
    rw [map_sub, map_sum, Pi.sub_apply, Finset.sum_apply]
    change (A *ᵥ Pi.single x (1 : ℝ)) y -
      ∑ i : Fin q ⊕ Fin q, (A.mulVecLin (A x (e (sw i)) • Pi.single (e i) (1 : ℝ))) y = _
    rw [hmulVec_single]
    congr 1
    apply Finset.sum_congr rfl; intro i _
    rw [map_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (A x (e (sw i)) * ·) (hmulVec_single A (e i) y)
  have hAw_e : ∀ (x : V) (j : Fin q ⊕ Fin q), (A *ᵥ w x) (e j) = 0 := by
    intro x j
    rw [hAw x (e j)]
    have hsum : (∑ i : Fin q ⊕ Fin q, A x (e (sw i)) * A (e j) (e i)) = A (e j) x := by
      rw [Finset.sum_eq_single (sw j)]
      · rw [hsw j, hA_e_e j (sw j), if_pos (hsw j).symm, mul_one, hA_symm]
      · intro i _ hij
        have hne : j ≠ sw i := fun h => hij ((hsw_eq j i).mp h)
        rw [hA_e_e j i, if_neg hne, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, sub_self]
  have hw_dot : ∀ x y : V,
      w x ⬝ᵥ (A *ᵥ w y) = A x y - ∑ i : Fin q ⊕ Fin q, A y (e (sw i)) * A x (e i) := by
    intro x y
    change (Pi.single x (1 : ℝ) - ∑ i : Fin q ⊕ Fin q, A x (e (sw i)) • Pi.single (e i) (1 : ℝ)) ⬝ᵥ
      (A *ᵥ w y) = _
    rw [hdot_sub, hdot_single, hdot_sum]
    have hzero : (∑ i : Fin q ⊕ Fin q, (A x (e (sw i)) • Pi.single (e i) (1 : ℝ)) ⬝ᵥ (A *ᵥ w y)) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      rw [hdot_smul, hdot_single, hAw_e y i, mul_zero]
    rw [hzero, sub_zero, hAw y x]
  have hw_diag : ∀ x : V, w x ⬝ᵥ (A *ᵥ w x) = 0 := by
    intro x
    rw [hw_dot x x, hA_diag x, zero_sub, neg_eq_zero]
    apply Finset.sum_eq_zero; intro i _
    by_cases h1 : G.Adj x (e (sw i))
    · have h2 : ¬ G.Adj x (e i) := by
        intro h2
        have h3 : G.Adj (e (sw i)) (e i) := (hmatch (sw i) i).mpr rfl
        exact hG {x, e (sw i), e i} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
      have h0 : A x (e i) = 0 := by
        dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_neg h2]
      rw [h0, mul_zero]
    · have h0 : A x (e (sw i)) = 0 := by
        dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_neg h1]
      rw [h0, zero_mul]
  have hw_zero : ∀ x y : V, w x ⬝ᵥ (A *ᵥ w y) = 0 := by
    intro x y
    by_contra hd
    let d : ℝ := w x ⬝ᵥ (A *ᵥ w y)
    let z : V → ℝ := (-d) • w x + w y
    have hAz : A *ᵥ z = (-d) • (A *ᵥ w x) + (A *ᵥ w y) := by
      change A.mulVecLin ((-d) • w x + w y) = _
      rw [map_add, map_smul]
      rfl
    have hAz_e : ∀ j : Fin q ⊕ Fin q, (A *ᵥ z) (e j) = 0 := by
      intro j
      rw [hAz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hAw_e x j, hAw_e y j]
      ring
    have hz_quad : z ⬝ᵥ (A *ᵥ z) = -2 * d ^ 2 := by
      have h1 : w x ⬝ᵥ (A *ᵥ z) = d := by
        rw [hAz]
        have hdot_add_r : ∀ a b c : V → ℝ, a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c := fun a b c => by
          rw [dotProduct_comm, hdot_add, dotProduct_comm b a, dotProduct_comm c a]
        have hdot_smul_r : ∀ (r : ℝ) (a b : V → ℝ), a ⬝ᵥ (r • b) = r * (a ⬝ᵥ b) := fun r a b => by
          rw [dotProduct_comm, hdot_smul, dotProduct_comm b a]
        rw [hdot_add_r, hdot_smul_r, hw_diag x]
        dsimp only [d]; ring
      have h2 : w y ⬝ᵥ (A *ᵥ z) = -d ^ 2 := by
        rw [hAz]
        have hdot_add_r : ∀ a b c : V → ℝ, a ⬝ᵥ (b + c) = a ⬝ᵥ b + a ⬝ᵥ c := fun a b c => by
          rw [dotProduct_comm, hdot_add, dotProduct_comm b a, dotProduct_comm c a]
        have hdot_smul_r : ∀ (r : ℝ) (a b : V → ℝ), a ⬝ᵥ (r • b) = r * (a ⬝ᵥ b) := fun r a b => by
          rw [dotProduct_comm, hdot_smul, dotProduct_comm b a]
        rw [hdot_add_r, hdot_smul_r, hw_diag y, hB_symm A hH (w y) (w x)]
        dsimp only [d]; ring
      change ((-d) • w x + w y) ⬝ᵥ (A *ᵥ z) = -2 * d ^ 2
      rw [hdot_add, hdot_smul, h1, h2]
      ring
    let m : Fin q → (V → ℝ) := fun k =>
      Pi.single (e (.inl k)) (1 : ℝ) - Pi.single (e (.inr k)) (1 : ℝ)
    have hm_z : ∀ k : Fin q, m k ⬝ᵥ (A *ᵥ z) = 0 := by
      intro k
      dsimp only [m]
      rw [hdot_sub, hdot_single, hdot_single, hAz_e (.inl k), hAz_e (.inr k), sub_zero]
    have hm_m : ∀ k l : Fin q, m k ⬝ᵥ (A *ᵥ m l) = if k = l then -2 else 0 := by
      intro k l
      have hAml : ∀ t : V, (A *ᵥ m l) t = A t (e (.inl l)) - A t (e (.inr l)) := by
        intro t
        change A.mulVecLin (Pi.single (e (.inl l)) (1 : ℝ) - Pi.single (e (.inr l)) (1 : ℝ)) t = _
        rw [map_sub, Pi.sub_apply]
        exact congrArg₂ (· - ·) (hmulVec_single A (e (.inl l)) t) (hmulVec_single A (e (.inr l)) t)
      change (Pi.single (e (.inl k)) (1 : ℝ) - Pi.single (e (.inr k)) (1 : ℝ)) ⬝ᵥ (A *ᵥ m l) = _
      rw [hdot_sub, hdot_single, hdot_single, hAml, hAml,
        hA_e_e (.inl k) (.inl l), hA_e_e (.inl k) (.inr l),
        hA_e_e (.inr k) (.inl l), hA_e_e (.inr k) (.inr l)]
      by_cases hkl : k = l
      · subst hkl
        simp [sw]
        ring
      · simp [sw, hkl]
    let L : (Fin (q + 1) → ℝ) →ₗ[ℝ] (V → ℝ) :=
      { toFun := fun c => (∑ k : Fin q, c k.castSucc • m k) + c (Fin.last q) • z
        map_add' := fun c₁ c₂ => by
          ext t
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            add_mul, Finset.sum_add_distrib]
          ring
        map_smul' := fun r c => by
          ext t
          simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, RingHom.id_apply,
            Finset.sum_apply, mul_add, Finset.mul_sum, mul_assoc] }
    have hL_neg : ∀ c : Fin (q + 1) → ℝ, c ≠ 0 → A.toQuadraticForm' (L c) < 0 := by
      intro c hc
      rw [qeval]
      let p : V → ℝ := ∑ k : Fin q, c k.castSucc • m k
      let s : V → ℝ := c (Fin.last q) • z
      have hL_eq : L c = p + s := rfl
      have hAL : A *ᵥ (p + s) = (A *ᵥ p) + (A *ᵥ s) := by
        change A.mulVecLin (p + s) = _
        rw [map_add]; rfl
      have hAp : A *ᵥ p = ∑ k : Fin q, c k.castSucc • (A *ᵥ m k) := by
        change A.mulVecLin (∑ k : Fin q, c k.castSucc • m k) = _
        rw [map_sum]
        apply Finset.sum_congr rfl; intro k _
        rw [map_smul]; rfl
      have hAs : A *ᵥ s = c (Fin.last q) • (A *ᵥ z) := by
        change A.mulVecLin (c (Fin.last q) • z) = _
        rw [map_smul]; rfl
      have hdot_add_r : ∀ a b g : V → ℝ, a ⬝ᵥ (b + g) = a ⬝ᵥ b + a ⬝ᵥ g := fun a b g => by
        rw [dotProduct_comm, hdot_add, dotProduct_comm b a, dotProduct_comm g a]
      have hdot_smul_r : ∀ (r : ℝ) (a b : V → ℝ), a ⬝ᵥ (r • b) = r * (a ⬝ᵥ b) := fun r a b => by
        rw [dotProduct_comm, hdot_smul, dotProduct_comm b a]
      have hdot_sum_r : ∀ (f : Fin q → V → ℝ) (a : V → ℝ),
          a ⬝ᵥ (∑ k : Fin q, f k) = ∑ k : Fin q, a ⬝ᵥ f k := fun f a => by
        rw [dotProduct_comm, hdot_sum]
        apply Finset.sum_congr rfl; intro k _
        exact dotProduct_comm _ _
      have hps : p ⬝ᵥ (A *ᵥ s) = 0 := by
        rw [hAs, hdot_smul_r]
        have hpz : p ⬝ᵥ (A *ᵥ z) = 0 := by
          dsimp only [p]
          rw [hdot_sum]
          apply Finset.sum_eq_zero; intro k _
          rw [hdot_smul, hm_z k, mul_zero]
        rw [hpz, mul_zero]
      have hsp : s ⬝ᵥ (A *ᵥ p) = 0 := by
        rw [hB_symm A hH s p, hps]
      have hpp : p ⬝ᵥ (A *ᵥ p) = -2 * ∑ k : Fin q, (c k.castSucc) ^ 2 := by
        rw [hAp]
        dsimp only [p]
        rw [hdot_sum]
        have hinner : ∀ k : Fin q,
            (c k.castSucc • m k) ⬝ᵥ (∑ l : Fin q, c l.castSucc • (A *ᵥ m l)) =
              -2 * (c k.castSucc) ^ 2 := by
          intro k
          rw [hdot_smul, hdot_sum_r]
          have hsum : (∑ l : Fin q, m k ⬝ᵥ (c l.castSucc • (A *ᵥ m l))) = -2 * c k.castSucc := by
            rw [Finset.sum_eq_single k]
            · rw [hdot_smul_r, hm_m k k, if_pos rfl]; ring
            · intro l _ hlk
              rw [hdot_smul_r, hm_m k l, if_neg hlk.symm, mul_zero]
            · intro h; exact absurd (Finset.mem_univ k) h
          rw [hsum]; ring
        simp_rw [hinner, ← Finset.mul_sum]
      have hss : s ⬝ᵥ (A *ᵥ s) = -2 * d ^ 2 * (c (Fin.last q)) ^ 2 := by
        rw [hAs]
        dsimp only [s]
        rw [hdot_smul, hdot_smul_r, hz_quad]
        ring
      have htot : L c ⬝ᵥ (A *ᵥ L c) =
          -2 * (∑ k : Fin q, (c k.castSucc) ^ 2) - 2 * d ^ 2 * (c (Fin.last q)) ^ 2 := by
        rw [hL_eq, hAL, hdot_add, hdot_add_r, hdot_add_r, hpp, hps, hsp, hss]
        ring
      rw [htot]
      have hd_pos : 0 < d ^ 2 := sq_pos_of_ne_zero hd
      have hsum_nn : 0 ≤ ∑ k : Fin q, (c k.castSucc) ^ 2 :=
        Finset.sum_nonneg (fun k _ => sq_nonneg _)
      have hlast_nn : 0 ≤ (c (Fin.last q)) ^ 2 := sq_nonneg _
      by_cases hlast : c (Fin.last q) = 0
      · have hexk : ∃ k : Fin q, c k.castSucc ≠ 0 := by
          by_contra h
          apply hc; ext idx
          refine Fin.lastCases ?_ ?_ idx
          · exact hlast
          · intro k; exact Classical.byContradiction fun hk => h ⟨k, hk⟩
        obtain ⟨k, hk⟩ := hexk
        have hk_pos : 0 < (c k.castSucc) ^ 2 := sq_pos_of_ne_zero hk
        have hsum_pos : 0 < ∑ j : Fin q, (c j.castSucc) ^ 2 :=
          Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨k, Finset.mem_univ k, hk_pos⟩
        nlinarith
      · have hlast_pos : 0 < (c (Fin.last q)) ^ 2 := sq_pos_of_ne_zero hlast
        nlinarith
    have hge : q + 1 ≤ {i | (G.isHermitian_adjMatrix ℝ).eigenvalues i < 0}.ncard :=
      countWitness A hH L hL_neg
    omega
  have hsum_eq : A v u = ∑ i : Fin q ⊕ Fin q, A u (e (sw i)) * A v (e i) := by
    have hz := hw_zero v u
    rw [hw_dot v u] at hz
    linarith
  have hterm_nn : ∀ i : Fin q ⊕ Fin q, 0 ≤ A u (e (sw i)) * A v (e i) := by
    intro i
    dsimp only [A]
    simp only [SimpleGraph.adjMatrix_apply]
    split_ifs <;> linarith
  constructor
  · intro huv
    have h1 : (∑ i : Fin q ⊕ Fin q, A u (e (sw i)) * A v (e i)) = 1 := by
      rw [← hsum_eq]
      dsimp only [A]
      rw [SimpleGraph.adjMatrix_apply, if_pos huv.symm]
    by_contra hnone
    have hall0 : ∀ i : Fin q ⊕ Fin q, A u (e (sw i)) * A v (e i) = 0 := by
      intro i
      by_cases ha : G.Adj u (e (sw i))
      · have hb : ¬ G.Adj v (e i) := fun hb => hnone ⟨i, ha, hb⟩
        have h0 : A v (e i) = 0 := by
          dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_neg hb]
        rw [h0, mul_zero]
      · have h0 : A u (e (sw i)) = 0 := by
          dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_neg ha]
        rw [h0, zero_mul]
    have h0 : (∑ i : Fin q ⊕ Fin q, A u (e (sw i)) * A v (e i)) = 0 :=
      Finset.sum_eq_zero (fun i _ => hall0 i)
    linarith
  · rintro ⟨i, hi1, hi2⟩
    have hti : A u (e (sw i)) * A v (e i) = 1 := by
      have h1 : A u (e (sw i)) = 1 := by
        dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_pos hi1]
      have h2 : A v (e i) = 1 := by
        dsimp only [A]; rw [SimpleGraph.adjMatrix_apply, if_pos hi2]
      rw [h1, h2, mul_one]
    have hge1 : 1 ≤ ∑ j : Fin q ⊕ Fin q, A u (e (sw j)) * A v (e j) := by
      calc
        (1 : ℝ) = A u (e (sw i)) * A v (e i) := hti.symm
        _ ≤ ∑ j : Fin q ⊕ Fin q, A u (e (sw j)) * A v (e j) :=
          Finset.single_le_sum (fun j _ => hterm_nn j) (Finset.mem_univ i)
    by_contra hnot
    have h0 : A v u = 0 := by
      dsimp only [A]
      rw [SimpleGraph.adjMatrix_apply, if_neg (fun h => hnot h.symm)]
    linarith

end Erdos128R8H2R1H4

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R8_H2_R1.H4 :=
  Erdos128R8H2R1H4.solve_H4
