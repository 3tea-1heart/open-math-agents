import OMAStatements.S_mo_262982
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic

namespace OMA.S_mo_262982
namespace Proof

section

variable {k A B M N : Type} [CommRing k] [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module B N] [Module Bᵐᵒᵖ N]
  [IsScalarTower k B N] [IsScalarTower k Bᵐᵒᵖ N] [SMulCommClass k Bᵐᵒᵖ N]

private theorem diff_apply {n : ℕ} (f : HochschildCochain k A M n) (a : Fin (n + 1) → A) :
    hochschildDiff k A M n f a = a 0 • f (fun j => a j.succ) +
      (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc)) := rfl

private def merge (i : ℕ) (a : ℕ → A) (j : ℕ) : A :=
  if j < i then a j else if j = i then a i * a (i + 1) else a (j + 1)

private theorem merge_merge (a : ℕ → A) (i j : ℕ) (h : i ≤ j) :
    merge j (merge i a) = merge i (merge (j + 1) a) := by
  funext t
  grind [merge]

variable [SMulCommClass A Aᵐᵒᵖ M]

private def evalPad {n : ℕ} (f : HochschildCochain k A M n) (a : ℕ → A) : M :=
  a 0 • (MulOpposite.op (a (n + 1)) • f (fun j => a (j.val + 1)))

private theorem evalPad_diff {n : ℕ} (f : HochschildCochain k A M n) (a : ℕ → A) :
    evalPad (hochschildDiff k A M n f) a =
      ∑ i ∈ Finset.range (n + 2), (-1 : k) ^ i • evalPad f (merge i a) := by
  have hm (i : Fin n) : mulAt i (fun j : Fin (n + 1) => a (j.val + 1)) =
      fun j => merge (i.val + 1) a (j.val + 1) := by
    funext j
    simp [mulAt, merge]
  have h₁ (i : Fin n) : ¬ n < i.val := by omega
  have h₂ (i : Fin n) : n ≠ i.val := by omega
  have hop (x y : A) (z : M) : MulOpposite.op x • y • z = y • MulOpposite.op x • z :=
    (smul_comm y (MulOpposite.op x) z).symm
  rw [Finset.sum_range, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp [evalPad, diff_apply, merge, hm, h₁, h₂, hop, smul_add, Finset.smul_sum,
    smul_algebra_smul_comm, ← mul_smul, ← MulOpposite.op_mul, add_assoc]

private theorem sumFaces (F : (ℕ → A) → M) (a : ℕ → A) (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range m,
      (-1 : k) ^ i • ((-1 : k) ^ j • F (merge j (merge i a))) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : ∑ i ∈ Finset.range (m + 1), ((-1 : k) ^ i • (-1 : k) ^ m • F (merge m (merge i a)) +
        (-1 : k) ^ (m + 1) • (-1 : k) ^ i • F (merge i (merge (m + 1) a))) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [merge_merge a i m (Finset.mem_range_succ_iff.mp hi), pow_succ, mul_neg_one, neg_smul,
          smul_comm, add_neg_cancel]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib] at h ih ⊢
    linear_combination (norm := abel) ih + h

private theorem differential_sq (n : ℕ) :
    (hochschildDiff k A M (n + 1)).comp (hochschildDiff k A M n) = 0 := by
  ext f x
  let a (j : ℕ) : A := if h : j ≠ 0 ∧ j - 1 < n + 2 then x ⟨j - 1, h.2⟩ else 1
  have h := sumFaces (k := k) (evalPad f) a (n + 2)
  simp only [← Finset.smul_sum, ← evalPad_diff] at h
  simpa [evalPad, a] using h

private def onC (f : A →ₐ[k] B) (g : N →ₗ[k] M) (n : ℕ) :
    HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n :=
  g.compMultilinearMapₗ k ∘ₗ MultilinearMap.compLinearMapₗ fun _ => f.toLinearMap

private theorem onC_diff (f : A →ₐ[k] B) (g : N →ₗ[k] M)
    (hl : ∀ (a : A) (x : N), g (f a • x) = a • g x)
    (hr : ∀ (a : A) (x : N), g (MulOpposite.op (f a) • x) = MulOpposite.op a • g x)
    (n : ℕ) (c : HochschildCochain k B N n) :
    onC f g (n + 1) (hochschildDiff k B N n c) =
      hochschildDiff k A M n (onC f g n c) := by
  refine MultilinearMap.ext fun a => ?_
  have hm (i : Fin n) : mulAt i (fun j => f (a j)) = fun j => f (mulAt i a j) := by
    funext j
    simp [mulAt, apply_ite f]
  change g (hochschildDiff k B N n c fun j => f (a j)) = _
  simp only [diff_apply, map_add, map_sum, map_smul, hl, hr, hm]
  rfl

variable (F : ∀ n, HochschildCochain k B N n →ₗ[k] HochschildCochain k A M n)
  (hF : ∀ n c, F (n + 1) (hochschildDiff k B N n c) = hochschildDiff k A M n (F n c))

private def onZ (n : ℕ) :
    LinearMap.ker (hochschildDiff k B N n) →ₗ[k] LinearMap.ker (hochschildDiff k A M n) :=
  (F n).restrict fun x hx => by
    rw [LinearMap.mem_ker, ← hF, LinearMap.mem_ker.mp hx, map_zero]

private def onHH : ∀ n, HochschildCohomology k B N n →ₗ[k] HochschildCohomology k A M n
  | 0 => onZ F hF 0
  | n + 1 => Submodule.mapQ _ _ (onZ F hF (n + 1)) fun _ ⟨v, hv⟩ =>
      Exists.intro (F n v) ((hF n v).symm.trans (congrArg (F (n + 1)) hv))

private theorem onHH_inv {G : ∀ n, HochschildCochain k A M n →ₗ[k] HochschildCochain k B N n} (hG)
    (h : ∀ n c, F n (G n c) = c) (n x) : onHH F hF n (onHH G hG n x) = x := by
  cases n
  · exact Subtype.ext (h _ _)
  · obtain ⟨z, rfl⟩ := Quot.exists_rep x
    exact congrArg (Quot.mk _) (Subtype.ext (h _ _))

private def dualPull (f : A →ₐ[k] B) : DualBimodule k B →ₗ[k] DualBimodule k A :=
  ⟨⟨fun x => ⟨x.toDual.comp f.toLinearMap⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩

private def dualMap (f : A →ₐ[k] B) :=
  onHH (onC f (dualPull f)) (onC_diff f (dualPull f)
    (fun a x => congrArg DualBimodule.mk (LinearMap.ext fun y => congrArg x.toDual (map_mul f y a).symm))
    (fun a x => congrArg DualBimodule.mk (LinearMap.ext fun y => congrArg x.toDual (map_mul f a y).symm)))

private def zeroEquiv {V : Type} [AddCommGroup V] [Module k V] (e : M ≃ₗ[k] V) (P : Submodule k V)
    (h : ∀ m : M, e m ∈ P ↔ ∀ a : A, a • m = MulOpposite.op a • m) :
    HochschildCohomology k A M 0 ≃ₗ[k] P :=
  ((MultilinearMap.constLinearEquivOfIsEmpty k k (fun _ : Fin 0 => A) M).symm.trans e).ofSubmodules
    (LinearMap.ker (hochschildDiff k A M 0)) P (by
      ext v
      obtain ⟨m, rfl⟩ := e.surjective v
      have hd (x : Fin 1 → A) : hochschildDiff k A M 0 (.constOfIsEmpty k _ m) x =
          x 0 • m - MulOpposite.op (x 0) • m := by
        simp [diff_apply, sub_eq_add_neg]
      rw [Submodule.mem_map_equiv, h]
      change hochschildDiff k A M 0 (.constOfIsEmpty k _ (e.symm (e m))) = 0 ↔ _
      rw [e.symm_apply_apply]
      exact ⟨fun h a => sub_eq_zero.mp ((hd fun _ => a).symm.trans (DFunLike.congr_fun h _)),
        fun h => MultilinearMap.ext fun x => (hd x).trans (sub_eq_zero.mpr (h _))⟩)

private def centerZero : HochschildCohomology k A A 0 ≃ₗ[k] Subalgebra.center k A :=
  zeroEquiv (.refl k A) (Subalgebra.center k A).toSubmodule fun _ => Subalgebra.mem_center_iff (R := k)

private def traceZero : HochschildCohomology k A (DualBimodule k A) 0 ≃ₗ[k] TraceFunctionals k A :=
  zeroEquiv ⟨⟨⟨DualBimodule.toDual, fun _ _ => rfl⟩, fun _ _ => rfl⟩, DualBimodule.mk,
      fun _ => rfl, fun _ => rfl⟩ (TraceFunctionals k A) fun _ =>
    ⟨fun h a => congrArg DualBimodule.mk (LinearMap.ext fun x => h x a),
      fun h x y => congrArg (fun z : DualBimodule k A => z.toDual x) (h y)⟩

end

section

variable (k : Type) [Field k]

private abbrev U := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)

private def E (i j : Fin 2) (h : i ≤ j := by decide) : U k :=
  ⟨.single i j 1, Matrix.blockTriangular_single h 1⟩

private theorem low (x : U k) : x.val 1 0 = 0 := x.2 (by decide)

private def diag (i : Fin 2) : U k →ₗ[k] k :=
  Matrix.entryLinearMap k k i i ∘ₗ (U k).val.toLinearMap

private def traceDiag : TraceFunctionals k (U k) ≃ₗ[k] k × k where
  toFun f := (f.val (E k 0 0), f.val (E k 1 1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun p := ⟨p.1 • diag k 0 + p.2 • diag k 1, fun x y => by
    simp [diag, Matrix.mul_apply, low, mul_comm]⟩
  left_inv f := by
    have h₀ : f.val (E k 0 1) = 0 := by
      have h := f.2 (E k 0 0) (E k 0 1)
      rwa [show E k 0 0 * E k 0 1 = E k 0 1 from Subtype.ext (by simp [E]),
        show E k 0 1 * E k 0 0 = 0 from Subtype.ext (by simp [E]), map_zero] at h
    refine Subtype.ext (LinearMap.ext fun x => ?_)
    have hx : x = x.val 0 0 • E k 0 0 + x.val 0 1 • E k 0 1 + x.val 1 1 • E k 1 1 := by
      refine Subtype.ext (Matrix.ext fun i j => ?_)
      fin_cases i <;> fin_cases j <;> simp [E, low]
    conv_rhs => rw [hx]
    simp [diag, h₀, mul_comm]
  right_inv p := by simp [diag, E]

end

end Proof
end OMA.S_mo_262982

open OMA.S_mo_262982 OMA.S_mo_262982.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_262982.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A M _ _ _ _ _ _ _ _ _ _ _ n
    exact differential_sq n
  · intro k A _ _ _
    exact ⟨⟨centerZero⟩, ⟨traceZero⟩⟩
  · intro k _ n
    refine ⟨fun f => dualMap f n, fun A _ _ => LinearMap.ext fun x => ?_,
      fun f g => LinearMap.ext fun x => ?_⟩ <;> cases n <;> (try rfl) <;>
      obtain ⟨z, rfl⟩ := Quot.exists_rep x <;> rfl
  · intro k A _ _ _ ⟨e, hl, hr⟩ n
    have hF := onC_diff (AlgHom.id k A) e.toLinearMap hl hr
    have hG := onC_diff (AlgHom.id k A) e.symm.toLinearMap
      (fun a x => e.injective (by simp [hl])) (fun a x => e.injective (by simp [hr]))
    exact ⟨.ofLinearMap (onHH _ hF n) (onHH _ hG n)
      (LinearMap.ext (onHH_inv _ hF hG (fun _ _ => MultilinearMap.ext fun _ => e.apply_symm_apply _) n))
      (LinearMap.ext (onHH_inv _ hG hF (fun _ _ => MultilinearMap.ext fun _ => e.symm_apply_apply _) n))⟩
  · intro k _
    refine ⟨U k, inferInstance, inferInstance, ?_, ?_⟩
    · have h : Subalgebra.center k (U k) ≤ ⊥ := fun x hx => by
        have h (i j : Fin 2) (hij : i ≤ j) := congrArg (fun y : U k => y.val 0 1)
          (Subalgebra.mem_center_iff.mp hx (E k i j hij))
        have h₁ := h 0 0 le_rfl
        have h₂ := h 0 1 (by decide)
        simp [E, Matrix.mul_apply, Matrix.single_apply] at h₁ h₂
        refine Algebra.mem_bot.mpr ⟨x.val 0 0, Subtype.ext (Matrix.ext fun i j => ?_)⟩
        fin_cases i <;> fin_cases j <;> simp [h₁, h₂, low, Matrix.algebraMap_matrix_apply]
      rw [centerZero.finrank_eq, le_bot_iff.mp h, Subalgebra.finrank_bot]
    · rw [(traceZero.trans (traceDiag k)).finrank_eq, Module.finrank_prod, Module.finrank_self]
