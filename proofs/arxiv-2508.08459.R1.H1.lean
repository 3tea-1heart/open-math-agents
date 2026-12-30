-- Credit: @dynamicwebpaige

import OMAReductions.R_arxiv_2508_08459_R1

namespace OMA.Proof_arxiv_2508_08459_R1_H1

open Filter OMA.S_arxiv_2508_08459
open scoped BigOperators Topology Matrix.Norms.Frobenius

private noncomputable def twoStateProb (r : Bool → ℝ) (t : ℝ) (a b : Bool) : ℝ :=
  (r (!b) + ((if a = b then r false + r true else 0) - r (!b)) *
    Real.exp (-(r false + r true) * t)) / (r false + r true)

private lemma hasDerivAt_twoStateProb {r : Bool → ℝ} (hγ : r false + r true ≠ 0) (a b : Bool)
    (t : ℝ) :
    HasDerivAt (fun s => twoStateProb r s a b)
      (twoStateProb r t a (!b) * r (!b) - twoStateProb r t a b * r b) t := by
  refine ((((hasDerivAt_id' t).const_mul _).exp.const_mul _).const_add _).div_const _
    |>.congr_deriv ?_
  unfold twoStateProb
  cases a <;> cases b <;> simp <;> field_simp <;> ring

private noncomputable def prodTransition (r : Bool → ℝ) (t : ℝ) (n : ℕ) :
    Matrix (Config n) (Config n) ℝ :=
  Matrix.of fun x y => ∏ i : Fin n, twoStateProb r t (x i) (y i)

private lemma prodTransition_eq_exp {p : Bool → Bool → ℝ} {r : Bool → ℝ}
    (hγ : r false + r true ≠ 0) {n : ℕ} (hr : ∀ (z : Config n) i, flipRate p z i = r (z i))
    (t : ℝ) : prodTransition r t n = NormedSpace.exp (t • generator p n) := by
  have hM (s : ℝ) : HasDerivAt (fun s => prodTransition r s n)
      (prodTransition r s n * generator p n) s := by
    refine hasDerivAt_pi.2 fun x => hasDerivAt_pi.2 fun y =>
      (HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ =>
        hasDerivAt_twoStateProb hγ (x i) (y i) s).congr_deriv ?_
    simp only [Matrix.mul_apply, generator, Matrix.of_apply, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hflip : Function.Involutive fun z : Config n => Function.update z i (!z i) :=
      fun z => by simp
    have h (b : Bool) : prodTransition r s n x (Function.update y i b) =
        twoStateProb r s (x i) b * ∏ j ∈ Finset.univ.erase i, twoStateProb r s (x j) (y j) := by
      simp only [prodTransition, Matrix.of_apply,
        Function.apply_update fun j => twoStateProb r s (x j),
        Finset.prod_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
    have h' := h (y i)
    rw [Function.update_eq_self] at h'
    simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, hflip.eq_iff,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, hr, Function.update_self, h, h', smul_eq_mul]
    ring
  have hF (s : ℝ) : HasDerivAt
      (fun s => prodTransition r s n * NormedSpace.exp (s • -generator p n)) 0 s := by
    refine ((hM s).fun_mul (hasDerivAt_exp_smul_const' (-generator p n) s)).congr_deriv ?_
    rw [Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, add_neg_cancel]
  have h := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt)
    (fun s => (hF s).deriv) t 0
  have h0 : prodTransition r 0 n = 1 := by
    ext x y
    simp [prodTransition, twoStateProb, ite_div, hγ, Finset.prod_boole, Matrix.one_apply,
      funext_iff]
  simp only [h0, zero_smul, neg_zero, NormedSpace.exp_zero, mul_one, smul_neg] at h
  refine left_inv_eq_right_inv h ?_
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl (t • generator p n)).neg_left,
    neg_add_cancel, NormedSpace.exp_zero]

end OMA.Proof_arxiv_2508_08459_R1_H1

theorem OMA.solution : OMA.R_arxiv_2508_08459_R1.H1 := by
  open OMA.Proof_arxiv_2508_08459_R1_H1 OMA.S_arxiv_2508_08459 Filter Topology in
  intro p _hp hpos hfalse htrue k pattern _hk initial
  let r : Bool → ℝ := fun a => cond a (1 - p true false) (p false false)
  have hα : 0 < r false := (hpos false).1
  have hβ : 0 < r true := sub_pos.mpr (hpos false).2
  have hγ : r false + r true ≠ 0 := (add_pos hα hβ).ne'
  have hr n (z : Config n) i : flipRate p z i = r (z i) := by
    cases h : z i <;> cases h' : rightNeighbor z i <;> simp [flipRate, r, h, h', hfalse, htrue]
  refine ⟨fun t => ∏ i : Fin k, twoStateProb r t (initial i) (pattern i), fun t _ => ?_,
    tendsto_finsetProd _ fun i _ => ?_⟩
  · refine tendsto_atTop_of_eventually_const (i₀ := k) fun n hn => ?_
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    have hsum (a : Bool) : ∑ b, twoStateProb r t a b = 1 := by
      cases a <;> simp [twoStateProb] <;> field_simp <;> ring
    have h (u : Config k) (v : Config m) :
        (∀ i : Fin k, ∃ j : Fin (k + m), j.val = i.val ∧ Fin.append u v j = pattern i) ↔
          u = pattern := by
      rw [funext_iff]
      refine forall_congr' fun i =>
        ⟨fun ⟨j, hj, h⟩ => ?_, fun h => ⟨Fin.castAdd m i, rfl, by simpa⟩⟩
      rwa [show j = Fin.castAdd m i from Fin.ext hj, Fin.append_left] at h
    unfold cylinderProbability
    rw [← (Fin.appendEquiv k m).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.appendEquiv_apply, h, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, ← prodTransition_eq_exp hγ (hr _),
      prodTransition, Matrix.of_apply, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      ← Finset.mul_sum, ← Fintype.prod_sum]
    simp only [hsum, Finset.prod_const_one, mul_one, Fin.val_castAdd]
  · have hexp : Tendsto (fun t => Real.exp (-(r false + r true) * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp <| tendsto_id.const_mul_atTop_of_neg
        (neg_lt_zero.mpr (add_pos hα hβ))
    refine (((hexp.const_mul _).const_add _).div_const _).mono_right (le_of_eq (congrArg _ ?_))
    cases pattern i <;> simp [r]
