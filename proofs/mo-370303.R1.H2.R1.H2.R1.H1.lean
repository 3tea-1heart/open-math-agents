import OMAReductions.R_mo_370303_R1_H2_R1_H2_R1
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Proof of mo-370303.R1.H2.R1.H2.R1.H1

Every algebraically closed field `K` is infinite: if `Finite K`, let `p = 1 + ∏ a, (X - C a)`
over `Fintype.ofFinite K`; `p` is monic of degree `Fintype.card K > 0`, hence has a root `r : K`
by `IsAlgClosed.exists_root`, yet `p.eval r = 1 ≠ 0`.
-/

theorem OMA.solution : OMA.R_mo_370303_R1_H2_R1_H2_R1.H1 := by
  intro K _ _ _ _ _ hfin
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let q : Polynomial K := ∏ a : K, (Polynomial.X - Polynomial.C a)
  let p : Polynomial K := 1 + q
  have hprod_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)
  have hprod_deg : q.natDegree = Fintype.card K := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun a _ => Polynomial.monic_X_sub_C a)]
    simp
  have hdeg_pos : 0 < q.natDegree := by
    rw [hprod_deg]
    exact Fintype.card_pos
  have hp_deg : p.degree ≠ 0 := by
    have hdeg1 : (1 : Polynomial K).degree < q.degree := by
      rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hprod_monic.ne_zero]
      exact_mod_cast hdeg_pos
    have hpeq : p.degree = q.degree := by
      dsimp only [p]
      rw [add_comm]
      exact Polynomial.degree_add_eq_left_of_degree_lt hdeg1
    rw [hpeq, Polynomial.degree_eq_natDegree hprod_monic.ne_zero]
    intro h0
    have : q.natDegree = 0 := by exact_mod_cast h0
    omega
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root p hp_deg
  have heval : p.eval r = 1 := by
    simp only [p, q, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_prod,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    have hzero : (∏ a : K, (r - a)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ r) (sub_self r)
    rw [hzero, add_zero]
  rw [Polynomial.IsRoot.def, heval] at hr
  exact False.elim (one_ne_zero hr)
