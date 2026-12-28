import OMAStatements.S_mo_372584
import Mathlib

-- Problem: mo-372584
-- Upstream: https://mathoverflow.net/questions/372584
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_372584

open OMA.S_mo_372584

variable {K l M : Type*} [Field K] [LieRing l] [LieAlgebra K l]
  [AddCommGroup M] [Module K M] [LieRingModule l M] [LieModule K l M]

theorem extract_weight (h : LieSubalgebra K l) (N : Submodule K M)
    (hn : ∀ x : h, ∀ w ∈ N, ⁅(x : l), w⁆ ∈ N) (s : Finset (h → K)) (f : (h → K) → M)
    (hf : ∀ i ∈ s, f i ∈ weightSpace h M i) (hs : ∑ i ∈ s, f i ∈ N) : ∀ i ∈ s, f i ∈ N := by
  classical
  induction s using Finset.strongInduction generalizing f with
  | _ s ih =>
    intro i hi
    by_cases hc : ∀ j ∈ s, j = i
    · rwa [Finset.sum_eq_single_of_mem i hi fun j hj e => (e <| hc j hj).elim] at hs
    push Not at hc
    obtain ⟨j, hj, hij⟩ := hc
    obtain ⟨x, hx⟩ := Function.ne_iff.mp hij
    refine (N.smul_mem_iff (sub_ne_zero.mpr hx.symm)).mp <| ih _ (Finset.erase_ssubset hj)
      (fun k => (k x - j x) • f k) (fun k hk => Submodule.smul_mem _ _ (hf k (Finset.mem_of_mem_erase hk)))
      ?_ i (Finset.mem_erase.mpr ⟨hij.symm, hi⟩)
    rw [Finset.sum_erase _ (by simp)]
    simp only [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
    rw [← Finset.sum_congr rfl fun k hk => hf k hk x, ← lie_sum]
    exact N.sub_mem (hn x _ hs) (N.smul_mem _ hs)

end OMA.Aux_mo_372584

theorem OMA.solution : type_of% @OMA.S_mo_372584.main := by
  open OMA.S_mo_372584 OMA.Aux_mo_372584 in
  refine ⟨?_, ?_, ?_⟩
  · intro K l M _ _ _ _ _ _ _ h gI htop
    refine have key := ?_; ⟨key, fun ht => ⟨?_, fun N hn => ?_⟩, fun ht hf u => ?_⟩
    · intro lam v hv
      let S := LieSubmodule.lieSpan K gI.toLieSubalgebra ({v} : Set M)
      have hstable (x : h) (w : M) (hw : w ∈ S) : ⁅(x : l), w⁆ ∈ S := by
        induction hw using LieSubmodule.lieSpan_induction with
        | mem y hy =>
          rw [Set.eq_of_mem_singleton hy, hv x]
          exact S.smul_mem _ (LieSubmodule.subset_lieSpan rfl)
        | zero => simp
        | add a b _ _ ia ib => simpa using S.add_mem ia ib
        | smul c a _ ia => simpa using S.smul_mem c ia
        | lie y a ha ia =>
          change ⁅(x : l), ⁅(y : l), a⁆⁆ ∈ S
          rw [leibniz_lie]
          exact S.add_mem (S.lie_mem (x := (⟨_, gI.lie_mem y.2⟩ : gI.toLieSubalgebra)) ha) (S.lie_mem ia)
      refine ⟨{ S.toSubmodule with lie_mem := fun {x w} hw => ?_ }, LieSubmodule.subset_lieSpan rfl, rfl⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp (show x ∈ _ from htop.ge trivial)
      rw [add_lie]
      exact S.add_mem (hstable ⟨a, ha⟩ w hw) (S.lie_mem (x := ⟨b, hb⟩) hw)
    · exact (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).mpr fun s v hv hs =>
        extract_weight h ⊥ (by simp) s v hv hs
    · refine le_antisymm (fun w hw => ?_) (iSup_le fun _ => inf_le_left)
      obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ w).mp (ht.ge trivial)
      exact sum_mem fun i hi => Submodule.mem_iSup_of_mem i
        ⟨extract_weight h N hn _ f (fun i _ => hf i) hw i hi, hf i⟩
    · refine Submodule.iSup_induction _ (motive := fun u => ∃ N : LieSubmodule K l M, Module.Finite K N ∧ u ∈ N)
        (show u ∈ ⨆ μ, _ from ht.ge trivial) (fun μ v hv => ?_)
        ⟨⊥, inferInstanceAs (Module.Finite K (⊥ : Submodule K M)), zero_mem _⟩
        fun a b ⟨A, _, ha⟩ ⟨B, _, hb⟩ => ⟨A ⊔ B, Submodule.finite_sup A.toSubmodule B.toSubmodule,
          add_mem (LieSubmodule.mem_sup_left ha) (LieSubmodule.mem_sup_right hb)⟩
      obtain ⟨N, hvN, hN⟩ := key μ v hv
      exact ⟨N, (hN ▸ hf μ v hv : Module.Finite K N.toSubmodule), hvN⟩
  · intro K l M _ _ _ _ _ _ _ hloc hsplit
    have fin {A B : LieSubmodule K l M} (h : A ≤ B) (hb : Module.Finite K B) : Module.Finite K A :=
      have : Module.Finite K B.toSubmodule := hb
      Submodule.finiteDimensional_of_le (S₂ := B.toSubmodule) h
    have hfin (N : LieSubmodule K l M) : Module.Finite K N → N ≤ sSup {A | IsAtom A} := by
      induction N using (measure fun A : LieSubmodule K l M => Module.finrank K A).wf.induction with
      | _ N ih =>
        intro hN
        by_cases hb : N = ⊥
        · exact hb ▸ bot_le
        by_cases ha : IsAtom N
        · exact le_sSup ha
        obtain ⟨U, hU, hnU⟩ : ∃ U < N, U ≠ ⊥ := by simpa [IsAtom, hb] using ha
        obtain ⟨W, hW, hInf, hSup⟩ := hsplit N hN U hU.le
        have hW' : W < N := hW.lt_of_ne fun e => hnU <| by rwa [e, inf_eq_left.mpr hU.le] at hInf
        have : Module.Finite K N.toSubmodule := hN
        exact hSup ▸ sup_le (ih U (Submodule.finrank_lt_finrank_of_lt (t := N.toSubmodule) hU) (fin hU.le hN))
          (ih W (Submodule.finrank_lt_finrank_of_lt (t := N.toSubmodule) hW') (fin hW hN))
    obtain ⟨T, hi, ht, ha⟩ := exists_sSupIndep_of_sSup_atoms_eq_top (α := LieSubmodule K l M)
      (top_unique fun u _ => have ⟨N, hN, hu⟩ := hloc u; hfin N hN hu)
    refine ⟨T, fun S hS => ⟨ha hS, ?_⟩, (sSupIndep_iff T).mp hi, sSup_eq_iSup' T ▸ ht⟩
    obtain ⟨u, hu, hne⟩ : ∃ u ∈ S, u ≠ 0 := by simpa [LieSubmodule.eq_bot_iff] using (ha hS).ne_bot
    obtain ⟨N, hN, huN⟩ := hloc u
    exact fin ((ha hS).not_disjoint_iff_le.mp fun h => hne <| h.le_bot ⟨hu, huN⟩) hN
  · let H : leviSL3 := ⟨⟨!![-1,0,0;0,0,0;0,0,1], LinearMap.mem_ker.mpr (by simp [Matrix.trace_fin_three])⟩,
      rfl, rfl, rfl, rfl⟩
    refine ⟨top_unique fun X _ => Submodule.mem_sup.mpr ⟨X.1.1 2 2 • H, cartanLevi.smul_mem _ ⟨rfl, rfl⟩,
      X - X.1.1 2 2 • H, ?_, add_sub_cancel _ _⟩, fun ht => ?_, fun ht => ?_⟩
    · change (X.1.1 - X.1.1 2 2 • H.1.1) 2 2 = 0
      simp [H]
    · exact one_ne_zero (ht.ge trivial : H ∈ sl2IdealLevi)
    · exact one_ne_zero (ht.ge trivial : (⟨LieAlgebra.SpecialLinear.single 0 1 (by decide) 1, rfl, rfl, rfl, rfl⟩ : leviSL3) ∈ cartanLevi).1
