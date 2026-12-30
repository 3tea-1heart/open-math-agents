import OMAStatements.S_mo_499084
import Mathlib

-- Problem: mo-499084
-- Upstream: https://mathoverflow.net/questions/499084
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_499084
open OMA.S_mo_499084

def tri (p : ℕ) (a b c : ZMod p) : T2 p := ⟨!![a, 0; b, c], rfl⟩

@[simp] theorem upper (p : ℕ) (x : T2 p) : x.val 0 1 = 0 := x.2

theorem reachP (p : ℕ) (a b c : ZMod p) (x y : ModP1 p) (h0 : a * x.vec 0 = y.vec 0)
    (h1 : b * x.vec 0 + c * x.vec 1 = y.vec 1) (U : Submodule (T2 p) (ModP1 p)) (hx : x ∈ U) :
    y ∈ U := by
  have e : tri p a b c • x = y := congrArg ModP1.mk <| funext fun i => by
    fin_cases i <;> simp [tri, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]
  exact e ▸ U.smul_mem _ hx

theorem reachS (p : ℕ) (a b : ZMod p) (x y : ModS1 p × ModS2 p) (h1 : a * x.1.val = y.1.val)
    (h2 : b * x.2.val = y.2.val) (U : Submodule (T2 p) (ModS1 p × ModS2 p)) (hx : x ∈ U) : y ∈ U :=
  (Prod.ext (congrArg ModS1.mk h1) (congrArg ModS2.mk h2) : tri p a 0 b • x = y) ▸ U.smul_mem _ hx

theorem Ysingle (b c a : ℕ) (r : ℚ) : opY (.single (b,c,a) r) = .single (b+1,c,a) r := by
  simp [opY, Finsupp.lsum_single]

theorem Zsingle (p b c a : ℕ) (r : ℚ) :
    opZ p (.single (b,c,a) r) = .single (b,c+1,a) (r * (p : ℚ)^b) := by
  simp [opZ, Finsupp.lsum_single]

theorem Xsingle (p b c a : ℕ) (r : ℚ) : opX p (.single (b,c,a) r) =
    .single (b,c,a+1) (r * (p : ℚ)^c) + .single (b-1,c+1,a) (r * qInt p b) := by
  cases b <;> simp [opX, Finsupp.lsum_single, qInt, smul_add]

theorem relXY (p : ℕ) : opX p * opY - opY * opX p = opZ p :=
  Finsupp.lhom_ext fun ⟨b,c,a⟩ r => by
    simp only [LinearMap.sub_apply, Module.End.mul_apply, Ysingle, Zsingle, Xsingle, map_add,
      Nat.add_sub_cancel]
    cases b <;> simp [qInt, Finset.sum_range_succ, mul_add, Finsupp.single_add]

theorem relXZ (p : ℕ) : opX p * opZ p = (p : ℚ) • (opZ p * opX p) :=
  Finsupp.lhom_ext fun ⟨b,c,a⟩ r => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Zsingle, Xsingle, map_add, smul_add,
      Finsupp.smul_single, smul_eq_mul]
    congr 2
    · ring
    · cases b <;> simp [qInt] <;> ring

theorem relZY (p : ℕ) : opZ p * opY = (p : ℚ) • (opY * opZ p) :=
  Finsupp.lhom_ext fun ⟨b,c,a⟩ r => by
    simp only [Module.End.mul_apply, LinearMap.smul_apply, Ysingle, Zsingle, Finsupp.smul_single,
      smul_eq_mul, pow_succ]
    ring_nf

noncomputable def hx (p : ℕ) : HallA2 p := ⟨opX p, Algebra.subset_adjoin (by simp)⟩
noncomputable def hy (p : ℕ) : HallA2 p := ⟨opY, Algebra.subset_adjoin (by simp)⟩
noncomputable def hz (p : ℕ) : HallA2 p := ⟨opZ p, Algebra.subset_adjoin (by simp)⟩

theorem embed (p : ℕ) (x : HallA2 p) (idx : ℕ → ℕ × ℕ × ℕ) (hi : Function.Injective idx)
    (h0 : idx 0 = (0,0,0)) (hs : ∀ n, x.val (.single (idx n) 1) = .single (idx (n+1)) 1) :
    ∃ ι : Polynomial ℚ →ₐ[ℚ] HallA2 p,
      Function.Injective ι ∧ ∀ n, (ι (hallVecBasis p n)).1 = (qFact p n)⁻¹ • x.val ^ n := by
  have hT n : (x.val ^ n) (.single (0,0,0) 1) = .single (idx n) 1 := by
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [pow_succ', Module.End.mul_apply, ih, hs]
  have h : LinearIndependent ℚ (x.val ^ ·) := .of_comp (LinearMap.applyₗ (.single (0,0,0) 1)) <| by
    simpa [Function.comp_def, hT] using Finsupp.basisSingleOne.linearIndependent.comp idx hi
  refine ⟨Polynomial.aeval x, (injective_iff_map_eq_zero _).2 fun P hP => Polynomial.ext fun n => ?_,
    fun n => by
    rw [Polynomial.aeval_subalgebra_coe, hallVecBasis, ← Polynomial.smul_eq_C_mul, map_smul,
      Polynomial.aeval_X_pow]⟩
  replace hP := congrArg Subtype.val hP
  rw [Polynomial.aeval_subalgebra_coe, Polynomial.aeval_eq_sum_range] at hP
  by_cases hn : n < P.natDegree + 1
  · exact linearIndependent_iff'.1 h _ _ hP n (Finset.mem_range.2 hn)
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end OMA.Aux_mo_499084

open OMA.S_mo_499084 OMA.Aux_mo_499084 in
theorem OMA.solution : type_of% @OMA.S_mo_499084.main := by
  refine ⟨fun A _ e he L M N _ _ _ _ _ _ f g hf hfg hg => ?_, fun p _ => ?_,
    fun p _ => ⟨?_, ?_, ?_⟩, fun p _ => ?_⟩
  · have hi : Function.Injective (jStarMod.map (e := e) f) := fun a b h =>
      Subtype.ext (hf (congrArg Subtype.val h))
    have hs : Function.Surjective (jStarMod.map (e := e) g) := fun n => by
      obtain ⟨m, hm⟩ := hg n.val
      refine ⟨⟨e • m, by rw [← mul_smul, he.out]⟩, Subtype.ext ?_⟩
      change g (e • m) = n.val
      rw [map_smul, hm, n.property]
    have hk : LinearMap.ker (jStarMod.map (e := e) g) =
        LinearMap.range (jStarMod.map (e := e) f) := by
      ext m
      constructor
      · intro hm
        obtain ⟨l, hl⟩ : m.val ∈ LinearMap.range f := hfg ▸ congrArg Subtype.val hm
        refine ⟨⟨e • l, by rw [← mul_smul, he.out]⟩, Subtype.ext ?_⟩
        change f (e • l) = m.val
        rw [map_smul, hl, m.property]
      · rintro ⟨l, rfl⟩
        exact Subtype.ext (show f l.val ∈ LinearMap.ker g from hfg ▸ ⟨_, rfl⟩)
    refine ⟨hi, hk, hs, fun h => ⟨hi.subsingleton, hs.subsingleton⟩, fun ⟨_, _⟩ => ?_⟩
    exact (LinearMap.range_eq_top.1
      (hk ▸ LinearMap.ker_eq_top.2 (Subsingleton.elim _ _))).subsingleton
  · have he : e1 p * e1 p = e1 p := Subtype.ext <| (Matrix.mul_fin_two ..).trans (by simp [e1])
    have : Fact (e1 p * e1 p = e1 p) := ⟨he⟩
    have h (y : T2 p) : e1 p * y * e1 p = tri p (y.val 0 0) 0 0 := Subtype.ext <| by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [e1, tri, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
    refine ⟨he, ⟨{ toFun := fun x => x.val.val 0 0
                   invFun := fun a => ⟨tri p a 0 0, ?_, ?_⟩
                   left_inv := fun x => Subtype.ext <| (h x.val).symm.trans <| by rw [x.2.1, x.2.2]
                   right_inv := fun _ => rfl
                   map_mul' := fun x y => ?_
                   map_add' := fun _ _ => rfl }⟩,
      fun a => ⟨tri p 0 0 a, rfl⟩,
      fun x => ⟨fun h => ⟨x, 1, ?_⟩, fun ⟨a, b, h⟩ => by simp [h, show proj2 p (e1 p) = 0 from rfl]⟩,
      ?_, ?_⟩
    iterate 2 exact Subtype.ext ((Matrix.mul_fin_two ..).trans (by simp [tri]))
    · change (x.val.val * y.val.val) 0 0 = _
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, Matrix.mul_apply, Fin.sum_univ_two, show x.val 1 1 = 0 from h]
    · refine ⟨⟨⟨⟨{x | x.vec 0 = 0}, fun ha hb => (congrArg₂ (· + ·) ha hb).trans (add_zero 0)⟩, rfl⟩,
        fun A x hx => show (A.val.mulVec x.vec) 0 = 0 by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, show x.vec 0 = 0 from hx]⟩,
        (Submodule.ne_bot_iff _).2 ⟨⟨![0,1]⟩, rfl, fun h => one_ne_zero (congrArg (·.vec 1) h)⟩,
        fun h => one_ne_zero (show (⟨![1,0]⟩ : ModP1 p) ∈ _ from h ▸ Submodule.mem_top),
        fun U => ?_⟩
      by_cases h : ∃ x ∈ U, x.vec 0 ≠ 0
      · obtain ⟨x, hx, hn⟩ := h
        exact .inr <| .inr <| Submodule.eq_top_iff'.2 fun y =>
          reachP p (y.vec 0 / x.vec 0) (y.vec 1 / x.vec 0) 0 x y (by simp [hn]) (by simp [hn]) U hx
      push Not at h
      refine or_iff_not_imp_left.2 fun hb => .inl <| le_antisymm h fun y hy => ?_
      obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hb
      have h1 : x.vec 1 ≠ 0 := fun e => hn <| congrArg ModP1.mk <| funext fun i => by
        fin_cases i; exacts [h x hx, e]
      exact reachP p 0 0 (y.vec 1) ⟨![0,1]⟩ y (by simp [show y.vec 0 = 0 from hy]) (by simp) U <|
        reachP p 0 0 (x.vec 1)⁻¹ x ⟨![0,1]⟩ (by simp) (by simp [h1]) U hx
    · have n1 : (⟨1⟩ : ModS1 p) ≠ 0 := fun h => one_ne_zero (congrArg ModS1.val h)
      have n2 : (⟨1⟩ : ModS2 p) ≠ 0 := fun h => one_ne_zero (congrArg ModS2.val h)
      refine ⟨.prod ⊤ ⊥, .prod ⊥ ⊤, ?_, ?_, ?_, ?_, ?_, fun U => ?_⟩
      iterate 5
        intro h
        have a := SetLike.ext_iff.1 h (⟨1⟩, 0)
        have b := SetLike.ext_iff.1 h (0, ⟨1⟩)
        simp [n1, n2] at a b
      have m1 (y) (hy : y ∈ U) (hn : y.1.val ≠ 0) : (⟨1⟩, 0) ∈ U :=
        reachS p y.1.val⁻¹ 0 y _ (inv_mul_cancel₀ hn) (zero_mul _) U hy
      have m2 (y) (hy : y ∈ U) (hn : y.2.val ≠ 0) : (0, ⟨1⟩) ∈ U :=
        reachS p 0 y.2.val⁻¹ y _ (zero_mul _) (inv_mul_cancel₀ hn) U hy
      by_cases h : ((⟨1⟩, 0) : ModS1 p × ModS2 p) ∈ U <;>
        by_cases h' : ((0, ⟨1⟩) : ModS1 p × ModS2 p) ∈ U
      · refine .inr <| .inr <| .inr <| Submodule.eq_top_iff'.2 fun y => ?_
        simpa using U.add_mem (reachS p y.1.val 0 _ (y.1, 0) (mul_one _) (zero_mul _) U h)
          (reachS p 0 y.2.val _ (0, y.2) (zero_mul _) (mul_one _) U h')
      · exact .inr <| .inl <| le_antisymm
          (fun y hy => ⟨trivial, congrArg ModS2.mk <| not_not.1 <| mt (m2 y hy) h'⟩)
          fun y hy => reachS p y.1.val 0 _ y (mul_one _)
            ((zero_mul _).trans (congrArg ModS2.val hy.2).symm) U h
      · exact .inr <| .inr <| .inl <| le_antisymm
          (fun y hy => ⟨congrArg ModS1.mk <| not_not.1 <| mt (m1 y hy) h, trivial⟩)
          fun y hy => reachS p 0 y.2.val _ y ((zero_mul _).trans (congrArg ModS1.val hy.1).symm)
            (mul_one _) U h'
      · exact .inl <| (Submodule.eq_bot_iff _).2 fun y hy => Prod.ext
          (congrArg ModS1.mk <| not_not.1 <| mt (m1 y hy) h)
          (congrArg ModS2.mk <| not_not.1 <| mt (m2 y hy) h')
  · rw [← Nat.card_congr (Projectivization.equivSubmodule _ _),
      Projectivization.card_of_finrank_two _ _ (by simp), Nat.card_zmod]
  · have h : qFact p 2 = p + 1 := by
      simp [qFact, qInt, Finset.prod_range_succ, Finset.sum_range_succ, add_comm]
    rw [hallVecBasis, hallVecBasis, h, ← smul_mul_assoc, Polynomial.smul_C, smul_eq_mul,
      mul_inv_cancel₀ (p.cast_add_one_ne_zero (R := ℚ))]
    simp [qFact, qInt, sq]
  · refine ⟨hx p, hy p, hz p, rfl, rfl, rfl, Subtype.ext (relXY p), fun h => ?_,
      Subtype.ext (relXZ p), Subtype.ext (relZY p), ?_⟩
    · have h0 : opZ p = 0 := by
        rw [← relXY p, sub_eq_zero]; exact congrArg Subtype.val h
      simpa [Zsingle] using DFunLike.congr_fun h0 (.single (0,0,0) 1)
    · have h := sub_eq_zero.2 (relXZ p)
      rw [← relXY p, mul_sub, sub_mul] at h
      exact Subtype.ext <| show opX p ^ 2 * opY - ((p : ℚ) + 1) • (opX p * opY * opX p) +
          (p : ℚ) • (opY * opX p ^ 2) = 0 by
        rw [← h]
        simp only [pow_two, mul_assoc]
        module
  · refine ⟨embed p (hy p) (fun n => (n,0,0)) (fun _ _ => by simp) rfl
        fun _ => Ysingle _ _ _ _,
      embed p (hz p) (fun n => (0,n,0)) (fun _ _ => by simp) rfl
        fun n => (Zsingle p 0 n 0 1).trans (by simp),
      embed p (hx p) (fun n => (0,0,n)) (fun _ _ => by simp) rfl
        fun n => (Xsingle p 0 0 n 1).trans (by simp [qInt]),
      fun ⟨Ψ, hΨ⟩ => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hΨ (hx p) (hy p) (hz p) rfl rfl rfl
    have h := congrArg Ψ (show hx p * hy p = hz p + hy p * hx p from
      Subtype.ext (sub_eq_iff_eq_add.1 (relXY p)))
    rw [map_mul, map_add, map_mul, h1, h2, h3] at h
    simp at h
