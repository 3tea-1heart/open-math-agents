import OMAStatements.S_mo_293890
import Mathlib

-- Problem: mo-293890
-- Upstream: https://mathoverflow.net/questions/293890
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_293890
open S_mo_293890

noncomputable abbrev L2 := lp (fun _ : ℕ => ℂ) 2

noncomputable def shiftₗ : L2 →ₗ[ℂ] L2 where
  toFun x := ⟨fun n : ℕ => n.casesOn 0 x, memℓp_gen ((summable_nat_add_iff 1).mp
    (by exact (lp.memℓp x).summable (by norm_num)))⟩
  map_add' x y := by ext (_|n); exacts [(add_zero 0).symm, rfl]
  map_smul' c x := by ext (_|n); exacts [(smul_zero c).symm, rfl]

noncomputable def shift : L2 →ₗᵢ[ℂ] L2 :=
  shiftₗ.isometryOfInner fun x y => by
    rw [lp.inner_eq_tsum, lp.inner_eq_tsum,
      (lp.summable_inner (𝕜 := ℂ) (shiftₗ x) (shiftₗ y)).tsum_eq_zero_add]
    exact add_eq_right.mpr (inner_zero_left _)

theorem shift_fixed (x : L2) (h : shift x = x) : x = 0 := by
  ext n
  induction n with
  | zero => rw [← h]; rfl
  | succ n ih => rw [← h]; exact ih

noncomputable def cayA : L2 →ₗ[ℂ] L2 := .id - shift.toLinearMap

noncomputable def cayB : L2 →ₗ[ℂ] L2 := Complex.I • (.id + shift.toLinearMap)

noncomputable def cayEquiv : L2 ≃ₗ[ℂ] LinearMap.range cayA :=
  .ofInjective cayA <| LinearMap.ker_eq_bot.mp <| (Submodule.eq_bot_iff _).mpr fun x hx =>
    shift_fixed x (sub_eq_zero.mp (show x - shift x = 0 from hx)).symm

noncomputable def cayOp : LinearMap.range cayA →ₗ[ℂ] L2 := cayB ∘ₗ cayEquiv.symm

theorem cayOp_equiv (x : L2) : cayOp (cayEquiv x) = cayB x :=
  congrArg cayB (cayEquiv.symm_apply_apply x)

theorem cayClosed : IsClosed (graphSubmodule _ cayOp : Set (WithLp 2 (L2 × L2))) := by
  have : (graphSubmodule _ cayOp : Set (WithLp 2 (L2 × L2))) =
      Set.range fun x => WithLp.toLp 2 (cayA x, cayB x) :=
    (cayEquiv.surjective.range_comp _).symm.trans (congrArg Set.range (funext fun x =>
      congrArg (fun z => WithLp.toLp 2 (cayA x, z)) (cayOp_equiv x)))
  rw [this]
  refine Function.LeftInverse.isClosed_range
    (f := fun p => (-Complex.I / 2) • (p.snd + Complex.I • p.fst))
    (fun x => ?_) (by fun_prop) (by simp [cayA, cayB]; fun_prop)
  change (-Complex.I / 2) • (Complex.I • (x + shift x) + Complex.I • (x - shift x)) = x
  match_scalars <;> ring_nf
  simp

end OMA.Aux_mo_293890

open OMA.S_mo_293890 OMA.Aux_mo_293890 in
theorem OMA.solution : type_of% @OMA.S_mo_293890.main := by
  refine (and_iff_left_of_imp fun h1 => ?_).mpr ?_
  · refine (and_iff_left_of_imp fun h2 => ?_).mpr ?_
    · refine ⟨?_, ?_⟩
      · intro H _ _ _ dom op hc hs
        refine ⟨fun h t => ?_, fun h => ⟨hs, fun y z hyz => ?_⟩⟩
        · obtain ⟨v, hv, -, he, -⟩ := (h2 H dom op hc h t).1
          exact ⟨v, hv, he⟩
        · have key (c : ℂ) (hc : c * c = -1) (t : H) : ∃ a : dom, op a - c • (a : H) = t := by
            obtain ⟨w, hw, he⟩ := h t
            refine ⟨⟨_, hw⟩ + c • w, ?_⟩
            simp only [← he, map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, smul_add,
              smul_smul, hc]
            module
          obtain ⟨a, h3⟩ := key Complex.I Complex.I_mul_I (z - Complex.I • y)
          obtain ⟨b, h4⟩ := key (-Complex.I) (by simp) (y - a)
          rw [neg_smul, sub_neg_eq_add] at h4
          have h5 := congrArg (inner ℂ (b : H)) h3
          have h6 : inner ℂ (op b + Complex.I • (b : H)) (y - (a : H)) = 0 := by
            simp only [inner_add_left, inner_smul_left, inner_sub_right, inner_smul_right,
              hyz b, hs b a, Complex.conj_I] at h5 ⊢
            linear_combination -h5
          rw [h4, inner_self_eq_zero, sub_eq_zero] at h6
          subst h6
          exact ⟨a.2, sub_left_inj.mp h3⟩
      · have := cayClosed.completeSpace_coe
        have hz (x : L2) : inner ℂ (shift x) (lp.single 2 0 (1 : ℂ)) = 0 :=
          (lp.inner_single_right _ _ _).trans (inner_zero_left _)
        refine ⟨_, cayOp, cayClosed, ?_, fun u v => ?_, fun h => ?_,
          ⟨lp.single 2 0 1, fun v hv h => ?_⟩,
          _, fun s t => ((graphSndCLM _ cayOp).adjoint_inner_right s t).symm⟩
        · rw [Submodule.dense_iff_topologicalClosure_eq_top,
            Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
          intro y hy
          have h : inner ℂ (y - shift y) y = 0 := hy _ ⟨y, rfl⟩
          rw [inner_sub_left, sub_eq_zero] at h
          exact shift_fixed y (eq_of_norm_le_re_inner_eq_norm_sq (𝕜 := ℂ) (shift.norm_map y).le
            (by rw [← h, inner_self_eq_norm_sq]))
        · obtain ⟨x, rfl⟩ := cayEquiv.surjective u
          obtain ⟨y, rfl⟩ := cayEquiv.surjective v
          rw [cayOp_equiv, cayOp_equiv]
          change inner ℂ (cayB x) (cayA y) = inner ℂ (cayA x) (cayB y)
          simp [cayA, cayB]
          ring
        · have hp : IsAdjointPair _ cayOp (lp.single 2 0 1) (-Complex.I • lp.single 2 0 1) :=
              fun v => by
            obtain ⟨x, rfl⟩ := cayEquiv.surjective v
            rw [cayOp_equiv]
            change inner ℂ (cayB x) _ = inner ℂ (cayA x) _
            simp [cayA, cayB, inner_smul_right, inner_sub_left, hz]
            ring
          obtain ⟨he, heq⟩ := h.2 _ _ hp
          have := h.1 ⟨_, he⟩ ⟨_, he⟩
          rw [heq] at this
          norm_num [inner_smul_left, inner_smul_right, lp.inner_single_left, Complex.ext_iff] at this
        · obtain ⟨x, hx⟩ := cayEquiv.surjective (⟨_, hv⟩ + Complex.I • v)
          have ha : cayA x = cayOp v + Complex.I • (v : L2) := congrArg Subtype.val hx
          have : cayB x - Complex.I • cayA x = lp.single 2 0 1 := by
            rw [← cayOp_equiv, hx, ha, ← h, map_add, map_smul, smul_add, smul_smul, Complex.I_mul_I]
            module
          have := congrArg (fun f : L2 => f 0) this
          change Complex.I * (x 0 + 0) - Complex.I * (x 0 - 0) = 1 at this
          simp at this
    · intro H _ _ _ dom op hc hs _ J D Jstar Dstar t
      obtain ⟨v, hv⟩ := (Jstar t).2
      have hvf : (v : H) = J (Jstar t) := congrArg WithLp.fst hv
      have hvs : op v = D (Jstar t) := congrArg WithLp.snd hv
      have hp := (h1 H dom op hc).2.2.1 t
      obtain ⟨hd, hde⟩ := hs.2 (op v) (t - v) (by rw [hvf, hvs]; exact hp.1)
      refine ⟨⟨v, hd, hvf, by rw [hde, add_sub_cancel], fun w hw he => Subtype.ext
        ((hp.2 w fun a => by rw [← he, add_sub_cancel_left]; exact hs.1 a ⟨_, hw⟩).trans
          hvf.symm)⟩, ?_⟩
      have hg : Dstar t = ⟨_, ⟨_, hd⟩, rfl⟩ := ext_inner_left ℂ fun ⟨_, a, rfl⟩ => by
        rw [D.adjoint_inner_right]
        change inner ℂ (op a) t = inner ℂ (a : H) (op v) + inner ℂ (op a) (op ⟨_, hd⟩)
        rw [← hs.1 a v, hde, ← inner_add_right, add_sub_cancel]
      exact (congrArg J hg).trans hvs
  · intro H _ _ _ dom op hc _ J D Jstar Dstar
    refine ⟨LinearMap.mkContinuous_norm_le _ zero_le_one _,
      LinearMap.mkContinuous_norm_le _ zero_le_one _,
      fun t => ⟨fun v => ?_, fun v hv => congrArg J
        (?_ : (⟨_, v, rfl⟩ : graphSubmodule dom op) = Jstar t)⟩,
      fun t v => ?_, fun t z hz => ext_inner_left ℂ fun ⟨_, a, rfl⟩ => by
        rw [D.adjoint_inner_right, J.adjoint_inner_right]
        exact hz a⟩
    · have h : inner ℂ (v : H) (J (Jstar t)) + inner ℂ (op v) (D (Jstar t)) = inner ℂ (v : H) t :=
        J.adjoint_inner_right ⟨_, v, rfl⟩ t
      rw [inner_sub_right, ← h, add_sub_cancel_left]
    · refine ext_inner_left ℂ fun ⟨_, a, rfl⟩ => .trans ?_ (J.adjoint_inner_right _ _).symm
      change inner ℂ (a : H) v + inner ℂ (op a) (op v) = inner ℂ (a : H) t
      rw [hv a, ← inner_add_right, add_sub_cancel]
    · have h : inner ℂ (v : H) (J (Dstar t)) + inner ℂ (op v) (D (Dstar t)) = inner ℂ (op v) t :=
        D.adjoint_inner_right ⟨_, v, rfl⟩ t
      rw [inner_sub_right, ← h, add_sub_cancel_right]
