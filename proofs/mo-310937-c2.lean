import OMAStatements.S_mo_310937_c2
import Mathlib

open OMA.S_mo_310937_c2

namespace OMA.P_mo_310937_c2

/-- The parametrisation `(s, t) ↦ (s, s, t s⁻¹, t)` of the torus. -/
noncomputable def par : Circle × Circle →* (Fin 4 → Circle) where
  toFun x := ![x.1, x.1, x.2 * x.1⁻¹, x.2]
  map_one' := by ext j; fin_cases j <;> simp
  map_mul' x y := by
    funext j
    fin_cases j
    · simp
    · simp
    · simp only [Prod.fst_mul, Prod.snd_mul, mul_inv]
      exact mul_mul_mul_comm _ _ _ _
    · simp

noncomputable def T : Subgroup (Fin 4 → Circle) := par.range

lemma mem_T (k : Fin 4 → Circle) : k ∈ T ↔ k 1 = k 0 ∧ k 2 = k 3 * (k 0)⁻¹ := by
  constructor
  · rintro ⟨x, rfl⟩
    simp [par]
  · rintro ⟨h1, h2⟩
    refine ⟨(k 0, k 3), ?_⟩
    funext j
    fin_cases j
    · simp [par]
    · simp [par, h1]
    · simp [par, h2]
    · simp [par]

lemma par_cont : Continuous par := by
  refine continuous_pi fun j => ?_
  fin_cases j
  · exact continuous_fst
  · exact continuous_fst
  · exact continuous_snd.mul continuous_fst.inv
  · exact continuous_snd

lemma eq_zero_of_exp (a : ℝ) (h : ∀ t : ℝ, Circle.exp (2 * Real.pi * (t * a)) = 1) : a = 0 := by
  by_contra ha
  have h1 := h (1 / (2 * a))
  have e : 2 * Real.pi * (1 / (2 * a) * a) = Real.pi := by field_simp
  rw [e, Circle.ext_iff] at h1
  simp at h1
  norm_num at h1

lemma mem_lie (v : Fin 4 → ℝ) : v ∈ lieAlg T ↔ v 1 = v 0 ∧ v 2 = v 3 - v 0 := by
  have key : v ∈ lieAlg T ↔ ∀ t : ℝ, torusExp (t • v) ∈ T := Iff.rfl
  rw [key]
  constructor
  · intro h
    constructor
    · refine sub_eq_zero.1 (eq_zero_of_exp _ fun t => ?_)
      have := ((mem_T _).1 (h t)).1
      simp only [torusExp, Pi.smul_apply, smul_eq_mul] at this
      rw [mul_sub, mul_sub, Circle.exp_sub, this, div_self']
    · refine sub_eq_zero.1 (eq_zero_of_exp _ fun t => ?_)
      have := ((mem_T _).1 (h t)).2
      simp only [torusExp, Pi.smul_apply, smul_eq_mul] at this
      rw [mul_sub, mul_sub, mul_sub, mul_sub, Circle.exp_sub, Circle.exp_sub, this,
        div_eq_mul_inv (Circle.exp (2 * Real.pi * (t * v 3))), div_self']
  · rintro ⟨h1, h2⟩ t
    rw [mem_T]
    simp only [torusExp, Pi.smul_apply, smul_eq_mul]
    rw [h1, h2]
    refine ⟨rfl, ?_⟩
    rw [mul_sub, mul_sub, Circle.exp_sub, div_eq_mul_inv]

def e1 : lieAlg T := ⟨![1, 1, -1, 0], (mem_lie _).2 (by simp)⟩
def e2 : lieAlg T := ⟨![0, 0, 1, 1], (mem_lie _).2 (by simp)⟩

lemma coord_apply (j : Fin 4) (v : lieAlg T) : coord T j v = v.1 j := rfl

lemma form_eq (φ : lieAlg T →L[ℝ] ℝ) : φ = φ e1 • coord T 0 + φ e2 • coord T 3 := by
  ext v
  have hv : v = v.1 0 • e1 + v.1 3 • e2 := by
    obtain ⟨h1, h2⟩ := (mem_lie _).1 v.2
    apply Subtype.ext
    funext j
    fin_cases j
    · simp [e1, e2]
    · simp [e1, e2, h1]
    · simp [e1, e2, h2]; ring
    · simp [e1, e2]
  conv_lhs => rw [hv]
  simp [coord_apply]
  ring

lemma form_ext {φ ψ : lieAlg T →L[ℝ] ℝ} (h1 : φ e1 = ψ e1) (h2 : φ e2 = ψ e2) : φ = ψ := by
  rw [form_eq φ, form_eq ψ, h1, h2]

noncomputable def p0 : lieAlg T →L[ℝ] ℝ := coord T 0 + coord T 3

lemma mom_apply (z : Fin 4 → ℂ) (v : lieAlg T) :
    momentum T z v = ∑ j, ‖z j‖ ^ 2 * v.1 j := by
  simp [momentum, coord_apply]

lemma level (z : Fin 4 → ℂ) : momentum T z = p0 ↔
    ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1 ∧ ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 = 1 := by
  have a1 : momentum T z e1 = ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 := by
    rw [mom_apply]; simp [Fin.sum_univ_four, e1]; ring
  have a2 : momentum T z e2 = ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 := by
    rw [mom_apply]; simp [Fin.sum_univ_four, e2]
  have b1 : p0 e1 = 1 := by simp [p0, coord_apply, e1]
  have b2 : p0 e2 = 1 := by simp [p0, coord_apply, e2]
  constructor
  · intro h
    rw [← a1, ← a2, h]; exact ⟨b1, b2⟩
  · rintro ⟨h1, h2⟩
    exact form_ext (by rw [a1, b1, h1]) (by rw [a2, b2, h2])

lemma supp {z : Fin 4 → ℂ} (h : momentum T z = p0) :
    (z 0 ≠ 0 ∨ z 1 ≠ 0) ∧ (z 2 ≠ 0 ∨ z 3 ≠ 0) := by
  obtain ⟨h1, h2⟩ := (level z).1 h
  constructor
  · by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at h1
    simp at h1
    nlinarith [sq_nonneg ‖z 2‖]
  · by_contra hc
    push Not at hc
    rw [hc.1, hc.2] at h2
    simp at h2

lemma gen {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : Fin 4 → F) (z w : Fin 4 → ℂ) :
    fderiv ℝ (fun z : Fin 4 → ℂ => ∑ j, ‖z j‖ ^ 2 • c j) z w
      = ∑ j, (2 * inner ℝ (z j) (w j)) • c j := by
  have hj : ∀ j ∈ (Finset.univ : Finset (Fin 4)),
      HasFDerivAt (fun z : Fin 4 → ℂ => ‖z j‖ ^ 2 • c j)
        (((2 • (innerSL ℝ (z j))).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j)).smulRight
            (c j)) z := fun j _ => by
    have h1 : HasFDerivAt (fun z : Fin 4 → ℂ => z j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℂ) j).hasFDerivAt
    have h2 := h1.norm_sq
    exact h2.smul_const (c j)
  rw [(HasFDerivAt.fun_sum hj).fderiv]
  simp
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

lemma mom_deriv (z w : Fin 4 → ℂ) :
    fderiv ℝ (momentum T) z w = ∑ j, (2 * inner ℝ (z j) (w j)) • coord T j :=
  gen (coord T) z w

lemma regular (z : Fin 4 → ℂ) (h : momentum T z = p0) :
    Function.Surjective (fderiv ℝ (momentum T) z) := by
  intro φ
  have hs := supp h
  have gen : ∀ j l : Fin 4, j ≠ l → z j ≠ 0 → z l ≠ 0 → ∀ a b : ℝ,
      φ = a • coord T j + b • coord T l → ∃ w, fderiv ℝ (momentum T) z w = φ := by
    intro j l hjl hj hl a b hab
    refine ⟨Pi.single j ((a / (2 * ‖z j‖ ^ 2) : ℝ) • z j) +
      Pi.single l ((b / (2 * ‖z l‖ ^ 2) : ℝ) • z l), ?_⟩
    have hj' : ‖z j‖ ≠ 0 := norm_ne_zero_iff.2 hj
    have hl' : ‖z l‖ ≠ 0 := norm_ne_zero_iff.2 hl
    rw [mom_deriv, hab, Finset.sum_eq_add j l hjl]
    · congr 1
      · congr 1
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjl, add_zero, inner_smul_right,
          real_inner_self_eq_norm_sq]
        field_simp
      · congr 1
        rw [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hjl.symm, zero_add,
          inner_smul_right, real_inner_self_eq_norm_sq]
        field_simp
    · rintro c - ⟨h1, h2⟩
      simp [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]
    · simp
    · simp
  have c1 : coord T 1 = coord T 0 := form_ext (by simp [coord_apply, e1]) (by simp [coord_apply, e2])
  have c2 : coord T 2 = coord T 3 - coord T 0 :=
    form_ext (by simp [coord_apply, e1]) (by simp [coord_apply, e2])
  have hφ := form_eq φ
  have hφ2 : φ = (φ e1 + φ e2) • coord T 0 + φ e2 • coord T 2 := by
    conv_lhs => rw [hφ]
    rw [c2]; module
  rcases hs with ⟨h0 | h0, h1 | h1⟩
  · exact gen 0 2 (by decide) h0 h1 _ _ hφ2
  · exact gen 0 3 (by decide) h0 h1 _ _ hφ
  · exact gen 1 2 (by decide) h0 h1 _ _ (by rw [c1]; exact hφ2)
  · exact gen 1 3 (by decide) h0 h1 _ _ (by rw [c1]; exact hφ)

lemma free (z : Fin 4 → ℂ) (h : momentum T z = p0) (k : Fin 4 → Circle) (hk : k ∈ T)
    (hz : ∀ j, (k j : ℂ) * z j = z j) : k = 1 := by
  have one : ∀ j, z j ≠ 0 → k j = 1 := fun j hj => by
    apply Circle.ext
    have := hz j
    simpa using mul_right_cancel₀ hj (this.trans (one_mul _).symm)
  obtain ⟨h1, h2⟩ := (mem_T k).1 hk
  obtain ⟨s1, s2⟩ := supp h
  have k0 : k 0 = 1 := by
    rcases s1 with s | s
    · exact one 0 s
    · rw [← h1]; exact one 1 s
  have k3 : k 3 = 1 := by
    rcases s2 with s | s
    · have := one 2 s
      rw [h2, k0] at this
      simpa using this
    · exact one 3 s
  funext j
  fin_cases j
  · exact k0
  · exact h1.trans k0
  · change k 2 = 1
    rw [h2, k0, k3]; simp
  · exact k3

lemma compact : IsCompact {z | momentum T z = p0} := by
  have e : {z | momentum T z = p0} = {z : Fin 4 → ℂ |
      ‖z 0‖ ^ 2 + ‖z 1‖ ^ 2 - ‖z 2‖ ^ 2 = 1 ∧ ‖z 2‖ ^ 2 + ‖z 3‖ ^ 2 = 1} := by
    ext z; exact level z
  rw [e]
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_eq (by fun_prop) (by fun_prop)).inter
      (isClosed_eq (by fun_prop) (by fun_prop))
  · refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℂ)) (r := 2)).subset ?_
    rintro z ⟨h1, h2⟩
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro j
    refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have := sq_nonneg ‖z 0‖
    have := sq_nonneg ‖z 1‖
    have := sq_nonneg ‖z 2‖
    have := sq_nonneg ‖z 3‖
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> nlinarith

lemma toric : IsToricManifold T p0 where
  closed := by
    have : (T : Set (Fin 4 → Circle)) = Set.range par := MonoidHom.coe_range par
    rw [this]
    exact (isCompact_range par_cont).isClosed
  connected := by
    have : (T : Set (Fin 4 → Circle)) = Set.range par := MonoidHom.coe_range par
    rw [this]
    have : ConnectedSpace Circle := by
      have h : Function.Surjective Circle.exp := fun z => ⟨_, Circle.exp_arg z⟩
      exact h.connectedSpace Circle.exp.continuous
    exact isConnected_range par_cont
  regular := regular
  free := free
  nonempty := ⟨![1, 0, 0, 1], (level _).2 (by simp)⟩
  compact := compact

open Polynomial in
/-- Restriction to the line `(x, x, -x, 0)`. -/
noncomputable def res : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] ℂ[X] :=
  MvPolynomial.aeval ![X, X, -X, 0]

lemma res_I (f : MvPolynomial (Fin 4) ℂ) (hf : f ∈ idealI T) : res f = 0 := by
  apply Polynomial.funext
  intro c
  have h1 : (Polynomial.aeval c) (res f) = MvPolynomial.aeval ![c, c, -c, 0] f := by
    rw [res, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext j
    fin_cases j <;> simp
  rw [Polynomial.coe_aeval_eq_eval] at h1
  rw [h1, Polynomial.eval_zero]
  refine MvPolynomial.mem_vanishingIdeal_iff.1 hf _ ?_
  have : (![c, c, -c, 0] : Fin 4 → ℂ) = c • (fun j => ((e1.1 j : ℝ) : ℂ)) := by
    funext j
    fin_cases j <;> simp [e1]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e1.1, e1.2, rfl⟩)

lemma res_J (r : ℝ) (hr : 0 < r) : idealJPoly T p0 r ≤ RingHom.ker res := by
  refine Ideal.span_le.2 ?_
  rintro f ⟨m, hm, hp, rfl⟩
  obtain ⟨h1, h2⟩ := (mem_lie _).1 hm
  have hp' : r ≤ (m 0 : ℝ) + m 3 := hp
  have h3 : m 3 ≠ 0 := by
    intro h
    rw [h] at h2 hp'
    have := (m 2).cast_nonneg (α := ℝ)
    simp at h2 hp'
    rw [h2.2] at hp'
    simp at hp'
    linarith
  change res _ = 0
  rw [res, MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Fin.prod_univ_four]
  simp [h3]

/-! ### Finiteness for the Laurent reading -/

/-- Farkas' lemma for finitely many linear forms. -/
lemma farkas {E ι : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq ι] (s : Finset ι) :
    ∀ (a : ι → E →ₗ[ℝ] ℝ) (b : E →ₗ[ℝ] ℝ),
      (∀ v, (∀ i ∈ s, a i v ≤ 0) → b v ≤ 0) →
        ∃ c : ι → ℝ, (∀ i, 0 ≤ c i) ∧ ∀ v, b v = ∑ i ∈ s, c i * a i v := by
  induction s using Finset.induction_on with
  | empty =>
    intro a b h
    refine ⟨0, fun _ => le_rfl, fun v => ?_⟩
    have h1 := h v (by simp)
    have h2 := h (-v) (by simp)
    rw [map_neg] at h2
    simp; linarith
  | insert k s hk ih =>
    intro a b h
    by_cases hb : ∀ v, (∀ i ∈ s, a i v ≤ 0) → b v ≤ 0
    · obtain ⟨c, hc, e⟩ := ih a b hb
      refine ⟨fun i => if i = k then 0 else c i, fun i => ?_, fun v => ?_⟩
      · dsimp only; split_ifs
        · exact le_rfl
        · exact hc i
      · rw [Finset.sum_insert hk, e v]
        simp only [if_true, zero_mul, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [if_neg (ne_of_mem_of_not_mem hi hk)]
    · push Not at hb
      obtain ⟨v, hv, hbv⟩ := hb
      have hkv : 0 < a k v := by
        by_contra hc
        push Not at hc
        have := h v (fun i hi => by
          rcases Finset.mem_insert.1 hi with rfl | hi
          · exact hc
          · exact hv i hi)
        linarith
      obtain ⟨c, hc, e⟩ := ih (fun i => a i - (a i v / a k v) • a k) (b - (b v / a k v) • a k)
        (fun w hw => by
          have := h (w - (a k w / a k v) • v) (fun i hi => by
            rcases Finset.mem_insert.1 hi with rfl | hi
            · simp [hkv.ne']
            · have := hw i hi
              simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub,
                map_smul] at this ⊢
              have e : a k w / a k v * a i v = a i v / a k v * a k w := by ring
              rw [e]; exact this)
          simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, map_sub,
            map_smul] at this ⊢
          have e : a k w / a k v * b v = b v / a k v * a k w := by ring
          rw [← e]; exact this)
      have hle : ∑ i ∈ s, c i * a i v ≤ 0 :=
        Finset.sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hc i) (hv i hi)
      refine ⟨fun i => if i = k then (b v - ∑ i ∈ s, c i * a i v) / a k v else c i,
        fun i => ?_, fun w => ?_⟩
      · dsimp only; split_ifs
        · exact div_nonneg (by linarith) hkv.le
        · exact hc i
      · rw [Finset.sum_insert hk]
        have e1 : ∑ i ∈ s, (if i = k then (b v - ∑ i ∈ s, c i * a i v) / a k v else c i) * a i w
            = ∑ i ∈ s, c i * a i w :=
          Finset.sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_of_not_mem hi hk)]
        have e2 := e w
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_sub,
          Finset.sum_sub_distrib] at e2
        have e3 : ∑ i ∈ s, c i * (a i v / a k v * a k w)
            = (∑ i ∈ s, c i * a i v) / a k v * a k w := by
          rw [Finset.sum_div, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e1]
        simp only [if_true]
        rw [e3] at e2
        have : b w = b v / a k v * a k w + ∑ i ∈ s, c i * a i w
          - (∑ i ∈ s, c i * a i v) / a k v * a k w := by linarith
        rw [this]; ring

section general

variable {n : ℕ} (K : Subgroup (Fin n → Circle))

lemma exp_add (v w : Fin n → ℝ) : torusExp (v + w) = torusExp v * torusExp w := by
  funext j; simp [torusExp, mul_add, Circle.exp_add]

lemma exp_int (m : Fin n → ℤ) : torusExp (fun j => (m j : ℝ)) = 1 := by
  funext j
  simp only [torusExp, Pi.one_apply]
  rw [Circle.exp_eq_one]
  exact ⟨m j, by ring⟩

/-- The preimage of `K` under `exp`. -/
def pre : AddSubgroup (Fin n → ℝ) where
  carrier := {v | torusExp v ∈ K}
  zero_mem' := by
    have : torusExp (0 : Fin n → ℝ) = 1 := by ext j; simp [torusExp]
    change torusExp _ ∈ K
    rw [this]; exact K.one_mem
  add_mem' := fun {v w} hv hw => by
    change torusExp _ ∈ K
    rw [exp_add]; exact K.mul_mem hv hw
  neg_mem' := fun {v} hv => by
    change torusExp _ ∈ K
    have : torusExp (-v) = (torusExp v)⁻¹ := by funext j; simp [torusExp, Circle.exp_neg]
    rw [this]; exact K.inv_mem hv

lemma pre_closed (hK : IsClosed (K : Set (Fin n → Circle))) :
    IsClosed (pre K : Set (Fin n → ℝ)) := by
  have hc : Continuous (torusExp : (Fin n → ℝ) → (Fin n → Circle)) :=
    continuous_pi fun j => Circle.exp.continuous.comp (by fun_prop)
  exact hK.preimage hc

end general

/-- A closed subgroup `H` of a finite-dimensional space is, near `0`, inside its largest
subspace `V`. -/
lemma near_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (H : AddSubgroup E) (hH : IsClosed (H : Set E)) (V : Submodule ℝ E)
    (hV : ∀ v, v ∈ V ↔ ∀ t : ℝ, t • v ∈ H) :
    ∃ δ > 0, ∀ h ∈ H, ‖h‖ < δ → h ∈ V := by
  by_contra hcon
  push Not at hcon
  have hVH : ∀ v ∈ V, v ∈ H := fun v hv => by simpa using (hV v).1 hv 1
  have key : ∀ k : ℕ, ∃ w ∈ H, w ∈ Vᗮ ∧ w ≠ 0 ∧ ‖w‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨h, hh, hlt, hn⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨h - V.starProjection h, H.sub_mem hh (hVH _ (V.starProjection_apply_mem h)),
      V.sub_starProjection_mem_orthogonal h, fun e => hn ?_, lt_of_le_of_lt ?_ hlt⟩
    · rw [sub_eq_zero.1 e]; exact V.starProjection_apply_mem h
    · rw [← V.starProjection_orthogonal_val]
      exact Vᗮ.norm_starProjection_apply_le h
  choose w hwH hwV hw0 hwn using key
  have hpos : ∀ k, 0 < ‖w k‖ := fun k => norm_pos_iff.2 (hw0 k)
  obtain ⟨x, hx, φ, hφ, hlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq
    (x := fun k => ‖w k‖⁻¹ • w k) (fun k => by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos k).ne'])
  have hn0 : Filter.Tendsto (fun k => ‖w k‖) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun k => (hwn k).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hxV : x ∈ V := by
    rw [hV]
    intro t
    have h1 : Filter.Tendsto (fun k => ((⌊t / ‖w (φ k)‖⌋ : ℤ) : ℝ) * ‖w (φ k)‖)
        Filter.atTop (nhds t) := by
      rw [← tendsto_sub_nhds_zero_iff]
      refine squeeze_zero_norm (fun k => ?_) (hn0.comp hφ.tendsto_atTop)
      have hp := hpos (φ k)
      have a1 := Int.floor_le (t / ‖w (φ k)‖)
      have a2 := Int.lt_floor_add_one (t / ‖w (φ k)‖)
      rw [le_div_iff₀ hp] at a1
      rw [div_lt_iff₀ hp] at a2
      rw [Real.norm_eq_abs, abs_le]
      simp only [Function.comp]
      constructor <;> nlinarith
    refine hH.mem_of_tendsto (h1.smul hlim) (Filter.Eventually.of_forall fun k => ?_)
    simp only [Function.comp]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hpos _).ne', mul_one, Int.cast_smul_eq_zsmul]
    exact H.zsmul_mem (hwH _) _
  have hxO : x ∈ Vᗮ := (Submodule.isClosed_orthogonal V).mem_of_tendsto hlim
    (Filter.Eventually.of_forall fun k => Vᗮ.smul_mem _ (hwV _))
  have : x = 0 := by
    have := Submodule.inner_right_of_mem_orthogonal hxV hxO
    exact inner_self_eq_zero.1 this
  rw [this] at hx
  simp at hx

section general

variable {n : ℕ} (K : Subgroup (Fin n → Circle))

lemma near_zero_lie (hK : IsClosed (K : Set (Fin n → Circle))) :
    ∃ δ > 0, ∀ h ∈ pre K, ‖h‖ < δ → h ∈ lieAlg K := by
  let e := EuclideanSpace.equiv (Fin n) ℝ
  obtain ⟨δ, hδ, hn⟩ := near_zero ((pre K).comap (e : EuclideanSpace ℝ (Fin n) →+ (Fin n → ℝ)))
    ((pre_closed K hK).preimage e.continuous)
    ((lieAlg K).comap (e : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (Fin n → ℝ))) (fun v => Iff.rfl)
  obtain ⟨δ', hδ', hc⟩ := Metric.continuous_iff.1 e.symm.continuous 0 δ hδ
  refine ⟨δ', hδ', fun h hh hl => ?_⟩
  have h1 := hc h (by simpa using hl)
  rw [map_zero, dist_zero_right] at h1
  have h2 := hn (e.symm h) (by
    change e (e.symm h) ∈ pre K
    rw [e.apply_symm_apply]; exact hh) h1
  have h3 : e (e.symm h) ∈ lieAlg K := h2
  rwa [e.apply_symm_apply] at h3

/-- The lattice vectors of `Lie(K)` approximate large multiples of any vector of `Lie(K)`. -/
lemma recur (hK : IsClosed (K : Set (Fin n → Circle))) (v : Fin n → ℝ) (hv : v ∈ lieAlg K)
    (δ : ℝ) (hδ : 0 < δ) (N : ℕ) :
    ∃ (k : ℕ) (m : Fin n → ℤ), N ≤ k ∧ (fun j => (m j : ℝ)) ∈ lieAlg K ∧
      ‖(k : ℝ) • v - (fun j => (m j : ℝ))‖ < δ := by
  obtain ⟨δ', hδ', hnear⟩ := near_zero_lie K hK
  let f : ℕ → (Fin n → ℝ) := fun i j => Int.fract ((i : ℝ) * v j)
  obtain ⟨x, -, φ, hφ, hlim⟩ := (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).tendsto_subseq
    (x := f) (fun i => ⟨fun j => Int.fract_nonneg _, fun j => (Int.fract_lt_one _).le⟩)
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff'] at hc
  obtain ⟨i, hi⟩ := hc (min δ δ') (lt_min hδ hδ')
  have hlt := hi (i + N + φ i) (by omega)
  have hge : i + N + φ i ≤ φ (i + N + φ i) := hφ.id_le _
  set a := φ (i + N + φ i)
  set b := φ i
  rw [dist_eq_norm] at hlt
  let m : Fin n → ℤ := fun j => ⌊(a : ℝ) * v j⌋ - ⌊(b : ℝ) * v j⌋
  have e : ((a - b : ℕ) : ℝ) • v - (fun j => (m j : ℝ)) = f a - f b := by
    funext j
    simp only [f, m, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.fract, Int.cast_sub]
    rw [Nat.cast_sub (by omega)]; ring
  have hlt' : ‖((a - b : ℕ) : ℝ) • v - (fun j => (m j : ℝ))‖ < min δ δ' := by rw [e]; exact hlt
  have hm : (fun j => (m j : ℝ)) ∈ pre K := by
    change torusExp _ ∈ K
    rw [exp_int]; exact K.one_mem
  have hmem := hnear _ ((pre K).sub_mem (hv ((a - b : ℕ) : ℝ)) hm)
    (hlt'.trans_le (min_le_right _ _))
  refine ⟨a - b, m, by omega, ?_, hlt'.trans_le (min_le_left _ _)⟩
  have := (lieAlg K).sub_mem ((lieAlg K).smul_mem ((a - b : ℕ) : ℝ) hv) hmem
  simpa using this

/-- If `v ∈ Lie(K)` has `v_j ≤ 0` on `Z` and `p(v) > 0`, some lattice vector has `m_j ≤ 0` on `Z`
and `p(m) ≥ r`. -/
lemma lattice (hK : IsClosed (K : Set (Fin n → Circle))) (p : lieAlg K →L[ℝ] ℝ) (r : ℝ)
    (Z : Finset (Fin n)) (v : lieAlg K) (hZ : ∀ j ∈ Z, v.1 j ≤ 0) (hp : 0 < p v) :
    ∃ (m : Fin n → ℤ) (hm : (fun j => (m j : ℝ)) ∈ lieAlg K), r ≤ p ⟨_, hm⟩ ∧
      ∀ j ∈ Z, m j ≤ 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((r + ‖p‖) / p v)
  obtain ⟨k, m, hk, hm, hlt⟩ := recur K hK v.1 v.2 1 one_pos N
  refine ⟨m, hm, ?_, fun j hj => ?_⟩
  · have e : p ⟨_, hm⟩ = k * p v - p ((k : ℝ) • v - ⟨_, hm⟩) := by
      rw [map_sub, map_smul, smul_eq_mul]; ring
    have h1 : ‖((k : ℝ) • v - ⟨_, hm⟩ : lieAlg K)‖ ≤ 1 := hlt.le
    have h2 := (le_abs_self _).trans (p.le_opNorm ((k : ℝ) • v - ⟨_, hm⟩))
    have h3 : ‖p‖ * ‖((k : ℝ) • v - ⟨_, hm⟩ : lieAlg K)‖ ≤ ‖p‖ :=
      mul_le_of_le_one_right (norm_nonneg p) h1
    have h4 : (N : ℝ) ≤ k := by exact_mod_cast hk
    rw [div_lt_iff₀ hp] at hN
    rw [e]
    nlinarith
  · have h1 := (norm_le_pi_norm _ j).trans_lt hlt
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h1
    have h2 := (abs_lt.1 h1).1
    have h3 : (k : ℝ) * v.1 j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos k.cast_nonneg (hZ j hj)
    have h4 : (m j : ℝ) < 1 := by linarith
    have : m j < 1 := by exact_mod_cast h4
    omega

lemma mom_apply' (z : Fin n → ℂ) (v : lieAlg K) :
    momentum K z v = ∑ j, ‖z j‖ ^ 2 * v.1 j := by
  have : ∀ j, coord K j v = v.1 j := fun _ => rfl
  simp [momentum, this]

/-- Where the action is free, a vector of `Lie(K)` that vanishes on the support is zero. -/
lemma free_zero {p : lieAlg K →L[ℝ] ℝ} (h : IsToricManifold K p) (z : Fin n → ℂ)
    (hz : momentum K z = p) (v : Fin n → ℝ) (hv : v ∈ lieAlg K) (h0 : ∀ j, z j ≠ 0 → v j = 0) :
    v = 0 := by
  funext j
  refine eq_zero_of_exp _ fun t => ?_
  have := h.free z hz _ (hv t) (fun j => by
    by_cases hj : z j = 0
    · simp [hj]
    · simp [torusExp, h0 j hj])
  exact congrFun this j

/-- The monomial `u^{m⁺}` lies in the ideal. -/
lemma mono_mem (p : lieAlg K →L[ℝ] ℝ) (r : ℝ) (m : Fin n → ℤ)
    (hm : (fun j => (m j : ℝ)) ∈ lieAlg K) (hr : r ≤ p ⟨_, hm⟩) :
    ∏ j, (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) ^ (m j).toNat ∈ idealJ K p r := by
  let _ : Algebra (MvPolynomial (Fin n) ℂ) (AddMonoidAlgebra ℂ (Fin n → ℤ)) :=
    (toLaurent n).toRingHom.toAlgebra
  have hp : ∀ a : Fin n → ℕ, toLaurent n (∏ j, (MvPolynomial.X j) ^ (a j))
      = AddMonoidAlgebra.single (fun j => (a j : ℤ)) 1 := by
    intro a
    have h1 : ∀ s : Finset (Fin n), ∏ j ∈ s, (AddMonoidAlgebra.single (Pi.single j (1 : ℤ)) (1 : ℂ)
        : AddMonoidAlgebra ℂ (Fin n → ℤ)) ^ (a j)
        = AddMonoidAlgebra.single (∑ j ∈ s, a j • (Pi.single j (1 : ℤ) : Fin n → ℤ)) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [AddMonoidAlgebra.one_def]
      | insert k s hk ih =>
        rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, AddMonoidAlgebra.single_pow,
          AddMonoidAlgebra.single_mul_single, one_pow, one_mul]
    rw [map_prod]
    simp only [map_pow, toLaurent, MvPolynomial.aeval_X]
    rw [h1]
    congr 1
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have e : toLaurent n (∏ j, (MvPolynomial.X j) ^ (m j).toNat)
      = toLaurent n (∏ j, (MvPolynomial.X j) ^ (-m j).toNat) * AddMonoidAlgebra.single m 1 := by
    rw [hp, hp, AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    funext j
    simp only [Pi.add_apply]
    omega
  change toLaurent n _ ∈ Submodule.span (MvPolynomial (Fin n) ℂ) _
  rw [e]
  exact Submodule.smul_mem _ (∏ j, (MvPolynomial.X j) ^ (-m j).toNat)
    (Submodule.subset_span ⟨m, hm, hr, rfl⟩)

/-- Real and imaginary parts of points of `Lie(K) ⊗ ℂ`. -/
lemma re_im (w : Fin n → ℂ)
    (hw : w ∈ Submodule.span ℂ {w : Fin n → ℂ | ∃ v ∈ lieAlg K, w = fun j => (v j : ℂ)}) :
    (fun j => (w j).re) ∈ lieAlg K ∧ (fun j => (w j).im) ∈ lieAlg K := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    simp only [Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨hv, (lieAlg K).zero_mem⟩
  | zero => exact ⟨(lieAlg K).zero_mem, (lieAlg K).zero_mem⟩
  | add x y _ _ hx hy =>
    exact ⟨(lieAlg K).add_mem hx.1 hy.1, (lieAlg K).add_mem hx.2 hy.2⟩
  | smul c x _ hx =>
    constructor
    · have := (lieAlg K).sub_mem ((lieAlg K).smul_mem c.re hx.1) ((lieAlg K).smul_mem c.im hx.2)
      exact this
    · have := (lieAlg K).add_mem ((lieAlg K).smul_mem c.re hx.2) ((lieAlg K).smul_mem c.im hx.1)
      exact this

/-- The only possible common zero is the origin. -/
lemma zero_only {p : lieAlg K →L[ℝ] ℝ} (h : IsToricManifold K p) (r : ℝ) (w : Fin n → ℂ)
    (hw : w ∈ MvPolynomial.zeroLocus ℂ (idealI K ⊔ idealJ K p r)) : w = 0 := by
  classical
  have hI : w ∈ (Submodule.span ℂ {w : Fin n → ℂ | ∃ v ∈ lieAlg K, w = fun j => (v j : ℂ)}) := by
    set L := Submodule.span ℂ {w : Fin n → ℂ | ∃ v ∈ lieAlg K, w = fun j => (v j : ℂ)} with hL
    by_contra hn
    obtain ⟨φ, hφ, hφ0⟩ := Submodule.exists_le_ker_of_notMem hn
    let q : MvPolynomial (Fin n) ℂ :=
      ∑ j, MvPolynomial.C (φ (Pi.single j 1)) * MvPolynomial.X j
    have hq : ∀ x, MvPolynomial.aeval x q = φ x := by
      intro x
      rw [LinearMap.pi_apply_eq_sum_univ φ x]
      simp only [q, map_sum, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (Pi.single j 1 : Fin n → ℂ) = fun i => if j = i then 1 else 0 := by
        funext i; simp [Pi.single_apply, eq_comm]
      rw [this, smul_eq_mul, mul_comm]
      rfl
    have h0 : q ∈ idealI K := by
      rw [idealI, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      rw [hq]; exact hφ0 hx
    have := MvPolynomial.mem_zeroLocus_iff.1 hw _ (Ideal.mem_sup_left h0)
    rw [hq] at this
    exact hφ this
  obtain ⟨h1, h2⟩ := re_im K w hI
  let Z : Finset (Fin n) := Finset.univ.filter fun j => w j = 0
  have hF : ∀ v : lieAlg K, (∀ j ∈ Z, v.1 j ≤ 0) → p v ≤ 0 := by
    intro v hv
    by_contra hp
    push Not at hp
    obtain ⟨m, hm, hr, hZ⟩ := lattice K h.closed p r Z v hv hp
    have := MvPolynomial.mem_zeroLocus_iff.1 hw _
      (Ideal.mem_sup_right (mono_mem K p r m hm hr))
    rw [map_prod, Finset.prod_eq_zero_iff] at this
    obtain ⟨j, -, hj⟩ := this
    rw [map_pow, MvPolynomial.aeval_X] at hj
    have hj0 : w j = 0 := eq_zero_of_pow_eq_zero hj
    have := hZ j (by simp [Z, hj0])
    rw [Int.toNat_of_nonpos this, pow_zero] at hj
    exact one_ne_zero hj
  obtain ⟨c, hc, e⟩ := farkas Z (fun j => (coord K j).toLinearMap) p.toLinearMap hF
  let z : Fin n → ℂ := fun j => if w j = 0 then ((Real.sqrt (c j) : ℝ) : ℂ) else 0
  have hz : momentum K z = p := by
    ext v
    rw [mom_apply']
    refine Eq.trans ?_ (e v).symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : w j = 0
    · simp only [z, hj, if_true, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Real.sq_sqrt (hc j)]
      rfl
    · simp [z, hj]
  have hs : ∀ j, z j ≠ 0 → w j = 0 := fun j hj => by
    by_contra hne
    exact hj (by simp [z, hne])
  have r0 := free_zero K h z hz _ h1 (fun j hj => by simp [hs j hj])
  have i0 := free_zero K h z hz _ h2 (fun j hj => by simp [hs j hj])
  funext j
  exact Complex.ext (congrFun r0 j) (congrFun i0 j)

/-- An ideal whose only possible zero is the origin has finite codimension. -/
lemma finite_of_zero (I : Ideal (MvPolynomial (Fin n) ℂ))
    (h : ∀ w ∈ MvPolynomial.zeroLocus ℂ I, w = 0) :
    Module.Finite ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
  have hint : ∀ j, IsIntegral ℂ (Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X j)) := by
    intro j
    have : (MvPolynomial.X j : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ) I,
        MvPolynomial.mem_vanishingIdeal_iff]
      intro w hw
      rw [h w hw]; simp
    obtain ⟨N, hN⟩ := this
    refine IsIntegral.of_pow (n := N + 1) (Nat.succ_pos _) ?_
    rw [← map_pow, pow_succ]
    have : Ideal.Quotient.mkₐ ℂ I (MvPolynomial.X j ^ N * MvPolynomial.X j) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (I.mul_mem_right _ hN)
    rw [this]; exact isIntegral_zero
  have : Algebra.IsIntegral ℂ (MvPolynomial (Fin n) ℂ ⧸ I) := by
    refine ⟨fun x => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    induction f using MvPolynomial.induction_on with
    | C a => exact isIntegral_algebraMap (R := ℂ) (x := a)
    | add f g hf hg => rw [map_add]; exact hf.add hg
    | mul_X f j hf => rw [map_mul]; exact hf.mul (hint j)
  exact Algebra.IsIntegral.finite

end general

end OMA.P_mo_310937_c2

open OMA.P_mo_310937_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_310937_c2.main := by
  refine ⟨fun n K p h r => finite_of_zero _ fun w hw => zero_only K h r w hw,
    4, T, p0, toric, 1, one_pos, fun hf => ?_⟩
  have hle : idealI T ⊔ idealJPoly T p0 1 ≤ RingHom.ker res :=
    sup_le (fun f hf => res_I f hf) (res_J 1 one_pos)
  let q := Ideal.Quotient.liftₐ (idealI T ⊔ idealJPoly T p0 1) res (fun a ha => hle ha)
  have hs : Function.Surjective q := by
    intro g
    refine ⟨Ideal.Quotient.mk _ (Polynomial.aeval (MvPolynomial.X 0) g), ?_⟩
    change res _ = g
    rw [← AlgHom.comp_apply]
    have : res.comp (Polynomial.aeval (MvPolynomial.X 0)) = AlgHom.id ℂ _ := by
      ext; simp [res]
    rw [this]; rfl
  have := Module.Finite.of_surjective q.toLinearMap hs
  exact Polynomial.not_finite this
