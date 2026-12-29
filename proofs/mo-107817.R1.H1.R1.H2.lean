import OMAReductions.R_mo_107817_R1_H1_R1

-- Step mo-107817.R1.H1.R1.H2: hypothesis H2 of reduction mo-107817.R1.H1.R1
-- Credit: @chrisneeley

namespace OMA.P_mo_107817_R1_H1_R1_H2

open OMA.R_mo_107817_R1
open scoped RealInnerProductSpace

/-- At most n elements generate the image of ρ. -/
def Gen {A V : Type} [CommGroup A] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (n : ℕ) : Prop :=
  ∃ s : Finset A, s.card ≤ n ∧ ∀ a : A, ∃ b ∈ Subgroup.closure (s : Set A), ρ b = ρ a

section
variable {A V : Type} [CommGroup A]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

noncomputable def op (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) : V →ₗ[ℝ] V := (ρ a).toLinearMap

@[simp] lemma op_apply (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (v : V) : op ρ a v = ρ a v := rfl

lemma comm_act (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a b : A) (v : V) : ρ a (ρ b v) = ρ b (ρ a v) := by
  rw [← act_mul, ← act_mul, mul_comm]

lemma act_inv_act (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (v : V) : ρ a⁻¹ (ρ a v) = v := by
  rw [← act_mul, inv_mul_cancel, act_one]

lemma act_act_inv (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (v : V) : ρ a (ρ a⁻¹ v) = v := by
  rw [← act_mul, mul_inv_cancel, act_one]

lemma inner_act (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (x y : V) : ⟪ρ a x, y⟫ = ⟪x, ρ a⁻¹ y⟫ := by
  have h := (ρ a).inner_map_map x (ρ a⁻¹ y)
  rwa [act_act_inv] at h

noncomputable def sym (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) : V →ₗ[ℝ] V := op ρ a + op ρ a⁻¹
noncomputable def skw (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) : V →ₗ[ℝ] V := op ρ a - op ρ a⁻¹

lemma sym_apply (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (v : V) : sym ρ a v = ρ a v + ρ a⁻¹ v := rfl
lemma skw_apply (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (v : V) : skw ρ a v = ρ a v - ρ a⁻¹ v := rfl

lemma sym_isSym (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) : (sym ρ a).IsSymmetric := by
  intro x y
  simp only [sym_apply, inner_add_left, inner_add_right, inner_act, inv_inv]
  ring

lemma skw_inner (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a : A) (x y : V) : ⟪skw ρ a x, y⟫ = -⟪x, skw ρ a y⟫ := by
  simp only [skw_apply, inner_sub_left, inner_sub_right, inner_act, inv_inv]
  ring

lemma skw_comm (ρ : A →* (V ≃ₗᵢ[ℝ] V)) (a b : A) (v : V) : skw ρ a (ρ b v) = ρ b (skw ρ a v) := by
  simp only [skw_apply, map_sub, comm_act ρ a b, comm_act ρ a⁻¹ b]

lemma scalar_of_sym [FiniteDimensional ℝ V] (ρ : A →* (V ≃ₗᵢ[ℝ] V)) [Nontrivial V]
    (irr : ∀ W : Submodule ℝ V, (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤)
    (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (hc : ∀ a v, T (ρ a v) = ρ a (T v)) :
    ∃ c : ℝ, ∀ v, T v = c • v := by
  have hn : 0 < Module.finrank ℝ V := Module.finrank_pos
  let i : Fin (Module.finrank ℝ V) := ⟨0, hn⟩
  let c := hT.eigenvalues rfl i
  refine ⟨c, ?_⟩
  have hinv : ∀ a, ∀ w ∈ Module.End.eigenspace T c, ρ a w ∈ Module.End.eigenspace T c := by
    intro a w hw
    rw [Module.End.mem_eigenspace_iff] at hw ⊢
    rw [hc, hw, map_smul]
  rcases irr _ hinv with h | h
  · exfalso
    have he := hT.hasEigenvector_eigenvectorBasis rfl i
    have hm : hT.eigenvectorBasis rfl i ∈ Module.End.eigenspace T c := he.1
    rw [h, Submodule.mem_bot] at hm
    exact he.2 hm
  · intro v
    have : v ∈ Module.End.eigenspace T c := by rw [h]; exact Submodule.mem_top
    exact Module.End.mem_eigenspace_iff.mp this

lemma gen_of_cyclic [Finite A] {R : Type} [CommRing R] [IsDomain R] (ρ : A →* (V ≃ₗᵢ[ℝ] V))
    (f : A →* R) (hf : ∀ a b, f a = f b → ρ a = ρ b) {n : ℕ} (hn : 1 ≤ n) : Gen ρ n := by
  classical
  let q := QuotientGroup.mk' f.ker
  let g : A ⧸ f.ker →* R := QuotientGroup.lift f.ker f le_rfl
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_one]
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective f.ker x
    exact (QuotientGroup.eq_one_iff a).mpr hx
  have : IsCyclic (A ⧸ f.ker) := isCyclic_of_injective_ringHom g hg
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := A ⧸ f.ker)
  obtain ⟨b0, rfl⟩ := QuotientGroup.mk'_surjective f.ker x
  refine ⟨{b0}, by simpa using hn, fun a => ?_⟩
  obtain ⟨k, hk'⟩ := Subgroup.mem_zpowers_iff.mp (hx (q a))
  refine ⟨b0 ^ k, Subgroup.zpow_mem _ (Subgroup.subset_closure (by simp)) k, ?_⟩
  apply hf
  rw [← map_zpow] at hk'
  exact congrArg g hk'

lemma irreducible [Finite A] [FiniteDimensional ℝ V] (ρ : A →* (V ≃ₗᵢ[ℝ] V)) [Nontrivial V]
    (irr : ∀ W : Submodule ℝ V, (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤) :
    Gen ρ (Module.finrank ℝ V) := by
  classical
  obtain ⟨v0, hv0⟩ := exists_ne (0 : V)
  have hn : 1 ≤ Module.finrank ℝ V := Module.finrank_pos
  have hS : ∀ a, ∃ c : ℝ, ∀ v, sym ρ a v = c • v := fun a =>
    scalar_of_sym ρ irr (sym ρ a) (sym_isSym ρ a) (fun b v => by
      simp only [sym_apply, map_add, comm_act ρ a b, comm_act ρ a⁻¹ b])
  choose c hc using hS
  -- 2 ρ a = c a + skw a
  have hsplit : ∀ a v, (2 : ℝ) • ρ a v = c a • v + skw ρ a v := by
    intro a v
    rw [← hc, sym_apply, skw_apply, two_smul]
    abel
  by_cases hz : ∀ a v, skw ρ a v = 0
  · have hsc : ∀ a v, ρ a v = (c a / 2) • v := by
      intro a v
      have := hsplit a v
      rw [hz, add_zero] at this
      rw [div_eq_inv_mul, mul_smul, ← this, smul_smul]
      norm_num
    have uniq : ∀ x y : ℝ, x • v0 = y • v0 → x = y := fun x y h => smul_left_injective ℝ hv0 h
    let f : A →* ℝ :=
      { toFun := fun a => c a / 2
        map_one' := uniq _ _ (by rw [← hsc, act_one, one_smul])
        map_mul' := fun a b => uniq _ _ (by rw [← hsc, act_mul, hsc b, hsc a, mul_smul]) }
    refine gen_of_cyclic ρ f (fun a b h => ?_) hn
    change c a / 2 = c b / 2 at h
    ext v
    rw [hsc a, hsc b, h]
  push Not at hz
  obtain ⟨g, w0, hw0⟩ := hz
  let T := skw ρ g
  let l : ℝ := c g ^ 2 - 4
  have hT2 : ∀ v, T (T v) = l • v := by
    intro v
    have e1 : T (T v) = sym ρ g (sym ρ g v) - (4 : ℝ) • v := by
      change skw ρ g (skw ρ g v) = _
      simp only [skw_apply, sym_apply, map_sub, map_add, act_inv_act, act_act_inv]
      module
    rw [e1, hc, hc, smul_smul, ← sub_smul]
    simp [l, sq]
  have hl : l < 0 := by
    have h1 : ⟪T w0, T w0⟫ = -l * ⟪w0, w0⟫ := by
      rw [skw_inner, show skw ρ g (T w0) = l • w0 from hT2 w0, inner_smul_right]
      ring
    have hpos : 0 < ⟪T w0, T w0⟫ := real_inner_self_pos.mpr hw0
    have hw : 0 ≤ ⟪w0, w0⟫ := real_inner_self_nonneg
    by_contra hneg
    push Not at hneg
    nlinarith
  let r := Real.sqrt (-l)
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr2 : r * r = -l := Real.mul_self_sqrt (by linarith)
  let J : V →ₗ[ℝ] V := r⁻¹ • T
  have hJ : ∀ v, J v = r⁻¹ • T v := fun v => rfl
  have hJ2 : ∀ v, J (J v) = -v := by
    intro v
    rw [hJ, hJ, map_smul, hT2, smul_smul, smul_smul]
    have : r⁻¹ * r⁻¹ * l = -1 := by
      field_simp
      linarith
    rw [this, neg_one_smul]
  have hform : ∀ a, ∃ y : ℝ, ∀ v, ρ a v = (c a / 2) • v + y • J v := by
    intro a
    let U : V →ₗ[ℝ] V := T * skw ρ a
    have hU : ∀ v, U v = T (skw ρ a v) := fun v => rfl
    have hcomm : ∀ v, T (skw ρ a v) = skw ρ a (T v) := by
      intro v
      change skw ρ g (skw ρ a v) = skw ρ a (skw ρ g v)
      conv_lhs => rw [skw_apply ρ a]
      rw [map_sub, skw_comm, skw_comm, skw_apply ρ a]
    have hUs : U.IsSymmetric := by
      intro x y
      rw [hU, hU, skw_inner, skw_inner, neg_neg, hcomm]
    obtain ⟨m, hm⟩ := scalar_of_sym ρ irr U hUs (fun b v => by
      rw [hU, hU, skw_comm]
      exact skw_comm ρ g b _)
    refine ⟨m / l * r / 2, fun v => ?_⟩
    have hs : skw ρ a v = (m / l) • T v := by
      have e := congrArg T (hm v)
      rw [hU, hT2, map_smul] at e
      have hl0 : l ≠ 0 := hl.ne
      calc skw ρ a v = l⁻¹ • (l • skw ρ a v) := by rw [smul_smul, inv_mul_cancel₀ hl0, one_smul]
        _ = (m / l) • T v := by rw [e, smul_smul, div_eq_inv_mul]
    have e := hsplit a v
    rw [hs] at e
    rw [hJ]
    calc ρ a v = (1 / 2 : ℝ) • ((2 : ℝ) • ρ a v) := by rw [smul_smul]; norm_num
      _ = _ := by
        rw [e, smul_add, smul_smul, smul_smul, smul_smul]
        congr 2
        · ring
        · field_simp
  choose y hy using hform
  -- dimension at most 2 is not needed for cyclicity
  have horth : ⟪v0, J v0⟫ = 0 := by
    rw [hJ, inner_smul_right]
    have h1 := skw_inner ρ g v0 v0
    rw [real_inner_comm] at h1
    change r⁻¹ * ⟪v0, skw ρ g v0⟫ = 0
    have : ⟪v0, skw ρ g v0⟫ = 0 := by linarith
    rw [this, mul_zero]
  have hJv : ⟪J v0, J v0⟫ = ⟪v0, v0⟫ := by
    rw [hJ, inner_smul_left, inner_smul_right, skw_inner, hT2, inner_smul_right]
    simp only [conj_trivial]
    field_simp
    nlinarith
  have hvpos : 0 < ⟪v0, v0⟫ := real_inner_self_pos.mpr hv0
  have uniq : ∀ x1 y1 x2 y2 : ℝ, x1 • v0 + y1 • J v0 = x2 • v0 + y2 • J v0 → x1 = x2 ∧ y1 = y2 := by
    intro x1 y1 x2 y2 h
    have e1 := congrArg (fun z => ⟪v0, z⟫) h
    have e2 := congrArg (fun z => ⟪J v0, z⟫) h
    have horth' : ⟪J v0, v0⟫ = 0 := by rw [real_inner_comm, horth]
    simp only [inner_add_right, inner_smul_right, horth, horth', hJv, mul_zero, add_zero,
      zero_add] at e1 e2
    exact ⟨mul_right_cancel₀ hvpos.ne' e1, mul_right_cancel₀ hvpos.ne' e2⟩
  have hJc : ∀ a v, J (ρ a v) = ρ a (J v) := by
    intro a v
    rw [hJ, hJ, map_smul, skw_comm]
  let f : A →* ℂ :=
    { toFun := fun a => ⟨c a / 2, y a⟩
      map_one' := by
        obtain ⟨h1, h2⟩ := uniq (c 1 / 2) (y 1) 1 0 (by rw [← hy, act_one]; simp)
        exact Complex.ext h1 h2
      map_mul' := fun a b => by
        have e : (c (a * b) / 2) • v0 + y (a * b) • J v0 =
            (c a / 2 * (c b / 2) - y a * y b) • v0 + (c a / 2 * y b + y a * (c b / 2)) • J v0 := by
          rw [← hy, act_mul, hy b, map_add, map_smul, map_smul, ← hJc, hy a, map_add, map_smul,
            map_smul, hJ2]
          module
        obtain ⟨h1, h2⟩ := uniq _ _ _ _ e
        exact Complex.ext h1 h2 }
  refine gen_of_cyclic ρ f (fun a b h => ?_) hn
  have h1 : c a / 2 = c b / 2 := congrArg Complex.re h
  have h2 : y a = y b := congrArg Complex.im h
  ext v
  rw [hy a, hy b, h1, h2]

end

lemma gen_all (n : ℕ) : ∀ (A V : Type) [CommGroup A] [Finite A]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = n → ∀ ρ : A →* (V ≃ₗᵢ[ℝ] V), Gen ρ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A V _ _ _ _ _ hn ρ
    classical
    by_cases h0 : n = 0
    · refine ⟨∅, by simp, fun a => ⟨1, Subgroup.one_mem _, ?_⟩⟩
      ext v
      have hz := finrank_zero_iff_forall_zero.mp (hn.trans h0)
      rw [hz (ρ 1 v), hz (ρ a v)]
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
    by_cases irr : ∀ W : Submodule ℝ V, (∀ a, ∀ w ∈ W, ρ a w ∈ W) → W = ⊥ ∨ W = ⊤
    · exact hn ▸ irreducible ρ irr
    push Not at irr
    obtain ⟨W, inv, hb, ht⟩ := irr
    have inv' := orthogonal_stable ρ W inv
    obtain ⟨σ, hσ⟩ := restrict_action ρ W inv
    obtain ⟨τ, hτ⟩ := restrict_action ρ Wᗮ inv'
    have ht' : Wᗮ ≠ ⊤ := mt W.orthogonal_eq_top_iff.mp hb
    obtain ⟨s1, hs1, hg1⟩ := ih _ ((Submodule.finrank_lt ht).trans_eq hn) A W rfl σ
    obtain ⟨s2, hs2, hg2⟩ := ih _ ((Submodule.finrank_lt ht').trans_eq hn) σ.ker Wᗮ rfl
      (τ.comp σ.ker.subtype)
    let s := s1 ∪ s2.image (fun k : σ.ker => (k : A))
    refine ⟨s, ?_, fun a => ?_⟩
    · calc s.card ≤ s1.card + (s2.image (fun k : σ.ker => (k : A))).card := Finset.card_union_le _ _
        _ ≤ Module.finrank ℝ W + Module.finrank ℝ Wᗮ :=
          add_le_add hs1 (Finset.card_image_le.trans hs2)
        _ = n := (Submodule.finrank_add_finrank_orthogonal W).trans hn
    obtain ⟨b, hb1, hbe⟩ := hg1 a
    have hk : b⁻¹ * a ∈ σ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hbe, inv_mul_cancel]
    obtain ⟨k, hk1, hke⟩ := hg2 ⟨b⁻¹ * a, hk⟩
    refine ⟨b * k, Subgroup.mul_mem _ ?_ ?_, ?_⟩
    · exact Subgroup.closure_mono (by intro x hx; simp [s, hx]) hb1
    · have : (k : A) ∈ (Subgroup.closure (s2 : Set σ.ker)).map σ.ker.subtype := ⟨k, hk1, rfl⟩
      rw [MonoidHom.map_closure] at this
      refine Subgroup.closure_mono ?_ this
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
    · have hW : ∀ w ∈ W, ρ (b * k) w = ρ a w := by
        intro w hw
        have e : σ (b * k) = σ a := by
          rw [map_mul, MonoidHom.mem_ker.mp k.2, mul_one, hbe]
        have := congrArg (fun e : W ≃ₗᵢ[ℝ] W => (e ⟨w, hw⟩ : V)) e
        simpa only [hσ] using this
      have hW' : ∀ w ∈ Wᗮ, ρ (b * k) w = ρ a w := by
        intro w hw
        have e : τ (b * k) = τ a := by
          change τ k = τ (b⁻¹ * a) at hke
          rw [map_mul, hke, ← map_mul, mul_inv_cancel_left]
        have := congrArg (fun e : Wᗮ ≃ₗᵢ[ℝ] Wᗮ => (e ⟨w, hw⟩ : V)) e
        simpa only [hτ] using this
      ext v
      have e : W.starProjection v + (v - W.starProjection v) = v := add_sub_cancel _ _
      rw [← e, map_add, map_add, hW _ (W.starProjection_apply_mem v),
        hW' _ (Submodule.sub_starProjection_mem_orthogonal v)]

end OMA.P_mo_107817_R1_H1_R1_H2

theorem OMA.solution : OMA.R_mo_107817_R1_H1_R1.H2 := by
  classical
  intro d A _ _ V _ _ _ hd ρ hρ
  obtain ⟨s, hs, hg⟩ := OMA.P_mo_107817_R1_H1_R1_H2.gen_all _ A V rfl ρ
  let L := s.toList
  have hL : L.length ≤ d := by simpa [L] using hs.trans hd
  refine ⟨fun i => L.getD i 1, ?_⟩
  rw [eq_top_iff]
  intro a _
  obtain ⟨b, hb, he⟩ := hg a
  obtain rfl := hρ he
  refine Subgroup.closure_mono ?_ hb
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_coe.mp hx))
  exact ⟨⟨i, hi.trans_le hL⟩, List.getD_eq_getElem _ _ hi⟩
