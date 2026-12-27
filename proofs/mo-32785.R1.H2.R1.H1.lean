import OMAReductions.R_mo_32785_R1_H2_R1

-- Step mo-32785.R1.H2.R1.H1: hypothesis H1 of reduction mo-32785.R1.H2.R1
-- Credit: @benfavre

open scoped BigOperators

namespace OMA.Proof_mo_32785_R1_H2_R1_H1

private lemma ker_inter_subset_ker_imp_mem_span
    {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V]
    (s : Finset ι) (φ : ι → (V →ₗ[ℝ] ℝ)) (ψ : V →ₗ[ℝ] ℝ)
    (h : ∀ v : V, (∀ i ∈ s, φ i v = 0) → ψ v = 0) :
    ∃ c : ι → ℝ, ψ = ∑ i ∈ s, c i • φ i := by
  induction s using Finset.induction_on generalizing ψ with
  | empty =>
    refine ⟨fun _ => 0, ?_⟩
    ext v
    simp [h v (fun _ hi => by simp at hi)]
  | @insert a s ha ih =>
    by_cases hdep : ∀ v : V, (∀ i ∈ s, φ i v = 0) → φ a v = 0
    · have hs : ∀ v : V, (∀ i ∈ s, φ i v = 0) → ψ v = 0 := by
        intro v hv
        apply h v
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact hdep v hv
        · exact hv i his
      obtain ⟨c, hc⟩ := ih ψ hs
      refine ⟨fun i => if i = a then 0 else c i, ?_⟩
      rw [Finset.sum_insert ha]
      dsimp only
      rw [if_pos rfl, zero_smul, zero_add, hc]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hia : i ≠ a := fun hEq => ha (hEq ▸ hi)
      simp [hia]
    · push Not at hdep
      obtain ⟨v₀, hv₀s, hv₀a⟩ := hdep
      let lam : ℝ := ψ v₀ / φ a v₀
      let ψ' : V →ₗ[ℝ] ℝ := ψ - lam • φ a
      have hs' : ∀ v : V, (∀ i ∈ s, φ i v = 0) → ψ' v = 0 := by
        intro v hv
        let w : V := v - (φ a v / φ a v₀) • v₀
        have hw : ∀ i ∈ insert a s, φ i w = 0 := by
          intro i hi
          rcases Finset.mem_insert.mp hi with rfl | his
          · simp only [w, map_sub, map_smul, smul_eq_mul]
            rw [div_mul_cancel₀ _ hv₀a, sub_self]
          · simp only [w, map_sub, map_smul, smul_eq_mul, hv i his, hv₀s i his, mul_zero, sub_zero]
        have hψw : ψ w = 0 := h w hw
        simp only [w, map_sub, map_smul, smul_eq_mul] at hψw
        simp only [ψ', LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, lam]
        have hEq : φ a v / φ a v₀ * ψ v₀ = ψ v₀ / φ a v₀ * φ a v := by ring
        linarith
      obtain ⟨c, hc⟩ := ih ψ' hs'
      refine ⟨fun i => if i = a then lam else c i, ?_⟩
      rw [Finset.sum_insert ha]
      dsimp only
      rw [if_pos rfl]
      have hsum : ∑ i ∈ s, (if i = a then lam else c i) • φ i = ∑ i ∈ s, c i • φ i := by
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hia : i ≠ a := fun hEq => ha (hEq ▸ hi)
        simp [hia]
      rw [hsum, ← hc]
      ext v
      simp [ψ']

private lemma exists_pos_norm_dist_of_isClosed
    {X : Type*} [NormedAddCommGroup X] {S : Set X} (hS : IsClosed S) {b₀ : X} (hb₀ : b₀ ∉ S) :
    ∃ r : ℝ, 0 < r ∧ ∀ s ∈ S, r ≤ ‖b₀ - s‖ := by
  obtain ⟨r, hrpos, hrball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl b₀ hb₀
  refine ⟨r, hrpos, fun s hs => ?_⟩
  by_contra hlt
  push Not at hlt
  have hmem : s ∈ Metric.ball b₀ r := by
    rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]
    exact hlt
  exact hrball hmem hs

private lemma exists_large_on_subspace
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (W : Subspace ℝ F) (b : StrongDual ℝ F)
    (h : ∀ g : StrongDual ℝ F, (∀ x : W, g x = b x) → (2 : ℝ) ≤ ‖g‖) :
    ∃ f₀ : W, ‖f₀.1‖ < ‖b f₀.1‖ := by
  let bW : StrongDual ℝ W := b.comp W.subtypeL
  obtain ⟨g, hgeq, hgnorm⟩ := exists_extension_norm_eq W bW
  have hg2 : (2 : ℝ) ≤ ‖g‖ := h g (fun x => hgeq x)
  by_contra hall
  push Not at hall
  have hle1 : ‖bW‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound bW zero_le_one (fun f₀ => ?_)
    simpa [bW, one_mul] using hall f₀
  linarith

end OMA.Proof_mo_32785_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_32785_R1_H2_R1.H1 := by
  classical
  intro E _ _ _ hnsurj
  let J : E →L[ℝ] StrongDual ℝ (StrongDual ℝ E) := NormedSpace.inclusionInDoubleDual ℝ E
  have hisom : Isometry J := (NormedSpace.inclusionInDoubleDualLi (E := E) ℝ).isometry
  have hclosed : IsClosed (Set.range J) := hisom.isUniformInducing.isComplete_range.isClosed
  have hnotmem : ∃ b₀ : StrongDual ℝ (StrongDual ℝ E), b₀ ∉ Set.range J := by
    by_contra h
    push Not at h
    exact hnsurj h
  obtain ⟨b₀, hb₀⟩ := hnotmem
  obtain ⟨r, hrpos, hrdist⟩ :=
    OMA.Proof_mo_32785_R1_H2_R1_H1.exists_pos_norm_dist_of_isClosed hclosed hb₀
  have hdist : ∀ y : E, r ≤ ‖b₀ - J y‖ := fun y => hrdist (J y) ⟨y, rfl⟩
  let b : StrongDual ℝ (StrongDual ℝ E) := (2 / r) • b₀
  have hbdist : ∀ y : E, (2 : ℝ) ≤ ‖b - J y‖ := by
    intro y
    let u : StrongDual ℝ (StrongDual ℝ E) := b₀ - J ((r / 2) • y)
    have h1 : b - J y = (2 / r) • u := by
      ext f
      change (2 / r) * b₀ f - J y f = (2 / r) * (b₀ f - J ((r / 2) • y) f)
      rw [map_smul]
      change (2 / r) * b₀ f - J y f = (2 / r) * (b₀ f - (r / 2) * J y f)
      field_simp [hrpos.ne']
    have h2 : ‖u‖ ≤ (r / 2) * ‖b - J y‖ := by
      apply ContinuousLinearMap.opNorm_le_iff (by positivity) |>.mpr
      intro f
      have hf : ‖(b - J y) f‖ ≤ ‖b - J y‖ * ‖f‖ := (b - J y).le_opNorm f
      have heq : ‖u f‖ = (r / 2) * ‖(b - J y) f‖ := by
        rw [h1]
        change ‖u f‖ = (r / 2) * ‖(2 / r) * u f‖
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / r)]
        field_simp [hrpos.ne']
      rw [heq]
      have := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ r / 2)
      linarith
    have hle : r ≤ ‖u‖ := hdist ((r / 2) • y)
    have h3 : r ≤ (r / 2) * ‖b - J y‖ := hle.trans h2
    have h4 : (2 / r) * r ≤ (2 / r) * ((r / 2) * ‖b - J y‖) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    have h5 : (2 / r) * r = (2 : ℝ) := by field_simp [hrpos.ne']
    have h6 : (2 / r) * ((r / 2) * ‖b - J y‖) = ‖b - J y‖ := by field_simp [hrpos.ne']
    linarith
  refine ⟨b, fun T => ?_⟩
  let W : Subspace ℝ (StrongDual ℝ E) :=
    { carrier := {f : StrongDual ℝ E | ∀ y ∈ T, f y = 0}
      add_mem' := fun hf hg y hy => by simp [hf y hy, hg y hy]
      zero_mem' := fun y _ => by simp
      smul_mem' := fun c f hf y hy => by simp [hf y hy] }
  have hex : ∃ f₀ : W, ‖f₀.1‖ < ‖b f₀.1‖ := by
    refine OMA.Proof_mo_32785_R1_H2_R1_H1.exists_large_on_subspace W b (fun g hgeq => ?_)
    have hkill : ∀ f : StrongDual ℝ E, (∀ y ∈ T, (J y).toLinearMap f = 0) →
        (b - g).toLinearMap f = 0 := by
      intro f hf
      have hfW : f ∈ W := fun y hy => by
        simpa [J, NormedSpace.dual_def] using hf y hy
      have hgf : g f = b f := hgeq ⟨f, hfW⟩
      simp [hgf]
    obtain ⟨c, hc⟩ := OMA.Proof_mo_32785_R1_H2_R1_H1.ker_inter_subset_ker_imp_mem_span
      T (fun y => (J y).toLinearMap) (b - g).toLinearMap hkill
    let y₀ : E := ∑ y ∈ T, c y • y
    have hbg : b - g = J y₀ := by
      ext f
      have hcf := LinearMap.congr_fun hc f
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        ContinuousLinearMap.coe_coe] at hcf
      change (b - g) f = J y₀ f
      rw [hcf]
      simp [y₀, map_sum, map_smul]
    have hgEq : g = b - J y₀ := by
      ext f
      have hf := congrArg (fun u : StrongDual ℝ (StrongDual ℝ E) => u f) hbg
      change b f - g f = J y₀ f at hf
      change g f = b f - J y₀ f
      linarith
    rw [hgEq]
    exact hbdist y₀
  obtain ⟨f₀, hf₀⟩ := hex
  have hbf0_ne : b f₀.1 ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hf₀
    have hnonneg : (0 : ℝ) ≤ ‖f₀.1‖ := norm_nonneg f₀.1
    linarith
  let f : StrongDual ℝ E := (b f₀.1)⁻¹ • f₀.1
  refine ⟨f, ?_, ?_, ?_⟩
  · have hpos : 0 < |b f₀.1| := abs_pos.mpr hbf0_ne
    have hlt : ‖f₀.1‖ < |b f₀.1| := by
      simpa [Real.norm_eq_abs] using hf₀
    apply ContinuousLinearMap.opNorm_le_bound f zero_le_one
    intro x
    rw [one_mul]
    change ‖(b f₀.1)⁻¹ * f₀.1 x‖ ≤ ‖x‖
    rw [norm_mul, Real.norm_eq_abs, abs_inv]
    have hfx : ‖f₀.1 x‖ ≤ ‖f₀.1‖ * ‖x‖ := f₀.1.le_opNorm x
    calc |b f₀.1|⁻¹ * ‖f₀.1 x‖ ≤ |b f₀.1|⁻¹ * (‖f₀.1‖ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hfx (inv_nonneg.mpr hpos.le)
      _ ≤ |b f₀.1|⁻¹ * (|b f₀.1| * ‖x‖) := by
          gcongr
      _ = ‖x‖ := by field_simp [hpos.ne']
  · simp [f, map_smul, smul_eq_mul, inv_mul_cancel₀ hbf0_ne]
  · intro y hy
    have hfy : f₀.1 y = 0 := f₀.2 y hy
    simp [f, hfy]
