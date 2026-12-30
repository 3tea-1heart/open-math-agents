import OMAStatements.S_mo_422913_c2
import Mathlib

namespace P422913

open OMA.S_mo_422913_c2
open scoped TensorProduct

universe u v

section general

variable {K : Type u} {g : Type v} [Field K] [LieRing g] [LieAlgebra K g]

lemma abel_iff (t : LieSubalgebra K g) :
    IsLieAbelian t ↔ ∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0 := by
  constructor
  · intro h a ha b hb
    have := h.trivial ⟨a, ha⟩ ⟨b, hb⟩
    simpa using congrArg Subtype.val this
  · intro h
    exact ⟨fun a b => Subtype.ext (by simpa using h a a.2 b b.2)⟩

/-- Every pairwise commuting set lies in a maximal abelian subalgebra. -/
lemma exists_max (s : Set g) (hs : ∀ a ∈ s, ∀ b ∈ s, ⁅a, b⁆ = 0) :
    ∃ t : LieSubalgebra K g, IsMaxAbelian K t ∧ s ⊆ t := by
  have h0 : IsLieAbelian (LieSubalgebra.lieSpan K g s) :=
    LieSubalgebra.isLieAbelian_lieSpan_iff.2 hs
  obtain ⟨t, hst, ht⟩ := zorn_le_nonempty₀ {t : LieSubalgebra K g | IsLieAbelian t} (by
    intro c hc hchain y hy
    refine ⟨LieSubalgebra.lieSpan K g (⋃ t ∈ c, (t : Set g)), ?_, ?_⟩
    · refine LieSubalgebra.isLieAbelian_lieSpan_iff.2 ?_
      intro a ha b hb
      simp only [Set.mem_iUnion] at ha hb
      obtain ⟨p, hp, ha⟩ := ha
      obtain ⟨q, hq, hb⟩ := hb
      rcases hchain.total hp hq with h | h
      · exact (abel_iff q).1 (hc hq) a (h ha) b hb
      · exact (abel_iff p).1 (hc hp) a ha b (h hb)
    · intro z hz a ha
      exact LieSubalgebra.subset_lieSpan (Set.mem_biUnion hz ha)) _ h0
  exact ⟨t, ht, fun a ha => hst (LieSubalgebra.subset_lieSpan ha)⟩

lemma mem_inter (x y : g) :
    y ∈ maxAbelianInter K x ↔ ∀ t : LieSubalgebra K g, IsMaxAbelian K t → x ∈ t → y ∈ t := by
  rw [maxAbelianInter, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  simp

lemma exists_max_mem (x : g) : ∃ t : LieSubalgebra K g, IsMaxAbelian K t ∧ x ∈ t := by
  obtain ⟨t, ht, h⟩ := exists_max (K := K) {x} (by simp)
  exact ⟨t, ht, h rfl⟩

lemma key (x y : g) :
    y ∈ maxAbelianInter K x ↔ ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0 := by
  rw [mem_inter]
  constructor
  · intro h z hz
    have hz' : ⁅z, x⁆ = 0 := by rw [← lie_skew, hz, neg_zero]
    obtain ⟨t, ht, hs⟩ := exists_max (K := K) {x, z} (by simp [hz, hz'])
    exact (abel_iff t).1 ht.prop y (h t ht (hs (by simp))) z (hs (by simp))
  · intro h t ht hx
    have hyt : ∀ z ∈ t, ⁅y, z⁆ = 0 := fun z hz => h z ((abel_iff t).1 ht.prop x hx z hz)
    obtain ⟨t', ht', hs⟩ := exists_max (K := K) (insert y (t : Set g)) (by
      intro a ha b hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · simp
      · exact hyt b hb
      · rw [← lie_skew, hyt a ha, neg_zero]
      · exact (abel_iff t).1 ht.prop a ha b hb)
    have : t' ≤ t := ht.2 ht'.prop (fun a ha => hs (Set.mem_insert_of_mem _ ha))
    exact this (hs (Set.mem_insert _ _))

lemma mem_cz (x z : g) : z ∈ centralizer K x ↔ ⁅x, z⁆ = 0 := Iff.rfl

lemma inter_eq (x : g) : (maxAbelianInter K x : Set g) = centerOfCentralizer K x := by
  ext y
  rw [SetLike.mem_coe, key]
  constructor
  · intro h
    have hy : ⁅x, y⁆ = 0 := by rw [← lie_skew, h x (lie_self x), neg_zero]
    refine ⟨⟨y, hy⟩, ?_, rfl⟩
    rw [SetLike.mem_coe, LieModule.mem_maxTrivSubmodule]
    intro z
    apply Subtype.ext
    change ⁅(z : g), y⁆ = 0
    rw [← lie_skew, h z z.2, neg_zero]
  · rintro ⟨y, hy, rfl⟩ z hz
    rw [SetLike.mem_coe, LieModule.mem_maxTrivSubmodule] at hy
    have := congrArg Subtype.val (hy ⟨z, hz⟩)
    change ⁅z, (y : g)⁆ = 0 at this
    rw [← lie_skew, this, neg_zero]

end general

section linalg

variable {V : Type v} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The inner product space structure of a positive definite form. -/
noncomputable abbrev core (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) : InnerProductSpace.Core ℝ V where
  inner u v := B u v
  conj_inner_symm u v := by simpa using hs v u
  re_inner_nonneg u := by
    by_cases h : u = 0
    · simp [h]
    · simpa using (hp u h).le
  add_left u v w := by simp
  smul_left u v r := by simp
  definite u h := by
    by_contra hu
    exact (hp u hu).ne' h

lemma joint (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) {ι : Type*} (T : ι → V →ₗ[ℝ] V)
    (hT : ∀ i u v, B (T i u) v = B u (T i v)) (hc : ∀ i j, Commute (T i) (T j)) :
    ⨆ χ : ι → ℝ, ⨅ i, Module.End.eigenspace (T i) (χ i) = ⊤ := by
  let c := core B hs hp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  exact LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := T)
    (fun i u v => hT i u v) (fun i j _ => hc i j)

lemma trace_neg (B : LinearMap.BilinForm ℝ V) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (T : V →ₗ[ℝ] V)
    (hT : ∀ u v, B (T u) v = -B u (T v)) (h0 : T ≠ 0) :
    LinearMap.trace ℝ V (T ∘ₗ T) < 0 := by
  let c := core B hs hp
  letI : NormedAddCommGroup V := c.toNormedAddCommGroup
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c.toCore
  let b := stdOrthonormalBasis ℝ V
  rw [LinearMap.trace_eq_sum_inner (T ∘ₗ T) b]
  have h1 : ∀ i, inner ℝ (b i) ((T ∘ₗ T) (b i)) = -B (T (b i)) (T (b i)) := by
    intro i
    rw [hT, neg_neg]
    rfl
  simp only [h1, Finset.sum_neg_distrib, neg_lt_zero]
  have hnn : ∀ u, 0 ≤ B u u := fun u => by
    by_cases h : u = 0
    · simp [h]
    · exact (hp u h).le
  refine Finset.sum_pos' (fun i _ => hnn _) ?_
  by_contra hne
  push Not at hne
  apply h0
  refine b.toBasis.ext fun i => ?_
  by_contra hi
  have := hp _ hi
  have h2 := hne i (Finset.mem_univ i)
  simp only [OrthonormalBasis.coe_toBasis] at this
  linarith

end linalg

section real

variable {g : Type v} [LieRing g] [LieAlgebra ℝ g]

/-- Real and imaginary part of an element of the complexification. -/
noncomputable def P (φ : ℂ →ₗ[ℝ] ℝ) : ℂ ⊗[ℝ] g →ₗ[ℝ] g :=
  TensorProduct.lift ((LinearMap.lsmul ℝ g).comp φ)

lemma P_tmul (φ : ℂ →ₗ[ℝ] ℝ) (a : ℂ) (u : g) : P φ (a ⊗ₜ[ℝ] u) = φ a • u := by
  simp [P]

lemma tl_tmul (h u : g) (a : ℂ) : ⁅(1 : ℂ) ⊗ₜ[ℝ] h, a ⊗ₜ[ℝ] u⁆ = a ⊗ₜ[ℝ] ⁅h, u⁆ := by
  rw [LieAlgebra.ExtendScalars.bracket_tmul, one_mul]

lemma tl_add (h : g) (p q : ℂ ⊗[ℝ] g) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] h, p + q⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] h, p⁆ + ⁅(1 : ℂ) ⊗ₜ[ℝ] h, q⁆ :=
  LieRing.lie_add _ _ _

lemma tl_sub (h : g) (p q : ℂ ⊗[ℝ] g) :
    ⁅(1 : ℂ) ⊗ₜ[ℝ] h, p - q⁆ = ⁅(1 : ℂ) ⊗ₜ[ℝ] h, p⁆ - ⁅(1 : ℂ) ⊗ₜ[ℝ] h, q⁆ := by
  rw [eq_sub_iff_add_eq, ← tl_add, sub_add_cancel]

lemma decomp (w : ℂ ⊗[ℝ] g) :
    ∃ a b : g, w = (1 : ℂ) ⊗ₜ[ℝ] a + Complex.I ⊗ₜ[ℝ] b := by
  induction w using TensorProduct.induction_on with
  | zero => exact ⟨0, 0, by simp⟩
  | tmul c u =>
    refine ⟨c.re • u, c.im • u, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Complex.ext <;> simp
  | add p q hp hq =>
    obtain ⟨a, b, rfl⟩ := hp
    obtain ⟨c, d, rfl⟩ := hq
    exact ⟨a + c, b + d, by simp only [TensorProduct.tmul_add]; abel⟩

lemma root_forward (t : LieSubalgebra ℝ g) (x y : g) (hx : x ∈ t) (hy : y ∈ t)
    (h : ∀ z : g, ⁅x, z⁆ = 0 → ⁅y, z⁆ = 0) (β : t →ₗ[ℝ] ℂ) (hβ : IsRoot t β)
    (h0 : β ⟨x, hx⟩ = 0) : β ⟨y, hy⟩ = 0 := by
  obtain ⟨-, w, hw, hw'⟩ := hβ
  have h1 := hw' ⟨x, hx⟩
  have h2 := hw' ⟨y, hy⟩
  obtain ⟨a, b, rfl⟩ := decomp w
  rw [h0, zero_smul] at h1
  rw [tl_add, tl_tmul, tl_tmul] at h1 h2
  have ha := congrArg (P Complex.reLm) h1
  have hb := congrArg (P Complex.imLm) h1
  simp only [map_add, P_tmul, map_zero] at ha hb
  have ha' : ⁅x, a⁆ = 0 := by simpa using ha
  have hb' : ⁅x, b⁆ = 0 := by simpa using hb
  rw [h a ha', h b hb', TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero] at h2
  exact (smul_eq_zero.1 h2.symm).resolve_right hw

variable (B : LinearMap.BilinForm ℝ g) (hs : ∀ u v, B u v = B v u)
    (hp : ∀ u, u ≠ 0 → 0 < B u u) (hi : ∀ z u v : g, B ⁅z, u⁆ v = -B u ⁅z, v⁆)

include hp hi in
/-- A joint eigenvector `u` of all `ad h ad k` that commutes with `x` but not with `y` gives a
root vanishing at `x` and not at `y`. -/
lemma root_vector (t : LieSubalgebra ℝ g) (hab : ∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0)
    (x y : g) (hx : x ∈ t) (hy : y ∈ t) (c : g → ℝ) (u : g)
    (hc : ∀ h ∈ t, ⁅h, ⁅y, u⁆⁆ = c h • u) (hxu : ⁅x, u⁆ = 0) (hyu : ⁅y, u⁆ ≠ 0)
    (hroot : ∀ β : t →ₗ[ℝ] ℂ, IsRoot t β → β ⟨x, hx⟩ = 0 → β ⟨y, hy⟩ = 0) : False := by
  have hu : u ≠ 0 := by rintro rfl; simp at hyu
  have hcomm : ∀ h ∈ t, ∀ v : g, ⁅h, ⁅y, v⁆⁆ = ⁅y, ⁅h, v⁆⁆ := by
    intro h hh v
    rw [leibniz_lie, hab h hh y hy, zero_lie, zero_add]
  have hBu := hp u hu
  have hcy : c y < 0 := by
    have h1 := hp _ hyu
    rw [hi, hc y hy, map_smul, smul_eq_mul] at h1
    by_contra hcon
    push Not at hcon
    nlinarith [mul_nonneg hcon hBu.le]
  have hprop : ∀ h ∈ t, c y • ⁅h, u⁆ = c h • ⁅y, u⁆ := by
    intro h hh
    rw [← lie_smul, ← hc y hy, hcomm h hh, hc h hh, lie_smul]
  obtain ⟨r, hr, hr2⟩ : ∃ r : ℝ, 0 < r ∧ r * r = -c y :=
    ⟨√(-c y), Real.sqrt_pos.2 (by linarith), Real.mul_self_sqrt (by linarith)⟩
  -- the root, defined through the form so that linearity is clear
  have hcB : ∀ h ∈ t, c h = B ⁅h, ⁅y, u⁆⁆ u / B u u := by
    intro h hh
    rw [hc h hh, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_div_cancel_right₀ _ hBu.ne']
  let β : t →ₗ[ℝ] ℂ :=
    { toFun := fun h => (((-(B ⁅(h : g), ⁅y, u⁆⁆ u / B u u) / r : ℝ)) : ℂ) * Complex.I
      map_add' := by
        intro a b
        have e : ((a + b : t) : g) = a + b := rfl
        simp only [e, add_lie, map_add, LinearMap.add_apply]
        push_cast
        ring
      map_smul' := by
        intro a b
        have e : ((a • b : t) : g) = a • (b : g) := rfl
        simp only [e, smul_lie, map_smul, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply, Complex.real_smul]
        push_cast
        ring }
  have hβ : ∀ h : t, β h = ((-(c h) / r : ℝ) : ℂ) * Complex.I := by
    intro h
    rw [hcB h h.2]
    rfl
  have hβy : β ⟨y, hy⟩ ≠ 0 := by
    rw [hβ]
    refine mul_ne_zero ?_ Complex.I_ne_zero
    exact_mod_cast (div_pos (by linarith : 0 < -c y) hr).ne'
  have hcx : c x = 0 := by
    have h1 := hc x hx
    rw [hcomm x hx, hxu, lie_zero] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_right hu
  refine hβy (hroot β ⟨fun h => hβy (by rw [h]; rfl),
    ((r : ℂ) ⊗ₜ[ℝ] u - Complex.I ⊗ₜ[ℝ] ⁅y, u⁆), ?_, ?_⟩ ?_)
  · intro h0
    have h1 := congrArg (P Complex.reLm) h0
    simp only [map_sub, P_tmul, map_zero] at h1
    have h2 : r • u = 0 := by simpa using h1
    exact hu ((smul_eq_zero.1 h2).resolve_left hr.ne')
  · intro h
    have e1 : ⁅(h : g), u⁆ = (-(c h) / (r * r)) • ⁅y, u⁆ := by
      have h1 := hprop h h.2
      have h2 : ⁅(h : g), u⁆ = (c y)⁻¹ • (c h • ⁅y, u⁆) := by
        rw [← h1, smul_smul, inv_mul_cancel₀ hcy.ne, one_smul]
      rw [h2, smul_smul, hr2]
      congr 1
      field_simp
    rw [hβ, tl_sub, tl_tmul, tl_tmul,
      hc h h.2, e1, smul_sub, TensorProduct.smul_tmul', TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have e2 : (-(c h) / (r * r)) • (r : ℂ) =
        -((((-(c h) / r : ℝ) : ℂ) * Complex.I) • Complex.I) := by
      rw [Complex.real_smul, smul_eq_mul, mul_assoc, Complex.I_mul_I]
      push_cast
      field_simp
    have e3 : (((-(c h) / r : ℝ) : ℂ) * Complex.I) • (r : ℂ) = -((c h) • Complex.I) := by
      rw [Complex.real_smul, smul_eq_mul]
      push_cast
      field_simp
    rw [e2, e3, TensorProduct.neg_tmul, TensorProduct.neg_tmul]
    abel
  · rw [hβ, hcx]
    simp

include hs hp hi in
lemma root_backward [FiniteDimensional ℝ g] (t : LieSubalgebra ℝ g)
    (hab : ∀ a ∈ t, ∀ b ∈ t, ⁅a, b⁆ = 0)
    (x y : g) (hx : x ∈ t) (hy : y ∈ t)
    (hroot : ∀ β : t →ₗ[ℝ] ℂ, IsRoot t β → β ⟨x, hx⟩ = 0 → β ⟨y, hy⟩ = 0)
    (z : g) (hz : ⁅x, z⁆ = 0) : ⁅y, z⁆ = 0 := by
  have hcomm : ∀ h ∈ t, ∀ k ∈ t, ∀ v : g, ⁅h, ⁅k, v⁆⁆ = ⁅k, ⁅h, v⁆⁆ := by
    intro h hh k hk v
    rw [leibniz_lie, hab h hh k hk, zero_lie, zero_add]
  let T : t × t → g →ₗ[ℝ] g := fun p =>
    (LieAlgebra.ad ℝ g (p.1 : g)) ∘ₗ (LieAlgebra.ad ℝ g (p.2 : g))
  have hTa : ∀ p v, T p v = ⁅(p.1 : g), ⁅(p.2 : g), v⁆⁆ := fun p v => rfl
  have hj := joint B hs hp T
    (by
      intro p a b
      rw [hTa, hTa, hi, hi, neg_neg, hcomm _ p.2.2 _ p.1.2])
    (by
      intro p q
      refine LinearMap.ext fun v => ?_
      change ⁅(p.1 : g), ⁅(p.2 : g), ⁅(q.1 : g), ⁅(q.2 : g), v⁆⁆⁆⁆ =
        ⁅(q.1 : g), ⁅(q.2 : g), ⁅(p.1 : g), ⁅(p.2 : g), v⁆⁆⁆⁆
      rw [hcomm _ p.2.2 _ q.1.2, hcomm _ p.2.2 _ q.2.2, hcomm _ p.1.2 _ q.1.2,
        hcomm _ p.1.2 _ q.2.2])
  -- it suffices that `z` is orthogonal to the range of `ad y`
  have hle : (⊤ : Submodule ℝ g) ≤ LinearMap.ker ((B z) ∘ₗ (LieAlgebra.ad ℝ g y)) := by
    rw [← hj]
    refine iSup_le fun χ u hu => ?_
    simp only [Submodule.mem_iInf, Module.End.mem_eigenspace_iff] at hu
    have hu' : ∀ h (hh : h ∈ t) k (hk : k ∈ t), ⁅h, ⁅k, u⁆⁆ = χ (⟨h, hh⟩, ⟨k, hk⟩) • u :=
      fun h hh k hk => hu (⟨h, hh⟩, ⟨k, hk⟩)
    rw [LinearMap.mem_ker]
    change B z ⁅y, u⁆ = 0
    by_cases hxx : χ (⟨x, hx⟩, ⟨x, hx⟩) = 0
    · have hxu : ⁅x, u⁆ = 0 := by
        by_contra hne
        have h1 := hp _ hne
        rw [hi, hu' x hx x hx, hxx] at h1
        simp at h1
      by_cases hyu : ⁅y, u⁆ = 0
      · rw [hyu, map_zero]
      · classical
        exact (root_vector B hp hi t hab x y hx hy
          (fun h => if hh : h ∈ t then χ (⟨h, hh⟩, ⟨y, hy⟩) else 0) u
          (fun h hh => by simp only [hh, dif_pos]; exact hu' h hh y hy) hxu hyu hroot).elim
    · have h1 : χ (⟨x, hx⟩, ⟨x, hx⟩) * B z ⁅y, u⁆ = 0 := by
        rw [← smul_eq_mul, ← map_smul, ← lie_smul, ← hu' x hx x hx, hcomm y hy x hx,
          ← neg_neg (B z _), ← hi, hz]
        simp
      exact (mul_eq_zero.1 h1).resolve_left hxx
  by_contra hne
  have h1 := hp _ hne
  have h2 : B z ⁅y, ⁅y, z⁆⁆ = 0 := hle (Submodule.mem_top (x := ⁅y, z⁆))
  rw [hi, h2] at h1
  simp at h1

lemma compact_iff [FiniteDimensional ℝ g] [LieAlgebra.IsSimple ℝ g] :
    CompactType g ↔ ∀ z : g, z ≠ 0 → killingForm ℝ g z z < 0 := by
  constructor
  · rintro ⟨B, hs, hp, hi⟩ z hz
    rw [killingForm_apply_apply]
    refine trace_neg B hs hp _ (fun u v => hi z u v) ?_
    intro h0
    apply hz
    have : z ∈ LieAlgebra.center ℝ g := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro v
      rw [← lie_skew]
      have := LinearMap.congr_fun h0 v
      change ⁅z, v⁆ = 0 at this
      rw [this, neg_zero]
    rw [LieAlgebra.center_eq_bot] at this
    simpa using this
  · intro h
    refine ⟨-killingForm ℝ g, fun u v => ?_, fun u hu => ?_, fun z u v => ?_⟩
    · simp only [LinearMap.neg_apply]
      rw [LieModule.traceForm_comm]
    · simpa using h u hu
    · simp only [LinearMap.neg_apply]
      rw [LieModule.traceForm_lieInvariant ℝ g g z u v]

end real

section so3

local instance matLieRing' : LieRing (Matrix (Fin 3) (Fin 3) ℝ) := LieRing.ofAssociativeRing

/-- The skew-symmetric matrix of `v ↦ (a, b, c) × v`. -/
def mk (a b c : ℝ) : so3 :=
  ⟨!![0, -c, b; c, 0, -a; -b, a, 0], by
    rw [LieAlgebra.Orthogonal.mem_so]
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

lemma mk_surj (x : so3) : ∃ a b c, x = mk a b c := by
  have h := (LieAlgebra.Orthogonal.mem_so _ _ _).1 x.2
  have h' : ∀ i j, x.1 j i = -x.1 i j := fun i j => congrFun (congrFun h i) j
  refine ⟨x.1 2 1, x.1 0 2, x.1 1 0, Subtype.ext ?_⟩
  have h00 := h' 0 0
  have h11 := h' 1 1
  have h22 := h' 2 2
  have h01 := h' 1 0
  have h12 := h' 2 1
  have h20 := h' 0 2
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk] <;> linarith

lemma mk_lie (a b c d e f : ℝ) :
    ⁅mk a b c, mk d e f⁆ = mk (b * f - c * e) (c * d - a * f) (a * e - b * d) := by
  apply Subtype.ext
  rw [LieSubalgebra.coe_bracket, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mk, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

lemma mk_inj {a b c d e f : ℝ} (h : mk a b c = mk d e f) : a = d ∧ b = e ∧ c = f := by
  have h' := congrArg Subtype.val h
  have h1 := congrFun (congrFun h' 2) 1
  have h2 := congrFun (congrFun h' 0) 2
  have h3 := congrFun (congrFun h' 1) 0
  simp [mk] at h1 h2 h3
  exact ⟨h1, h2, h3⟩

lemma mk_zero : mk 0 0 0 = 0 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk]

lemma mk_smul (r a b c : ℝ) : r • mk a b c = mk (r * a) (r * b) (r * c) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk]

lemma mk_add (a b c d e f : ℝ) : mk a b c + mk d e f = mk (a + d) (b + e) (c + f) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mk] <;> ring

lemma so3_compact : CompactType so3 := by
  refine ⟨LinearMap.mk₂ ℝ (fun X Y : so3 => -(Matrix.trace (X.1 * Y.1))) ?_ ?_ ?_ ?_, ?_, ?_, ?_⟩
  · intro a b c; simp [add_mul]; ring
  · intro a b c; simp
  · intro a b c; simp [mul_add]; ring
  · intro a b c; simp
  · intro a b
    simp only [LinearMap.mk₂_apply]
    rw [Matrix.trace_mul_comm]
  · intro x hx
    obtain ⟨a, b, c, rfl⟩ := mk_surj x
    simp only [LinearMap.mk₂_apply]
    have : -(Matrix.trace ((mk a b c).1 * (mk a b c).1)) = 2 * (a ^ 2 + b ^ 2 + c ^ 2) := by
      simp [mk, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring
    rw [this]
    by_contra hn
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc
    exact hx mk_zero
  · intro z u v
    simp only [LinearMap.mk₂_apply, LieSubalgebra.coe_bracket, Ring.lie_def, sub_mul, mul_sub,
      Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle z.1 u.1 v.1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.trace_mul_cycle v.1 z.1 u.1]
    ring

lemma so3_simple : LieAlgebra.IsSimple ℝ so3 := by
  constructor
  · intro I
    by_cases hI : I = ⊥
    · exact Or.inl hI
    right
    rw [LieSubmodule.eq_bot_iff] at hI
    push Not at hI
    obtain ⟨x, hxI, hx⟩ := hI
    obtain ⟨a, b, c, rfl⟩ := mk_surj x
    have hl : ∀ p q r d e f, mk d e f ∈ I →
        mk (q * f - r * e) (r * d - p * f) (p * e - q * d) ∈ I := by
      intro p q r d e f h
      rw [← mk_lie]
      exact lie_mem_right ℝ so3 I _ _ h
    have hsm : ∀ r d e f, mk d e f ∈ I → mk (r * d) (r * e) (r * f) ∈ I := by
      intro r d e f h
      rw [← mk_smul]
      exact I.smul_mem r h
    -- some basis vector lies in the ideal, hence all do
    have h3 : mk 1 0 0 ∈ I ∧ mk 0 1 0 ∈ I ∧ mk 0 0 1 ∈ I := by
      have c1 : mk 1 0 0 ∈ I → mk 0 1 0 ∈ I := fun h => by simpa using hl 0 0 1 1 0 0 h
      have c2 : mk 0 1 0 ∈ I → mk 0 0 1 ∈ I := fun h => by simpa using hl 1 0 0 0 1 0 h
      have c3 : mk 0 0 1 ∈ I → mk 1 0 0 ∈ I := fun h => by simpa using hl 0 1 0 0 0 1 h
      by_cases ha : a = 0
      · by_cases hb : b = 0
        · have hc : c ≠ 0 := by
            rintro rfl
            subst ha hb
            exact hx mk_zero
          have h := hsm c⁻¹ _ _ _ (hl 0 0 1 _ _ _ (hl 0 1 0 _ _ _ hxI))
          subst ha hb
          have h' : mk 0 1 0 ∈ I := by simpa [hc] using h
          exact ⟨c3 (c2 h'), h', c2 h'⟩
        · have h := hsm b⁻¹ _ _ _ (hl 0 1 0 _ _ _ (hl 1 0 0 _ _ _ hxI))
          have h' : mk 1 0 0 ∈ I := by simpa [hb] using h
          exact ⟨h', c1 h', c2 (c1 h')⟩
      · have h := hsm a⁻¹ _ _ _ (hl 1 0 0 _ _ _ (hl 0 1 0 _ _ _ hxI))
        have h' : mk 0 1 0 ∈ I := by simpa [ha] using h
        exact ⟨c3 (c2 h'), h', c2 h'⟩
    rw [eq_top_iff]
    intro y _
    obtain ⟨p, q, r, rfl⟩ := mk_surj y
    have := I.add_mem (I.add_mem (hsm p _ _ _ h3.1) (hsm q _ _ _ h3.2.1)) (hsm r _ _ _ h3.2.2)
    simpa [mk_add] using this
  · intro h
    have := h.trivial (mk 1 0 0) (mk 0 1 0)
    rw [mk_lie, ← mk_zero] at this
    have := (mk_inj this).2.2
    norm_num at this

lemma so3_cent (x y : so3) (hx : x ≠ 0) (h : ⁅x, y⁆ = 0) : y ∈ Submodule.span ℝ {x} := by
  obtain ⟨a, b, c, rfl⟩ := mk_surj x
  obtain ⟨d, e, f, rfl⟩ := mk_surj y
  rw [mk_lie, ← mk_zero] at h
  obtain ⟨h1, h2, h3⟩ := mk_inj h
  have hn : a ^ 2 + b ^ 2 + c ^ 2 ≠ 0 := by
    intro hn
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc
    exact hx mk_zero
  rw [Submodule.mem_span_singleton]
  refine ⟨(a * d + b * e + c * f) / (a ^ 2 + b ^ 2 + c ^ 2), ?_⟩
  rw [mk_smul]
  congr 1 <;> rw [div_mul_eq_mul_div, div_eq_iff hn]
  · linear_combination b * h3 - c * h2
  · linear_combination c * h1 - a * h3
  · linear_combination a * h2 - b * h1

lemma so3_max (x : so3) (hx : x ≠ 0) (t : LieSubalgebra ℝ so3) (ht : IsMaxAbelian ℝ t)
    (hxt : x ∈ t) : t.toSubmodule = Submodule.span ℝ {x} := by
  apply le_antisymm
  · intro y hy
    exact so3_cent x y hx ((abel_iff t).1 ht.prop x hxt y hy)
  · rw [Submodule.span_singleton_le_iff_mem]
    exact hxt

lemma so3_line (x : so3) (hx : x ≠ 0) :
    (∀ t : LieSubalgebra ℝ so3,
      (IsMaxAbelian ℝ t ∧ x ∈ t) ↔ t.toSubmodule = Submodule.span ℝ {x}) ∧
    (maxAbelianInter ℝ x).toSubmodule = Submodule.span ℝ {x} := by
  constructor
  · intro t
    constructor
    · rintro ⟨h1, h2⟩
      exact so3_max x hx t h1 h2
    · intro h
      obtain ⟨t', h1, h2⟩ := exists_max_mem (K := ℝ) x
      have : t = t' := LieSubalgebra.toSubmodule_injective (h.trans (so3_max x hx t' h1 h2).symm)
      rw [this]
      exact ⟨h1, h2⟩
  · apply le_antisymm
    · intro y hy
      have h1 := (key (K := ℝ) x y).1 hy x (lie_self x)
      exact so3_cent x y hx (by rw [← lie_skew, h1, neg_zero])
    · rw [Submodule.span_singleton_le_iff_mem]
      exact (key (K := ℝ) x x).2 fun z hz => hz

end so3

end P422913

open P422913 OMA.S_mo_422913_c2

theorem OMA.solution : type_of% @OMA.S_mo_422913_c2.main := by
  refine ⟨?_, ?_, ?_, so3_simple, so3_compact, so3_line⟩
  · intro g _ _ _ _ hc
    refine ⟨fun x => ⟨exists_max_mem x, inter_eq x, key x, ?_⟩, ?_⟩
    · intro t hx ht y
      obtain ⟨B, hs, hp, hi⟩ := hc
      constructor
      · intro h
        have hy := (mem_inter x y).1 h t ht hx
        exact ⟨hy, fun β hβ h0 => root_forward t x y hx hy ((key x y).1 h) β hβ h0⟩
      · rintro ⟨hy, h⟩
        exact (key x y).2 (root_backward B hs hp hi t ((abel_iff t).1 ht.prop) x y hx hy h)
    · rw [eq_bot_iff]
      intro y hy
      have h1 := (key (K := ℝ) (0 : g) y).1 hy
      have : y ∈ LieAlgebra.center ℝ g := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro v
        rw [← lie_skew, h1 v (zero_lie v), neg_zero]
      rw [LieAlgebra.center_eq_bot] at this
      simpa using this
  · intro g _ _ _ _
    exact compact_iff
  · intro K g _ _ _ x
    exact ⟨exists_max_mem x, inter_eq x, key x⟩
