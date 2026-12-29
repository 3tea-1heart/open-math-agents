import OMAStatements.S_mo_218808_c2
import Mathlib
namespace OMA.P_mo_218808_c2
open Finset
abbrev Eu (n : ℕ) := EuclideanSpace ℝ (Fin n)
section simplex
variable {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → Eu n}

/-- the data used below -/
structure Gram (v : Fin (n + 1) → Eu n) : Prop where
  self : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ)
  off : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = -(1 / n : ℝ)
  sum : ∑ i, v i = 0
  span : Submodule.span ℝ (Set.range v) = ⊤

include hn in
theorem gram_of (h1 : AffineIndependent ℝ v) (h2 : ∃ l : ℝ, ∀ i j, i ≠ j → dist (v i) (v j) = l)
    (h3 : ∀ i, ‖v i‖ = 1) (h4 : ∑ i, v i = 0) : Gram v := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hs : ∀ i, inner ℝ (v i) (v i) = (1 : ℝ) := fun i => by
    rw [real_inner_self_eq_norm_sq, h3]; norm_num
  obtain ⟨l, hl⟩ := h2
  have hc : ∀ i j, i ≠ j → inner ℝ (v i) (v j) = (1 - l ^ 2 / 2 : ℝ) := fun i j hij => by
    have := norm_sub_sq_real (v i) (v j)
    rw [← dist_eq_norm, hl i j hij, h3, h3] at this
    linarith
  refine ⟨hs, fun i j hij => ?_, h4, ?_⟩
  · have h : inner ℝ (v i) (∑ j, v j) = (0 : ℝ) := by rw [h4, inner_zero_right]
    rw [inner_sum, ← add_sum_erase _ _ (mem_univ i), hs,
      sum_congr rfl (fun j hj => hc i j (ne_of_mem_erase hj).symm)] at h
    simp only [sum_const, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.add_sub_cancel] at h
    rw [hc i j hij]
    field_simp at h ⊢
    linarith
  · have h := (h1.affineSpan_eq_top_iff_card_eq_finrank_add_one).2 (by simp)
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ affineSpan ℝ (Set.range v) := by rw [h]; trivial
    exact affineSpan_subset_span hx

variable (G : Gram v)
include G

include hn in
theorem frame_vert (j : Fin (n + 1)) {W : Type*} [AddCommGroup W] [Module ℝ W] (u : Fin (n + 1) → W)
    (hu : ∑ i, u i = 0) :
    ∑ i, (inner ℝ (v i) (v j) : ℝ) • u i = ((n + 1) / n : ℝ) • u j := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← add_sum_erase _ _ (mem_univ j), G.self,
    sum_congr rfl (fun i hi => by rw [G.off i j (ne_of_mem_erase hi)]), ← smul_sum,
    sum_erase_eq_sub (mem_univ j), hu, zero_sub, smul_neg, neg_smul, neg_neg, ← add_smul]
  congr 1
  field_simp

/-- `x ↦ (n/(n+1)) ∑ ⟨v i, x⟩ u i`, the linear map with `v i ↦ u i`. -/
noncomputable def lin (v : Fin (n + 1) → Eu n) {W : Type*} [AddCommGroup W] [Module ℝ W]
    (u : Fin (n + 1) → W) : Eu n →ₗ[ℝ] W where
  toFun x := (n / (n + 1) : ℝ) • ∑ i, (inner ℝ (v i) x : ℝ) • u i
  map_add' x y := by simp [inner_add_right, add_smul, sum_add_distrib]
  map_smul' c x := by
    simp only [inner_smul_right, RingHom.id_apply, mul_smul, ← smul_sum]
    rw [smul_comm]

include hn in
theorem lin_vert {W : Type*} [AddCommGroup W] [Module ℝ W] (u : Fin (n + 1) → W)
    (hu : ∑ i, u i = 0) (j : Fin (n + 1)) : lin v u (v j) = u j := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  change (n / (n + 1) : ℝ) • ∑ i, (inner ℝ (v i) (v j) : ℝ) • u i = _
  rw [frame_vert hn G j u hu, smul_smul]
  have : (n / (n + 1) * ((n + 1) / n) : ℝ) = 1 := by field_simp
  rw [this, one_smul]

theorem ext_vert {W : Type*} [AddCommGroup W] [Module ℝ W] {f g : Eu n →ₗ[ℝ] W}
    (h : ∀ i, f (v i) = g (v i)) : f = g :=
  LinearMap.ext_on_range G.span h

include hn in
theorem frame (x : Eu n) : (n / (n + 1) : ℝ) • ∑ i, (inner ℝ (v i) x : ℝ) • v i = x := by
  have : lin v v = LinearMap.id := ext_vert G fun i => lin_vert hn G v G.sum i
  exact congrArg (fun f => f x) this

theorem sum_perm (σ : Equiv.Perm (Fin (n + 1))) : ∑ i, v (σ i) = 0 := by
  rw [Equiv.sum_comp σ v, G.sum]

/-- the matrix of the extension of `σ` -/
noncomputable def mat (v : Fin (n + 1) → Eu n) (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun a b => (n / (n + 1) : ℝ) * ∑ i, v (σ i) a * v i b

omit G in
theorem mat_lin (σ : Equiv.Perm (Fin (n + 1))) :
    Matrix.toEuclideanLin (mat v σ) = lin v (fun i => v (σ i)) := by
  ext x a
  simp only [lin, Matrix.toLpLin_apply, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVec,
    dotProduct, mat, PiLp.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply]
  simp only [mul_assoc, ← mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun b _ => ?_
  simp; ring

include hn in
theorem mat_vert (σ : Equiv.Perm (Fin (n + 1))) (i) :
    Matrix.toEuclideanLin (mat v σ) (v i) = v (σ i) := by
  rw [mat_lin, lin_vert hn G _ (sum_perm G σ)]

theorem mat_ext {A B : Matrix (Fin n) (Fin n) ℝ}
    (h : ∀ i, Matrix.toEuclideanLin A (v i) = Matrix.toEuclideanLin B (v i)) : A = B :=
  Matrix.toEuclideanLin.injective (ext_vert G h)

omit G in
theorem toE_mul (A B : Matrix (Fin n) (Fin n) ℝ) (x) : Matrix.toEuclideanLin (A * B) x =
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

omit G in
theorem toE_one (x) : Matrix.toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) x = x := by
  simp

include hn in
theorem mat_mul (σ τ : Equiv.Perm (Fin (n + 1))) : mat v (σ * τ) = mat v σ * mat v τ :=
  mat_ext G fun i => by rw [toE_mul, mat_vert hn G, mat_vert hn G, mat_vert hn G]; rfl

include hn in
theorem mat_one : mat v 1 = 1 :=
  mat_ext G fun i => by rw [toE_one, mat_vert hn G]; rfl

omit G in
theorem mat_star (σ : Equiv.Perm (Fin (n + 1))) : (mat v σ).transpose = mat v σ⁻¹ := by
  ext a b
  simp only [Matrix.transpose_apply, mat]
  congr 1
  rw [← Equiv.sum_comp σ (fun i => v (σ⁻¹ i) a * v i b)]
  exact sum_congr rfl fun i _ => by simp [mul_comm]

/-- the representation -/
noncomputable def rep : Equiv.Perm (Fin (n + 1)) →* Matrix.orthogonalGroup (Fin n) ℝ where
  toFun σ := ⟨mat v σ, by
    rw [Matrix.mem_orthogonalGroup_iff, mat_star, ← mat_mul hn G, mul_inv_cancel, mat_one hn G]⟩
  map_one' := Subtype.ext (mat_one hn G)
  map_mul' σ τ := Subtype.ext (mat_mul hn G σ τ)

include hn in
theorem v_inj : Function.Injective v := fun i j h => by
  by_contra hij
  have h1 := G.off i j hij
  rw [h, G.self] at h1
  have : (0 : ℝ) < 1 / n := by positivity
  linarith

end simplex
end OMA.P_mo_218808_c2
namespace OMA.P_mo_218808_c2
open Finset Bundle OMA.S_mo_218808_c2

section theta
variable {n : ℕ} (hn : 1 ≤ n) {v : Fin (n + 1) → Eu n}
abbrev Ve (n : ℕ) := Fin (n + 1) → ℝ

noncomputable def P (v : Fin (n + 1) → Eu n) : Ve n →ₗ[ℝ] Eu n where
  toFun x := ∑ i, x i • v i
  map_add' x y := by simp [add_smul, sum_add_distrib]
  map_smul' c x := by simp [mul_smul, smul_sum]

/-- the action of `O(n)` on `ℝ^{n+1}` that extends the permutation of coordinates -/
noncomputable def Th (v : Fin (n + 1) → Eu n) (g : O n) : Ve n →ₗ[ℝ] Ve n where
  toFun x i := (∑ j, x j) / (n + 1) +
    (n / (n + 1) : ℝ) * inner ℝ (v i) (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ) (P v x))
  map_add' x y := by
    ext i
    simp only [map_add, inner_add_right, Pi.add_apply, sum_add_distrib]
    ring
  map_smul' c x := by
    ext i
    simp only [map_smul, inner_smul_right, Pi.smul_apply, smul_eq_mul, ← mul_sum,
      RingHom.id_apply]
    ring

theorem Th_apply (g : O n) (x : Ve n) (i) : Th v g x i = (∑ j, x j) / (n + 1) +
    (n / (n + 1) : ℝ) * inner ℝ (v i)
      (Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ) (P v x)) := rfl

variable (G : Gram v)
include G

include hn in
theorem P_Th (g : O n) (x : Ve n) :
    P v (Th v g x) = Matrix.toEuclideanLin (g : Matrix (Fin n) (Fin n) ℝ) (P v x) := by
  change ∑ i, (Th v g x i) • v i = _
  simp only [Th_apply, add_smul, sum_add_distrib, ← smul_sum, G.sum, smul_zero, zero_add, mul_smul]
  exact frame hn G _

theorem sum_Th (g : O n) (x : Ve n) : ∑ i, Th v g x i = ∑ i, x i := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  simp only [Th_apply, sum_add_distrib, ← mul_sum, ← sum_inner, G.sum, inner_zero_left, mul_zero,
    add_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp

include hn in
theorem Th_mul (g h : O n) (x : Ve n) : Th v (g * h) x = Th v g (Th v h x) := by
  ext i
  rw [Th_apply, Th_apply, sum_Th G, P_Th hn G, ← toE_mul]
  rfl

include hn in
theorem Th_one (x : Ve n) : Th v 1 x = x := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  ext i
  have h1 : Matrix.toEuclideanLin ((1 : O n) : Matrix (Fin n) (Fin n) ℝ) (P v x) = P v x :=
    toE_one _
  have h2 : inner ℝ (v i) (P v x) = x i - (1 / n : ℝ) * (∑ j, x j - x i) := by
    change inner ℝ (v i) (∑ j, x j • v j) = _
    rw [inner_sum, ← add_sum_erase _ _ (mem_univ i), inner_smul_right, G.self,
      sum_congr rfl (fun j hj => by
        rw [inner_smul_right, G.off i j (ne_of_mem_erase hj).symm]), ← sum_mul,
      sum_erase_eq_sub (mem_univ i)]
    ring
  rw [Th_apply, h1, h2]
  field_simp
  ring

variable {ρ : Equiv.Perm (Fin (n + 1)) →* O n} (E : Extends v ρ)

omit G in
include E in
theorem Th_rho (g : O n) (σ : Equiv.Perm (Fin (n + 1))) (x : Ve n) :
    Th v (g * ρ σ) (fun i => x (σ i)) = Th v g x := by
  have h : Matrix.toEuclideanLin (ρ σ : Matrix (Fin n) (Fin n) ℝ) (P v (fun i => x (σ i)))
      = P v x := by
    change Matrix.toEuclideanLin (ρ σ : Matrix (Fin n) (Fin n) ℝ) (∑ i, x (σ i) • v i)
      = ∑ i, x i • v i
    rw [map_sum, ← Equiv.sum_comp σ (fun i => x i • v i)]
    exact sum_congr rfl fun i _ => by rw [map_smul, E σ i]
  ext i
  rw [Th_apply, Th_apply, Equiv.sum_comp σ x, ← h, ← toE_mul]
  rfl

omit G in
theorem Th_cont : Continuous fun p : O n × Ve n => Th v p.1 p.2 := by
  refine continuous_pi fun i => ?_
  have h : ∀ p : O n × Ve n, Th v p.1 p.2 i = (∑ j, p.2 j) / (n + 1) + (n / (n + 1) : ℝ) *
      ∑ a, (∑ b, (p.1 : Matrix (Fin n) (Fin n) ℝ) a b * ∑ j, p.2 j * v j b) * v i a := by
    intro p
    have hP : ∀ b, (P v p.2) b = ∑ j, p.2 j * v j b := fun b => by simp [P]
    rw [Th_apply]
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply, hP]
  simp only [h]
  have h2 : ∀ a b, Continuous fun p : O n × Ve n => (p.1 : Matrix (Fin n) (Fin n) ℝ) a b :=
    fun a b => (continuous_subtype_val.comp continuous_fst).matrix_elem a b
  have h3 : ∀ j, Continuous fun p : O n × Ve n => p.2 j :=
    fun j => (continuous_apply j).comp continuous_snd
  exact ((continuous_finsetSum _ fun j _ => h3 j).div_const _).add
    (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      (continuous_finsetSum _ fun b _ => (h2 a b).mul
        (continuous_finsetSum _ fun j _ => (h3 j).mul continuous_const)).mul continuous_const))

omit G in
theorem comp_inv (F : O n → Ve n → Ve n) (h : Continuous fun p : O n × Ve n => F p.1 p.2) :
    Continuous fun p : O n × Ve n => F p.1⁻¹ p.2 := by
  have h2 : Continuous fun p : O n × Ve n => ((p.1⁻¹, p.2) : O n × Ve n) :=
    ((continuous_inv (G := O n)).comp continuous_fst).prodMk continuous_snd
  exact h.comp h2

omit G in
theorem Th_cont_inv : Continuous fun p : O n × Ve n => Th v p.1⁻¹ p.2 :=
  comp_inv (fun g x => Th v g x) Th_cont

noncomputable def fwd (v : Fin (n + 1) → Eu n) (E : Extends v ρ) :
    Total ρ → (O n ⧸ ρ.range) × Ve n :=
  Quot.lift (fun p => ((p.1 : O n ⧸ ρ.range), Th v p.1 p.2)) (by
    rintro ⟨g, x⟩ q ⟨σ, rfl⟩
    refine Prod.ext ?_ (Th_rho E g σ x).symm
    exact QuotientGroup.eq.2 ⟨σ, by simp⟩)

noncomputable def bwd (v : Fin (n + 1) → Eu n) (ρ : Equiv.Perm (Fin (n + 1)) →* O n) :
    (O n ⧸ ρ.range) × Ve n → Total ρ :=
  fun p => Quot.mk _ (p.1.out, Th v p.1.out⁻¹ p.2)

omit G in
theorem mk_shift (g : O n) (σ : Equiv.Perm (Fin (n + 1))) (x : Ve n) :
    (Quot.mk _ (g * ρ σ, fun i => x (σ i)) : Total ρ) = Quot.mk _ (g, x) :=
  (Quot.sound ⟨σ, rfl⟩).symm

include hn E in
theorem bwd_mk (g : O n) (y : Ve n) :
    bwd v ρ ((g : O n ⧸ ρ.range), y) = Quot.mk _ (g, Th v g⁻¹ y) := by
  obtain ⟨⟨_, σ, rfl⟩, h⟩ := QuotientGroup.mk_out_eq_mul ρ.range g
  change Quot.mk _ ((g : O n ⧸ ρ.range).out, Th v ((g : O n ⧸ ρ.range).out)⁻¹ y) = _
  rw [h]
  change Quot.mk _ (g * ρ σ, Th v (g * ρ σ)⁻¹ y) = _
  rw [← mk_shift g σ]
  congr 2
  rw [mul_inv_rev, Th_mul hn G, ← map_inv]
  have := Th_rho E 1 σ⁻¹ (fun i => Th v g⁻¹ y (σ i))
  rw [one_mul, Th_one hn G] at this
  simpa using this

omit G in
theorem fwd_cont : Continuous (fwd v E) := by
  have h : Continuous fun p : O n × Ve n => ((p.1 : O n ⧸ ρ.range), Th v p.1 p.2) :=
    (QuotientGroup.continuous_mk.comp continuous_fst).prodMk Th_cont
  exact continuous_quot_lift _ h

include hn G E in
theorem bwd_cont : Continuous (bwd v ρ) := by
  have hq : IsOpenQuotientMap (Prod.map (QuotientGroup.mk : O n → O n ⧸ ρ.range)
      (id : Ve n → Ve n)) :=
    IsOpenQuotientMap.prodMap QuotientGroup.isOpenQuotientMap_mk IsOpenQuotientMap.id
  refine hq.continuous_comp_iff.1 ?_
  have h1 : bwd v ρ ∘ Prod.map (QuotientGroup.mk : O n → O n ⧸ ρ.range) (id : Ve n → Ve n)
      = fun p => Quot.mk _ (p.1, Th v p.1⁻¹ p.2) := by
    funext ⟨g, y⟩
    exact bwd_mk hn G E g y
  rw [h1]
  have h3 : Continuous fun p : O n × Ve n => Th v p.1⁻¹ p.2 := Th_cont_inv
  exact continuous_quot_mk.comp (continuous_fst.prodMk h3)

include hn G in
theorem bwd_fwd (z : Total ρ) : bwd v ρ (fwd v E z) = z := by
  obtain ⟨⟨g, x⟩, rfl⟩ := Quot.exists_rep z
  change bwd v ρ ((g : O n ⧸ ρ.range), Th v g x) = _
  rw [bwd_mk hn G E, ← Th_mul hn G, inv_mul_cancel, Th_one hn G]

include hn G in
theorem fwd_bwd (z : (O n ⧸ ρ.range) × Ve n) : fwd v E (bwd v ρ z) = z := by
  obtain ⟨b, y⟩ := z
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  rw [bwd_mk hn G E]
  change ((g : O n ⧸ ρ.range), Th v g (Th v g⁻¹ y)) = _
  rw [← Th_mul hn G, mul_inv_cancel, Th_one hn G]

noncomputable def homeo : Total ρ ≃ₜ (O n ⧸ ρ.range) × Ve n where
  toFun := fwd v E
  invFun := bwd v ρ
  left_inv := bwd_fwd hn G E
  right_inv := fwd_bwd hn G E
  continuous_toFun := fwd_cont E
  continuous_invFun := bwd_cont hn G E

theorem homeo_mk (g : O n) (x : Ve n) :
    homeo hn G E (Quot.mk _ (g, x)) = ((g : O n ⧸ ρ.range), Th v g x) := rfl

/-- the trivial bundle -/
noncomputable def triv (B : Type) [TopologicalSpace B] (n : ℕ) : RealVectorBundle B where
  F := Ve n
  E := Bundle.Trivial B (Ve n)

include hn E in
theorem exists_eta : ∃ η : RealVectorBundle (O n ⧸ ρ.range), IsEta ρ η :=
  ⟨triv _ n, (homeo hn G E).trans (Bundle.Trivial.homeomorphProd _ _).symm,
    fun g => ⟨Th v g, fun _ => rfl⟩⟩

noncomputable def ThE (g : O n) : Ve n ≃ₗ[ℝ] Ve n :=
  { Th v g with
    invFun := Th v g⁻¹
    left_inv := fun x => by
      change Th v g⁻¹ (Th v g x) = x
      rw [← Th_mul hn G, inv_mul_cancel, Th_one hn G]
    right_inv := fun x => by
      change Th v g (Th v g⁻¹ x) = x
      rw [← Th_mul hn G, mul_inv_cancel, Th_one hn G] }

include hn E in
theorem eta_triv (η : RealVectorBundle (O n ⧸ ρ.range)) (hη : IsEta ρ η) :
    ∃ Ψ : TotalSpace η.F η.E ≃ₜ (O n ⧸ ρ.range) × Ve n, ∀ b, ∃ ψ : η.E b ≃ₗ[ℝ] Ve n,
      ∀ e, Ψ ⟨b, e⟩ = (b, ψ e) := by
  obtain ⟨Φ, hΦ⟩ := hη
  refine ⟨Φ.symm.trans (homeo hn G E), fun b => ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  obtain ⟨L, hL⟩ := hΦ g
  have hinj : Function.Injective L := fun x y hxy => by
    have h1 : Φ (Quot.mk _ (g, x)) = Φ (Quot.mk _ (g, y)) := by rw [hL, hL, hxy]
    have h2 := congrArg (homeo hn G E) (Φ.injective h1)
    rw [homeo_mk, homeo_mk] at h2
    exact (ThE hn G g).injective (congrArg Prod.snd h2)
  have hsurj : Function.Surjective L := fun e => by
    obtain ⟨⟨h, x⟩, hx⟩ := Quot.exists_rep (Φ.symm ⟨(g : O n ⧸ ρ.range), e⟩)
    have h1 : Φ (Quot.mk _ (h, x)) = ⟨(g : O n ⧸ ρ.range), e⟩ := by rw [hx, Φ.apply_symm_apply]
    obtain ⟨L', hL'⟩ := hΦ h
    have h2 : (g : O n ⧸ ρ.range) = h := by
      have := congrArg TotalSpace.proj (h1.symm.trans (hL' x))
      exact this
    obtain ⟨σ, hσ⟩ := QuotientGroup.eq.1 h2
    have h3 : h = g * ρ σ := by rw [hσ]; simp
    have h4 : (Quot.mk _ (h, x) : Total ρ) = Quot.mk _ (g, fun i => x (σ⁻¹ i)) := by
      rw [← mk_shift g σ, h3]
      simp
    rw [h4, hL] at h1
    exact ⟨_, TotalSpace.mk_injective _ h1⟩
  have hbij : Function.Bijective L := ⟨hinj, hsurj⟩
  refine ⟨(LinearEquiv.ofBijective L hbij).symm.trans (ThE hn G g), fun e => ?_⟩
  obtain ⟨x, rfl⟩ := hsurj e
  have h5 : (LinearEquiv.ofBijective L hbij).symm (L x) = x :=
    (LinearEquiv.ofBijective L hbij).symm_apply_apply x
  have h6 : homeo hn G E (Φ.symm ⟨(g : O n ⧸ ρ.range), L x⟩) = ((g : O n ⧸ ρ.range), Th v g x) := by
    rw [← hL, Φ.symm_apply_apply, homeo_mk]
  exact h6.trans (congrArg (fun z => ((g : O n ⧸ ρ.range), ThE hn G g z)) h5.symm)

end theta

section general
variable {B : Type} [TopologicalSpace B] {n : ℕ}

theorem isTrivial_of (η : RealVectorBundle B) (b₀ : B)
    (Ψ : TotalSpace η.F η.E ≃ₜ B × Ve n)
    (h : ∀ b, ∃ ψ : η.E b ≃ₗ[ℝ] Ve n, ∀ e, Ψ ⟨b, e⟩ = (b, ψ e)) : η.IsTrivial := by
  obtain ⟨ψ₀, -⟩ := h b₀
  obtain ⟨A⟩ : Nonempty (Ve n ≃L[ℝ] η.F) := ⟨(ψ₀.symm.trans
    ((trivializationAt η.F η.E b₀).continuousLinearEquivAt ℝ b₀
      (mem_baseSet_trivializationAt η.F η.E b₀)).toLinearEquiv).toContinuousLinearEquiv⟩
  let T : TotalSpace η.F η.E ≃ₜ B × η.F :=
    Ψ.trans ((Homeomorph.refl B).prodCongr A.toHomeomorph)
  have hT : ∀ b, ∃ ψ : η.E b ≃ₗ[ℝ] Ve n, ∀ e, T ⟨b, e⟩ = (b, A (ψ e)) := fun b => by
    obtain ⟨ψ, hψ⟩ := h b
    refine ⟨ψ, fun e => ?_⟩
    change (Prod.map id A) (Ψ ⟨b, e⟩) = _
    rw [hψ]; rfl
  let t : Trivialization η.F (π η.F η.E) :=
    { toOpenPartialHomeomorph := T.toOpenPartialHomeomorph
      baseSet := Set.univ
      open_baseSet := isOpen_univ
      source_eq := rfl
      target_eq := Set.univ_prod_univ.symm
      proj_toFun := fun p _ => by
        obtain ⟨b, e⟩ := p
        obtain ⟨ψ, hψ⟩ := hT b
        exact congrArg Prod.fst (hψ e) }
  refine ⟨t, ⟨fun b _ => ?_⟩, rfl⟩
  obtain ⟨ψ, hψ⟩ := hT b
  have h2 : (fun x : η.E b => (t ⟨b, x⟩).2) = fun x => A (ψ x) :=
    funext fun x => congrArg Prod.snd (hψ x)
  rw [h2]
  exact ⟨fun x y => by simp, fun c x => by simp⟩

theorem coh_unit (k : ℕ) (hk : 1 ≤ k) (x : Cohomology k Unit) : x = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction x using Submodule.Quotient.induction_on with
  | _ a =>
  obtain ⟨a, ha⟩ := a
  rw [Submodule.Quotient.mk_eq_zero]
  change a ∈ LinearMap.range (delta m Unit)
  let s₀ : C(stdSimplex ℝ (Fin (m + 1 + 1)), Unit) := ⟨fun _ => (), continuous_const⟩
  have hs : ∀ s, a s = a s₀ := fun s => congrArg a (Subsingleton.elim _ _)
  rcases Nat.even_or_odd m with hm | hm
  · have h1 := congrFun (LinearMap.mem_ker.1 ha) ⟨fun _ => (), continuous_const⟩
    have h2 : ∑ i : Fin (m + 1 + 2), a s₀ = 0 :=
      Eq.trans (sum_congr rfl fun i _ => (hs _).symm) h1
    have h3 : ((m + 1 + 2 : ℕ) : ZMod 2) = 1 :=
      (ZMod.natCast_eq_one_iff_odd).2 (by obtain ⟨r, hr⟩ := hm; exact ⟨r + 1, by omega⟩)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h3, one_mul] at h2
    have h4 : a = 0 := funext fun s => (hs s).trans h2
    rw [h4]; exact Submodule.zero_mem _
  · refine ⟨fun _ => a s₀, funext fun s => ?_⟩
    have h3 : ((m + 2 : ℕ) : ZMod 2) = 1 :=
      (ZMod.natCast_eq_one_iff_odd).2 (by obtain ⟨r, hr⟩ := hm; exact ⟨r + 1, by omega⟩)
    change ∑ i : Fin (m + 2), a s₀ = a s
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h3, one_mul, hs]

theorem sw_zero (η : RealVectorBundle B) (Ψ : TotalSpace η.F η.E ≃ₜ B × Ve n)
    (h : ∀ b, ∃ ψ : η.E b ≃ₗ[ℝ] Ve n, ∀ e, Ψ ⟨b, e⟩ = (b, ψ e)) (W : StiefelWhitney)
    (k : ℕ) (hk : 1 ≤ k) : W.w η k = 0 := by
  choose ψ hψ using h
  have hc : Continuous (fun p : TotalSpace η.F η.E =>
      (⟨(), ψ p.1 p.2⟩ : TotalSpace (triv Unit n).F (triv Unit n).E)) := by
    have h1 : (fun p : TotalSpace η.F η.E =>
      (⟨(), ψ p.1 p.2⟩ : TotalSpace (triv Unit n).F (triv Unit n).E)) =
        fun p => (Bundle.Trivial.homeomorphProd Unit (Ve n)).symm ((), (Ψ p).2) := by
      funext p
      have := congrArg Prod.snd (hψ p.1 p.2)
      change _ = (⟨(), (Ψ p).2⟩ : TotalSpace (Ve n) (Bundle.Trivial Unit (Ve n)))
      rw [show (Ψ p).2 = ψ p.1 p.2 from this]
      rfl
    rw [h1]
    exact (Homeomorph.continuous _).comp
      (continuous_const.prodMk (continuous_snd.comp Ψ.continuous))
  rw [W.natural η (triv Unit n) ⟨fun _ => (), continuous_const⟩ ψ hc k,
    coh_unit k hk (W.w (triv Unit n) k), map_zero]

end general
end OMA.P_mo_218808_c2

open OMA.S_mo_218808_c2 OMA.P_mo_218808_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_218808_c2.main := by
  intro n hn v ⟨h1, h2, h3, h4⟩
  have G : Gram v := gram_of hn h1 h2 h3 h4
  refine ⟨⟨rep hn G, fun σ i => mat_vert hn G σ i, fun ρ hρ => ?_⟩, fun ρ E => ⟨?_, ?_, ?_⟩⟩
  · refine MonoidHom.ext fun σ => Subtype.ext (mat_ext G fun i => ?_)
    rw [hρ σ i]
    exact (mat_vert hn G σ i).symm
  · intro σ τ h
    refine Equiv.ext fun i => v_inj hn G ?_
    rw [← E σ i, ← E τ i, h]
  · exact exists_eta hn G E
  · intro η hη
    obtain ⟨Ψ, h⟩ := eta_triv hn G E η hη
    exact ⟨isTrivial_of η ((1 : O n) : O n ⧸ ρ.range) Ψ h, fun W =>
      ⟨W.w_zero η, fun k hk => sw_zero η Ψ h W k hk⟩⟩
