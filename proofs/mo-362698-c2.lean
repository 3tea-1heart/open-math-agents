import OMAStatements.S_mo_362698_c2

namespace OMA.P_mo_362698_c2
open Equiv OMA.S_mo_362698_c2

section general
variable {k G W : Type*} [Field k] [CharZero k] [Group G] [Fintype G] [AddCommGroup W] [Module k W]

lemma leftReg_eq (g : G) (y : MonoidAlgebra k G) : Representation.leftRegular k G g y =
    MonoidAlgebra.single g 1 * y := by
  have : Representation.leftRegular k G g = LinearMap.mulLeft k (MonoidAlgebra.single g 1) := by
    ext; simp
  rw [this]; rfl

/-- If `c` kills `W`, every equivariant map from `k[G] c` to `W` is zero. -/
lemma hom_zero (σ : Representation k G W) (c : MonoidAlgebra k G)
    (V : Subrepresentation (Representation.leftRegular k G))
    (hV : V.toSubmodule = LinearMap.range (LinearMap.mulRight k c))
    (hc : σ.asAlgebraHom c = 0)
    (φ : Representation.IntertwiningMap V.toRepresentation σ) : φ = 0 := by
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend φ.toLinearMap
  have hψ' : ∀ v : V.toSubmodule, ψ v = φ v := fun v => LinearMap.congr_fun hψ v
  let w : MonoidAlgebra k G →ₗ[k] W :=
    ∑ g : G, σ g ∘ₗ ψ ∘ₗ LinearMap.mulLeft k (MonoidAlgebra.single g⁻¹ 1)
  have hw : ∀ y, w y = σ.asAlgebraHom y (w 1) := by
    intro y
    have : w = (LinearMap.applyₗ (w 1)) ∘ₗ σ.asAlgebraHom.toLinearMap := by
      ext h
      simp only [w, LinearMap.sum_apply, LinearMap.comp_apply, MonoidAlgebra.lsingle_apply,
        LinearMap.mulLeft_apply, MonoidAlgebra.single_mul_single, mul_one,
        AlgHom.toLinearMap_apply, Representation.asAlgebraHom_single, one_smul,
        LinearMap.applyₗ_apply_apply, map_sum]
      rw [← Equiv.sum_comp (Equiv.mulLeft h)]
      refine Finset.sum_congr rfl fun g _ => ?_
      simp [mul_assoc]
    exact LinearMap.congr_fun this y
  ext v
  obtain ⟨v, hv⟩ := v
  obtain ⟨x, hx⟩ := hV ▸ hv
  have h0 : w v = 0 := by
    rw [hw, ← hx]
    simp [hc]
  have h1 : w v = (Fintype.card G : k) • φ ⟨v, hv⟩ := by
    simp only [w, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [Finset.sum_congr rfl (g := fun _ => φ ⟨v, hv⟩)]
    · simp [Nat.cast_smul_eq_nsmul]
    · intro g _
      have := hψ' (V.toRepresentation g⁻¹ ⟨v, hv⟩)
      rw [φ.isIntertwining] at this
      rw [← leftReg_eq]
      change ψ (Representation.leftRegular k G g⁻¹ v) = _ at this
      rw [this, ← Module.End.mul_apply, ← map_mul]
      simp
  rw [h0] at h1
  have h2 := (smul_eq_zero.mp h1.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero)
  exact h2

/-- If `c w ≠ 0` there is a nonzero equivariant map from `k[G] c`. -/
lemma exists_hom (σ : Representation k G W) (c : MonoidAlgebra k G)
    (V : Subrepresentation (Representation.leftRegular k G))
    (hV : V.toSubmodule = LinearMap.range (LinearMap.mulRight k c)) (w : W)
    (hc : σ.asAlgebraHom c w ≠ 0) :
    ∃ φ : Representation.IntertwiningMap V.toRepresentation σ, φ ≠ 0 := by
  refine ⟨LinearMap.intertwiningMap_of_isIntertwiningMap _ _
    (((LinearMap.applyₗ w) ∘ₗ σ.asAlgebraHom.toLinearMap) ∘ₗ V.toSubmodule.subtype) ?_, ?_⟩
  · intro g v
    change σ.asAlgebraHom (Representation.leftRegular k G g v) w = σ g (σ.asAlgebraHom v w)
    rw [leftReg_eq]
    simp
  · intro h
    have hm : c ∈ V.toSubmodule := hV ▸ ⟨1, by simp⟩
    exact hc (congrArg (fun f => f ⟨c, hm⟩) h)

end general

variable {k : Type*} [Field k] [CharZero k] {n r : ℕ} {lam : YoungDiagram}

/-- The block of a number. -/
def block (d : Fin r → ℕ) (h : ∑ i, d i = n) (z : Fin n) : Fin r :=
  ((finSigmaFinEquiv.trans (finCongr h)).symm z).1

lemma block_young (d : Fin r → ℕ) (h : ∑ i, d i = n) (s) (z : Fin n) :
    block d h (youngEmbedding d h s z) = block d h z := by
  simp [block, youngEmbedding, Equiv.permCongrHom, Equiv.permCongr_apply,
    Perm.sigmaCongrRightHom, Perm.sigmaCongrRight]

lemma swap_mem (d : Fin r → ℕ) (h : ∑ i, d i = n) (z w : Fin n) (hzw : block d h z = block d h w) :
    ∃ s, youngEmbedding d h s = swap z w := by
  obtain ⟨⟨i, a⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr h)).surjective z
  obtain ⟨⟨j, b⟩, rfl⟩ := (finSigmaFinEquiv.trans (finCongr h)).surjective w
  simp only [block, Equiv.symm_apply_apply] at hzw
  subst hzw
  refine ⟨Pi.mulSingle i (swap a b), ?_⟩
  have h1 : Perm.sigmaCongrRightHom (fun i => Fin (d i)) (Pi.mulSingle i (swap a b)) =
      swap ⟨i, a⟩ ⟨i, b⟩ := by
    ext1 ⟨j, c⟩
    change (⟨j, _⟩ : Σ i, Fin (d i)) = _
    by_cases hj : j = i
    · subst hj
      simp only [Pi.mulSingle_eq_same, swap_apply_def, Sigma.mk.injEq, heq_eq_eq, true_and]
      split_ifs <;> rfl
    · rw [swap_apply_of_ne_of_ne (by simp [hj]) (by simp [hj])]
      simp [Pi.mulSingle_eq_of_ne hj]
  change (finSigmaFinEquiv.trans (finCongr h)).permCongr _ = _
  rw [h1]
  exact Equiv.symm_trans_swap_trans _ _ _

/-- The class of `g` in the induced representation. -/
noncomputable def cl (k : Type*) [Field k] (d : Fin r → ℕ) (h : ∑ i, d i = n) (g : Perm (Fin n)) :
    Representation.IndV (youngEmbedding d h) (Representation.trivial k (∀ i, Perm (Fin (d i))) k) :=
  Representation.IndV.mk _ _ g 1

lemma rows_cl (d : Fin r → ℕ) (h : ∑ i, d i = n) (g g' : Perm (Fin n)) :
    tensorRows k d h g (cl k d h g') = cl k d h (g' * g⁻¹) :=
  Representation.ind_mk _ _ _ _ _

lemma cl_mul (d : Fin r → ℕ) (h : ∑ i, d i = n) (s) (g : Perm (Fin n)) :
    cl k d h (youngEmbedding d h s * g) = cl k d h g := by
  have := Representation.Coinvariants.mk_self_apply (Representation.tprod
    ((Representation.leftRegular k (Perm (Fin n))).comp (youngEmbedding d h))
    (Representation.trivial k (∀ i, Perm (Fin (d i))) k)) s
    ((MonoidAlgebra.single g 1) ⊗ₜ (1 : k))
  simpa [cl] using this

lemma kill (T : lam.cells ≃ Fin n) (d : Fin r → ℕ) (h : ∑ i, d i = n) (hr : r < lam.colLen 0) :
    (tensorRows k d h).asAlgebraHom (youngSymmetrizer k T) = 0 := by
  rw [youngSymmetrizer, map_mul]
  convert mul_zero _
  apply Representation.IndV.hom_ext
  intro g
  ext
  change (tensorRows k d h).asAlgebraHom _ (cl k d h g) = 0
  have hc : ∀ i : Fin (lam.colLen 0), ((i : ℕ), 0) ∈ lam.cells := fun i => by
    simpa using YoungDiagram.mem_iff_lt_colLen.mpr i.2
  obtain ⟨i, j, hij, hb⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (lam.colLen 0) => block d h (g (T ⟨_, hc i⟩))) (by simpa using hr)
  set x := T ⟨_, hc i⟩ with hx
  set y := T ⟨_, hc j⟩ with hy
  have hxy : x ≠ y := by
    intro e
    have := T.injective e
    simp only [Subtype.mk.injEq, Prod.mk.injEq, and_true] at this
    exact hij (Fin.ext this)
  have hcol : col T x = col T y := by simp [col, hx, hy]
  have hsw : ∀ z, col T (swap x y z) = col T z := by
    intro z
    rw [swap_apply_def]
    split_ifs with h1 h2
    · rw [h1, hcol]
    · rw [h2, hcol]
    · rfl
  obtain ⟨s, hs⟩ := swap_mem d h (g x) (g y) hb
  simp only [map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single, LinearMap.smul_apply,
    rows_cl]
  refine Finset.sum_involution (fun q _ => q * swap x y) ?_ ?_ ?_ ?_
  · intro q _
    have : cl k d h (g * (q * swap x y)⁻¹) = cl k d h (g * q⁻¹) := by
      rw [← cl_mul d h s (g * q⁻¹), hs, Equiv.swap_apply_apply]
      congr 1
      simp [mul_assoc]
    rw [this, ← add_smul]
    simp [Perm.sign_swap hxy]
  · intro q _ _ e
    exact hxy (swap_eq_one_iff.mp (mul_eq_left.mp e))
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    intro z
    rw [Perm.mul_apply, hq, hsw]
  · intro q _
    simp [mul_assoc]

lemma young_ne (T : lam.cells ≃ Fin n) (hr : lam.colLen 0 ≤ r) :
    ∃ (d : Fin r → ℕ) (h : ∑ i, d i = n), ∃ w,
      (tensorRows k d h).asAlgebraHom (youngSymmetrizer k T) w ≠ 0 := by
  have hrow : ∀ x, row T x < r := fun x => by
    have h1 : ((T.symm x).1.1, (T.symm x).1.2) ∈ lam := (T.symm x).2
    have h2 : ((T.symm x).1.1, 0) ∈ lam := lam.up_left_mem le_rfl (Nat.zero_le _) h1
    exact (YoungDiagram.mem_iff_lt_colLen.mp h2).trans_le hr
  let R : Fin n → Fin r := fun x => ⟨row T x, hrow x⟩
  let d : Fin r → ℕ := fun i => Fintype.card {x // R x = i}
  let e : Fin n ≃ Σ i, Fin (d i) := (Equiv.sigmaFiberEquiv R).symm.trans
    (Equiv.sigmaCongrRight fun i => Fintype.equivFin _)
  have h : ∑ i, d i = n := by
    simpa using (Fintype.card_congr e).symm
  let g₀ : Perm (Fin n) := e.trans (finSigmaFinEquiv.trans (finCongr h))
  have hg₀ : ∀ x, block d h (g₀ x) = R x := fun x => by
    simp only [block, g₀, Equiv.trans_apply, Equiv.symm_trans_apply, Equiv.symm_apply_apply]
    rfl
  classical
  let χ : Perm (Fin n) → k := fun g => if ∀ x, block d h (g x) = R x then 1 else 0
  let f : TensorProduct k (MonoidAlgebra k (Perm (Fin n))) k →ₗ[k] k :=
    TensorProduct.lift (LinearMap.lsmul k k ∘ₗ
      Finsupp.linearCombination k χ ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap)
  have hf : ∀ g a, f (MonoidAlgebra.single g 1 ⊗ₜ a) = χ g * a := by
    intro g a
    simp [f]
  let L : Representation.IndV (youngEmbedding d h)
      (Representation.trivial k (∀ i, Perm (Fin (d i))) k) →ₗ[k] k :=
    Representation.Coinvariants.lift _ f (by
      intro s
      apply TensorProduct.ext
      apply MonoidAlgebra.lhom_ext'
      intro g
      ext
      simp [hf, χ, block_young])
  have hL : ∀ g, L (cl k d h g) = χ g := fun g => by
    change f (MonoidAlgebra.single g 1 ⊗ₜ (1 : k)) = _
    rw [hf, mul_one]
  refine ⟨d, h, cl k d h g₀, fun h0 => ?_⟩
  have h1 := congrArg L h0
  simp only [youngSymmetrizer, Finset.sum_mul_sum, MonoidAlgebra.single_mul_single, one_mul,
    map_sum, LinearMap.sum_apply, Representation.asAlgebraHom_single, LinearMap.smul_apply,
    rows_cl, map_smul, hL, map_zero] at h1
  have h2 : ∀ p : Perm (Fin n), (∀ x, row T (p x) = row T x) → ∀ q : Perm (Fin n),
      (∀ x, col T (q x) = col T x) → χ (g₀ * (p * q)⁻¹) = if q = 1 then 1 else 0 := by
    intro p hp q hq
    have hiff : (∀ x, block d h ((g₀ * (p * q)⁻¹) x) = R x) ↔ q = 1 := by
      simp only [Perm.mul_apply, hg₀]
      constructor
      · intro H
        ext1 x
        have h3 := H (p (q x))
        rw [show (p * q)⁻¹ (p (q x)) = x by simp [mul_inv_rev], Fin.ext_iff] at h3
        simp only [R, Perm.mul_apply, hp] at h3
        have h4 := hq x
        apply T.symm.injective
        exact Subtype.ext (Prod.ext h3.symm h4)
      · rintro rfl x
        apply Fin.ext
        have := hp (p⁻¹ x)
        rw [show p (p⁻¹ x) = x by simp] at this
        simp [R, this]
    simp only [χ, hiff]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : k))] at h1
  · simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_eq_zero,
      Finset.card_eq_zero] at h1
    exact Finset.notMem_empty (1 : Perm (Fin n)) (h1 ▸ by simp)
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    rw [Finset.sum_eq_single_of_mem 1 (by simp)]
    · rw [h2 p hp 1 (by simp)]; simp
    · intro q hq hq1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rw [h2 p hp q hq]; simp [hq1]

end OMA.P_mo_362698_c2

open OMA.S_mo_362698_c2 OMA.P_mo_362698_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_362698_c2.main := by
  intro k _ _ n r lam T
  constructor
  · rintro ⟨d, h, hm⟩
    by_contra hr
    apply hm
    have := kill (k := k) T d h (not_le.mp hr)
    have : Subsingleton (Representation.IntertwiningMap (specht k T).toRepresentation
        (tensorRows k d h)) :=
      ⟨fun a b => by rw [hom_zero _ _ _ rfl this a, hom_zero _ _ _ rfl this b]⟩
    exact Module.finrank_zero_of_subsingleton
  · intro hr
    obtain ⟨d, h, w, hw⟩ := young_ne (k := k) T hr
    refine ⟨d, h, ?_⟩
    obtain ⟨φ, hφ⟩ := exists_hom _ _ (specht k T) rfl w hw
    have : Nontrivial (Representation.IntertwiningMap (specht k T).toRepresentation
        (tensorRows k d h)) := ⟨φ, 0, hφ⟩
    exact Module.finrank_pos.ne'
