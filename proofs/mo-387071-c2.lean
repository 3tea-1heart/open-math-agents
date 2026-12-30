import OMAStatements.S_mo_387071_c2
open CategoryTheory Module
namespace OMA.P_mo_387071_c2
open OMA.S_mo_387071_c2
variable {G : Type} [Group G]

lemma schur (V : FDRep ℂ G) [Simple V] (T : V →ₗ[ℂ] V) (hT : ∀ g, V.ρ g ∘ₗ T = T ∘ₗ V.ρ g) :
    ∃ c : ℂ, T = c • LinearMap.id := by
  have h1 : finrank ℂ (V ⟶ V) = 1 := finrank_endomorphism_simple_eq_one ℂ V
  rw [← LinearEquiv.finrank_eq (Representation.linHom.invariantsEquivFDRepHom V V)] at h1
  have key : ∀ S : V →ₗ[ℂ] V, (∀ g, V.ρ g ∘ₗ S = S ∘ₗ V.ρ g) →
      S ∈ Representation.invariants (Representation.linHom V.ρ V.ρ) := by
    intro S hS g
    rw [Representation.linHom_apply, ← LinearMap.comp_assoc, hS g, LinearMap.comp_assoc]
    rw [← Module.End.mul_eq_comp (V.ρ g), ← map_mul]
    simp
    rfl
  have hid := key LinearMap.id (fun g => rfl)
  have hne : (⟨LinearMap.id, hid⟩ :
      Representation.invariants (Representation.linHom V.ρ V.ρ)) ≠ 0 := by
    intro h
    have h0 : (LinearMap.id : V →ₗ[ℂ] V) = 0 := congrArg Subtype.val h
    have hs : ∀ S : Representation.invariants (Representation.linHom V.ρ V.ρ), S = 0 := by
      intro S
      apply Subtype.ext
      change S.1 = 0
      rw [← LinearMap.comp_id S.1]
      have : (LinearMap.id : V →ₗ[ℂ] V) = 0 := h0
      rw [this, LinearMap.comp_zero]
    have : Subsingleton (Representation.invariants (Representation.linHom V.ρ V.ρ)) :=
      ⟨fun a b => (hs a).trans (hs b).symm⟩
    rw [finrank_zero_of_subsingleton] at h1
    exact zero_ne_one h1
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hne).mp h1 ⟨T, key T hT⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

lemma simple_of [Finite G] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) [ρ.IsIrreducible] : Simple (FDRep.of ρ) := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  rw [FDRep.simple_iff_end_is_rank_one,
    ← LinearEquiv.finrank_eq (Representation.linHom.invariantsEquivFDRepHom _ _)]
  exact (Representation.invariantsEquivIntertwiningMap ρ ρ).finrank_eq.trans
    (Representation.IsIrreducible.finrank_intertwiningMap_self ρ)

lemma pos (V : FDRep ℂ G) [Simple V] : (finrank ℂ V : ℂ) ≠ 0 := by
  intro h
  have h1 : finrank ℂ (V ⟶ V) = 1 := finrank_endomorphism_simple_eq_one ℂ V
  have h2 : finrank ℂ V = 0 := by exact_mod_cast h
  have : Subsingleton V := finrank_zero_iff.mp h2
  rw [← LinearEquiv.finrank_eq (Representation.linHom.invariantsEquivFDRepHom V V),
    finrank_zero_of_subsingleton] at h1
  exact zero_ne_one h1

lemma act_simple [Finite G] (z : MonoidAlgebra ℂ G)
    (h : ∀ V : FDRep ℂ G, Simple V → Representation.asAlgebraHom V.ρ z = 0)
    (M : Type) [AddCommGroup M] [Module ℂ M] [Module (MonoidAlgebra ℂ G) M]
    [IsScalarTower ℂ (MonoidAlgebra ℂ G) M]
    [hs : IsSimpleModule (MonoidAlgebra ℂ G) M] (m : M) : z • m = 0 := by
  have : Module.Finite ℂ (MonoidAlgebra ℂ G) := inferInstance
  have : FiniteDimensional ℂ M := Module.Finite.trans (MonoidAlgebra ℂ G) _
  let ρ : Representation ℂ G M := Representation.ofModule' M
  have hρ : Representation.asAlgebraHom ρ = Algebra.lsmul ℂ ℂ M := by
    simp only [ρ, Representation.asAlgebraHom, Representation.ofModule']
    exact Equiv.apply_symm_apply _ _
  let e : ρ.asModule ≃ₗ[MonoidAlgebra ℂ G] M :=
    { ρ.asModuleEquiv with
      map_smul' := fun r x => by
        have := Representation.asModuleEquiv_map_smul ρ r x
        rw [hρ] at this
        exact this }
  have : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule := IsSimpleModule.congr e
  have hirr : ρ.IsIrreducible := (Representation.irreducible_iff_isSimpleModule_asModule ρ).mpr this
  have h1 := h (FDRep.of ρ) (simple_of ρ)
  rw [FDRep.of_ρ', hρ] at h1
  exact congrArg (fun T : M →ₗ[ℂ] M => T m) h1

/-- an element of the group algebra acting as zero on all simple representations is zero -/
lemma eq_zero_of_act [Finite G] (z : MonoidAlgebra ℂ G)
    (h : ∀ V : FDRep ℂ G, Simple V → Representation.asAlgebraHom V.ρ z = 0) : z = 0 := by
  have : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  have h0 : z ∈ Ring.jacobson (MonoidAlgebra ℂ G) := by
    rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
    intro I hI
    have hs : IsSimpleModule (MonoidAlgebra ℂ G) (MonoidAlgebra ℂ G ⧸ I) :=
      isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp hI)
    have := act_simple z h (MonoidAlgebra ℂ G ⧸ I) (Submodule.Quotient.mk 1)
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this
    simpa using this
  rw [IsSemisimpleRing.jacobson_eq_bot] at h0
  exact h0

lemma comm_sum [Fintype G] (V : FDRep ℂ G) (f : G → ℂ) (hf : ∀ g h, f (h * g * h⁻¹) = f g) (h : G) :
    V.ρ h ∘ₗ (∑ g, f g • V.ρ g) = (∑ g, f g • V.ρ g) ∘ₗ V.ρ h := by
  rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (MulAut.conj h).toEquiv _ _ (fun g => ?_)
  simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, hf,
    mul_smul_comm, smul_mul_assoc, ← map_mul]
  congr 1
  congr 1
  group

lemma sum_scalar [Fintype G] (V : FDRep ℂ G) [Simple V] (f : G → ℂ)
    (hf : ∀ g h, f (h * g * h⁻¹) = f g) :
    ∑ g, f g • V.ρ g = ((∑ g, f g * V.character g) / finrank ℂ V) • LinearMap.id := by
  obtain ⟨c, hc⟩ := schur V _ (comm_sum V f hf)
  have ht := congrArg (LinearMap.trace ℂ V) hc
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_id] at ht
  have hd := pos V
  rw [hc]
  congr 1
  rw [eq_div_iff hd, ← ht]
  rfl

lemma orth [Fintype G] (V W : FDRep ℂ G) [Simple V] [Simple W] [Decidable (Nonempty (V ≅ W))] :
    ∑ g : G, V.character g * W.character g⁻¹ =
      if Nonempty (V ≅ W) then (Fintype.card G : ℂ) else 0 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have := invertibleOfNonzero hc
  have h := FDRep.char_orthonormal V W
  rw [inv_mul_eq_iff_eq_mul₀ hc] at h
  rw [h]
  split_ifs <;> simp

lemma reg {ι : Type} [Fintype G] [Fintype ι] {V : ι → FDRep ℂ G} (hV : IsCompleteIrreps V)
    [DecidableEq G] (g : G) :
    ∑ i, (finrank ℂ (V i) : ℂ) * (V i).character g = if g = 1 then (Fintype.card G : ℂ) else 0 := by
  classical
  obtain ⟨hs, hinj, hall⟩ := hV
  let f : G → ℂ := fun g => (if g⁻¹ = 1 then (Fintype.card G : ℂ) else 0)
    - ∑ i, (finrank ℂ (V i) : ℂ) * (V i).character g⁻¹
  have hf : ∀ g h, f (h * g * h⁻¹) = f g := by
    intro g h
    have e : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
    simp only [f, e, FDRep.char_conj, conj_eq_one_iff]
  have hz : (∑ g, MonoidAlgebra.single g (f g) : MonoidAlgebra ℂ G) = 0 := by
    apply eq_zero_of_act
    intro W hW
    simp only [map_sum, Representation.asAlgebraHom_single]
    rw [sum_scalar W f hf]
    obtain ⟨j, ⟨φ⟩⟩ := hall W hW
    have hj := hs j
    have : ∑ g, f g * W.character g = 0 := by
      rw [FDRep.char_iso φ]
      simp only [f, sub_mul, Finset.sum_sub_distrib, inv_eq_one, ite_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_mul, FDRep.char_one]
      rw [Finset.sum_comm]
      have : ∀ i, ∑ g : G, (finrank ℂ (V i) : ℂ) * (V i).character g⁻¹ * (V j).character g
          = if i = j then (finrank ℂ (V i) : ℂ) * (Fintype.card G : ℂ) else 0 := by
        intro i
        have hi := hs i
        have h1 := orth (V j) (V i)
        simp_rw [mul_assoc, ← Finset.mul_sum, mul_comm ((V i).character _)]
        rw [h1]
        by_cases hij : i = j
        · subst hij
          rw [if_pos ⟨Iso.refl _⟩, if_pos rfl]
        · rw [if_neg (fun h => hij (hinj j i h).symm), if_neg hij, mul_zero]
      simp_rw [this]
      simp [mul_comm]
    rw [this]; simp
  have h2 : f g⁻¹ = 0 := by
    have := congrArg (fun z : MonoidAlgebra ℂ G => z.coeff g⁻¹) hz
    simpa [Finsupp.single_apply] using this
  simp only [f, inv_inv] at h2
  exact (sub_eq_zero.mp h2).symm

lemma sum_comm_word [Fintype G] (V : FDRep ℂ G) [Simple V] :
    ∑ p : G × G, V.ρ (p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
      = (((Fintype.card G : ℂ) / finrank ℂ V) ^ 2) • LinearMap.id := by
  classical
  have hd := pos V
  have h1 : ∀ b : G, ∑ a : G, V.ρ (a * b * a⁻¹)
      = ((Fintype.card G : ℂ) * V.character b / finrank ℂ V) • LinearMap.id := by
    intro b
    obtain ⟨c, hc⟩ := schur V (∑ a : G, V.ρ (a * b * a⁻¹)) (by
      intro g
      rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul]
      refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a => ?_)
      simp only [Equiv.coe_mulLeft, ← map_mul]
      congr 1
      group)
    have ht := congrArg (LinearMap.trace ℂ V) hc
    simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_id] at ht
    have h2 : ∀ a : G, LinearMap.trace ℂ V (V.ρ (a * b * a⁻¹)) = V.character b :=
      fun a => FDRep.char_conj V b a
    simp only [h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
    rw [hc, ht, mul_div_cancel_right₀ _ hd]
  have h3 : ∑ b : G, V.character b • V.ρ b⁻¹
      = ((Fintype.card G : ℂ) / finrank ℂ V) • LinearMap.id := by
    have e : ∑ b : G, V.character b • V.ρ b⁻¹ = ∑ b : G, V.character b⁻¹ • V.ρ b :=
      Fintype.sum_equiv (Equiv.inv G) _ _ (fun b => by simp)
    have h4 := sum_scalar V (fun b => V.character b⁻¹) (by
      intro g h
      have : (h * g * h⁻¹)⁻¹ = h * g⁻¹ * h⁻¹ := by group
      rw [this, FDRep.char_conj])
    have h5 := orth V V
    rw [if_pos ⟨Iso.refl _⟩] at h5
    rw [e, h4]
    simp_rw [mul_comm (V.character _⁻¹)]
    rw [h5]
  rw [Fintype.sum_prod_type_right]
  have h6 : ∀ b : G, ∑ a : G, V.ρ (a * b * a⁻¹ * b⁻¹)
      = ((Fintype.card G : ℂ) / finrank ℂ V) • (V.character b • V.ρ b⁻¹) := by
    intro b
    simp only [map_mul V.ρ (_ * _⁻¹) b⁻¹]
    rw [← Finset.sum_mul, h1 b, smul_mul_assoc, smul_smul]
    congr 1
    ring
  simp only [h6]
  rw [← Finset.smul_sum, h3, smul_smul, sq]

lemma sum_sq_word [Fintype G] (V : FDRep ℂ G) [Simple V] :
    ∑ a : G, V.ρ (a ^ 2)
      = ((Fintype.card G : ℂ) * indicator 2 V / finrank ℂ V) • LinearMap.id := by
  have hd := pos V
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  obtain ⟨c, hc'⟩ := schur V (∑ a : G, V.ρ (a ^ 2)) (by
    intro g
    rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, Finset.mul_sum, Finset.sum_mul]
    refine Fintype.sum_equiv (MulAut.conj g).toEquiv _ _ (fun a => ?_)
    simp only [MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, ← map_mul, conj_pow]
    congr 1
    group)
  have ht := congrArg (LinearMap.trace ℂ V) hc'
  simp only [map_sum, map_smul, smul_eq_mul, LinearMap.trace_id] at ht
  rw [hc', indicator, mul_div_cancel₀ _ hc]
  congr 1
  rw [eq_div_iff hd, ← ht]
  rfl

lemma sum_ofFn {A : Type} [Fintype A] (V : FDRep ℂ G) (u : A → G) (n : ℕ) :
    ∑ x : Fin n → A, V.ρ (List.ofFn fun i => u (x i)).prod = (∑ a, V.ρ (u a)) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n + 1) => A)) _ _ (fun p => ?_)).symm
    simp [Fin.consEquiv, List.ofFn_succ]

lemma sum_char_ofFn [Fintype G] {A : Type} [Fintype A] (V : FDRep ℂ G) (u : A → G) (n : ℕ) (c : ℂ)
    (h : ∑ a, V.ρ (u a) = c • LinearMap.id) :
    ∑ x : Fin n → A, V.character (List.ofFn fun i => u (x i)).prod = c ^ n * finrank ℂ V := by
  have h1 := congrArg (LinearMap.trace ℂ V) (sum_ofFn V u n)
  rw [h, smul_pow, ← Module.End.one_eq_id, one_pow, map_smul, LinearMap.trace_one, map_sum] at h1
  exact h1

lemma pairs_bij (A : Type) [Fintype A] (g : ℕ) : Function.Bijective
    (fun (x : Fin (2 * g) → A) (i : Fin g) =>
      ((x ⟨2 * i, by omega⟩, x ⟨2 * i + 1, by omega⟩) : A × A)) := by
  classical
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro x y h
    funext k
    have h1 := congrFun h ⟨k / 2, by omega⟩
    simp only [Prod.mk.injEq] at h1
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
    · have e : k = ⟨2 * (k / 2), by omega⟩ := Fin.ext (by simp only; omega)
      rw [e]; exact h1.1
    · have e : k = ⟨2 * (k / 2) + 1, by omega⟩ := Fin.ext (by simp only; omega)
      rw [e]; exact h1.2
  · simp [pow_mul, sq]

lemma lift_orientable (g : ℕ) (x : Fin (2 * g) → G) :
    FreeGroup.lift x (orientableWord g) = (List.ofFn fun i : Fin g =>
      (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹)
        (x ⟨2 * i, by omega⟩, x ⟨2 * i + 1, by omega⟩)).prod := by
  rw [orientableWord, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

lemma lift_nonorientable (n : ℕ) (x : Fin n → G) :
    FreeGroup.lift x (nonorientableWord n) = (List.ofFn fun i : Fin n =>
      (fun a : G => a ^ 2) (x i)).prod := by
  rw [nonorientableWord, map_list_prod, List.map_ofFn]
  congr 2
  funext i
  simp

lemma weight_orientable [Fintype G] (V : FDRep ℂ G) [Simple V] (g : ℕ) :
    weight (orientableWord g) V = (finrank ℂ V : ℂ) ^ (1 - 2 * g : ℤ) := by
  have hd := pos V
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weight]
  simp_rw [lift_orientable]
  have := (pairs_bij G g).sum_comp (fun y : Fin g → G × G => V.character (List.ofFn fun i =>
      (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (y i)).prod)
  rw [this, sum_char_ofFn V _ g _ (sum_comm_word V), ← pow_mul, div_pow, zpow_sub₀ hd, zpow_one]
  have e : ((finrank ℂ V : ℂ)) ^ (2 * g : ℤ) = (finrank ℂ V : ℂ) ^ (2 * g) := by
    rw [← zpow_natCast]; push_cast; rfl
  rw [e]
  field_simp

lemma weight_nonorientable [Fintype G] (V : FDRep ℂ G) [Simple V] (n : ℕ) :
    weight (nonorientableWord n) V
      = indicator 2 V ^ n * (finrank ℂ V : ℂ) ^ (1 - n : ℤ) := by
  have hd := pos V
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [weight]
  simp_rw [lift_nonorientable]
  rw [sum_char_ofFn V _ n _ (sum_sq_word V), div_pow, mul_pow, zpow_sub₀ hd, zpow_one, zpow_natCast]
  field_simp

/-- homomorphisms from a presented group are solutions of the relations -/
def homEquiv {k : ℕ} (R : Set (FreeGroup (Fin k))) :
    (PresentedGroup R →* G) ≃ {x : Fin k → G // ∀ r ∈ R, FreeGroup.lift x r = 1} where
  toFun f := ⟨fun i => f (PresentedGroup.of i), fun r hr => by
    have h : FreeGroup.lift (fun i => f (PresentedGroup.of i)) = f.comp (PresentedGroup.mk R) := by
      ext i
      simp [PresentedGroup.of]
    rw [h, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
  invFun x := PresentedGroup.toGroup x.2
  left_inv f := by
    ext i
    simp
  right_inv x := by
    apply Subtype.ext
    funext i
    simp

lemma count [Fintype G] [DecidableEq G] {k : ℕ} (R : Set (FreeGroup (Fin k)))
    [DecidablePred fun x : Fin k → G => ∀ r ∈ R, FreeGroup.lift x r = 1] (c : ℂ) :
    ∑ x : Fin k → G, (if ∀ r ∈ R, FreeGroup.lift x r = 1 then c else 0)
      = c * Nat.card (PresentedGroup R →* G) := by
  rw [Nat.card_congr (homEquiv R), Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

lemma one_relator {ι : Type} [Fintype G] [Fintype ι] {V : ι → FDRep ℂ G} (hV : IsCompleteIrreps V)
    (k : ℕ) (w : FreeGroup (Fin k)) :
    ∑ i, (finrank ℂ (V i) : ℂ) * weight w (V i)
      = (Fintype.card G : ℂ) ^ ((2 - k : ℤ) - 1) * Nat.card (PresentedGroup {w} →* G) := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := count (G := G) {w} (Fintype.card G : ℂ)
  simp only [Set.mem_singleton_iff, forall_eq] at h1
  simp only [weight, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [reg hV]
  rw [h1]
  have e : ((2 - k : ℤ) - 1) = 1 - k := by ring
  rw [e, zpow_sub₀ hc, zpow_one, zpow_natCast]
  ring

lemma finite_pres {ι : Type} [Fintype G] [Fintype ι] {V : ι → FDRep ℂ G} (hV : IsCompleteIrreps V)
    (k r : ℕ) (w : Fin r → FreeGroup (Fin k)) :
    ∑ i : Fin r → ι, (∏ j, (finrank ℂ (V (i j)) : ℂ)) * jointWeight w (fun j => V (i j))
      = (Fintype.card G : ℂ) ^ ((1 - k + r : ℤ) - 1)
        * Nat.card (PresentedGroup (Set.range w) →* G) := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have h1 := count (G := G) (Set.range w) ((Fintype.card G : ℂ) ^ r)
  simp only [Set.forall_mem_range] at h1
  simp only [jointWeight, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h2 : ∀ x : Fin k → G, ∑ i : Fin r → ι, (∏ j, (finrank ℂ (V (i j)) : ℂ)) *
      ∏ j, (V (i j)).character (FreeGroup.lift x (w j))
      = if ∀ j, FreeGroup.lift x (w j) = 1 then (Fintype.card G : ℂ) ^ r else 0 := by
    intro x
    simp only [← Finset.prod_mul_distrib]
    rw [← Fintype.prod_sum
      (fun j i => (finrank ℂ (V i) : ℂ) * (V i).character (FreeGroup.lift x (w j)))]
    simp only [reg hV]
    split_ifs with h
    · simp [h]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
  simp only [h2]
  rw [h1]
  have e : ((1 - k + r : ℤ) - 1) = r - k := by ring
  rw [e, zpow_sub₀ hc, zpow_natCast, zpow_natCast]
  ring

def homZ3 : (Multiplicative (ZMod 3) →* G) ≃ {g : G // g ^ 3 = 1} where
  toFun f := ⟨f (Multiplicative.ofAdd 1), by
    rw [← map_pow]
    have : (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 := by decide
    rw [this, map_one]⟩
  invFun g := AddMonoidHom.toMultiplicativeLeft
    (ZMod.lift 3 ⟨zmultiplesHom (Additive G) (Additive.ofMul g.1), by
      simp only [zmultiplesHom_apply]
      exact congrArg Additive.ofMul (by exact_mod_cast g.2 : g.1 ^ (3 : ℤ) = 1)⟩)
  left_inv f := by
    apply MonoidHom.ext
    intro x
    obtain ⟨n, rfl⟩ : ∃ n : ℤ, Multiplicative.ofAdd ((n : ℤ) : ZMod 3) = x :=
      ⟨(Multiplicative.toAdd x).val, by simp⟩
    have h : Multiplicative.ofAdd ((n : ℤ) : ZMod 3) = Multiplicative.ofAdd (1 : ZMod 3) ^ n := by
      rw [← ofAdd_zsmul, zsmul_one]
    rw [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd, ZMod.lift_coe, h, map_zpow]
    rfl
  right_inv g := by
    apply Subtype.ext
    have h : (1 : ZMod 3) = ((1 : ℤ) : ZMod 3) := by simp
    simp only [AddMonoidHom.toMultiplicativeLeft_apply_apply, toAdd_ofAdd]
    rw [h, ZMod.lift_coe]
    simp

lemma z3 {ι : Type} [Fintype G] [Fintype ι] {V : ι → FDRep ℂ G} (hV : IsCompleteIrreps V) :
    ∑ i, (finrank ℂ (V i) : ℂ) * indicator 3 (V i)
      = Nat.card (Multiplicative (ZMod 3) →* G) := by
  classical
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [indicator, mul_div_assoc', ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [reg hV]
  rw [Nat.card_congr homZ3, Nat.card_eq_fintype_card, Fintype.card_subtype,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_right₀ _ hc]

lemma exists_complete (G : Type) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (V : ι → FDRep ℂ G), IsCompleteIrreps V := by
  classical
  let C : Set (G → ℂ) := {χ | ∃ W : FDRep ℂ G, Simple W ∧ W.character = χ}
  have hC : ∀ c : C, ∃ W : FDRep ℂ G, Simple W ∧ W.character = c.1 := fun c => c.2
  choose V hs hchar using hC
  have hc : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have iso_of : ∀ A B : FDRep ℂ G, Simple A → Simple B → A.character = B.character →
      Nonempty (A ≅ B) := by
    intro A B hA hB h
    by_contra hn
    have h1 := orth A B
    have h2 := orth A A
    rw [if_neg hn, ← h] at h1
    rw [if_pos ⟨Iso.refl _⟩, h1] at h2
    exact hc h2.symm
  have hli : LinearIndependent ℂ (fun c : C => c.1) := by
    rw [linearIndependent_iff']
    intro s a ha c hcs
    have hsc := hs c
    have h1 : ∑ g : G, (∑ i ∈ s, a i • i.1) g * (V c).character g⁻¹ = 0 := by
      rw [ha]; simp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul] at h1
    rw [Finset.sum_comm] at h1
    have h2 : ∀ i ∈ s, ∑ g : G, a i * i.1 g * (V c).character g⁻¹
        = if i = c then a c * Fintype.card G else 0 := by
      intro i _
      have hsi := hs i
      simp_rw [mul_assoc, ← Finset.mul_sum, ← hchar i]
      rw [orth]
      by_cases hic : i = c
      · subst hic
        rw [if_pos ⟨Iso.refl _⟩, if_pos rfl]
      · rw [if_neg, if_neg hic, mul_zero]
        rintro ⟨φ⟩
        exact hic (Subtype.ext (by rw [← hchar i, ← hchar c, FDRep.char_iso φ]))
    rw [Finset.sum_congr rfl h2, Finset.sum_ite_eq' s c, if_pos hcs] at h1
    exact (mul_eq_zero.mp h1).resolve_right hc
  have : Finite C := hli.finite
  refine ⟨C, Fintype.ofFinite C, V, hs, ?_, ?_⟩
  · rintro i j ⟨φ⟩
    exact Subtype.ext (by rw [← hchar i, ← hchar j, FDRep.char_iso φ])
  · intro W hW
    exact ⟨⟨W.character, W, hW, rfl⟩, iso_of _ _ hW (hs _) (hchar ⟨W.character, W, hW, rfl⟩).symm⟩

lemma dim_one {G : Type} [CommGroup G] (V : FDRep ℂ G) [Simple V] : finrank ℂ V = 1 := by
  have hd := pos V
  have h1 : ∀ T : V →ₗ[ℂ] V, ∃ c : ℂ, c • (LinearMap.id : V →ₗ[ℂ] V) = T := by
    intro T
    obtain ⟨c, hc⟩ := schur V T (by
      intro g
      obtain ⟨c, hc⟩ := schur V (V.ρ g) (by
        intro h
        rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul, mul_comm])
      rw [hc]
      ext x
      simp)
    exact ⟨c, hc.symm⟩
  have hne : (LinearMap.id : V →ₗ[ℂ] V) ≠ 0 := by
    intro h
    have := congrArg (LinearMap.trace ℂ V) h
    rw [LinearMap.trace_id, map_zero] at this
    exact hd this
  have h2 := finrank_eq_one (LinearMap.id : V →ₗ[ℂ] V) hne h1
  rw [finrank_linearMap] at h2
  exact Nat.eq_one_of_mul_eq_one_left h2

lemma card_comm {G ι : Type} [CommGroup G] [Fintype G] [Fintype ι] {V : ι → FDRep ℂ G}
    (hV : IsCompleteIrreps V) : Fintype.card ι = Fintype.card G := by
  classical
  have h := reg hV 1
  have h1 : ∀ i, finrank ℂ (V i) = 1 := fun i => by
    have := hV.1 i
    exact dim_one (V i)
  simp only [FDRep.char_one, h1, if_pos] at h
  have h2 : (Fintype.card ι : ℂ) = Fintype.card G := by simpa using h
  exact_mod_cast h2

lemma formula_comm {G : Type} [CommGroup G] [Fintype G] (e f : ℝ)
    (h : ∀ (ι : Type) [Fintype ι] (V : ι → FDRep ℂ G), IsCompleteIrreps V →
        ∑ i, (finrank ℂ (V i) : ℝ) ^ e
          = (Fintype.card G : ℝ) ^ f * Nat.card (Multiplicative (ZMod 3) →* G)) :
    (Fintype.card G : ℝ) = (Fintype.card G : ℝ) ^ f * Nat.card {g : G // g ^ 3 = 1} := by
  obtain ⟨ι, _, V, hV⟩ := exists_complete G
  have h1 := h ι V hV
  have h2 : ∀ i, finrank ℂ (V i) = 1 := fun i => by
    have := hV.1 i
    exact dim_one (V i)
  simp only [h2, Nat.cast_one, Real.one_rpow, Finset.sum_const, Finset.card_univ,
    card_comm hV, nsmul_eq_mul, mul_one] at h1
  rwa [Nat.card_congr homZ3] at h1

lemma no_exponents : ¬ ∃ e f : ℝ, ∀ (G ι : Type) [Group G] [Fintype G] [Fintype ι]
    (V : ι → FDRep ℂ G), IsCompleteIrreps V →
        ∑ i, (finrank ℂ (V i) : ℝ) ^ e
          = (Fintype.card G : ℝ) ^ f * Nat.card (Multiplicative (ZMod 3) →* G) := by
  rintro ⟨e, f, h⟩
  have h2 := formula_comm (G := Multiplicative (ZMod 2)) e f (fun ι _ V hV => h _ ι V hV)
  have h3 := formula_comm (G := Multiplicative (ZMod 3)) e f (fun ι _ V hV => h _ ι V hV)
  have c2 : Nat.card {g : Multiplicative (ZMod 2) // g ^ 3 = 1} = 1 := by
    rw [Nat.card_eq_fintype_card]; decide
  have c3 : Nat.card {g : Multiplicative (ZMod 3) // g ^ 3 = 1} = 3 := by
    rw [Nat.card_eq_fintype_card]; decide
  rw [c2, Fintype.card_multiplicative, ZMod.card] at h2
  rw [c3, Fintype.card_multiplicative, ZMod.card] at h3
  push_cast at h2 h3
  have hf3 : (3 : ℝ) ^ f = 1 := by linarith
  have hf0 : f = 0 := by
    have := congrArg Real.log hf3
    rw [Real.log_rpow (by norm_num), Real.log_one] at this
    exact (mul_eq_zero.mp this).resolve_right (Real.log_pos (by norm_num)).ne'
  rw [hf0, Real.rpow_zero] at h2
  norm_num at h2

end OMA.P_mo_387071_c2

open OMA.S_mo_387071_c2 OMA.P_mo_387071_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_387071_c2.main := by
  refine ⟨?_, no_exponents⟩
  intro G ι _ _ _ V hV
  refine ⟨one_relator hV, ?_, ?_, finite_pres hV, z3 hV⟩
  · intro g
    have hw : ∀ i, weight (orientableWord g) (V i) = (finrank ℂ (V i) : ℂ) ^ (1 - 2 * g : ℤ) :=
      fun i => by
        have := hV.1 i
        exact weight_orientable (V i) g
    refine ⟨hw, ?_⟩
    have h := one_relator hV (2 * g) (orientableWord g)
    push_cast at h
    rw [← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := hV.1 i
    have hd := pos (V i)
    rw [hw i, ← zpow_one_add₀ hd]
    congr 1
    ring
  · intro n
    have hw : ∀ i, weight (nonorientableWord n) (V i)
        = indicator 2 (V i) ^ n * (finrank ℂ (V i) : ℂ) ^ (1 - n : ℤ) :=
      fun i => by
        have := hV.1 i
        exact weight_nonorientable (V i) n
    refine ⟨hw, ?_⟩
    rw [← one_relator hV n (nonorientableWord n)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := hV.1 i
    have hd := pos (V i)
    rw [hw i, mul_left_comm, ← zpow_one_add₀ hd]
    congr 2
    ring
