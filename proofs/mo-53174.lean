import OMAStatements.S_mo_53174
import Mathlib

noncomputable section
namespace MO53174
open OMA.S_mo_53174
open scoped Matrix

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
variable {r : ℕ} {d m : Fin r → ℕ}

private lemma row_mul
    (Z : Π i, Matrix (Fin (d i)) (Fin (m i)) F)
    (i : Fin r) (p j : Fin (d i)) :
    (fun t => (Pi.single (M := fun t => Matrix (Fin (d t)) (Fin (d t)) F)
        i (Matrix.single p j 1) t) * Z t) =
      ∑ k, Z i j k • Pi.single (M := fun t => Matrix (Fin (d t)) (Fin (m t)) F)
        i (Matrix.single p k 1) := by
  funext t
  by_cases h : t = i
  · subst t
    ext a b
    by_cases ha : a = p <;>
      simp [Finset.sum_apply, Matrix.sum_apply, Matrix.single_apply, ha, Ne.symm]
  · simp [Finset.sum_apply, h]

private lemma commLeft
    (hd : ∀ i, 0 < d i)
    (Φ : V ≃ₗ[F] (Π i, Matrix (Fin (d i)) (Fin (m i)) F))
    {A : Subalgebra F (Module.End F V)}
    (hA : ∀ T : Module.End F V, T ∈ A ↔
      ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
        ∀ v i, Φ (T v) i = X i * Φ v i)
    (T : Module.End F V) :
    T ∈ centralizerSubalg A ↔
      ∃ Y : Π i, Matrix (Fin (m i)) (Fin (m i)) F,
        ∀ v i, Φ (T v) i = Φ v i * Y i := by
  rw [centralizerSubalg, Subalgebra.mem_centralizer_iff]
  constructor
  · intro ht
    let p : ∀ i, Fin (d i) := fun i => ⟨0, hd i⟩
    refine ⟨fun i => .of fun k l => Φ (T (Φ.symm (Pi.single i (.single (p i) k 1)))) i (p i) l,
      fun v i => ?_⟩
    ext j l
    let X : Π t, Matrix (Fin (d t)) (Fin (d t)) F := Pi.single i (.single (p i) j 1)
    let L := Φ.symm.conj (LinearMap.pi fun t =>
      mulLeftLinearMap (Fin (m t)) F (X t) ∘ₗ .proj t)
    have hL (w : V) (t : Fin r) : Φ (L w) t = X t * Φ w t := by simp [L, LinearEquiv.conj_apply]
    have e : Φ (T (L v)) i (p i) l = _ := congrArg (fun w => Φ (T w) i (p i) l) <| Φ.injective <|
      (funext (hL v)).trans <| (row_mul (Φ v) i (p i) j).trans
        (show _ = Φ (∑ k, Φ v i j k • Φ.symm (Pi.single i (.single (p i) k 1))) by simp)
    have ht' : L (T v) = T (L v) := DFunLike.congr_fun (ht L ((hA L).mpr ⟨X, hL⟩)) v
    rw [← ht', hL] at e
    rw [Matrix.mul_apply]
    simpa [X, Finset.sum_apply, Matrix.sum_apply] using e
  · rintro ⟨Y, hY⟩ S hS
    obtain ⟨X, hX⟩ := (hA S).mp hS
    exact LinearMap.ext fun v => Φ.injective <| funext fun i => by
      simp only [Module.End.mul_apply, hX, hY, Matrix.mul_assoc]

variable {A B : Subalgebra F (Module.End F V)}

private lemma swap (h : IsMultiplicityFreePair A B) : IsMultiplicityFreePair B A := by
  obtain ⟨r, d, m, hd, hm, Φ, hA, hB⟩ := h
  refine ⟨r, m, d, hm, hd, Φ.trans (.piCongrRight fun i => Matrix.transposeLinearEquiv _ _ F F),
    fun T => (hB T).trans ?_, fun T => (hA T).trans ?_⟩ <;>
  constructor <;> rintro ⟨X, hX⟩ <;> refine ⟨fun i => (X i)ᵀ, fun v i => ?_⟩ <;>
  simpa using congrArg Matrix.transpose (hX v i)

private lemma central (h : IsMultiplicityFreePair A B) : centralizerSubalg A = B := by
  obtain ⟨r, d, m, hd, hm, Φ, hA, hB⟩ := h
  exact SetLike.ext fun T => (commLeft hd Φ hA T).trans (hB T).symm

private lemma joint (h : IsMultiplicityFreePair A B) :
    centralizerSubalg (A ⊔ B) = A ⊓ B ∧
    ∀ T U : Module.End F V, T ∈ A ⊓ B → U ∈ A ⊓ B → T * U = U * T :=
  ⟨(Subalgebra.centralizer_coe_sup _ _).trans <|
      (congrArg₂ (· ⊓ ·) (central h) (central (swap h))).trans (inf_comm _ _),
    fun T _ hT hU => (Subalgebra.mem_centralizer_iff F).mp
      ((central h).symm ▸ hU.2 : _ ∈ centralizerSubalg A) T hT.1⟩

section Units

variable (ρ : (Π i, Matrix (Fin (d i)) (Fin (d i)) F) →ₐ[F] Module.End F V)
    (p : ∀ i, Fin (d i))

private def unitMap (i : Fin r) (j k : Fin (d i)) : Module.End F V :=
  ρ (Pi.single i (Matrix.single j k 1))

private lemma units_mul (i : Fin r) (j k l : Fin (d i)) :
    unitMap ρ i j k * unitMap ρ i k l = unitMap ρ i j l := by
  simp [unitMap, ← map_mul, ← Pi.single_mul]

private lemma units_orth (i : Fin r) (j k l n : Fin (d i)) (h : k ≠ l) :
    unitMap ρ i j k * unitMap ρ i l n = 0 := by
  simp [unitMap, ← map_mul, ← Pi.single_mul, h]

private lemma blocks_orth {i t : Fin r} (h : t ≠ i) (j k : Fin (d i)) (l n : Fin (d t)) :
    unitMap ρ i j k * unitMap ρ t l n = 0 := by
  rw [unitMap, unitMap, ← map_mul, ← map_zero ρ]
  congr 1
  funext s
  by_cases hs : s = i
  · simp [hs, h.symm]
  · simp [hs]

private lemma units_sum : (∑ i, ∑ j, unitMap ρ i j j) = 1 := by
  simp only [unitMap, ← map_sum, ← map_one ρ]
  refine congrArg ρ (funext fun i => ?_)
  rw [Finset.sum_apply, Finset.sum_eq_single i]
  · simp [Matrix.sum_single_one]
  · exact fun t _ h => by simp [h.symm]
  · simp

private def space (i : Fin r) : Submodule F V :=
  LinearMap.range (unitMap ρ i (p i) (p i))

private lemma space_nontriv (hρ : Function.Injective ρ) (i : Fin r) :
    Nontrivial (space ρ p i) := by
  rw [space, unitMap, Submodule.nontrivial_iff_ne_bot, Ne, LinearMap.range_eq_bot,
    map_eq_zero_iff ρ hρ]
  intro h
  simpa using congrFun (congrFun (congrFun h i) (p i)) (p i)

private def coord (i : Fin r) (j : Fin (d i)) : V →ₗ[F] space ρ p i :=
  (unitMap ρ i (p i) j).codRestrict _ fun v =>
    ⟨unitMap ρ i (p i) j v, by rw [← Module.End.mul_apply, units_mul]⟩

private lemma coord_action (X : Π i, Matrix (Fin (d i)) (Fin (d i)) F)
    (v : V) (i : Fin r) (j : Fin (d i)) :
    coord ρ p i j (ρ X v) = ∑ k, X i j k • coord ρ p i k v := by
  have he : unitMap ρ i (p i) j * ρ X = ∑ k, X i j k • unitMap ρ i (p i) k :=
    (map_mul ρ _ _).symm.trans <| (congrArg ρ (row_mul X i (p i) j)).trans (by simp [unitMap])
  apply Subtype.ext
  rw [Submodule.coe_sum]
  exact (DFunLike.congr_fun he v).trans (LinearMap.sum_apply _ _ _)

private def unpack : V ≃ₗ[F] (Π i, Fin (d i) → space ρ p i) :=
  { LinearMap.pi fun i => LinearMap.pi (coord ρ p i) with
    invFun := fun x => ∑ i, ∑ j, unitMap ρ i j (p i) (x i j)
    left_inv := fun v => by
      change (∑ i, ∑ j, unitMap ρ i j (p i) (unitMap ρ i (p i) j v)) = v
      simp only [← Module.End.mul_apply, units_mul, ← LinearMap.sum_apply, units_sum,
        Module.End.one_apply]
    right_inv := fun x => by
      funext i j
      apply Subtype.ext
      change unitMap ρ i (p i) j (∑ t, ∑ k, unitMap ρ t k (p t) (x t k)) = (x i j : V)
      simp only [map_sum, ← Module.End.mul_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single j, units_mul]
      · obtain ⟨v, hv⟩ := (x i j).property
        rw [← hv, ← Module.End.mul_apply, units_mul]
      · intro k _ h
        rw [units_orth _ _ _ _ _ _ h.symm]
        rfl
      · simp
      · exact fun t _ h => by simp [blocks_orth ρ h]
      · simp }

private def blocks [Module.Finite F V] :
    V ≃ₗ[F] (Π i, Matrix (Fin (d i)) (Fin (Module.finrank F (space ρ p i))) F) :=
  (unpack ρ p).trans <| .piCongrRight fun i =>
    .piCongrRight fun _ => (Module.finBasis F (space ρ p i)).equivFun

private lemma blocks_action [Module.Finite F V]
    (X : Π i, Matrix (Fin (d i)) (Fin (d i)) F) (v : V) (i : Fin r) :
    blocks ρ p (ρ X v) i = X i * blocks ρ p v i := by
  ext j l
  change (Module.finBasis F (space ρ p i)).equivFun (coord ρ p i j (ρ X v)) l = _
  rw [coord_action]
  simp [Matrix.mul_apply]
  rfl

end Units

private lemma decomp [IsAlgClosed F] [Module.Finite F V]
    (A : Subalgebra F (Module.End F V)) [IsSemisimpleModule A V] :
    IsMultiplicityFreePair A (centralizerSubalg A) := by
  have := IsArtinianRing.of_finite F A
  have : IsSemisimpleRing A := IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr <|
    le_bot_iff.mp <| (IsSemisimpleModule.jacobson_le_annihilator A V).trans_eq <|
    Module.annihilator_eq_bot.mpr inferInstance
  obtain ⟨r, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  let ρ := A.val.comp e.symm.toAlgHom
  have hρ : Function.Injective ρ := Subtype.val_injective.comp e.symm.injective
  let p : ∀ i, Fin (d i) := fun i => ⟨0, Nat.pos_of_ne_zero (hd i).out⟩
  have pos : ∀ i, 0 < d i := fun i => (p i).isLt
  have hA (T : Module.End F V) : T ∈ A ↔
      ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F,
        ∀ v i, blocks ρ p (T v) i = X i * blocks ρ p v i := by
    refine ⟨fun ht => ⟨e ⟨T, ht⟩, fun v i => by rw [← blocks_action]; simp [ρ]⟩,
      fun ⟨X, hX⟩ => ?_⟩
    have eq : T = ρ X := LinearMap.ext fun v => (blocks ρ p).injective <| funext fun i => by
      rw [hX, blocks_action]
    exact eq ▸ (e.symm X).property
  exact ⟨r, _, _, pos, fun i => Module.finrank_pos_iff.mpr (space_nontriv ρ p hρ i),
    blocks ρ p, hA, commLeft pos _ hA⟩

end MO53174

open OMA.S_mo_53174 MO53174 in
theorem OMA.solution : type_of% @OMA.S_mo_53174.main := by
  refine ⟨fun A _ => ⟨decomp A, central (swap (decomp A))⟩,
    fun _ _ h => ⟨central h, central (swap h)⟩, fun _ _ => joint, ?_⟩
  intro F G _ _ _ _ _
  have : NeZero (Nat.card G : F) := by
    rw [Nat.card_eq_fintype_card]
    exact ⟨(isUnit_of_invertible (Fintype.card G : F)).ne_zero⟩
  obtain ⟨r, d, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F (MonoidAlgebra F G)
  have pos : ∀ i, 0 < d i := fun i => Nat.pos_of_ne_zero (hd i).out
  let E : MonoidAlgebra F G ≃ₗ[F] (G → F) :=
    (MonoidAlgebra.coeffLinearEquiv F).trans (Finsupp.linearEquivFunOnFinite F F G)
  let Φ := E.symm.trans e.toLinearEquiv
  let μ := (E.conjAlgEquiv F).toAlgHom.comp (Algebra.lmul F (MonoidAlgebra F G))
  have top : Algebra.adjoin F (Set.range (MonoidAlgebra.of F G)) = ⊤ :=
    eq_top_iff.mpr fun x _ => Algebra.adjoin_mono (Set.image_subset_range _ _)
      (MonoidAlgebra.mem_adjoin_support x)
  have hμ : leftRegSubalg F G = μ.range := by
    rw [leftRegSubalg, ← Algebra.map_top, ← top, AlgHom.map_adjoin, ← Set.range_comp]
    congr 2
    funext g
    ext f t
    simp [μ, E, leftTrans, MonoidAlgebra.coeff_single_mul_apply]
  have hL (T : Module.End F (G → F)) : T ∈ leftRegSubalg F G ↔
      ∃ X : Π i, Matrix (Fin (d i)) (Fin (d i)) F, ∀ f i, Φ (T f) i = X i * Φ f i := by
    rw [hμ, AlgHom.mem_range, e.surjective.exists]
    refine exists_congr fun x => LinearMap.ext_iff.trans (forall_congr' fun f => ?_)
    simp [Φ, μ, ← Pi.mul_apply, ← funext_iff, ← map_mul, LinearEquiv.eq_symm_apply, eq_comm]
  have key : centralizerSubalg (leftRegSubalg F G) = rightRegSubalg F G := by
    classical
    refine le_antisymm (fun T hT => ?_) ((Algebra.adjoin_le ?_).trans
      (Subalgebra.le_centralizer_iff _ _ |>.mp (Algebra.adjoin_le_centralizer_centralizer F _)))
    · have h : T = ∑ y, T (Pi.single 1 1) y • rightTrans y⁻¹ := by
        refine (Pi.basisFun F G).ext fun k => funext fun x => ?_
        have : (Pi.single k 1 : G → F) = leftTrans k (Pi.single 1 1) := by
          ext t; simp [leftTrans, Pi.single_apply, inv_mul_eq_one, eq_comm]
        rw [Pi.basisFun_apply, this, ← Module.End.mul_apply T,
          ← hT _ (Algebra.subset_adjoin ⟨k, rfl⟩)]
        simp [leftTrans, rightTrans, Pi.single_apply, ← mul_assoc, mul_inv_eq_one]
      rw [h]
      exact sum_mem fun y _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self _)) _
    · rintro _ ⟨g, rfl⟩ _ ⟨k, rfl⟩
      exact LinearMap.ext fun f => funext fun x => congrArg f (mul_assoc _ _ _)
  have hR (T : Module.End F (G → F)) : T ∈ rightRegSubalg F G ↔
      ∃ Y : Π i, Matrix (Fin (d i)) (Fin (d i)) F, ∀ f i, Φ (T f) i = Φ f i * Y i :=
    key ▸ commLeft pos Φ hL T
  have hp : IsMultiplicityFreePair (leftRegSubalg F G) (rightRegSubalg F G) :=
    ⟨r, d, d, pos, pos, Φ, hL, hR⟩
  refine ⟨key, central (swap hp), r, d, pos, ?_, Φ, hL, hR⟩
  simpa [Module.finrank_pi_fintype, Module.finrank_matrix, pow_two] using Φ.finrank_eq.symm
