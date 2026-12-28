import OMAStatements.S_mo_427557
import Mathlib

-- Problem: mo-427557
-- Upstream: https://mathoverflow.net/questions/427557
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_427557

open OMA.S_mo_427557 Polynomial
open scoped commutatorElement

/-- If each non-identity element acts nontrivially in some representation on `V`, then dimension
`card ι` separates `G`, where `ι` indexes a basis of `V`. -/
theorem sep_of {G V ι : Type} [Group G] [AddCommGroup V] [Module ℂ V] [Fintype ι]
    (b : Module.Basis ι ℂ V) (h : ∀ g : G, g ≠ 1 → ∃ f : G →* Module.End ℂ V, f g ≠ 1) :
    SeparatesUpTo G (Fintype.card ι) := by
  intro g hg
  obtain ⟨f, hf⟩ := h g hg
  refine ⟨_, le_rfl, ((LinearMap.toMatrixAlgEquiv
    (b.reindex (Fintype.equivFin ι))).toMulEquiv.toMonoidHom.comp f).toHomUnits, fun e => hf ?_⟩
  simpa using congrArg Units.val e

theorem sep_comap {G K : Type} [Group G] [Group K] {n : ℕ} (f : G →* K) (hf : Function.Injective f)
    (h : SeparatesUpTo K n) : SeparatesUpTo G n := by
  intro g hg
  obtain ⟨d, hd, r, hr⟩ := h (f g) ((map_ne_one_iff f hf).2 hg)
  exact ⟨d, hd, r.comp f, hr⟩

/-- The Heisenberg group over `ZMod p`. -/
structure H (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p

instance (p : ℕ) : Mul (H p) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c + y.b * x.a⟩⟩
instance (p : ℕ) : One (H p) := ⟨⟨0, 0, 0⟩⟩
instance (p : ℕ) : Inv (H p) := ⟨fun x => ⟨-x.a, -x.b, x.b * x.a - x.c⟩⟩

theorem H.mul_def {p : ℕ} (x y : H p) :
    x * y = ⟨x.a + y.a, x.b + y.b, x.c + y.c + y.b * x.a⟩ := rfl
theorem H.one_def {p : ℕ} : (1 : H p) = ⟨0, 0, 0⟩ := rfl
theorem H.inv_def {p : ℕ} (x : H p) : x⁻¹ = ⟨-x.a, -x.b, x.b * x.a - x.c⟩ := rfl

instance (p : ℕ) : Group (H p) :=
  .ofLeftAxioms
    (fun x y z => by simp only [H.mul_def]; congr 1 <;> ring)
    (fun x => by simp [H.mul_def, H.one_def])
    (fun x => by simp [H.mul_def, H.one_def, H.inv_def])

def H.z (p : ℕ) : H p := ⟨0, 0, 1⟩

theorem H.z_pow (p : ℕ) : H.z p ^ p = 1 := by
  have (n : ℕ) : H.z p ^ n = ⟨0, 0, n⟩ := by
    induction n <;> simp [*, pow_succ, H.mul_def, H.one_def] <;> simp [H.z]
  simp [this, H.one_def]

theorem H.z_mem (p : ℕ) : H.z p ∈ commutator (H p) := by
  have e : H.z p = ⁅(⟨1, 0, 0⟩ : H p), ⟨0, 1, 0⟩⁆ := by
    simp [commutatorElement_def, H.mul_def, H.inv_def, H.z]
  exact e ▸ Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem H.comm_le (p : ℕ) : commutator (H p) ≤ Subgroup.center (H p) :=
  Subgroup.commutator_le.2 fun x _ y _ => Subgroup.mem_center_iff.2 fun g => by
    simp [commutatorElement_def, H.mul_def, H.inv_def, add_comm]

theorem H.lower {p d : ℕ} [Fact p.Prime]
    (r : H p →* Matrix.GeneralLinearGroup (Fin d) ℂ) (h : r (H.z p) ≠ 1) : p ≤ d := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let R : Representation ℂ (H p) (Fin d → ℂ) :=
    Matrix.toLinAlgEquiv'.toMulEquiv.toMonoidHom.comp ((Units.coeHom _).comp r)
  obtain ⟨μ, hμ, h0⟩ : (0 : ℂ) ∈ (fun k => (cyclotomic p ℂ).eval k) '' spectrum ℂ (R (H.z p)) := by
    rw [← spectrum.map_polynomial_aeval_of_degree_pos _ _ (degree_cyclotomic_pos p ℂ hp.pos),
      spectrum.zero_mem_iff]
    intro hu
    have e : aeval (R (H.z p)) (cyclotomic p ℂ * (X - 1)) = 0 := by
      simp [cyclotomic_prime_mul_X_sub_one, aeval_X_pow, ← map_pow, H.z_pow]
    rw [map_mul, map_sub, aeval_X, map_one, hu.mul_right_eq_zero, sub_eq_zero] at e
    exact h (Units.ext (Matrix.toLinAlgEquiv'.injective (e.trans (map_one _).symm)))
  have hE : ∀ g, Module.End.eigenspace (R (H.z p)) μ ≤
      (Module.End.eigenspace (R (H.z p)) μ).comap (R g) := fun g =>
    Module.End.mapsTo_genEigenspace_of_comm
      (Commute.map (Subgroup.mem_center_iff.1 (H.comm_le p (H.z_mem p)) g).symm R) μ 1
  let S := R.subrepresentation _ hE
  have hS : S (H.z p) = μ • 1 :=
    LinearMap.ext fun v => Subtype.ext (Module.End.mem_eigenspace_iff.1 v.2)
  have hd : μ ^ Module.finrank ℂ (Module.End.eigenspace (R (H.z p)) μ) = 1 := by
    have := Units.ext_iff.1
      (Abelianization.commutator_subset_ker (LinearMap.det.comp S).toHomUnits (H.z_mem p))
    simpa [hS] using this
  have hpos := Submodule.one_le_finrank_iff.2 (Module.End.hasEigenvalue_iff_mem_spectrum.2 hμ)
  exact (Nat.le_of_dvd hpos ((isRoot_cyclotomic_iff.1 h0).dvd_of_pow_eq_one _ hd)).trans
    ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℂ))

end OMA.Aux_mo_427557

theorem OMA.solution : type_of% @OMA.S_mo_427557.main := by
  refine ⟨fun G _ _ => ?_, fun G _ _ => ⟨fun h a b => ?_, fun h g hg => ?_⟩,
    fun G K _ _ n => ⟨fun h => ⟨OMA.Aux_mo_427557.sep_comap (.inl G K) (Prod.mk_left_injective 1) h,
      OMA.Aux_mo_427557.sep_comap (.inr G K) (Prod.mk_right_injective 1) h⟩,
      fun ⟨hG, hK⟩ x hx => ?_⟩, fun p hp => ?_⟩
  · have h := OMA.Aux_mo_427557.sep_of (G := G) (MonoidAlgebra.basis G ℂ) fun _ hg =>
      ⟨(Algebra.lmul ℂ _).toMonoidHom.comp (MonoidAlgebra.of ℂ G), fun e => hg
        (Algebra.lmul_injective.comp MonoidAlgebra.of_injective (e.trans (map_one _).symm))⟩
    refine ⟨_, ?_, isLeast_csInf ⟨_, h⟩⟩
    exact Nat.sInf_le h
  · by_contra hab
    obtain ⟨d, hd, r, hr⟩ := h _ (mt mul_inv_eq_one.1 hab)
    have : Subsingleton (Fin d) := Fin.subsingleton_iff_le_one.2 hd
    refine hr ?_
    rw [map_mul, map_inv, mul_inv_eq_one, map_mul, map_mul]
    ext i j
    simp [Matrix.mul_apply, Subsingleton.elim j i, Fintype.sum_subsingleton _ i, mul_comm]
  · let : CommGroup G := { ‹Group G› with mul_comm := h }
    obtain ⟨r, hr⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G ℂ hg
    exact ⟨1, le_rfl, (Matrix.GeneralLinearGroup.scalar (Fin 1)).comp r, fun e =>
      hr ((map_eq_one_iff _ (Units.map_injective fun _ _ => Matrix.scalar_inj.1)).1 e)⟩
  · rcases not_and_or.1 (mt Prod.mk_eq_one.2 hx) with h | h
    · obtain ⟨d, hd, r, hr⟩ := hG _ h
      exact ⟨d, hd, r.comp (.fst G K), hr⟩
    · obtain ⟨d, hd, r, hr⟩ := hK _ h
      exact ⟨d, hd, r.comp (.snd G K), hr⟩
  · have : Fact p.Prime := ⟨hp⟩
    have : NeZero p := ⟨hp.ne_zero⟩
    have hz : OMA.Aux_mo_427557.H.z p ≠ 1 := fun h => one_ne_zero (congrArg OMA.Aux_mo_427557.H.c h)
    let ρ : OMA.Aux_mo_427557.H p →* Module.End ℂ (ZMod p → ℂ) :=
      { toFun := fun x => LinearMap.mulLeft ℂ (fun i => ZMod.stdAddChar (x.c + x.b * i)) ∘ₗ
          LinearMap.funLeft ℂ ℂ (· + x.a)
        map_one' := LinearMap.ext fun f => funext fun i => by
          simp [OMA.Aux_mo_427557.H.one_def, LinearMap.funLeft_apply]
        map_mul' := fun x y => LinearMap.ext fun f => funext fun i => by
          simp [OMA.Aux_mo_427557.H.mul_def, LinearMap.funLeft_apply, ← mul_assoc,
            ← AddChar.map_add_eq_mul, add_assoc]
          exact .inl (congrArg _ (by ring)) }
    refine ⟨OMA.Aux_mo_427557.H p, inferInstance,
      Fintype.ofEquiv (ZMod p × ZMod p × ZMod p)
        ⟨fun v => ⟨v.1, v.2.1, v.2.2⟩, fun x => (x.a, x.b, x.c), fun _ => rfl, fun _ => rfl⟩, ?_,
      OMA.Aux_mo_427557.H.comm_le p,
      fun h => hz (Subgroup.mem_bot.1 (h ▸ OMA.Aux_mo_427557.H.z_mem p)), ?_, fun n hn => ?_⟩
    · rw [Fintype.ofEquiv_card]
      simp [pow_succ, mul_assoc]
    · have := OMA.Aux_mo_427557.sep_of (Pi.basisFun ℂ (ZMod p)) (G := OMA.Aux_mo_427557.H p)
        fun g hg => ⟨ρ, fun e => hg (by
          have h (f : ZMod p → ℂ) (i) : ZMod.stdAddChar (g.c + g.b * i) * f (i + g.a) = f i :=
            congrFun (LinearMap.congr_fun e f) i
          have inj (a : ZMod p) (ha : ZMod.stdAddChar a = 1) : a = 0 :=
            ZMod.injective_stdAddChar (ha.trans (AddChar.map_zero_eq_one _).symm)
          have hc : g.c = 0 := inj _ (by simpa using h 1 0)
          have hb : g.b = 0 := inj _ (by simpa [hc] using h 1 1)
          have ha : g.a = 0 := inj _ (by simpa [hc, hb] using h ZMod.stdAddChar 0)
          cases g
          subst ha hb hc
          rfl)⟩
      simpa using this
    · obtain ⟨d, hd, r, hr⟩ := hn _ hz
      exact (OMA.Aux_mo_427557.H.lower r hr).trans hd
