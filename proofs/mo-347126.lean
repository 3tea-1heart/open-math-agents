import OMAStatements.S_mo_347126
import Mathlib

-- Problem: mo-347126
-- Upstream: https://mathoverflow.net/questions/347126
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.Aux_mo_347126
open OMA.S_mo_347126 IsLocalRing

section General
variable {R : Type} [CommRing R] [IsLocalRing R]

theorem cd_ext {f g : ContDual R}
    (h : ∀ x, f.toAddMonoidHom x = g.toAddMonoidHom x) : f = g := by
  cases f; cases g
  congr 1
  exact AddMonoidHom.ext h

def ev : ContDual R →+ QModZ := ⟨⟨fun f => f.toAddMonoidHom 1, rfl⟩, fun _ _ => rfl⟩

theorem cd_ann (f : ContDual R) (J : Ideal R) :
    (∀ r ∈ J, r • f = 0) ↔ ∀ x ∈ J, f.toAddMonoidHom x = 0 :=
  ⟨fun h x hx => mul_one x ▸ congr(($(h x hx)).toAddMonoidHom 1),
    fun h _ hr => cd_ext fun x => h _ (J.mul_mem_right x hr)⟩

theorem essential (f : ContDual R) (hf : f ≠ 0) :
    ∃ r : R, r • f ≠ 0 ∧ ∀ m ∈ maximalIdeal R, m • (r • f) = 0 := by
  obtain ⟨n, hn⟩ := f.continuous
  rw [← cd_ann] at hn
  induction n generalizing f with
  | zero => exact (hf (by simpa using hn 1 (by simp))).elim
  | succ n ih =>
    by_cases h : ∀ m ∈ maximalIdeal R, m • f = 0
    · exact ⟨1, by simpa, by simpa⟩
    · push Not at h
      obtain ⟨a, ha, hne⟩ := h
      obtain ⟨r, h1, h2⟩ := ih _ hne fun r hr => by
        rw [smul_smul]; exact hn _ (pow_succ (maximalIdeal R) n ▸ Ideal.mul_mem_mul hr ha)
      exact ⟨r * a, by rwa [mul_smul], by rwa [mul_smul]⟩

theorem extend_from_ker {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (g : A →+ QModZ) (h : f.ker ≤ g.ker) :
    ∃ b : B →+ QModZ, b.comp f = g := by
  obtain ⟨b, hb⟩ := CharacterModule.dual_surjective_of_injective
    (QuotientAddGroup.kerLift f).toIntLinearMap (QuotientAddGroup.kerLift_injective f)
    (QuotientAddGroup.lift f.ker g h)
  exact ⟨b, AddMonoidHom.ext fun a => DFunLike.congr_fun hb (a : A ⧸ f.ker)⟩

theorem dual_injective [IsNoetherianRing R] : Module.Injective R (ContDual R) := by
  apply Module.Baer.injective
  intro I g
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (⊤ : Submodule R I)
  choose N hN using fun x : I => (g x).continuous
  have hn : ∀ x : I, ∀ r ∈ maximalIdeal R ^ s.sup N, r • g x = 0 := fun x r hr => by
    have : r ∈ (Submodule.span R (g '' s)).annihilator :=
      (Submodule.mem_annihilator_span _ _).mpr fun ⟨_, a, ha, rfl⟩ =>
        (cd_ann (g a) _).mpr (hN a) r (Ideal.pow_le_pow_right (Finset.le_sup ha) hr)
    rw [Submodule.span_image, hs] at this
    exact Submodule.mem_annihilator.mp this _ ⟨x, trivial, rfl⟩
  obtain ⟨k, hk⟩ := (maximalIdeal R).exists_pow_inf_eq_pow_smul (M := R) I
  let j : I →+ R ⧸ maximalIdeal R ^ (k + s.sup N) :=
    (Ideal.Quotient.mk _).toAddMonoidHom.comp I.subtype.toAddMonoidHom
  obtain ⟨b, hb⟩ := extend_from_ker j (ev.comp g.toAddMonoidHom) fun x hx => by
    have hh := hk (k + s.sup N) (by omega)
    simp only [Ideal.smul_eq_mul, Ideal.mul_top, Nat.add_sub_cancel_left] at hh
    have hx' : (x : R) ∈ maximalIdeal R ^ s.sup N • I :=
      Ideal.mul_mono_right inf_le_right (hh.le ⟨Ideal.Quotient.eq_zero_iff_mem.mp hx, x.2⟩)
    obtain ⟨y, hy, he⟩ := (Submodule.smul_le.mpr fun r hr z hz =>
      ⟨r • ⟨z, hz⟩, (g.map_smul r _).trans (hn _ _ hr), rfl⟩ :
        maximalIdeal R ^ s.sup N • I ≤ (LinearMap.ker g).map I.subtype) hx'
    obtain rfl := Subtype.ext he
    change ev (g y) = 0
    rw [LinearMap.mem_ker.mp hy, map_zero]
  refine ⟨LinearMap.toSpanSingleton R _ ⟨b.comp (Ideal.Quotient.mk _).toAddMonoidHom,
    k + s.sup N, fun x hx => by simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]⟩,
    fun x hx => cd_ext fun y => ?_⟩
  have hxy : b (Ideal.Quotient.mk _ (y * x)) = (g (y • (⟨x, hx⟩ : I))).toAddMonoidHom 1 :=
    DFunLike.congr_fun hb (y • (⟨x, hx⟩ : I))
  rw [map_smul, mul_comm] at hxy
  exact hxy.trans (congrArg _ (mul_one y))

theorem finite_characters (K : Type) [Field K] [Finite K] :
    ∃ c : K →+ QModZ, c 1 ≠ 0 ∧
      Function.Bijective (fun a : K => c.comp (AddMonoidHom.mulLeft a)) := by
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let := ZMod.algebra K p
  let b := Module.finBasis (ZMod p) K
  obtain ⟨c, hc⟩ : ∃ c : K →+ QModZ, c 1 ≠ 0 :=
    CharacterModule.exists_character_apply_ne_zero_of_ne_zero one_ne_zero
  have hf : Function.Injective fun a : K => c.comp (AddMonoidHom.mulLeft a) := by
    intro a a' h
    by_contra hne
    have ht : c (a * (a-a')⁻¹) = c (a' * (a-a')⁻¹) := DFunLike.congr_fun h _
    apply hc
    rw [← mul_inv_cancel₀ (sub_ne_zero.mpr hne), sub_mul, map_sub, ht, sub_self]
  have he : ∀ (χ : K →+ QModZ) i, ∃ j : Fin p, (((j : ℚ) / p * 1 : ℚ) : QModZ) = χ (b i) := by
    intro χ i
    have hz : p • χ (b i) = 0 := by
      rw [← map_nsmul, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, map_zero]
    obtain ⟨j, hj, h⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos p)).mp hz
    exact ⟨⟨j, hj⟩, h⟩
  choose F hF using he
  have hF_inj : Function.Injective F := fun χ ψ h => AddMonoidHom.ext fun x => by
    rw [← b.sum_repr x, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← ZMod.natCast_zmod_val (b.repr x i), Nat.cast_smul_eq_nsmul, map_nsmul, map_nsmul,
      ← hF χ, ← hF ψ, h]
  have := Finite.of_injective F hF_inj
  exact ⟨c, hc, hf.bijective_of_nat_card_le ((Nat.card_le_card_of_injective F hF_inj).trans_eq
    (by rw [Module.natCard_eq_pow_finrank (K := ZMod p) (V := K)]; simp))⟩

theorem finite_hull [Finite (ResidueField R)] :
      ∃ ι : ResidueField R →ₗ[R] ContDual R,
        Function.Injective ι ∧
        ∀ N : Submodule R (ContDual R), N ≠ ⊥ → (N ⊓ LinearMap.range ι) ≠ ⊥ := by
  obtain ⟨c, hc, hb⟩ := finite_characters (ResidueField R)
  let ι : ResidueField R →ₗ[R] ContDual R :=
    { toFun := fun a => ⟨(c.comp (AddMonoidHom.mulLeft a)).comp (residue R).toAddMonoidHom,
        1, fun x hx => by
          rw [pow_one] at hx
          change c (a * residue R x) = 0
          rw [(residue_eq_zero_iff x).mpr hx, mul_zero, map_zero]⟩
      map_add' := fun a b => cd_ext fun x =>
        (congrArg c (add_mul a b _)).trans (map_add c _ _)
      map_smul' := fun r a => cd_ext fun x => by
        change c (residue R r * a * residue R x) = c (a * residue R (r*x))
        rw [map_mul (residue R), mul_comm (residue R r), mul_assoc] }
  refine ⟨ι, fun a b h => hb.1 (AddMonoidHom.ext fun x => ?_), fun N hN => ?_⟩
  · obtain ⟨r, rfl⟩ := residue_surjective x
    exact congr(($h).toAddMonoidHom r)
  · obtain ⟨f, hf, hne⟩ := (Submodule.ne_bot_iff N).mp hN
    obtain ⟨r, hr, h⟩ := essential f hne
    obtain ⟨χ, hχ⟩ := extend_from_ker (residue R).toAddMonoidHom (r • f).toAddMonoidHom
      fun x hx => (cd_ann _ _).mp h x ((residue_eq_zero_iff x).mp hx)
    obtain ⟨a, ha⟩ := hb.2 χ
    exact (Submodule.ne_bot_iff _).mpr ⟨r • f, ⟨N.smul_mem r hf, a,
      cd_ext fun x => (DFunLike.congr_fun ha _).trans (DFunLike.congr_fun hχ x)⟩, hr⟩

theorem aut_smul (σ : R ≃+* R) (r : R) (φ : ContDual R) :
    ContDual.autAction σ (r • φ) = σ r • ContDual.autAction σ φ :=
  cd_ext fun x => congrArg φ.toAddMonoidHom (by simp)

theorem aut_socle (σ : R ≃+* R) (φ : ContDual R)
    (h : ∀ m ∈ maximalIdeal R, m • φ = 0) :
    ∀ m ∈ maximalIdeal R, m • ContDual.autAction σ φ = 0 := by
  intro m hm
  rw [← σ.apply_symm_apply m, ← aut_smul, h _ ((map_mem_nonunits_iff σ.symm _).mpr hm)]
  rfl

end General

section Localized
variable (p : ℕ) [hp : Fact p.Prime]
variable [hP : (Ideal.span ({(p : ℤ)} : Set ℤ)).IsPrime]
variable (R : Type) [CommRing R] [Algebra ℤ R]
  [hL : IsLocalization.AtPrime R (Ideal.span ({(p : ℤ)} : Set ℤ))] [IsLocalRing R]

include hp hL in
theorem loc_residue_finite : Finite (ResidueField R) := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have := Finite.of_equiv _ (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  exact Finite.of_equiv _
    (IsLocalization.AtPrime.equivQuotMaximalIdeal (Ideal.span {(p : ℤ)}) R).toEquiv

theorem loc_eval :
      ∃ eval1 : ContDual R →+ QModZ,
        (∀ φ : ContDual R, eval1 φ = φ.toAddMonoidHom 1) ∧
        Function.Injective eval1 ∧
        ∀ z : QModZ, (∃ φ : ContDual R, eval1 φ = z) ↔ ∃ n : ℕ, (p ^ n) • z = 0 := by
  refine ⟨ev, fun _ => rfl,
    (injective_iff_map_eq_zero _).mpr fun f (hf : f.toAddMonoidHom 1 = 0) => ?_,
    fun z => ⟨?_, ?_⟩⟩
  · obtain ⟨n, hn⟩ := f.continuous
    refine cd_ext fun x => (?_ : f.toAddMonoidHom x = 0)
    obtain ⟨y, hy⟩ := (IsLocalization.AtPrime.equivQuotMaximalIdealPow
      (Ideal.span {(p : ℤ)}) R n).surjective (Ideal.Quotient.mk _ x)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk, eq_comm, Ideal.Quotient.eq] at hy
    have hh := hn _ hy
    rw [map_sub, sub_eq_zero, eq_intCast] at hh
    rw [hh, ← zsmul_one, map_zsmul, hf, smul_zero]
  · rintro ⟨f, rfl⟩
    obtain ⟨n, hn⟩ := f.continuous
    refine ⟨n, ?_⟩
    change (p^n) • f.toAddMonoidHom 1 = 0
    rw [← map_nsmul, nsmul_one, Nat.cast_pow]
    refine hn _ (Ideal.pow_mem_pow ?_ n)
    simpa using (IsLocalization.AtPrime.to_map_mem_maximal_iff R (Ideal.span {(p : ℤ)}) p).mpr
      (Ideal.mem_span_singleton_self _)
  · rintro ⟨n, hn⟩
    obtain ⟨χ, hχ⟩ := extend_from_ker
      ((Ideal.Quotient.mk (maximalIdeal R ^ n)).toAddMonoidHom.comp (Int.castAddHom R))
      (zmultiplesHom QModZ z) fun a ha => by
        have : a ∈ Ideal.span {(p : ℤ)} ^ n := by
          rw [← IsLocalization.AtPrime.under_maximalIdeal_pow (Ideal.span {(p : ℤ)}) R,
            Ideal.mem_under, eq_intCast]
          exact Ideal.Quotient.eq_zero_iff_mem.mp ha
        rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at this
        obtain ⟨b, rfl⟩ := this
        change (_ : ℤ) • z = 0
        rw [mul_comm, mul_zsmul, ← Nat.cast_pow, natCast_zsmul, hn, smul_zero]
    refine ⟨⟨χ.comp (Ideal.Quotient.mk _).toAddMonoidHom, n, fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx]⟩, ?_⟩
    change χ (Ideal.Quotient.mk _ 1) = z
    simpa using DFunLike.congr_fun hχ 1

end Localized
end OMA.Aux_mo_347126

open OMA.S_mo_347126 OMA.Aux_mo_347126 in
theorem OMA.solution : type_of% @OMA.S_mo_347126.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ _ _
    exact ⟨dual_injective, essential⟩
  · intro R _ _ _ _
    exact ⟨dual_injective, finite_hull⟩
  · intro R _ _
    exact ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, aut_smul, aut_socle⟩
  · intro p hp _ Rp
    have : CharZero Rp := charZero_of_injective_algebraMap (IsLocalization.injective Rp
      (Ideal.span {(p : ℤ)}).primeCompl_le_nonZeroDivisors)
    have := loc_residue_finite p Rp
    refine ⟨‹_›, ⟨fun f => ?_⟩, dual_injective, finite_hull, loc_eval p Rp⟩
    have := (f.charZero_iff f.injective).mpr ‹_›
    exact not_finite (IsLocalRing.ResidueField Rp)
