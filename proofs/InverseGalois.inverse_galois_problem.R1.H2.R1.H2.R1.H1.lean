import OMAReductions.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.PolynomialGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

/-
# Abelian Inverse Galois Problem via Cyclotomic Fields

Proves `OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1.H1`: every finite abelian
subgroup `H ≤ Perm (Fin n)` (`4 ≤ n`, `4 ≤ Nat.card H`) is isomorphic to the Galois group of an
irreducible monic integer polynomial over `ℚ`.

1. **Schur's cyclotomic prime theorem (`exists_prime_gt_and_dvd_pred`):** For every `m ≥ 2` and
   `B : ℕ`, any prime factor `p` of `Φ_m(m · (B + 2)!)` satisfies `B < p` and `m ∣ p - 1`.
2. **Cyclotomic realization of finite abelian groups:** Given `H`, list its elements `eH : Fin k ≃ H`
   and set `d i := 2 * orderOf (eH i) ≥ 2`. Choose strictly increasing primes `p : Fin k → ℕ` with
   `d i ∣ p i - 1`, set `M := ∏ i, p i`, and compose the cyclotomic Galois isomorphism
   `Gal(ℚ(ζ_M)/ℚ) ≃* (ZMod M)ˣ`, Chinese Remainder Theorem `(ZMod M)ˣ ≃* ∏ i, (ZMod (p i))ˣ`,
   cyclic quotients `(ZMod (p i))ˣ ↠ ZMod (d i)`, and evaluation `(c ↦ ∏ i, (eH i)^(c i))` to obtain
   a surjection `π : Gal(ℚ(ζ_M)/ℚ) ↠ H`.
3. **Fixed field and integral primitive element:** The fixed field `K = fixedField π.ker` is a finite
   Galois extension of `ℚ` with `H ≃* Gal(K/ℚ)`. Clearing denominators on a primitive element of
   `K / ℚ` yields an integral primitive element `b` whose `ℤ`-minimal polynomial `minpoly ℤ b` is
   monic, remains irreducible over `ℚ` by Gauss's lemma, and has splitting field `K`.

Author: Xavier Butler (with AI research assistance).
-/

namespace InverseGaloisAbelianH1Aux

open Polynomial IntermediateField

-- ============================================================================
-- Section 1: Infinitely Many Primes p ≡ 1 (mod m) via Cyclotomic Polynomials
-- ============================================================================

/-- Elementary Schur theorem: for any `m ≥ 2` and bound `B`, there is a prime `p > B`
such that `m ∣ p - 1`. -/
private lemma exists_prime_gt_and_dvd_pred (m B : ℕ) (hm : 2 ≤ m) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ m ∣ p - 1 := by
  let q : ℕ := m * (B + 2).factorial
  have hfac_ge : 2 ≤ (B + 2).factorial := by
    have h2 : 2 ≤ B + 2 := by omega
    calc 2 = (2 : ℕ).factorial := by decide
      _ ≤ (B + 2).factorial := Nat.factorial_le h2
  have hq_ge : 4 ≤ q := by
    dsimp only [q]
    nlinarith
  have hq_ne1 : q ≠ 1 := by omega
  let v : ℤ := (Polynomial.cyclotomic m ℤ).eval (q : ℤ)
  have hv_gt : q - 1 < v.natAbs :=
    Polynomial.sub_one_lt_natAbs_cyclotomic_eval (by omega) hq_ne1
  have hv_ne1 : v.natAbs ≠ 1 := by omega
  let p : ℕ := v.natAbs.minFac
  have hp : p.Prime := Nat.minFac_prime hv_ne1
  have hp_dvd_natAbs : p ∣ v.natAbs := Nat.minFac_dvd v.natAbs
  have hp_dvd_v : (p : ℤ) ∣ v := Int.natCast_dvd.mpr hp_dvd_natAbs
  have hq_dvd_vsub1 : (q : ℤ) ∣ v - 1 := by
    have h0 : (Polynomial.cyclotomic m ℤ).eval (0 : ℤ) = 1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      exact Polynomial.cyclotomic_coeff_zero ℤ (by omega)
    have hsub : ((q : ℤ) - 0) ∣ (Polynomial.cyclotomic m ℤ).eval (q : ℤ) -
        (Polynomial.cyclotomic m ℤ).eval 0 :=
      Polynomial.sub_dvd_eval_sub (q : ℤ) 0 (Polynomial.cyclotomic m ℤ)
    simpa only [sub_zero, h0] using hsub
  have hp_ndvd_q : ¬ (p ∣ q) := by
    intro hdiv
    have h1 : (p : ℤ) ∣ (q : ℤ) := Int.ofNat_dvd.mpr hdiv
    have h2 : (p : ℤ) ∣ v - 1 := dvd_trans h1 hq_dvd_vsub1
    have h3 : (p : ℤ) ∣ 1 := by
      have := dvd_sub hp_dvd_v h2
      simpa using this
    have h4 : p ∣ 1 := Int.ofNat_dvd.mp h3
    exact hp.not_dvd_one h4
  have hp_ndvd_m : ¬ (p ∣ m) := fun h => hp_ndvd_q (dvd_mul_of_dvd_left h _)
  have hp_gt_B : B < p := by
    by_contra hle
    push Not at hle
    have hle2 : p ≤ B + 2 := by omega
    have hdiv_fac : p ∣ (B + 2).factorial := Nat.dvd_factorial hp.pos hle2
    exact hp_ndvd_q (dvd_mul_of_dvd_right hdiv_fac m)
  have : Fact p.Prime := ⟨hp⟩
  have hm_nz : NeZero (m : ZMod p) := ⟨by
    intro h0
    exact hp_ndvd_m ((ZMod.natCast_eq_zero_iff m p).mp h0)⟩
  have hq_nz : (q : ZMod p) ≠ 0 := by
    intro h0
    exact hp_ndvd_q ((ZMod.natCast_eq_zero_iff q p).mp h0)
  have hroot : (Polynomial.cyclotomic m (ZMod p)).IsRoot (q : ZMod p) := by
    change (Polynomial.cyclotomic m (ZMod p)).eval (q : ZMod p) = 0
    have hmap : Polynomial.cyclotomic m (ZMod p) =
        (Polynomial.cyclotomic m ℤ).map (Int.castRingHom (ZMod p)) :=
      (Polynomial.map_cyclotomic_int m (ZMod p)).symm
    rw [hmap, show (q : ZMod p) = ((q : ℤ) : ZMod p) by simp, Polynomial.eval_intCast_map]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr hp_dvd_v
  have hprim : IsPrimitiveRoot (q : ZMod p) m := isRoot_cyclotomic_iff.mp hroot
  let u : (ZMod p)ˣ := Units.mk0 (q : ZMod p) hq_nz
  have hu_pow : u ^ m = 1 := by
    ext
    simp only [Units.val_pow_eq_pow_val, Units.val_one, Units.val_mk0, u]
    exact hprim.pow_eq_one
  have hord : orderOf u = m := by
    refine orderOf_eq_of_pow_and_pow_div_prime (by omega) hu_pow ?_
    intro r hr hrm hpow
    have hpow' : (q : ZMod p) ^ (m / r) = 1 := by
      have := congrArg Units.val hpow
      simpa [u] using this
    have hle : m ≤ m / r := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd (by omega) hrm) hr.pos)
      (hprim.dvd_of_pow_eq_one _ hpow')
    have hlt : m / r < m := Nat.div_lt_self (by omega) hr.one_lt
    omega
  have hdvd : m ∣ p - 1 := by
    rw [← hord, ← ZMod.card_units p]
    exact orderOf_dvd_card
  exact ⟨p, hp, hp_gt_B, hdvd⟩

/-- Given `d : Fin k → ℕ` with `2 ≤ d i`, choose strictly increasing primes `p : Fin k → ℕ`
with `d i ∣ p i - 1`. -/
private lemma exists_strictMono_primes_dvd_pred :
    ∀ (k : ℕ) (d : Fin k → ℕ), (∀ i, 2 ≤ d i) →
      ∃ p : Fin k → ℕ, StrictMono p ∧ ∀ i, (p i).Prime ∧ d i ∣ p i - 1
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | k + 1, d, hd => by
    obtain ⟨p', hp'_mono, hp'_prop⟩ :=
      exists_strictMono_primes_dvd_pred k (fun i => d i.castSucc) (fun i => hd i.castSucc)
    let B : ℕ := Finset.univ.sup p'
    obtain ⟨q, hq_prime, hq_gt, hq_dvd⟩ :=
      exists_prime_gt_and_dvd_pred (d (Fin.last k)) B (hd (Fin.last k))
    refine ⟨Fin.snoc p' q, ?_, ?_⟩
    · intro i j hij
      revert i hij
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · refine Fin.lastCases (fun h => absurd h (lt_irrefl _)) (fun i' _ => ?_)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact lt_of_le_of_lt (Finset.le_sup (f := p') (Finset.mem_univ i')) hq_gt
      · refine Fin.lastCases (fun h => ?_) (fun i' h => ?_)
        · exfalso; exact not_lt_of_ge (Fin.le_last j'.castSucc) h
        · simp only [Fin.snoc_castSucc]
          exact hp'_mono (Fin.castSucc_lt_castSucc_iff.mp h)
    · intro i
      refine Fin.lastCases ?_ (fun i' => ?_) i
      · simp only [Fin.snoc_last]; exact ⟨hq_prime, hq_dvd⟩
      · simp only [Fin.snoc_castSucc]; exact hp'_prop i'

-- ============================================================================
-- Section 2: CRT and Surjection from (ZMod (∏ pᵢ))ˣ to ∏ Multiplicative (ZMod dᵢ)
-- ============================================================================

/-- Chinese Remainder Theorem for a finite product of pairwise coprime moduli. -/
private noncomputable def zmodProdEquiv :
    ∀ (k : ℕ) (m : Fin k → ℕ), (∀ i j, i ≠ j → Nat.Coprime (m i) (m j)) →
      ZMod (∏ i : Fin k, m i) ≃+* ∀ i : Fin k, ZMod (m i)
  | 0, _, _ =>
    { toFun := fun _ i => Fin.elim0 i
      invFun := fun _ => 0
      left_inv := fun x => by
        change (0 : ZMod 1) = x
        exact Subsingleton.elim _ _
      right_inv := fun f => funext fun i => Fin.elim0 i
      map_mul' := fun _ _ => funext fun i => Fin.elim0 i
      map_add' := fun _ _ => funext fun i => Fin.elim0 i }
  | k + 1, m, hcop => by
    let m' : Fin k → ℕ := fun i => m i.castSucc
    have hcop' : ∀ i j : Fin k, i ≠ j → Nat.Coprime (m' i) (m' j) := fun i j hij =>
      hcop i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective k h))
    have hcop_last : Nat.Coprime (∏ i : Fin k, m' i) (m (Fin.last k)) :=
      Nat.Coprime.prod_left fun i _ =>
        hcop i.castSucc (Fin.last k) (Fin.castSucc_ne_last i)
    have hprod : (∏ i : Fin (k + 1), m i) = (∏ i : Fin k, m' i) * m (Fin.last k) :=
      Fin.prod_univ_castSucc m
    let e1 : ZMod (∏ i : Fin (k + 1), m i) ≃+* ZMod ((∏ i : Fin k, m' i) * m (Fin.last k)) :=
      ZMod.ringEquivCongr hprod
    let e2 : ZMod ((∏ i : Fin k, m' i) * m (Fin.last k)) ≃+*
        ZMod (∏ i : Fin k, m' i) × ZMod (m (Fin.last k)) :=
      ZMod.chineseRemainder hcop_last
    let e3 : ZMod (∏ i : Fin k, m' i) ≃+* (∀ i : Fin k, ZMod (m' i)) :=
      zmodProdEquiv k m' hcop'
    let e4 : (ZMod (∏ i : Fin k, m' i) × ZMod (m (Fin.last k))) ≃+*
        ((∀ i : Fin k, ZMod (m' i)) × ZMod (m (Fin.last k))) :=
      RingEquiv.prodCongr e3 (RingEquiv.refl _)
    let e5 : ((∀ i : Fin k, ZMod (m' i)) × ZMod (m (Fin.last k))) ≃+*
        (∀ i : Fin (k + 1), ZMod (m i)) :=
      { toFun := fun p => Fin.snoc (α := fun i => ZMod (m i)) p.1 p.2
        invFun := fun f => (fun i => f i.castSucc, f (Fin.last k))
        left_inv := fun ⟨f, a⟩ => by
          ext i
          · simp only [Fin.snoc_castSucc]
          · simp only [Fin.snoc_last]
        right_inv := fun f => by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc]
        map_mul' := fun ⟨f1, a1⟩ ⟨f2, a2⟩ => by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [Prod.snd_mul, Fin.snoc_last, Pi.mul_apply]
          · simp only [Prod.fst_mul, Fin.snoc_castSucc, Pi.mul_apply]
        map_add' := fun ⟨f1, a1⟩ ⟨f2, a2⟩ => by
          funext i
          refine Fin.lastCases ?_ (fun i' => ?_) i
          · simp only [Prod.snd_add, Fin.snoc_last, Pi.add_apply]
          · simp only [Prod.fst_add, Fin.snoc_castSucc, Pi.add_apply] }
    exact e1.trans (e2.trans (e4.trans e5))

/-- Surjection from `(ZMod p)ˣ` onto `Multiplicative (ZMod d)` whenever `p` is prime and `d ∣ p - 1`. -/
private lemma exists_surj_zmodUnits_to_multZMod (p d : ℕ) (hp : p.Prime) (hd_pos : 1 ≤ d)
    (hd : d ∣ p - 1) :
    ∃ φ : (ZMod p)ˣ →* Multiplicative (ZMod d), Function.Surjective φ := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p - 1) := ⟨by have := hp.two_le; omega⟩
  have : NeZero d := ⟨by omega⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hgp : g ^ (p - 1) = 1 := by rw [← hord, pow_orderOf_eq_one]
  -- Build isomorphism `Multiplicative (ZMod (p - 1)) ≃* (ZMod p)ˣ` sending `a ↦ g ^ a.val`.
  let ψ : Multiplicative (ZMod (p - 1)) →* (ZMod p)ˣ :=
    { toFun := fun a => g ^ (Multiplicative.toAdd a).val
      map_one' := by simp
      map_mul' := fun a b => by
        change g ^ (Multiplicative.toAdd a + Multiplicative.toAdd b).val =
          g ^ (Multiplicative.toAdd a).val * g ^ (Multiplicative.toAdd b).val
        rw [← pow_add, ZMod.val_add]
        conv_rhs => rw [← Nat.div_add_mod ((Multiplicative.toAdd a).val + (Multiplicative.toAdd b).val) (p - 1)]
        rw [pow_add, pow_mul, hgp, one_pow, one_mul] }
  have hψ_inj : Function.Injective ψ := by
    intro a b hab
    have h1 : g ^ (Multiplicative.toAdd a).val = g ^ (Multiplicative.toAdd b).val := hab
    have heq_mod : (Multiplicative.toAdd a).val ≡ (Multiplicative.toAdd b).val [MOD orderOf g] :=
      pow_eq_pow_iff_modEq.mp h1
    rw [hord] at heq_mod
    have hlt_a : (Multiplicative.toAdd a).val < p - 1 := ZMod.val_lt _
    have hlt_b : (Multiplicative.toAdd b).val < p - 1 := ZMod.val_lt _
    have hval_eq : (Multiplicative.toAdd a).val = (Multiplicative.toAdd b).val := by
      rw [Nat.ModEq, Nat.mod_eq_of_lt hlt_a, Nat.mod_eq_of_lt hlt_b] at heq_mod
      exact heq_mod
    exact Multiplicative.toAdd.injective (ZMod.val_injective (p - 1) hval_eq)
  have hψ_bij : Function.Bijective ψ :=
    (Fintype.bijective_iff_injective_and_card ψ).mpr ⟨hψ_inj, by
      rw [Fintype.card_of_bijective Multiplicative.toAdd.bijective, ZMod.card, hcard]⟩
  let e : (ZMod p)ˣ ≃* Multiplicative (ZMod (p - 1)) := (MulEquiv.ofBijective ψ hψ_bij).symm
  let castM : Multiplicative (ZMod (p - 1)) →* Multiplicative (ZMod d) :=
    AddMonoidHom.toMultiplicative (ZMod.castHom hd (ZMod d)).toAddMonoidHom
  refine ⟨castM.comp e.toMonoidHom, ?_⟩
  intro y
  let n : ℕ := (Multiplicative.toAdd y).val
  refine ⟨e.symm (Multiplicative.ofAdd (n : ZMod (p - 1))), ?_⟩
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, castM]
  change Multiplicative.ofAdd ((ZMod.castHom hd (ZMod d)) (n : ZMod (p - 1))) = y
  rw [map_natCast, ZMod.natCast_zmod_val]
  rfl

-- ============================================================================
-- Section 3: Cyclotomic Galois Group Isomorphism Gal(ℚ(ζ_M)/ℚ) ≃* (ZMod M)ˣ
-- ============================================================================

/-- For every `M ≥ 1` and `M`-th cyclotomic extension `L / ℚ`, `Gal(L / ℚ) ≃* (ZMod M)ˣ`. -/
private lemma exists_cyclotomic_gal_equiv_units (M : ℕ) (hM : 1 ≤ M)
    (L : Type*) [Field L] [Algebra ℚ L] [FiniteDimensional ℚ L] [IsCyclotomicExtension {M} ℚ L] :
    have : NeZero M := ⟨by omega⟩
    Nonempty ((L ≃ₐ[ℚ] L) ≃* (ZMod M)ˣ) := by
  have : NeZero M := ⟨by omega⟩
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {M} ℚ L
  have hfinrank : Module.finrank ℚ L = M.totient :=
    IsCyclotomicExtension.finrank L (Polynomial.cyclotomic.irreducible_rat (by omega))
  let ζ : L := IsCyclotomicExtension.zeta M ℚ L
  have hζ : IsPrimitiveRoot ζ M := IsCyclotomicExtension.zeta_spec M ℚ L
  have hadj : Algebra.adjoin ℚ ({ζ} : Set L) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hsub : Algebra.adjoin ℚ {b : L | ∃ m ∈ ({M} : Set ℕ), m ≠ 0 ∧ b ^ m = 1} ≤
        Algebra.adjoin ℚ ({ζ} : Set L) := by
      refine Algebra.adjoin_le ?_
      rintro b ⟨m, hm, _, hbm⟩
      rw [Set.mem_singleton_iff] at hm
      subst hm
      obtain ⟨k, _, rfl⟩ := hζ.eq_pow_of_pow_eq_one hbm
      exact Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_singleton ζ)) k
    exact hsub (IsCyclotomicExtension.adjoin_roots (S := {M}) (A := ℚ) x)
  -- For every σ ∈ Gal(L/ℚ), σ ζ = ζ ^ a.val for a unique a ∈ (ZMod M)ˣ.
  have hσ_ex : ∀ σ : L ≃ₐ[ℚ] L, ∃! a : (ZMod M)ˣ, ζ ^ (a : ZMod M).val = σ ζ := by
    intro σ
    have hσζ_prim : IsPrimitiveRoot (σ ζ) M := hζ.map_of_injective σ.injective
    obtain ⟨k, hk_lt, hk_eq⟩ := hζ.eq_pow_of_pow_eq_one hσζ_prim.pow_eq_one
    have hk_cop : Nat.Coprime k M := (hζ.pow_iff_coprime (by omega) k).mp (hk_eq.symm ▸ hσζ_prim)
    let a : (ZMod M)ˣ := ZMod.unitOfCoprime k hk_cop
    have ha_val : (a : ZMod M).val = k := by
      rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hk_lt]
    refine ⟨a, by dsimp only; rw [ha_val]; exact hk_eq, ?_⟩
    intro b hb
    have hpow : ζ ^ (b : ZMod M).val = ζ ^ (a : ZMod M).val :=
      hb.trans (by rw [ha_val]; exact hk_eq.symm)
    have hval_eq : (b : ZMod M).val = (a : ZMod M).val :=
      hζ.pow_inj (ZMod.val_lt _) (ZMod.val_lt _) hpow
    exact Units.ext (ZMod.val_injective M hval_eq)
  let χ : (L ≃ₐ[ℚ] L) →* (ZMod M)ˣ :=
    { toFun := fun σ => (hσ_ex σ).choose
      map_one' := by
        symm
        apply (hσ_ex 1).choose_spec.2
        have hval : ((1 : (ZMod M)ˣ) : ZMod M).val = 1 % M := by
          rw [Units.val_one, ← Nat.cast_one, ZMod.val_natCast]
        rw [hval]
        conv_rhs => rw [AlgEquiv.one_apply, ← pow_one ζ, ← Nat.div_add_mod 1 M]
        rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
      map_mul' := fun σ τ => by
        let a := (hσ_ex σ).choose
        let b := (hσ_ex τ).choose
        have ha : ζ ^ (a : ZMod M).val = σ ζ := (hσ_ex σ).choose_spec.1
        have hb : ζ ^ (b : ZMod M).val = τ ζ := (hσ_ex τ).choose_spec.1
        refine ((hσ_ex (σ * τ)).choose_spec.2 (a * b) ?_).symm
        change ζ ^ ((a : ZMod M) * (b : ZMod M)).val = σ (τ ζ)
        rw [ZMod.val_mul]
        have hmod_pow : ζ ^ (((a : ZMod M).val * (b : ZMod M).val) % M) =
            ζ ^ ((a : ZMod M).val * (b : ZMod M).val) := by
          conv_rhs => rw [← Nat.div_add_mod ((a : ZMod M).val * (b : ZMod M).val) M]
          rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]
        rw [hmod_pow, pow_mul, ha, ← map_pow, hb] }
  have hχ_spec : ∀ σ : L ≃ₐ[ℚ] L, ζ ^ (χ σ : ZMod M).val = σ ζ :=
    fun σ => (hσ_ex σ).choose_spec.1
  have hχ_inj : Function.Injective χ := by
    intro σ τ hst
    apply AlgEquiv.ext
    intro y
    have hy : y ∈ Algebra.adjoin ℚ ({ζ} : Set L) := hadj.symm ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · intro z hz
      rw [Set.mem_singleton_iff] at hz
      subst hz
      rw [← hχ_spec σ, ← hχ_spec τ, hst]
    · intro q; rw [AlgEquiv.commutes, AlgEquiv.commutes]
    · intro x1 x2 _ _ hx1 hx2; rw [map_add, map_add, hx1, hx2]
    · intro x1 x2 _ _ hx1 hx2; rw [map_mul, map_mul, hx1, hx2]
  have : Fintype (L ≃ₐ[ℚ] L) := Fintype.ofFinite _
  have hcard_gal : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card (ZMod M)ˣ := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L,
      hfinrank, ZMod.card_units_eq_totient]
  have hχ_bij : Function.Bijective χ :=
    (Fintype.bijective_iff_injective_and_card χ).mpr ⟨hχ_inj, hcard_gal⟩
  exact ⟨MulEquiv.ofBijective χ hχ_bij⟩

-- ============================================================================
-- Section 4: Every Finite Abelian Group Is a Galois Group of a Monic ℤ[X]
-- ============================================================================

/-- Any finite commutative group is a quotient of `∏ i : Fin k, Multiplicative (ZMod (d i))`
with all `d i ≥ 2`. -/
private lemma exists_surj_from_multZMod_prod (H : Type) [CommGroup H] [Finite H] :
    ∃ (k : ℕ) (d : Fin k → ℕ) (_ : ∀ i, 2 ≤ d i)
      (ψ : (∀ i : Fin k, Multiplicative (ZMod (d i))) →* H), Function.Surjective ψ := by
  have : Fintype H := Fintype.ofFinite H
  let k : ℕ := Fintype.card H
  let eH : Fin k ≃ H := (Fintype.equivFin H).symm
  let d : Fin k → ℕ := fun i => 2 * orderOf (eH i)
  have hd_ge2 : ∀ i : Fin k, 2 ≤ d i := fun i => by
    have hpos : 0 < orderOf (eH i) := orderOf_pos (eH i)
    dsimp only [d]; omega
  have hpow_d : ∀ i : Fin k, (eH i) ^ (d i) = 1 := fun i => by
    dsimp only [d]
    rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
  have : ∀ i : Fin k, NeZero (d i) := fun i => ⟨by have := hd_ge2 i; omega⟩
  let ψ : (∀ i : Fin k, Multiplicative (ZMod (d i))) →* H :=
    { toFun := fun c => ∏ i : Fin k, (eH i) ^ (Multiplicative.toAdd (c i)).val
      map_one' := by simp
      map_mul' := fun a b => by
        simp only [Pi.mul_apply, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        change (eH i) ^ (Multiplicative.toAdd (a i) + Multiplicative.toAdd (b i)).val =
          (eH i) ^ (Multiplicative.toAdd (a i)).val * (eH i) ^ (Multiplicative.toAdd (b i)).val
        rw [← pow_add, ZMod.val_add]
        conv_rhs =>
          rw [← Nat.div_add_mod ((Multiplicative.toAdd (a i)).val + (Multiplicative.toAdd (b i)).val) (d i)]
        rw [pow_add, pow_mul, hpow_d i, one_pow, one_mul] }
  refine ⟨k, d, hd_ge2, ψ, ?_⟩
  intro h
  let i₀ : Fin k := eH.symm h
  let c : ∀ i : Fin k, Multiplicative (ZMod (d i)) :=
    fun i => if hi : i = i₀ then Multiplicative.ofAdd (1 : ZMod (d i)) else 1
  refine ⟨c, ?_⟩
  have hterm : ∀ i : Fin k, (eH i) ^ (Multiplicative.toAdd (c i)).val = if i = i₀ then h else 1 := by
    intro i
    by_cases hi : i = i₀
    · subst hi
      simp only [c, ↓reduceDIte, toAdd_ofAdd, ↓reduceIte]
      have : Fact (1 < d i₀) := ⟨by have := hd_ge2 i₀; omega⟩
      rw [ZMod.val_one, pow_one]
      exact eH.apply_symm_apply h
    · simp only [c, hi, ↓reduceDIte, toAdd_one, ZMod.val_zero, pow_zero, ↓reduceIte]
  change (∏ i : Fin k, (eH i) ^ (Multiplicative.toAdd (c i)).val) = h
  rw [Finset.prod_congr rfl (fun i _ => hterm i)]
  simp

/-- Any finite Galois extension `K / ℚ` with `H ≃* Gal(K/ℚ)` yields a monic `f : ℤ[X]`
whose image in `ℚ[X]` is irreducible with Galois group isomorphic to `H`. -/
private lemma exists_monic_int_of_galois (H K : Type) [Group H] [Finite H]
    [Field K] [Algebra ℚ K] [FiniteDimensional ℚ K] [IsGalois ℚ K]
    (e : H ≃* (K ≃ₐ[ℚ] K)) :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (H ≃* (f.map (Int.castRingHom ℚ)).Gal) := by
  obtain ⟨a, ha⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨d, hd⟩ := (IsGalois.integral ℚ a).exists_multiple_integral_of_isLocalization
    (nonZeroDivisors ℤ) a
  let b : K := d • a
  have hb : ℚ⟮b⟯ = ⊤ := by
    apply top_unique
    rw [← ha, adjoin_simple_le_iff]
    have hdQ : ((d : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast (mem_nonZeroDivisors_iff_ne_zero.mp d.property)
    have hdK : algebraMap ℚ K ((d : ℤ) : ℚ) ≠ 0 := by
      intro hzero
      exact hdQ ((algebraMap ℚ K).injective (hzero.trans (map_zero _).symm))
    have hinv := (ℚ⟮b⟯).inv_mem ((ℚ⟮b⟯).algebraMap_mem ((d : ℤ) : ℚ))
    have hmul := (ℚ⟮b⟯).mul_mem hinv (mem_adjoin_simple_self ℚ b)
    have hb_eq : b = algebraMap ℚ K ((d : ℤ) : ℚ) * a := by
      simp [b, Submonoid.smul_def, zsmul_eq_mul]
    simpa only [hb_eq, ← mul_assoc, inv_mul_cancel₀ hdK, one_mul] using hmul
  have hsplit : (minpoly ℚ b).IsSplittingField ℚ K := by
    refine ⟨IsGalois.splits ℚ b, ?_⟩
    rw [eq_top_iff, ← IntermediateField.top_toSubalgebra, ← hb,
      adjoin_simple_toSubalgebra_of_isAlgebraic (IsGalois.integral ℚ b).isAlgebraic]
    apply Algebra.adjoin_mono
    rw [Set.singleton_subset_iff, Polynomial.mem_rootSet]
    exact ⟨minpoly.ne_zero (IsGalois.integral ℚ b), minpoly.aeval _ _⟩
  have heq : (minpoly ℤ b).map (Int.castRingHom ℚ) = minpoly ℚ b :=
    (minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hd).symm
  refine ⟨minpoly ℤ b, minpoly.monic hd, ?_⟩
  rw [heq]
  exact ⟨minpoly.irreducible (IsGalois.integral ℚ b),
    ⟨e.trans (Polynomial.IsSplittingField.algEquiv K (minpoly ℚ b)).autCongr⟩⟩

/-- Every finite commutative group is realized by an irreducible monic `f : ℤ[X]`. -/
private lemma realizable_monic_int_of_commGroup (H : Type) [CommGroup H] [Finite H] :
    ∃ f : ℤ[X], f.Monic ∧ Irreducible (f.map (Int.castRingHom ℚ)) ∧
      Nonempty (H ≃* (f.map (Int.castRingHom ℚ)).Gal) := by
  obtain ⟨k, d, hd_ge2, ψ, hψ_surj⟩ := exists_surj_from_multZMod_prod H
  obtain ⟨p, hp_mono, hp_prop⟩ := exists_strictMono_primes_dvd_pred k d hd_ge2
  have hp_cop : ∀ i j : Fin k, i ≠ j → Nat.Coprime (p i) (p j) := fun i j hij =>
    (Nat.coprime_primes (hp_prop i).1 (hp_prop j).1).mpr (fun h => hij (hp_mono.injective h))
  let M : ℕ := ∏ i : Fin k, p i
  have hM_pos : 1 ≤ M :=
    Finset.one_le_prod' fun i _ => (hp_prop i).1.one_lt.le
  have : NeZero M := ⟨by omega⟩
  -- Build surjection `(ZMod M)ˣ ↠ ∀ i, Multiplicative (ZMod (d i))`.
  let ePiUnits : (∀ i : Fin k, ZMod (p i))ˣ ≃* (∀ i : Fin k, (ZMod (p i))ˣ) :=
    { toFun := fun u i =>
        { val := u.val i
          inv := u.inv i
          val_inv := congrFun u.val_inv i
          inv_val := congrFun u.inv_val i }
      invFun := fun f =>
        { val := fun i => (f i).val
          inv := fun i => (f i).inv
          val_inv := funext fun i => (f i).val_inv
          inv_val := funext fun i => (f i).inv_val }
      left_inv := fun u => Units.ext (funext fun _ => rfl)
      right_inv := fun f => funext fun i => Units.ext rfl
      map_mul' := fun _ _ => funext fun _ => Units.ext rfl }
  let eCRT : (ZMod M)ˣ ≃* (∀ i : Fin k, (ZMod (p i))ˣ) :=
    (Units.mapEquiv (zmodProdEquiv k p hp_cop).toMulEquiv).trans ePiUnits
  have hφ_ex : ∀ i : Fin k, ∃ φ : (ZMod (p i))ˣ →* Multiplicative (ZMod (d i)),
      Function.Surjective φ := fun i =>
    exists_surj_zmodUnits_to_multZMod (p i) (d i) (hp_prop i).1 (by have := hd_ge2 i; omega) (hp_prop i).2
  let φProd : (∀ i : Fin k, (ZMod (p i))ˣ) →* (∀ i : Fin k, Multiplicative (ZMod (d i))) :=
    { toFun := fun u i => (hφ_ex i).choose (u i)
      map_one' := funext fun i => map_one _
      map_mul' := fun u v => funext fun i => map_mul _ (u i) (v i) }
  have hφProd_surj : Function.Surjective φProd := fun y =>
    ⟨fun i => ((hφ_ex i).choose_spec (y i)).choose,
     funext fun i => ((hφ_ex i).choose_spec (y i)).choose_spec⟩
  -- Compose with `Gal(ℚ(ζ_M)/ℚ) ≃* (ZMod M)ˣ` and `ψ`.
  have : NeZero (M : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  have : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have : IsGalois ℚ (CyclotomicField M ℚ) :=
    IsCyclotomicExtension.isGalois {M} ℚ (CyclotomicField M ℚ)
  obtain ⟨eGal⟩ := exists_cyclotomic_gal_equiv_units M hM_pos (CyclotomicField M ℚ)
  let π : (CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ) →* H :=
    ψ.comp (φProd.comp (eCRT.toMonoidHom.comp eGal.toMonoidHom))
  have hπ_surj : Function.Surjective π :=
    hψ_surj.comp (hφProd_surj.comp (eCRT.surjective.comp eGal.surjective))
  -- Take the fixed field fixedField (π.ker) inside CyclotomicField M ℚ!
  have : IsGalois ℚ (IntermediateField.fixedField π.ker) :=
    IsGalois.of_fixedField_normal_subgroup π.ker
  have eQuotH : (CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ) ⧸ π.ker ≃* H :=
    QuotientGroup.quotientKerEquivOfSurjective π hπ_surj
  have eQuotK : (CyclotomicField M ℚ ≃ₐ[ℚ] CyclotomicField M ℚ) ⧸ π.ker ≃*
      (IntermediateField.fixedField π.ker ≃ₐ[ℚ] IntermediateField.fixedField π.ker) :=
    IsGalois.normalAutEquivQuotient π.ker
  exact exists_monic_int_of_galois H (IntermediateField.fixedField π.ker) (eQuotH.symm.trans eQuotK)

end InverseGaloisAbelianH1Aux

/-- Solution to `InverseGalois.inverse_galois_problem.R1.H2.R1.H2.R1.H1`. -/
theorem OMA.solution : OMA.R_InverseGalois_inverse_galois_problem_R1_H2_R1_H2_R1.H1 := by
  intro n H _ _ hcomm
  let : CommGroup H := { (inferInstance : Group H) with mul_comm := hcomm }
  exact InverseGaloisAbelianH1Aux.realizable_monic_int_of_commGroup H
