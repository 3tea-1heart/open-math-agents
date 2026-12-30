import OMAStatements.S_mo_86388

open CategoryTheory Opposite AlgebraicGeometry Topology Polynomial Limits Abelian
open scoped Classical
open OMA.S_mo_86388

universe u

namespace OMA.P_mo_86388

noncomputable section

/-! ### Part 1: The 1-dimensional Noetherian local ring of a nodal curve -/

/-- The coordinate ring of the nodal cubic `y^2 = x^2 (x + 1)` over `ℚ`,
realized as `{ p ∈ ℚ[t] | p(1) = p(-1) }`. -/
def nodeSubring : Subring ℚ[X] where
  carrier := { p : ℚ[X] | p.eval 1 = p.eval (-1) }
  mul_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, eval_mul]; exact congrArg₂ (· * ·) ha hb
  one_mem' := by simp
  add_mem' {a b} ha hb := by simp only [Set.mem_setOf_eq, eval_add]; exact congrArg₂ (· + ·) ha hb
  zero_mem' := by simp
  neg_mem' {a} ha := by simp only [Set.mem_setOf_eq, eval_neg]; exact congrArg Neg.neg ha

instance : Algebra ℚ nodeSubring :=
  RingHom.toAlgebra
    { toFun := fun q => ⟨C q, by simp [nodeSubring]⟩
      map_one' := by apply Subtype.ext; simp
      map_mul' := fun _ _ => by apply Subtype.ext; simp
      map_zero' := by apply Subtype.ext; simp
      map_add' := fun _ _ => by apply Subtype.ext; simp }

/-- The element `x = t^2 - 1` in `nodeSubring`. -/
def xR : nodeSubring := ⟨X ^ 2 - 1, by simp [nodeSubring]⟩

/-- The element `y = t (t^2 - 1)` in `nodeSubring`. -/
def yR : nodeSubring := ⟨X * (X ^ 2 - 1), by simp [nodeSubring]⟩

lemma xR_val : (xR : ℚ[X]) = X ^ 2 - 1 := rfl
lemma yR_val : (yR : ℚ[X]) = X * (X ^ 2 - 1) := rfl

lemma xR_ne_zero : xR ≠ 0 := by
  intro h
  have h0 : ((X ^ 2 - 1 : ℚ[X]).eval 0) = (0 : ℚ[X]).eval 0 := congrArg (fun p : nodeSubring => p.1.eval 0) h
  norm_num at h0

lemma xR_monic : (X ^ 2 - 1 : ℚ[X]).Monic := by
  rw [← map_one C]
  exact monic_X_pow_sub_C 1 (by decide)

lemma xR_natDegree : (X ^ 2 - 1 : ℚ[X]).natDegree = 2 := by
  rw [← map_one C, natDegree_X_pow_sub_C]

lemma xR_pow_natDegree (k : ℕ) : ((xR ^ k : nodeSubring) : ℚ[X]).natDegree = 2 * k := by
  have hv : ((xR ^ k : nodeSubring) : ℚ[X]) = (X ^ 2 - 1 : ℚ[X]) ^ k := by simp [xR]
  rw [hv, xR_monic.natDegree_pow, xR_natDegree]
  ring

lemma xR_pow_leadingCoeff (k : ℕ) : ((xR ^ k : nodeSubring) : ℚ[X]).leadingCoeff = 1 := by
  have hv : ((xR ^ k : nodeSubring) : ℚ[X]) = (X ^ 2 - 1 : ℚ[X]) ^ k := by simp [xR]
  rw [hv]
  exact xR_monic.pow k

lemma yR_mul_xR_pow_natDegree (k : ℕ) : ((yR * xR ^ k : nodeSubring) : ℚ[X]).natDegree = 2 * k + 3 := by
  have hv : ((yR * xR ^ k : nodeSubring) : ℚ[X]) = X * (X ^ 2 - 1 : ℚ[X]) ^ (k + 1) := by
    change X * (X ^ 2 - 1) * (X ^ 2 - 1) ^ k = X * (X ^ 2 - 1) ^ (k + 1)
    ring
  rw [hv, natDegree_mul X_ne_zero (xR_monic.pow (k + 1)).ne_zero, natDegree_X,
    xR_monic.natDegree_pow, xR_natDegree]
  ring

lemma yR_mul_xR_pow_leadingCoeff (k : ℕ) : ((yR * xR ^ k : nodeSubring) : ℚ[X]).leadingCoeff = 1 := by
  have hv : ((yR * xR ^ k : nodeSubring) : ℚ[X]) = X * (X ^ 2 - 1 : ℚ[X]) ^ (k + 1) := by
    change X * (X ^ 2 - 1) * (X ^ 2 - 1) ^ k = X * (X ^ 2 - 1) ^ (k + 1)
    ring
  rw [hv]
  exact monic_X.mul (xR_monic.pow (k + 1))

lemma mem_adjoin_xR_yR (p : nodeSubring) :
    p ∈ Algebra.adjoin ℚ ({xR, yR} : Set nodeSubring) := by
  classical
  induction hn : p.1.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases h0 : n = 0
    · rw [h0] at hn
      have hp : p = algebraMap ℚ nodeSubring (p.1.coeff 0) := by
        apply Subtype.ext
        exact Polynomial.eq_C_of_natDegree_eq_zero hn
      rw [hp]
      exact Subalgebra.algebraMap_mem _ _
    · by_cases h1 : n = 1
      · rw [h1] at hn
        have hp1 : p.1 = C (p.1.coeff 1) * X + C (p.1.coeff 0) := by
          ext m
          rcases m with _ | _ | m
          · simp
          · simp
          · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show p.1.natDegree < m + 2 by omega)]
        have hev : p.1.eval 1 = p.1.eval (-1) := p.2
        rw [hp1] at hev
        simp only [eval_add, eval_mul, eval_C, eval_X] at hev
        have hc1 : p.1.coeff 1 = 0 := by linarith
        have hlc : p.1.leadingCoeff = 0 := by
          rw [leadingCoeff, hn, hc1]
        have hp0 : p.1 = 0 := leadingCoeff_eq_zero.mp hlc
        rw [hp0] at hn
        simp at hn
      · have hge2 : 2 ≤ n := by omega
        set c := p.1.leadingCoeff
        rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
        · have hk1 : 1 ≤ k := by omega
          set q : nodeSubring := algebraMap ℚ nodeSubring c * xR ^ k
          have hqmem : q ∈ Algebra.adjoin ℚ ({xR, yR} : Set nodeSubring) :=
            Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
              (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) k)
          have hc0 : c ≠ 0 := by
            intro hcz
            have hp0 : p.1 = 0 := leadingCoeff_eq_zero.mp hcz
            rw [hp0] at hn; simp at hn; omega
          have hqdeg : q.1.natDegree = n := by
            have hqval : q.1 = C c * ((xR ^ k : nodeSubring) : ℚ[X]) := rfl
            rw [hqval, natDegree_C_mul hc0, xR_pow_natDegree]
            omega
          have hqlc : q.1.leadingCoeff = c := by
            have hqval : q.1 = C c * ((xR ^ k : nodeSubring) : ℚ[X]) := rfl
            rw [hqval, leadingCoeff_mul, leadingCoeff_C, xR_pow_leadingCoeff, mul_one]
          have hlt : (p - q).1.natDegree < n := by
            by_cases hpq : (p - q).1 = 0
            · rw [hpq, natDegree_zero]; omega
            · refine lt_of_le_of_ne ?_ ?_
              · exact (natDegree_sub_le p.1 q.1).trans (max_le hn.le hqdeg.le)
              · intro heq
                have hcoeff : (p - q).1.coeff n = 0 := by
                  change (p.1 - q.1).coeff n = 0
                  have hp_c : p.1.coeff n = c := by rw [← hn]; rfl
                  have hq_c : q.1.coeff n = c := by rw [← hqdeg]; exact hqlc
                  rw [coeff_sub, hp_c, hq_c, sub_self]
                have hnz : (p - q).1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpq
                rw [leadingCoeff, heq] at hnz
                exact hnz hcoeff
          have hrem := ih (p - q).1.natDegree hlt (p - q) rfl
          have : p = (p - q) + q := by ring
          rw [this]
          exact Subalgebra.add_mem _ hrem hqmem
        · have hk1 : 1 ≤ k := by omega
          set q : nodeSubring := algebraMap ℚ nodeSubring c * (yR * xR ^ (k - 1))
          have hqmem : q ∈ Algebra.adjoin ℚ ({xR, yR} : Set nodeSubring) :=
            Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
              (Subalgebra.mul_mem _ (Algebra.subset_adjoin (by simp))
                (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) (k - 1)))
          have hc0 : c ≠ 0 := by
            intro hcz
            have hp0 : p.1 = 0 := leadingCoeff_eq_zero.mp hcz
            rw [hp0] at hn; simp at hn; omega
          have hqdeg : q.1.natDegree = n := by
            have hqval : q.1 = C c * ((yR * xR ^ (k - 1) : nodeSubring) : ℚ[X]) := rfl
            rw [hqval, natDegree_C_mul hc0, yR_mul_xR_pow_natDegree]
            omega
          have hqlc : q.1.leadingCoeff = c := by
            have hqval : q.1 = C c * ((yR * xR ^ (k - 1) : nodeSubring) : ℚ[X]) := rfl
            rw [hqval, leadingCoeff_mul, leadingCoeff_C, yR_mul_xR_pow_leadingCoeff, mul_one]
          have hlt : (p - q).1.natDegree < n := by
            by_cases hpq : (p - q).1 = 0
            · rw [hpq, natDegree_zero]; omega
            · refine lt_of_le_of_ne ?_ ?_
              · exact (natDegree_sub_le p.1 q.1).trans (max_le hn.le hqdeg.le)
              · intro heq
                have hcoeff : (p - q).1.coeff n = 0 := by
                  change (p.1 - q.1).coeff n = 0
                  have hp_c : p.1.coeff n = c := by rw [← hn]; rfl
                  have hq_c : q.1.coeff n = c := by rw [← hqdeg]; exact hqlc
                  rw [coeff_sub, hp_c, hq_c, sub_self]
                have hnz : (p - q).1.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hpq
                rw [leadingCoeff, heq] at hnz
                exact hnz hcoeff
          have hrem := ih (p - q).1.natDegree hlt (p - q) rfl
          have : p = (p - q) + q := by ring
          rw [this]
          exact Subalgebra.add_mem _ hrem hqmem

instance : Algebra.FiniteType ℚ nodeSubring := by
  refine ⟨⟨{xR, yR}, ?_⟩⟩
  rw [eq_top_iff]
  intro p _
  simpa using mem_adjoin_xR_yR p

instance : IsNoetherianRing nodeSubring :=
  Algebra.FiniteType.isNoetherianRing ℚ nodeSubring

/-- Evaluation at `1` on `nodeSubring`. -/
def ev1 : nodeSubring →+* ℚ where
  toFun p := p.1.eval 1
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

lemma ev1_surjective : Function.Surjective ev1 := fun q =>
  ⟨algebraMap ℚ nodeSubring q, by simp [ev1]⟩

/-- The maximal ideal of the node `(1, -1)` in `nodeSubring`. -/
def nodeMaxIdeal : Ideal nodeSubring := RingHom.ker ev1

instance : nodeMaxIdeal.IsMaximal :=
  RingHom.ker_isMaximal_of_surjective ev1 ev1_surjective

instance : nodeMaxIdeal.IsPrime := Ideal.IsMaximal.isPrime inferInstance

lemma xR_mem_nodeMaxIdeal : xR ∈ nodeMaxIdeal := by
  simp [nodeMaxIdeal, ev1, xR]

/-- The 1-dimensional Noetherian local domain of the nodal curve. -/
abbrev NodeLocalRing : Type := Localization.AtPrime nodeMaxIdeal

lemma even_factor_xR (g : ℚ[X]) (hg0 : g ≠ 0) (heven : g.comp (-X) = g) :
    ∃ (k : ℕ) (u : ℚ[X]), u.comp (-X) = u ∧ u.eval 1 ≠ 0 ∧ g = (X ^ 2 - 1) ^ k * u := by
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | h n ih =>
    by_cases h1 : g.eval 1 = 0
    · have hm1 : g.eval (-1) = 0 := by
        have := congrArg (fun p => p.eval 1) heven
        simpa [eval_comp] using this.trans h1
      have hd1 : (X - 1 : ℚ[X]) ∣ g := by
        rw [← map_one C, dvd_iff_isRoot]; exact h1
      obtain ⟨g1, hg1⟩ := hd1
      have hm1' : g1.eval (-1) = 0 := by
        have := congrArg (fun p => p.eval (-1)) hg1
        simp only [eval_mul, eval_sub, eval_X, eval_one, hm1] at this
        linarith
      have hd2 : (X + 1 : ℚ[X]) ∣ g1 := by
        have : (X - C (-1 : ℚ)) ∣ g1 := dvd_iff_isRoot.mpr hm1'
        simpa [sub_neg_eq_add] using this
      obtain ⟨g2, hg2⟩ := hd2
      have hg_eq : g = (X ^ 2 - 1) * g2 := by
        rw [hg1, hg2]; ring
      have hg2_ne : g2 ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hg_eq; exact hg0 hg_eq
      have hg2_even : g2.comp (-X) = g2 := by
        have hcomp : ((X ^ 2 - 1) * g2).comp (-X) = (X ^ 2 - 1) * g2 := by
          rw [← hg_eq]; exact heven
        rw [mul_comp, sub_comp, pow_comp, X_comp, one_comp] at hcomp
        have hsq : (-X : ℚ[X]) ^ 2 = X ^ 2 := by ring
        rw [hsq] at hcomp
        exact mul_left_cancel₀ (by
          intro h0
          have := congrArg (fun p : ℚ[X] => p.eval 0) h0
          norm_num at this) hcomp
      have hdeg_lt : g2.natDegree < n := by
        rw [← hn, hg_eq, natDegree_mul (by
          intro h0
          have := congrArg (fun p : ℚ[X] => p.eval 0) h0
          norm_num at this) hg2_ne, ← map_one C, natDegree_X_pow_sub_C]
        omega
      obtain ⟨k, u, hu_even, hu1, hg2_fac⟩ := ih g2.natDegree hdeg_lt g2 hg2_ne hg2_even rfl
      refine ⟨k + 1, u, hu_even, hu1, ?_⟩
      rw [hg_eq, hg2_fac, pow_succ]; ring
    · exact ⟨0, g, heven, h1, by simp⟩

lemma dvd_xR_pow_up_to_unit (p : nodeSubring) (hp : p ≠ 0) :
    ∃ (k : ℕ) (u : nodeSubring) (q : nodeSubring), u ∉ nodeMaxIdeal ∧ p * q = xR ^ k * u := by
  have hp1 : p.1 ≠ 0 := fun h => hp (Subtype.ext h)
  let q : nodeSubring := ⟨p.1.comp (-X), by
    change (p.1.comp (-X)).eval 1 = (p.1.comp (-X)).eval (-1)
    simp only [eval_comp, eval_neg, eval_X, neg_neg]
    exact p.2.symm⟩
  have hq1 : q.1 ≠ 0 := by
    intro h0
    have := congrArg (fun f : ℚ[X] => f.comp (-X)) h0
    simp only [q, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, Polynomial.zero_comp] at this
    exact hp1 this
  let g : ℚ[X] := p.1 * q.1
  have hg0 : g ≠ 0 := mul_ne_zero hp1 hq1
  have hgeven : g.comp (-X) = g := by
    change (p.1 * p.1.comp (-X)).comp (-X) = p.1 * p.1.comp (-X)
    rw [mul_comp, comp_assoc, neg_comp, X_comp, neg_neg, comp_X, mul_comm]
  obtain ⟨k, u, hu_even, hu1, hg_eq⟩ := even_factor_xR g hg0 hgeven
  have hu_mem : u ∈ nodeSubring := by
    change u.eval 1 = u.eval (-1)
    have := congrArg (fun f : ℚ[X] => f.eval 1) hu_even
    simpa [eval_comp] using this.symm
  refine ⟨k, ⟨u, hu_mem⟩, q, ?_, ?_⟩
  · simpa [nodeMaxIdeal, ev1] using hu1
  · apply Subtype.ext
    simpa [xR, g] using hg_eq

lemma sq_mem_span_xR_of_mem_nodeMaxIdeal (r : nodeSubring) (hr : r ∈ nodeMaxIdeal) :
    ∃ w : nodeSubring, r ^ 2 = xR * w := by
  have hr1 : r.1.eval 1 = 0 := hr
  have hrm1 : r.1.eval (-1) = 0 := r.2.symm.trans hr1
  obtain ⟨r1, hr1_eq⟩ := dvd_iff_isRoot.mpr hr1
  have hr1m1 : r1.eval (-1) = 0 := by
    have := congrArg (fun f : ℚ[X] => f.eval (-1)) hr1_eq
    simp only [eval_mul, eval_sub, eval_X, eval_C, eval_one, hrm1] at this
    linarith
  have hd2 : (X + 1 : ℚ[X]) ∣ r1 := by
    have : (X - C (-1 : ℚ)) ∣ r1 := dvd_iff_isRoot.mpr hr1m1
    simpa [sub_neg_eq_add] using this
  obtain ⟨r2, hr2_eq⟩ := hd2
  have hr_eq : r.1 = (X ^ 2 - 1) * r2 := by
    rw [hr1_eq, hr2_eq, map_one]; ring
  refine ⟨⟨(X ^ 2 - 1) * r2 ^ 2, by simp [nodeSubring]⟩, ?_⟩
  apply Subtype.ext
  change r.1 ^ 2 = (X ^ 2 - 1) * ((X ^ 2 - 1) * r2 ^ 2)
  rw [hr_eq]; ring

lemma ringKrullDim_nodeLocalRing : ringKrullDim NodeLocalRing = 1 := by
  rw [ringKrullDim_eq_one_iff_of_isLocalRing_isDomain]
  constructor
  · intro hf
    have hx_ne : algebraMap nodeSubring NodeLocalRing xR ≠ 0 := by
      intro h0
      exact xR_ne_zero (IsLocalization.injective NodeLocalRing nodeMaxIdeal.primeCompl_le_nonZeroDivisors (by simpa using h0))
    have hunit : IsUnit (algebraMap nodeSubring NodeLocalRing xR) := by
      obtain ⟨inv, hinv⟩ := hf.mul_inv_cancel hx_ne
      exact ⟨⟨algebraMap nodeSubring NodeLocalRing xR, inv, hinv, mul_comm inv _ ▸ hinv⟩, rfl⟩
    exact ((IsLocalization.AtPrime.isUnit_to_map_iff NodeLocalRing nodeMaxIdeal xR).mp hunit) xR_mem_nodeMaxIdeal
  · intro a ha b hb
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl a
    have hp0 : p ≠ 0 := by
      intro hp0
      rw [hp0, map_zero] at hps
      have hs0 : (algebraMap nodeSubring NodeLocalRing s.1) ≠ 0 :=
        IsUnit.ne_zero (IsLocalization.map_units NodeLocalRing s)
      exact ha ((mul_eq_zero.mp hps).resolve_right hs0)
    obtain ⟨k, u, q, hu, hmul⟩ := dvd_xR_pow_up_to_unit p hp0
    obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl b
    have hr_mem : r ∈ nodeMaxIdeal := by
      have : algebraMap nodeSubring NodeLocalRing r ∈ IsLocalRing.maximalIdeal NodeLocalRing := by
        rw [← hrt]
        exact Ideal.mul_mem_right _ _ hb
      by_contra hnot
      have hu : IsUnit (algebraMap nodeSubring NodeLocalRing r) :=
        IsLocalization.map_units NodeLocalRing (⟨r, hnot⟩ : nodeMaxIdeal.primeCompl)
      exact IsLocalRing.notMem_maximalIdeal.mpr hu this
    obtain ⟨w, hw⟩ := sq_mem_span_xR_of_mem_nodeMaxIdeal r hr_mem
    rw [Ideal.mem_radical_iff]
    refine ⟨2 * k, ?_⟩
    rw [Ideal.mem_span_singleton]
    have ht_unit : IsUnit (algebraMap nodeSubring NodeLocalRing t.1) :=
      IsLocalization.map_units NodeLocalRing t
    have hu_unit : IsUnit (algebraMap nodeSubring NodeLocalRing u) :=
      IsLocalization.map_units NodeLocalRing (⟨u, hu⟩ : nodeMaxIdeal.primeCompl)
    have hb_eq : b = algebraMap nodeSubring NodeLocalRing r * ↑(ht_unit.unit⁻¹) := by
      rw [← hrt, mul_assoc]
      simp
    have hx_eq : algebraMap nodeSubring NodeLocalRing xR ^ k =
        a * (algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing q * ↑(hu_unit.unit⁻¹)) := by
      have h1 : algebraMap nodeSubring NodeLocalRing (p * q) = algebraMap nodeSubring NodeLocalRing (xR ^ k * u) :=
        congrArg (algebraMap nodeSubring NodeLocalRing) hmul
      simp only [map_mul, map_pow] at h1
      rw [← hps] at h1
      calc algebraMap nodeSubring NodeLocalRing xR ^ k
          = algebraMap nodeSubring NodeLocalRing xR ^ k * algebraMap nodeSubring NodeLocalRing u * ↑(hu_unit.unit⁻¹) := by
              rw [mul_assoc]; simp
        _ = (a * algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing q) * ↑(hu_unit.unit⁻¹) := by
              rw [h1]
        _ = a * (algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing q * ↑(hu_unit.unit⁻¹)) := by
              ring
    refine ⟨(algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing q * ↑(hu_unit.unit⁻¹)) *
      (algebraMap nodeSubring NodeLocalRing w ^ k * (↑(ht_unit.unit⁻¹) : NodeLocalRing) ^ (2 * k)), ?_⟩
    have hbr : algebraMap nodeSubring NodeLocalRing r ^ (2 * k) =
        algebraMap nodeSubring NodeLocalRing xR ^ k * algebraMap nodeSubring NodeLocalRing w ^ k := by
      rw [pow_mul, ← map_pow, hw, map_mul, mul_pow]
    calc b ^ (2 * k)
        = (algebraMap nodeSubring NodeLocalRing r * ↑(ht_unit.unit⁻¹)) ^ (2 * k) := by rw [hb_eq]
      _ = algebraMap nodeSubring NodeLocalRing r ^ (2 * k) * (↑(ht_unit.unit⁻¹) : NodeLocalRing) ^ (2 * k) := mul_pow _ _ _
      _ = algebraMap nodeSubring NodeLocalRing xR ^ k * algebraMap nodeSubring NodeLocalRing w ^ k *
            (↑(ht_unit.unit⁻¹) : NodeLocalRing) ^ (2 * k) := by rw [hbr]
      _ = a * ((algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing q * ↑(hu_unit.unit⁻¹)) *
            (algebraMap nodeSubring NodeLocalRing w ^ k * (↑(ht_unit.unit⁻¹) : NodeLocalRing) ^ (2 * k))) := by
            rw [hx_eq]; ring

/-- Universe-lifted copy of `NodeLocalRing` in universe `u`. -/
abbrev A : Type u := ULift.{u} NodeLocalRing

instance : IsNoetherianRing A.{u} :=
  isNoetherianRing_of_ringEquiv NodeLocalRing ULift.ringEquiv.symm

instance : IsLocalRing A.{u} :=
  ULift.ringEquiv.symm.isLocalRing

instance : IsDomain A.{u} :=
  Function.Injective.isDomain ULift.ringEquiv.toRingHom ULift.ringEquiv.injective

lemma ringKrullDim_A : ringKrullDim A.{u} = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv ULift.ringEquiv]
  exact ringKrullDim_nodeLocalRing

instance : Algebra ℚ A.{u} :=
  RingHom.toAlgebra ((ULift.ringEquiv.symm.toRingHom : NodeLocalRing →+* A.{u}).comp
    ((algebraMap nodeSubring NodeLocalRing).comp (algebraMap ℚ nodeSubring)))

/-- `x` in `A`. -/
def xA : A.{u} := ULift.up (algebraMap nodeSubring NodeLocalRing xR)

/-- `y` in `A`. -/
def yA : A.{u} := ULift.up (algebraMap nodeSubring NodeLocalRing yR)

lemma xA_ne_zero : xA.{u} ≠ 0 := by
  intro h
  have h0 : algebraMap nodeSubring NodeLocalRing xR = 0 := congrArg ULift.down h
  exact xR_ne_zero (IsLocalization.injective NodeLocalRing nodeMaxIdeal.primeCompl_le_nonZeroDivisors (by simpa using h0))

lemma xA_mem_maxIdeal : xA.{u} ∈ IsLocalRing.maximalIdeal A.{u} := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have hu' : IsUnit (algebraMap nodeSubring NodeLocalRing xR) := hu.map ULift.ringEquiv
  exact ((IsLocalization.AtPrime.isUnit_to_map_iff NodeLocalRing nodeMaxIdeal xR).mp hu') xR_mem_nodeMaxIdeal

lemma isUnit_xA_add_one : IsUnit (xA.{u} + 1) := by
  by_contra h
  have hmem : xA.{u} + 1 ∈ IsLocalRing.maximalIdeal A.{u} :=
    (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr h)
  have h1 : (1 : A.{u}) ∈ IsLocalRing.maximalIdeal A.{u} := by
    have := Ideal.sub_mem _ hmem xA_mem_maxIdeal
    simpa using this
  exact Ideal.IsMaximal.ne_top inferInstance (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

lemma isUnit_two_A : IsUnit (2 : A.{u}) := by
  have : (2 : A.{u}) = algebraMap ℚ A.{u} 2 := by rw [map_ofNat]
  rw [this]
  exact (isUnit_iff_ne_zero.mpr (by norm_num : (2 : ℚ) ≠ 0)).map (algebraMap ℚ A.{u})

lemma yA_sq : yA.{u} ^ 2 = xA.{u} ^ 2 * (xA.{u} + 1) := by
  apply ULift.ext
  have hR : yR ^ 2 = xR ^ 2 * (xR + 1) := by
    apply Subtype.ext
    change (X * (X ^ 2 - 1) : ℚ[X]) ^ 2 = (X ^ 2 - 1) ^ 2 * (X ^ 2 - 1 + 1)
    ring
  simpa [xA, yA] using congrArg (algebraMap nodeSubring NodeLocalRing) hR

/-- The base scheme `X = Spec A`. -/
abbrev Xnode : Scheme.{u} := Spec (CommRingCat.of A.{u})

/-- The terminal object `X ⟶ X` of `Xnode.Etale`. -/
def T : Xnode.{u}.Etale := Scheme.Etale.mk (𝟙 Xnode.{u})

def isTerminal_T : IsTerminal T.{u} :=
  IsTerminal.ofUniqueHom (fun U => (Scheme.Etale.forgetFullyFaithful Xnode).preimage (Over.homMk U.hom (Category.comp_id _)))
    (fun U f => by
      apply (Scheme.Etale.forget Xnode).map_injective
      ext1
      exact (Category.comp_id f.left).symm.trans (Over.w f.hom))

/-! ### Part 2: Nisnevich sheaves of locally constant `ℤ`-valued functions -/

lemma etale_left_of_hom {U V : Xnode.{u}.Etale} (f : V ⟶ U) : Etale f.left := by
  have hV : Etale V.hom := V.prop
  have hU : Etale U.hom := U.prop
  have hfl : f.left ≫ U.hom = V.hom := Over.w f.hom
  have : Etale (f.left ≫ U.hom) := by rw [hfl]; exact hV
  exact Etale.of_comp f.left U.hom

/-- Object part of `locConstPresheaf`. -/
abbrev locConstObj (U₀ : Xnode.{u}.Opens) (V : Xnode.{u}.Etaleᵒᵖ) : AddCommGrpCat.{u + 1} :=
  AddCommGrpCat.of (LocallyConstant (V.unop.hom.base ⁻¹' U₀.1) (ULift.{u + 1} ℤ))

lemma locConstMap_mem (U₀ : Xnode.{u}.Opens) {V W : Xnode.{u}.Etale} (f : W ⟶ V)
    (w : W.hom.base ⁻¹' U₀.1) : V.hom.base (f.left.base w.1) ∈ U₀.1 := by
  have hfl : f.left ≫ V.hom = W.hom := Over.w f.hom
  have hbase : (f.left ≫ V.hom).base w.1 = W.hom.base w.1 := congrArg (fun m => m.base w.1) hfl
  exact hbase.symm ▸ w.2

/-- Continuous map on `U₀`-preimages induced by an étale morphism. -/
def locConstMapAux (U₀ : Xnode.{u}.Opens) {V W : Xnode.{u}.Etale} (f : W ⟶ V) :
    C(W.hom.base ⁻¹' U₀.1, V.hom.base ⁻¹' U₀.1) :=
  ⟨fun w => ⟨f.left.base w.1, locConstMap_mem U₀ f w⟩,
   Continuous.subtype_mk (f.left.base.hom.continuous.comp continuous_subtype_val) _⟩

/-- Morphism part of `locConstPresheaf`. -/
def locConstMap (U₀ : Xnode.{u}.Opens) {V W : Xnode.{u}.Etaleᵒᵖ} (f : V ⟶ W) :
    locConstObj U₀ V ⟶ locConstObj U₀ W :=
  AddCommGrpCat.ofHom
    { toFun := fun g =>
        LocallyConstant.mk (fun w => g (locConstMapAux U₀ f.unop w))
          (g.isLocallyConstant.comp_continuous (locConstMapAux U₀ f.unop).continuous)
      map_zero' := by apply LocallyConstant.ext; intro _; rfl
      map_add' := fun _ _ => by apply LocallyConstant.ext; intro _; rfl }

lemma locConstMap_id (U₀ : Xnode.{u}.Opens) (V : Xnode.{u}.Etaleᵒᵖ) :
    locConstMap U₀ (𝟙 V) = 𝟙 (locConstObj U₀ V) := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro g
  apply LocallyConstant.ext
  intro w
  exact congrArg g (Subtype.ext (by simp))

lemma locConstMap_comp (U₀ : Xnode.{u}.Opens) {U V W : Xnode.{u}.Etaleᵒᵖ} (f : U ⟶ V) (g : V ⟶ W) :
    locConstMap U₀ (f ≫ g) = locConstMap U₀ f ≫ locConstMap U₀ g := by
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro h
  apply LocallyConstant.ext
  intro w
  exact congrArg h (Subtype.ext rfl)

/-- For any open subset `U₀` of `X`, the presheaf `V ↦ LocallyConstant (V.hom⁻¹ U₀) (ULift ℤ)`. -/
def locConstPresheaf (U₀ : Xnode.{u}.Opens) : Xnode.{u}.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1} where
  obj := locConstObj U₀
  map := locConstMap U₀
  map_id := locConstMap_id U₀
  map_comp := locConstMap_comp U₀

/-- `locConstPresheaf U₀` is a sheaf for the Nisnevich topology. -/
lemma isSheaf_locConstPresheaf (U₀ : Xnode.{u}.Opens) :
    Presheaf.IsSheaf (nisnevichTopology Xnode.{u}) (locConstPresheaf U₀) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (nisnevichTopology Xnode.{u}) (locConstPresheaf U₀) (forget AddCommGrpCat.{u + 1})]
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS sf hsf
  let toLC : ∀ {V : Xnode.{u}.Etale},
      (locConstPresheaf U₀ ⋙ forget AddCommGrpCat.{u + 1}).obj (op V) →
        LocallyConstant (V.hom.base ⁻¹' U₀.1) (ULift.{u + 1} ℤ) := fun s => s
  have hpoint : ∀ x : U.hom.base ⁻¹' U₀.1,
      ∃ (V : Xnode.Etale) (f : V ⟶ U) (_ : S f) (v : V.hom.base ⁻¹' U₀.1), f.left.base v.1 = x.1 := by
    intro x
    obtain ⟨V, f, hf, s, hs⟩ := hS x.1
    let pt : Spec (U.left.residueField x.1) := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (U.left.residueField x.1))
    let v : V.left := s.base pt
    have hfv : f.left.base v = x.1 := by
      have h1 := congrArg (fun m : Spec (U.left.residueField x.1) ⟶ U.left => m.base pt) hs
      exact h1.trans (Scheme.fromSpecResidueField_apply x.1 pt)
    have hvU : V.hom.base v ∈ U₀.1 := by
      have hfl : f.left ≫ U.hom = V.hom := Over.w f.hom
      have hbase : U.hom.base (f.left.base v) = V.hom.base v := congrArg (fun m => m.base v) hfl
      rw [← hbase, hfv]
      exact x.2
    exact ⟨V, f, hf, ⟨v, hvU⟩, hfv⟩
  have hcompat : ∀ {V₁ V₂ : Xnode.Etale} (f₁ : V₁ ⟶ U) (f₂ : V₂ ⟶ U) (hf₁ : S f₁) (hf₂ : S f₂)
      (v₁ : V₁.hom.base ⁻¹' U₀.1) (v₂ : V₂.hom.base ⁻¹' U₀.1),
      f₁.left.base v₁.1 = f₂.left.base v₂.1 → toLC (sf f₁ hf₁) v₁ = toLC (sf f₂ hf₂) v₂ := by
    intro V₁ V₂ f₁ f₂ hf₁ hf₂ v₁ v₂ heq
    have : Etale f₁.left := etale_left_of_hom f₁
    have : Etale f₂.left := etale_left_of_hom f₂
    have : Etale V₂.hom := V₂.prop
    let P : Xnode.Etale := Scheme.Etale.mk (Limits.pullback.snd f₁.left f₂.left ≫ V₂.hom)
    let p₂ : P ⟶ V₂ := (Scheme.Etale.forgetFullyFaithful Xnode).preimage
      (Over.homMk (Limits.pullback.snd f₁.left f₂.left) rfl)
    let p₁ : P ⟶ V₁ := (Scheme.Etale.forgetFullyFaithful Xnode).preimage
      (Over.homMk (Limits.pullback.fst f₁.left f₂.left) (by
        have h1 : f₁.left ≫ U.hom = V₁.hom := Over.w f₁.hom
        have h2 : f₂.left ≫ U.hom = V₂.hom := Over.w f₂.hom
        change Limits.pullback.fst f₁.left f₂.left ≫ V₁.hom = Limits.pullback.snd f₁.left f₂.left ≫ V₂.hom
        exact (congrArg (Limits.pullback.fst f₁.left f₂.left ≫ ·) h1.symm).trans
          ((Limits.pullback.condition_assoc U.hom).trans
            (congrArg (Limits.pullback.snd f₁.left f₂.left ≫ ·) h2))))
    have hcomm : p₁ ≫ f₁ = p₂ ≫ f₂ := by
      apply (Scheme.Etale.forget Xnode).map_injective
      ext1
      exact Limits.pullback.condition
    obtain ⟨w, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback v₁.1 v₂.1 heq
    have hwU : P.hom.base w ∈ U₀.1 := by
      have hbase : P.hom.base w = V₂.hom.base ((Limits.pullback.snd f₁.left f₂.left).base w) := rfl
      rw [hbase, hw2]
      exact v₂.2
    have hsf' := hsf p₁ p₂ hf₁ hf₂ hcomm
    have hval := congrArg (fun g => toLC (V := P) g ⟨w, hwU⟩) hsf'
    have hp1 : p₁.left.base w = v₁.1 := hw1
    have hp2 : p₂.left.base w = v₂.1 := hw2
    have hsub1 : (⟨p₁.left.base w, locConstMap_mem U₀ p₁ ⟨w, hwU⟩⟩ : V₁.hom.base ⁻¹' U₀.1) = v₁ :=
      Subtype.ext hp1
    have hsub2 : (⟨p₂.left.base w, locConstMap_mem U₀ p₂ ⟨w, hwU⟩⟩ : V₂.hom.base ⁻¹' U₀.1) = v₂ :=
      Subtype.ext hp2
    change toLC (sf f₁ hf₁) ⟨p₁.left.base w, locConstMap_mem U₀ p₁ ⟨w, hwU⟩⟩ =
      toLC (sf f₂ hf₂) ⟨p₂.left.base w, locConstMap_mem U₀ p₂ ⟨w, hwU⟩⟩ at hval
    rwa [hsub1, hsub2] at hval
  choose V_of f_of hf_of v_of hv_of using hpoint
  let gfun : (U.hom.base ⁻¹' U₀.1) → ULift.{u + 1} ℤ := fun x => toLC (sf (f_of x) (hf_of x)) (v_of x)
  have hg_lc : IsLocallyConstant gfun := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    have : Etale (f_of x).left := etale_left_of_hom (f_of x)
    have hopen_v : IsOpen ((toLC (sf (f_of x) (hf_of x))) ⁻¹' {c}) :=
      (toLC (sf (f_of x) (hf_of x))).isLocallyConstant.isOpen_fiber c
    rw [isOpen_induced_iff] at hopen_v
    obtain ⟨W, hWopen, hWeq⟩ := hopen_v
    have hWopen' : IsOpen ((W ∩ (V_of x).hom.base ⁻¹' U₀.1)) :=
      hWopen.inter (U₀.2.preimage (V_of x).hom.continuous)
    have himg_open : IsOpen ((f_of x).left.base '' (W ∩ (V_of x).hom.base ⁻¹' U₀.1)) :=
      (f_of x).left.isOpenMap _ hWopen'
    refine ⟨Subtype.val ⁻¹' ((f_of x).left.base '' (W ∩ (V_of x).hom.base ⁻¹' U₀.1)), ?_,
      himg_open.preimage continuous_subtype_val, ?_⟩
    · rintro y ⟨v, ⟨hvW, hvU⟩, hvy⟩
      have hv_mem : (⟨v, hvU⟩ : (V_of x).hom.base ⁻¹' U₀.1) ∈ (toLC (sf (f_of x) (hf_of x))) ⁻¹' {c} := by
        rw [← hWeq]; exact hvW
      have h1 : toLC (sf (f_of x) (hf_of x)) ⟨v, hvU⟩ = c := hv_mem
      have h2 : gfun y = toLC (sf (f_of x) (hf_of x)) ⟨v, hvU⟩ :=
        hcompat (f_of y) (f_of x) (hf_of y) (hf_of x) (v_of y) ⟨v, hvU⟩ ((hv_of y).trans hvy.symm)
      exact h2.trans h1
    · refine ⟨(v_of x).1, ⟨?_, (v_of x).2⟩, hv_of x⟩
      have : v_of x ∈ (toLC (sf (f_of x) (hf_of x))) ⁻¹' {c} := hx
      rw [← hWeq] at this
      exact this
  let g : (locConstPresheaf U₀ ⋙ forget AddCommGrpCat.{u + 1}).obj (op U) :=
    LocallyConstant.mk gfun hg_lc
  refine ⟨g, ?_, ?_⟩
  · intro V f hf
    apply LocallyConstant.ext
    intro v
    have hfvU : U.hom.base (f.left.base v.1) ∈ U₀.1 := locConstMap_mem U₀ f v
    exact hcompat (f_of ⟨f.left.base v.1, hfvU⟩) f (hf_of _) hf (v_of _) v (hv_of _)
  · intro g' hg'
    apply LocallyConstant.ext
    intro x
    have h1 := hg' (f_of x) (hf_of x)
    have h2 := congrArg (fun h => toLC h (v_of x)) h1
    have hvx : (⟨(f_of x).left.base (v_of x).1, locConstMap_mem U₀ (f_of x) (v_of x)⟩ : U.hom.base ⁻¹' U₀.1) = x :=
      Subtype.ext (hv_of x)
    change toLC g' ⟨(f_of x).left.base (v_of x).1, locConstMap_mem U₀ (f_of x) (v_of x)⟩ = gfun x at h2
    rwa [hvx] at h2

/-- The Nisnevich sheaf `V ↦ LocallyConstant (V.hom⁻¹ U₀) (ULift ℤ)`. -/
def locConstSheaf (U₀ : Xnode.{u}.Opens) : Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1} :=
  ⟨locConstPresheaf U₀, isSheaf_locConstPresheaf U₀⟩

/-- The sheaf of locally constant `ℤ`-valued functions on `Xnode.Etale`. -/
abbrev ZLoc : Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1} := locConstSheaf ⊤

/-- The open subset `D(xA) ⊆ Spec A` (the generic point). -/
def genOpen : Xnode.{u}.Opens := Xnode.{u}.basicOpen (Scheme.ΓSpecIso (CommRingCat.of A.{u}) |>.inv xA)

/-- The pushforward sheaf `j_* ℤ_U` on `Xnode.Etale`. -/
abbrev JSheaf : Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1} := locConstSheaf genOpen

lemma ZLoc_obj_eq (W : Xnode.{u}.Etale) :
    ZLoc.{u}.obj.obj (op W) =
      AddCommGrpCat.of (LocallyConstant (W.hom.base ⁻¹' Set.univ) (ULift.{u + 1} ℤ)) := rfl

lemma JSheaf_obj_eq (W : Xnode.{u}.Etale) :
    JSheaf.{u}.obj.obj (op W) =
      AddCommGrpCat.of (LocallyConstant (W.hom.base ⁻¹' genOpen.{u}.1) (ULift.{u + 1} ℤ)) := rfl

/-- Equivalence between `ZLoc(W)` and `LocallyConstant (W.hom⁻¹ Set.univ) (ULift ℤ)`. -/
def ZEquiv (W : Xnode.{u}.Etale) :
    ZLoc.{u}.obj.obj (op W) ≃+ LocallyConstant (W.hom.base ⁻¹' Set.univ) (ULift.{u + 1} ℤ) :=
  (eqToIso (ZLoc_obj_eq W)).addCommGroupIsoToAddEquiv

/-- Equivalence between `JSheaf(W)` and `LocallyConstant (W.hom⁻¹ genOpen) (ULift ℤ)`. -/
def JEquiv (W : Xnode.{u}.Etale) :
    JSheaf.{u}.obj.obj (op W) ≃+ LocallyConstant (W.hom.base ⁻¹' genOpen.{u}.1) (ULift.{u + 1} ℤ) :=
  (eqToIso (JSheaf_obj_eq W)).addCommGroupIsoToAddEquiv

lemma JEquiv_map {U W : Xnode.{u}.Etale} (g : W ⟶ U) (s : JSheaf.{u}.obj.obj (op U))
    (w : W.hom.base ⁻¹' genOpen.{u}.1) :
    JEquiv W (JSheaf.{u}.obj.map g.op s) w =
      JEquiv U s ⟨g.left.base w.1, by
        have hfl : g.left ≫ U.hom = W.hom := Over.w g.hom
        simpa [← hfl] using w.2⟩ := by
  simp only [JEquiv, show JSheaf_obj_eq W = rfl from rfl, show JSheaf_obj_eq U = rfl from rfl,
    eqToIso_refl]
  rfl

/-- The canonical restriction `ZLoc ⟶ JSheaf`. -/
def alpha : ZLoc.{u} ⟶ JSheaf.{u} :=
  ⟨{ app := fun V => AddCommGrpCat.ofHom
      { toFun := fun g =>
          LocallyConstant.mk (fun v : V.unop.hom.base ⁻¹' genOpen.1 => g ⟨v.1, trivial⟩)
            (g.isLocallyConstant.comp_continuous (Continuous.subtype_mk continuous_subtype_val _))
        map_zero' := by apply LocallyConstant.ext; intro _; rfl
        map_add' := fun _ _ => by apply LocallyConstant.ext; intro _; rfl }
     naturality := fun _ _ _ => by apply AddCommGrpCat.hom_ext; ext g w; rfl }⟩

lemma JEquiv_apply_alpha (W : Xnode.{u}.Etale) (g : ZLoc.{u}.obj.obj (op W))
    (w : W.hom.base ⁻¹' genOpen.{u}.1) :
    JEquiv W (alpha.{u}.hom.app (op W) g) w = ZEquiv W g ⟨w.1, trivial⟩ := by
  simp only [JEquiv, ZEquiv, show JSheaf_obj_eq W = rfl from rfl, show ZLoc_obj_eq W = rfl from rfl,
    eqToIso_refl]
  rfl

lemma mem_genOpen_iff (p : Xnode.{u}) : p ∈ genOpen.{u} ↔ xA.{u} ∉ p.asIdeal := by
  change p ∈ (Spec (CommRingCat.of A.{u})).basicOpen ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv xA) ↔ _
  rw [basicOpen_eq_of_affine]
  rfl

lemma genOpen_nonempty : (genOpen.{u}.1 : Set Xnode.{u}).Nonempty := by
  let p : Xnode.{u} := (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum A.{u})
  refine ⟨p, (mem_genOpen_iff p).mpr ?_⟩
  simpa [p] using xA_ne_zero

lemma genOpen_dense_preimage (V : Xnode.{u}.Etale) :
    Dense (V.hom.base ⁻¹' genOpen.1) := by
  haveI : Etale V.hom := V.prop
  rw [dense_iff_inter_open]
  intro W hWopen hWne
  have himg_open : IsOpen (V.hom.base '' W) := V.hom.isOpenMap W hWopen
  have himg_ne : (V.hom.base '' W).Nonempty := hWne.image _
  haveI : IrreducibleSpace Xnode.{u} := by
    change IrreducibleSpace (PrimeSpectrum A.{u})
    infer_instance
  obtain ⟨y, -, ⟨w, hwW, rfl⟩, hy2⟩ :=
    PreirreducibleSpace.isPreirreducible_univ (X := Xnode.{u}) _ _ himg_open genOpen.2
      (by simpa using himg_ne) (by simpa using genOpen_nonempty)
  exact ⟨w, hwW, hy2⟩

instance mono_alpha : Mono alpha.{u} := by
  rw [Sheaf.Hom.mono_iff_presheaf_mono]
  rw [NatTrans.mono_iff_mono_app]
  intro V
  rw [AddCommGrpCat.mono_iff_injective]
  intro g₁ g₂ h
  apply (ZEquiv V.unop).injective
  apply LocallyConstant.ext
  rintro ⟨v, _⟩
  let f₁ := ZEquiv V.unop g₁
  let f₂ := ZEquiv V.unop g₂
  have hcont1 : Continuous (fun w : V.unop.left => f₁ ⟨w, trivial⟩) :=
    f₁.continuous.comp (Continuous.subtype_mk continuous_id _)
  have hcont2 : Continuous (fun w : V.unop.left => f₂ ⟨w, trivial⟩) :=
    f₂.continuous.comp (Continuous.subtype_mk continuous_id _)
  have hdense := genOpen_dense_preimage V.unop
  have heq_on : Set.EqOn (fun w : V.unop.left => f₁ ⟨w, trivial⟩)
      (fun w : V.unop.left => f₂ ⟨w, trivial⟩) (V.unop.hom.base ⁻¹' genOpen.1) := by
    intro w hw
    have h1 := JEquiv_apply_alpha V.unop g₁ ⟨w, hw⟩
    have h2 := JEquiv_apply_alpha V.unop g₂ ⟨w, hw⟩
    have h3 := congrArg (fun s : JSheaf.{u}.obj.obj (op V.unop) => JEquiv V.unop s ⟨w, hw⟩) h
    exact h1.symm.trans (h3.trans h2)
  exact congrFun (hcont1.ext_on hdense hcont2 heq_on) v

/-! ### Part 3: Retract `constantSheaf ℤ ⟶ KSheaf X 0 ⟶ ZLoc` and `constantSheaf ℤ ≅ ZLoc` -/

/-- The constant sheaf `ℤ` on `X_Nis`. -/
abbrev ZConst : Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1} :=
  (constantSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ))

/-- Map from constant presheaf `ℤ` to `ZLoc.obj`. -/
def constToZLocPre :
    (Functor.const Xnode.{u}.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ ZLoc.{u}.obj where
  app V := AddCommGrpCat.ofHom
    { toFun := fun k => LocallyConstant.const _ k
      map_zero' := by ext; rfl
      map_add' := fun _ _ => by ext; rfl }
  naturality _ _ _ := by ext; rfl

/-- The canonical morphism `ZConst ⟶ ZLoc`. -/
def constToZLoc : ZConst.{u} ⟶ ZLoc.{u} :=
  ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv _ _).symm constToZLocPre

instance : Presheaf.IsLocallyInjective (nisnevichTopology Xnode.{u}) constToZLocPre.{u} := by
  rw [Presheaf.isLocallyInjective_iff_equalizerSieve_mem_imp]
  intro U k₁ k₂ h u
  obtain ⟨V, f, hf, s, hs⟩ := h u
  refine ⟨V, f, ?_, s, hs⟩
  change k₁ = k₂
  let v : V.left := s.base ⟨⊥, Ideal.isPrime_bot⟩
  have hval := congrArg (fun g : ZLoc.{u}.obj.obj (op V) => ZEquiv V g ⟨v, trivial⟩) hf
  have h1 : ZEquiv V (ZLoc.{u}.obj.map f.op (constToZLocPre.{u}.app U k₁)) ⟨v, trivial⟩ = k₁ := rfl
  have h2 : ZEquiv V (ZLoc.{u}.obj.map f.op (constToZLocPre.{u}.app U k₂)) ⟨v, trivial⟩ = k₂ := rfl
  exact h1.symm.trans (hval.trans h2)

instance : Presheaf.IsLocallySurjective (nisnevichTopology Xnode.{u}) constToZLocPre.{u} :=
  ⟨fun {U} g u => by
    let gLC := ZEquiv U g
    let W : U.left.Opens := ⟨(fun w : U.left => gLC ⟨w, trivial⟩) ⁻¹' {gLC ⟨u, trivial⟩},
      (gLC.isLocallyConstant.comp_continuous (Continuous.subtype_mk continuous_id _)).isOpen_fiber _⟩
    have hWio : IsOpenImmersion W.ι := inferInstance
    have : Etale W.ι := inferInstance
    have : Etale U.hom := U.prop
    let V : Xnode.Etale := Scheme.Etale.mk (W.ι ≫ U.hom)
    let f : V ⟶ U := (Scheme.Etale.forgetFullyFaithful Xnode).preimage (Over.homMk W.ι rfl)
    have huW : u ∈ W := rfl
    let s : Spec (U.left.residueField u) ⟶ V.left :=
      @IsOpenImmersion.lift _ _ _ W.ι (U.left.fromSpecResidueField u) hWio (by
        rw [Scheme.range_fromSpecResidueField, Set.singleton_subset_iff]
        exact ⟨⟨u, huW⟩, rfl⟩)
    refine ⟨V, f, ⟨gLC ⟨u, trivial⟩, ?_⟩, s, ?_⟩
    · apply (ZEquiv V).injective
      apply LocallyConstant.ext
      rintro ⟨w, _⟩
      have h1 : ZEquiv V (constToZLocPre.{u}.app (op V) (gLC ⟨u, trivial⟩)) ⟨w, trivial⟩ = gLC ⟨u, trivial⟩ := rfl
      have h2 : ZEquiv V (ZLoc.{u}.obj.map f.op g) ⟨w, trivial⟩ = gLC ⟨f.left.base w, trivial⟩ := rfl
      rw [h1, h2]
      exact w.2.symm
    · change s ≫ W.ι = U.left.fromSpecResidueField u
      exact @IsOpenImmersion.lift_fac _ _ _ W.ι (U.left.fromSpecResidueField u) hWio _⟩

instance isIso_constToZLoc : IsIso constToZLoc.{u} := by
  have hW : (nisnevichTopology Xnode.{u}).W constToZLocPre.{u} :=
    (nisnevichTopology Xnode.{u}).W_of_isLocallyBijective constToZLocPre.{u}
  have hfac : constToZLoc.{u} =
      (presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map constToZLocPre.{u} ≫
        (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app ZLoc.{u} := by
    rw [constToZLoc, Adjunction.homEquiv_symm_apply]
  rw [hfac]
  have h1 : IsIso ((presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map constToZLocPre.{u}) :=
    ((nisnevichTopology Xnode.{u}).W_iff constToZLocPre.{u}).mp hW
  have h2 : IsIso ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app ZLoc.{u}) :=
    inferInstance
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

/-- The rank-1 free module as an `ExactDiagram R (Fin 2)`. -/
def freeOne (R : Type u) [CommRing R] : ExactDiagram R (Fin 2) where
  d a := if a.1.1 = 0 ∧ a.1.2 = 1 then 1 else 0
  m a b _ :=
    if ha : a.1.1 = 0 ∧ a.1.2 = 1 then
      if hb : b.1.1 = 0 ∧ b.1.2 = 1 then
        Matrix.of fun _ _ => 1
      else 0
    else 0
  comp a b c hab hbc := by
    ext i j
    by_cases ha : a.1.1 = 0 ∧ a.1.2 = 1
    · by_cases hb : b.1.1 = 0 ∧ b.1.2 = 1
      · by_cases hc : c.1.1 = 0 ∧ c.1.2 = 1
        · have hbd : (if b.1.1 = 0 ∧ b.1.2 = 1 then 1 else 0) = 1 := if_pos hb
          simp only [ha, hb, hc, and_self, ↓reduceDIte]
          rw [Matrix.mul_apply]
          simp [hbd]
        · exfalso; simp [hc] at i; exact i.elim0
      · exfalso
        have h1 : a.1.1 ≤ b.1.1 := hab.1
        have h2 : b.1.1 ≤ b.1.2 := b.2
        have h3 : b.1.2 ≤ c.1.2 := hbc.2
        have h4 : a.1.2 ≤ b.1.2 := hab.2
        have hb2 : b.1.2 = 1 := by omega
        have hb1 : b.1.1 = 1 := by omega
        have hc1 : c.1.1 = 1 := by have := hbc.1; omega
        have hc2 : c.1.2 = 1 := by have := c.2; omega
        have hci : (if c.1.1 = 0 ∧ c.1.2 = 1 then 1 else 0) = 0 := by simp [hc1]
        rw [hci] at i; exact i.elim0
    · exfalso; simp [ha] at j; exact j.elim0
  diag i := by fin_cases i <;> simp
  exact i j k hij hjk := by
    fin_cases i <;> fin_cases j <;> fin_cases k
    all_goals (simp only [Fin.mk_le_mk] at hij hjk; try omega)
    all_goals first
      | exact ⟨0, 0, by ext a; exact a.elim0, by ext a; exact a.elim0, by ext a; exact a.elim0⟩
      | exact ⟨1, 0, Matrix.one_mul _, by ext a; exact a.elim0,
          (congrArg₂ (· + ·) (Matrix.mul_one _) (Matrix.zero_mul _)).trans (add_zero _)⟩
      | exact ⟨0, 1, by ext a; exact a.elim0, Matrix.mul_one _,
          (congrArg₂ (· + ·) (Matrix.zero_mul _) (Matrix.one_mul _)).trans (zero_add _)⟩

lemma freeOne_baseChange {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) :
    (freeOne R).baseChange f = freeOne S := by
  simp only [ExactDiagram.baseChange, freeOne]
  congr 1
  funext a b hab
  by_cases ha : a.1.1 = 0 ∧ a.1.2 = 1 <;> by_cases hb : b.1.1 = 0 ∧ b.1.2 = 1 <;>
    ext i j <;> simp only [ha, hb, and_self, ↓reduceDIte] <;>
    first | exact map_one f | exact map_zero f

/-- Morphism from constant presheaf `ℤ` to `KPresheaf X 0`. -/
def constToKPre :
    (Functor.const Xnode.{u}.Etaleᵒᵖ).obj (AddCommGrpCat.of (ULift.{u + 1} ℤ)) ⟶ KPresheaf Xnode.{u} 0 where
  app V :=
    let p : (KPresheaf Xnode.{u} 0).obj V :=
      ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne _)))
    AddCommGrpCat.ofHom
      { toFun := fun k => k.down • p
        map_zero' := zero_zsmul p
        map_add' := fun a b => add_zsmul p a.down b.down }
  naturality V W f := by
    ext ⟨k⟩
    let pV : (KPresheaf Xnode.{u} 0).obj V :=
      ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne _)))
    let pW : (KPresheaf Xnode.{u} 0).obj W :=
      ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne _)))
    change k • pW = ((KPresheaf Xnode.{u} 0).map f).hom (k • pV)
    rw [map_zsmul]
    congr 1
    apply ULift.ext
    change QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne _)) =
      QuotientAddGroup.mk (FreeAbelianGroup.of ((freeOne _).baseChange _))
    rw [freeOne_baseChange]

/-- Morphism `ZConst ⟶ KSheaf X 0`. -/
def phi : ZConst.{u} ⟶ KSheaf Xnode.{u} 0 :=
  (presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map constToKPre.{u}

/-- Evaluation ring hom `Γ(V, 𝒪_V) →+* κ(v)` for `v : V.left`. -/
def evalAtPoint (V : Xnode.{u}.Etale) (v : V.left) :
    Γ(V.left, ⊤) →+* V.left.residueField v :=
  (V.left.Γevaluation v).hom

lemma charZero_residueField (V : Xnode.{u}.Etale) (v : V.left) :
    CharZero (V.left.residueField v) := by
  let f : ℚ →+* V.left.residueField v :=
    (evalAtPoint V v).comp (((Scheme.Γ.map V.hom.op).hom).comp
      (((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom).comp (algebraMap ℚ A.{u})))
  exact ⟨fun a b h => Nat.cast_injective (R := ℚ) (f.injective (by simpa using h))⟩

/-- For an idempotent matrix over a field `F`, its trace equals the finrank of its range. -/
lemma trace_idempotent_eq_finrank {F : Type*} [Field F] {d : ℕ}
    (M : Matrix (Fin d) (Fin d) F) (hM : M * M = M) :
    Matrix.trace M = (Module.finrank F (LinearMap.range M.mulVecLin) : F) := by
  have hproj : LinearMap.IsProj (LinearMap.range M.mulVecLin) M.mulVecLin :=
    ⟨fun x => ⟨x, rfl⟩, fun x ⟨y, hy⟩ => by
      rw [← hy]
      change (M.mulVecLin.comp M.mulVecLin) y = M.mulVecLin y
      rw [← Matrix.mulVecLin_mul, hM]⟩
  have htr := hproj.trace
  rw [← htr, LinearMap.trace_eq_matrix_trace F (Pi.basisFun F (Fin d))]
  congr 1
  ext i j
  simp [Matrix.mulVec_single]

/-- The rank of an `ExactDiagram R (Fin 2)` at a point `v : V.left`. -/
def diagramRankAt (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) (v : V.left) : ℕ :=
  let a : {a : Fin 2 × Fin 2 // a.1 ≤ a.2} := ⟨(0, 1), by decide⟩
  let M : Matrix (Fin (P.d a)) (Fin (P.d a)) (V.left.residueField v) :=
    (P.m a a le_rfl).map (evalAtPoint V v)
  Module.finrank (V.left.residueField v) (LinearMap.range M.mulVecLin)

lemma trace_eval_eq_diagramRankAt (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) (v : V.left) :
    evalAtPoint V v (Matrix.trace (P.m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl)) =
      (diagramRankAt V P v : V.left.residueField v) := by
  let a : {a : Fin 2 × Fin 2 // a.1 ≤ a.2} := ⟨(0, 1), by decide⟩
  have hM : (P.m a a le_rfl).map (evalAtPoint V v) * (P.m a a le_rfl).map (evalAtPoint V v) =
      (P.m a a le_rfl).map (evalAtPoint V v) := by
    rw [← Matrix.map_mul, P.comp a a a le_rfl le_rfl]
  exact (AddMonoidHom.map_trace (evalAtPoint V v).toAddMonoidHom _).trans
    (trace_idempotent_eq_finrank _ hM)

lemma diagramRankAt_le (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) (v : V.left) :
    diagramRankAt V P v ≤ P.d ⟨(0, 1), by decide⟩ := by
  let a : {a : Fin 2 × Fin 2 // a.1 ≤ a.2} := ⟨(0, 1), by decide⟩
  calc diagramRankAt V P v
      ≤ Module.finrank (V.left.residueField v) (Fin (P.d a) → V.left.residueField v) :=
        Submodule.finrank_le _
    _ = P.d a := by simp

lemma evalAtPoint_eq_zero_iff_not_mem_basicOpen (V : Xnode.{u}.Etale) (v : V.left) (t : Γ(V.left, ⊤)) :
    evalAtPoint V v t = 0 ↔ v ∉ V.left.basicOpen t :=
  V.left.evaluation_eq_zero_iff_notMem_basicOpen (U := ⊤) v trivial t

lemma isLocallyConstant_diagramRankAt (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) :
    IsLocallyConstant (fun v : V.hom.base ⁻¹' Set.univ => ULift.up (diagramRankAt V P v.1 : ℤ)) := by
  rw [IsLocallyConstant.iff_isOpen_fiber]
  rintro ⟨k⟩
  by_cases hk : ∃ n : ℕ, n ≤ P.d ⟨(0, 1), by decide⟩ ∧ (n : ℤ) = k
  · obtain ⟨n, hn, rfl⟩ := hk
    let t : Γ(V.left, ⊤) := Matrix.trace (P.m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl)
    have hset : (fun v : V.hom.base ⁻¹' Set.univ => ULift.up (diagramRankAt V P v.1 : ℤ)) ⁻¹' {ULift.up (n : ℤ)} =
        Subtype.val ⁻¹' (⋂ (j : Fin (P.d ⟨(0, 1), by decide⟩ + 1)) (_ : j.1 ≠ n),
          (V.left.basicOpen (t - (j.1 : Γ(V.left, ⊤)))).1) := by
      ext ⟨v, _⟩
      have := charZero_residueField V v
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ULift.up.injEq, Int.ofNat_inj, Set.mem_iInter]
      constructor
      · intro hvn j hjn
        by_contra hnot
        have h0 := (evalAtPoint_eq_zero_iff_not_mem_basicOpen V v _).mpr hnot
        rw [map_sub, map_natCast, trace_eval_eq_diagramRankAt, hvn, sub_eq_zero] at h0
        exact hjn (Nat.cast_injective h0.symm)
      · intro hall
        by_contra hne
        have hle := diagramRankAt_le V P v
        have hmem := hall ⟨diagramRankAt V P v, Nat.lt_succ_of_le hle⟩ hne
        have hnz : evalAtPoint V v (t - (diagramRankAt V P v : Γ(V.left, ⊤))) ≠ 0 := by
          intro h0
          exact ((evalAtPoint_eq_zero_iff_not_mem_basicOpen V v _).mp h0) hmem
        rw [map_sub, map_natCast, trace_eval_eq_diagramRankAt, sub_self] at hnz
        exact hnz rfl
    rw [hset]
    refine (isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => (V.left.basicOpen _).2).preimage
      continuous_subtype_val
  · have hemp : (fun v : V.hom.base ⁻¹' Set.univ => ULift.up (diagramRankAt V P v.1 : ℤ)) ⁻¹' {ULift.up k} = ∅ := by
      ext ⟨v, _⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, ULift.up.injEq, Set.mem_empty_iff_false, iff_false]
      intro h
      exact hk ⟨diagramRankAt V P v, diagramRankAt_le V P v, h⟩
    rw [hemp]
    exact isOpen_empty

/-- The locally constant rank function of an `ExactDiagram Γ(V, ⊤) (Fin 2)`. -/
def diagramRankLC (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) :
    LocallyConstant (V.hom.base ⁻¹' Set.univ) (ULift.{u + 1} ℤ) :=
  ⟨fun v => ULift.up (diagramRankAt V P v.1 : ℤ), isLocallyConstant_diagramRankAt V P⟩

lemma diagramRankAt_exact (V : Xnode.{u}.Etale) (σ : ExactDiagram Γ(V.left, ⊤) (Fin 3)) (v : V.left) :
    diagramRankAt V (σ.restrict (Fin.succAboveOrderEmb 1).toOrderHom) v =
      diagramRankAt V (σ.restrict (Fin.succAboveOrderEmb 2).toOrderHom) v +
        diagramRankAt V (σ.restrict (Fin.succAboveOrderEmb 0).toOrderHom) v := by
  have := charZero_residueField V v
  apply Nat.cast_injective (R := V.left.residueField v)
  rw [Nat.cast_add, ← trace_eval_eq_diagramRankAt, ← trace_eval_eq_diagramRankAt,
    ← trace_eval_eq_diagramRankAt, ← map_add]
  congr 1
  obtain ⟨r, s, h1, h2, h3⟩ := σ.exact 0 1 2 (by decide) (by decide)
  have htr := congrArg Matrix.trace h3
  rw [Matrix.trace_add, Matrix.trace_mul_comm _ r, Matrix.trace_mul_comm s _, h1, h2] at htr
  exact htr.symm

/-- The rank homomorphism `K₀(Γ(V, ⊤)) →+ LocallyConstant V (ULift ℤ)`. -/
def k0RankHom (V : Xnode.{u}.Etale) :
    (KPresheaf Xnode.{u} 0).obj (op V) ⟶ ZLoc.{u}.obj.obj (op V) :=
  AddCommGrpCat.ofHom
    ((QuotientAddGroup.lift (k0Rel Γ(V.left, ⊤)) (FreeAbelianGroup.lift (diagramRankLC V)) (by
      rw [k0Rel, AddSubgroup.closure_le]
      rintro _ ⟨σ, rfl⟩
      simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, map_add, FreeAbelianGroup.lift_apply_of]
      apply LocallyConstant.ext
      rintro ⟨v, _⟩
      apply ULift.ext
      change (diagramRankAt V _ v : ℤ) - ((diagramRankAt V _ v : ℤ) + (diagramRankAt V _ v : ℤ)) = 0
      have h := diagramRankAt_exact V σ v
      omega)).comp
      { toFun := ULift.down
        map_zero' := rfl
        map_add' := fun _ _ => rfl })

lemma diagramRankAt_baseChange {V W : Xnode.{u}.Etale} (f : W ⟶ V)
    (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) (w : W.left) :
    diagramRankAt W (P.baseChange (Scheme.Γ.map f.left.op).hom) w =
      diagramRankAt V P (f.left.base w) := by
  have := charZero_residueField W w
  apply Nat.cast_injective (R := W.left.residueField w)
  rw [← trace_eval_eq_diagramRankAt]
  have hfac : ∀ t : Γ(V.left, ⊤),
      evalAtPoint W w ((Scheme.Γ.map f.left.op).hom t) =
        (f.left.residueFieldMap w).hom (evalAtPoint V (f.left.base w) t) := by
    intro t
    have hnat := Scheme.evaluation_naturality (f := f.left) (V := ⊤) w trivial
    have h1 := congrArg (fun m => m.hom t) hnat
    exact h1.symm
  have htr : evalAtPoint W w (Matrix.trace ((P.baseChange (Scheme.Γ.map f.left.op).hom).m
      ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl)) =
      (f.left.residueFieldMap w).hom
        (evalAtPoint V (f.left.base w) (Matrix.trace (P.m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl))) := by
    have hm : Matrix.trace ((P.m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl).map
        (Scheme.Γ.map f.left.op).hom) =
        (Scheme.Γ.map f.left.op).hom (Matrix.trace (P.m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl)) :=
      (AddMonoidHom.map_trace (Scheme.Γ.map f.left.op).hom.toAddMonoidHom _).symm
    exact (congrArg (evalAtPoint W w) hm).trans (hfac _)
  exact htr.trans (by rw [trace_eval_eq_diagramRankAt, map_natCast])

/-- Natural transformation `KPresheaf Xnode 0 ⟶ ZLoc.obj`. -/
def kPreToZLoc : KPresheaf Xnode.{u} 0 ⟶ ZLoc.{u}.obj where
  app V := k0RankHom V.unop
  naturality V W f := by
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    rintro ⟨x⟩
    refine QuotientAddGroup.induction_on x fun y => ?_
    refine FreeAbelianGroup.induction_on y ?_ ?_ ?_ ?_
    · change (k0RankHom W.unop).hom (((KPresheaf Xnode.{u} 0).map f).hom 0) =
        (ZLoc.{u}.obj.map f).hom ((k0RankHom V.unop).hom 0)
      simp
    · intro P
      apply LocallyConstant.ext
      rintro ⟨w, _⟩
      change ULift.up (diagramRankAt W.unop (P.baseChange _) w : ℤ) =
        ULift.up (diagramRankAt V.unop P (f.unop.left.base w) : ℤ)
      congr 2
      exact diagramRankAt_baseChange f.unop P w
    · intro P ih
      let p : (KPresheaf Xnode.{u} 0).obj V := ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of P))
      change ((KPresheaf Xnode.{u} 0).map f ≫ k0RankHom W.unop).hom (-p) =
        (k0RankHom V.unop ≫ ZLoc.{u}.obj.map f).hom (-p)
      rw [map_neg, map_neg, ih]
    · intro a b iha ihb
      let pa : (KPresheaf Xnode.{u} 0).obj V := ULift.up (QuotientAddGroup.mk a)
      let pb : (KPresheaf Xnode.{u} 0).obj V := ULift.up (QuotientAddGroup.mk b)
      change ((KPresheaf Xnode.{u} 0).map f ≫ k0RankHom W.unop).hom (pa + pb) =
        (k0RankHom V.unop ≫ ZLoc.{u}.obj.map f).hom (pa + pb)
      rw [map_add, map_add, iha, ihb]

/-- Morphism `KSheaf Xnode 0 ⟶ ZLoc`. -/
def psi : KSheaf Xnode.{u} 0 ⟶ ZLoc.{u} :=
  ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv _ _).symm kPreToZLoc.{u}

lemma diagramRankAt_freeOne (V : Xnode.{u}.Etale) (v : V.left) :
    diagramRankAt V (freeOne Γ(V.left, ⊤)) v = 1 := by
  have := charZero_residueField V v
  apply Nat.cast_injective (R := V.left.residueField v)
  rw [← trace_eval_eq_diagramRankAt, Nat.cast_one]
  have htr : Matrix.trace ((freeOne Γ(V.left, ⊤)).m ⟨(0, 1), by decide⟩ ⟨(0, 1), by decide⟩ le_rfl) = 1 := by
    simp only [freeOne, Matrix.trace, Matrix.diag, Matrix.of_apply, and_self, ↓reduceDIte,
      Finset.sum_const, nsmul_eq_mul, mul_one]
    change ((Finset.univ : Finset (Fin 1)).card : Γ(V.left, ⊤)) = 1
    simp
  rw [htr, map_one]

lemma k0RankHom_apply_of (V : Xnode.{u}.Etale) (P : ExactDiagram Γ(V.left, ⊤) (Fin 2)) :
    (k0RankHom V).hom (ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of P))) = diagramRankLC V P :=
  rfl

lemma phi_comp_psi : phi.{u} ≫ psi.{u} = constToZLoc.{u} := by
  apply ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv _ ZLoc.{u}).injective
  rw [constToZLoc, Equiv.apply_symm_apply]
  change ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv _ ZLoc.{u})
    ((presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map constToKPre.{u} ≫
      ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv (KPresheaf Xnode.{u} 0) ZLoc.{u}).symm kPreToZLoc.{u}) =
    constToZLocPre.{u}
  rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply]
  ext V ⟨k⟩
  apply LocallyConstant.ext
  rintro ⟨v, _⟩
  apply ULift.ext
  have h1 : ((constToKPre.{u} ≫ kPreToZLoc.{u}).app V).hom ⟨k⟩ =
      k • (k0RankHom V.unop).hom (ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne Γ(V.unop.left, ⊤))))) := by
    let p : (KPresheaf Xnode.{u} 0).obj V :=
      ULift.up (QuotientAddGroup.mk (FreeAbelianGroup.of (freeOne Γ(V.unop.left, ⊤))))
    change (k0RankHom V.unop).hom (k • p) = k • (k0RankHom V.unop).hom p
    exact map_zsmul (k0RankHom V.unop).hom k p
  rw [h1, k0RankHom_apply_of]
  change (k • (ULift.up (diagramRankAt V.unop (freeOne Γ(V.unop.left, ⊤)) v : ℤ) : ULift.{u + 1} ℤ)).down = k
  rw [diagramRankAt_freeOne]
  change k • (1 : ℤ) = k
  simp

/-! ### Part 4: The standard étale Nisnevich cover `V = Spec C ⟶ X` -/

/-- The standard étale pair `(f = X^2 - (xA + 1), g = X + 1)` over `A`. -/
def nodePair : StandardEtalePair A.{u} where
  f := X ^ 2 - C (xA + 1)
  monic_f := by
    rw [Monic, leadingCoeff, natDegree_X_pow_sub_C]
    simp [coeff_X_pow, coeff_one]
  g := X + 1
  cond := by
    obtain ⟨u, hu⟩ := isUnit_xA_add_one.{u}
    obtain ⟨u2, hu2⟩ := isUnit_two_A.{u}
    refine ⟨C ((↑u2⁻¹ : A.{u}) * (↑u⁻¹ : A.{u})) * X, -C (↑u⁻¹ : A.{u}), 0, ?_⟩
    rw [pow_zero]
    have hder : derivative (X ^ 2 - C (xA.{u} + 1)) = C (2 : A.{u}) * X := by
      simp [derivative_sub, derivative_pow, derivative_C]
    rw [hder]
    have h2 : (2 : A.{u}) * ↑u2⁻¹ = 1 := by rw [← hu2]; exact Units.mul_inv u2
    have hu1 : (xA.{u} + 1) * ↑u⁻¹ = 1 := by rw [← hu]; exact Units.mul_inv u
    calc C (2 : A.{u}) * X * (C ((↑u2⁻¹ : A.{u}) * (↑u⁻¹ : A.{u})) * X) +
            (X ^ 2 - C (xA.{u} + 1)) * -C (↑u⁻¹ : A.{u})
        = C (((2 : A.{u}) * ↑u2⁻¹) * ↑u⁻¹) * X ^ 2 - C (↑u⁻¹ : A.{u}) * X ^ 2 +
            C ((xA.{u} + 1) * ↑u⁻¹) := by
            simp only [map_mul]; ring
      _ = 1 := by rw [h2, one_mul, hu1, map_one]; ring

/-- The standard étale `A`-algebra `C = (A[s]/(s^2 - (xA+1)))_{s+1}`. -/
abbrev Cring : Type u := nodePair.{u}.Ring

/-- The generator `s` in `C`. -/
def sC : Cring.{u} := nodePair.{u}.X

lemma sC_sq : sC.{u} ^ 2 = algebraMap A.{u} Cring.{u} (xA + 1) := by
  have h : Polynomial.aeval sC.{u} (X ^ 2 - C (xA.{u} + 1)) = 0 := nodePair.{u}.hasMap_X.1
  simp [sub_eq_zero] at h
  simpa [map_add, map_one] using h

lemma isUnit_sC_add_one : IsUnit (sC.{u} + 1) := by
  have h : IsUnit (aeval sC.{u} (X + 1 : A.{u}[X])) := nodePair.{u}.hasMap_X.2
  rw [map_add, aeval_X, map_one] at h
  exact h

lemma isUnit_sC : IsUnit sC.{u} := by
  have h : IsUnit (sC.{u} ^ 2) := by
    rw [sC_sq]
    exact isUnit_xA_add_one.map (algebraMap A Cring)
  exact (isUnit_pow_iff (by decide : 2 ≠ 0)).mp h

/-- The étale cover `V = Spec C ⟶ X`. -/
def V : Xnode.{u}.Etale :=
  have hEt : RingHom.Etale (algebraMap A.{u} Cring.{u}) :=
    RingHom.etale_algebraMap.mpr inferInstance
  haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap A.{u} Cring.{u}))) :=
    (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hEt
  Scheme.Etale.mk (Spec.map (CommRingCat.ofHom (algebraMap A.{u} Cring.{u})))

/-- The morphism `V ⟶ T` in `Xnode.Etale`. -/
def fV : V.{u} ⟶ T.{u} := isTerminal_T.from V.{u}

/-- Evaluation at the closed point on `NodeLocalRing`. -/
def evClosedNLR : NodeLocalRing →+* ℚ :=
  IsLocalization.lift (S := NodeLocalRing) (M := nodeMaxIdeal.primeCompl) (g := ev1) (fun s => by
    have hs : ev1 s.1 ≠ 0 := s.2
    exact isUnit_iff_ne_zero.mpr hs)

/-- Evaluation at the closed point `v₊ : A →+* ℚ`. -/
def evClosedA : A.{u} →+* ℚ := evClosedNLR.comp ULift.ringEquiv.toRingHom

lemma evClosedA_xA : evClosedA.{u} xA = 0 := by
  change evClosedNLR (algebraMap nodeSubring NodeLocalRing xR) = 0
  rw [evClosedNLR, IsLocalization.lift_eq]
  exact xR_mem_nodeMaxIdeal

lemma ker_evClosedA : RingHom.ker evClosedA.{u} = IsLocalRing.maximalIdeal A.{u} := by
  have hsurj : Function.Surjective evClosedA.{u} := fun q =>
    ⟨ULift.ringEquiv.symm (algebraMap nodeSubring NodeLocalRing (algebraMap ℚ nodeSubring q)), by
      simp only [evClosedA, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
        RingEquiv.apply_symm_apply, evClosedNLR, IsLocalization.lift_eq]
      simp [ev1]⟩
  have : (RingHom.ker evClosedA.{u}).IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ hsurj
  exact IsLocalRing.eq_maximalIdeal inferInstance

/-- Embedding `NodeLocalRing →+* RatFunc ℚ`. -/
def toRatFuncNLR : NodeLocalRing →+* RatFunc ℚ :=
  IsLocalization.lift (S := NodeLocalRing) (M := nodeMaxIdeal.primeCompl)
    (g := (algebraMap ℚ[X] (RatFunc ℚ)).comp nodeSubring.subtype)
    (fun s => by
      have hs : s.1.1 ≠ 0 := fun h0 => s.2 (by simp [nodeMaxIdeal, ev1, h0])
      exact isUnit_iff_ne_zero.mpr fun h0 =>
        hs (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)))

/-- The embedding `A →+* RatFunc ℚ`. -/
def toRatFuncA : A.{u} →+* RatFunc ℚ := toRatFuncNLR.comp ULift.ringEquiv.toRingHom

lemma toRatFuncA_injective : Function.Injective toRatFuncA.{u} := by
  intro a b hab
  apply ULift.ringEquiv.injective
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl (ULift.ringEquiv a)
  obtain ⟨⟨q, t⟩, hqt⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl (ULift.ringEquiv b)
  have hs' : toRatFuncA.{u} a * algebraMap ℚ[X] (RatFunc ℚ) s.1.1 = algebraMap ℚ[X] (RatFunc ℚ) p.1 := by
    have := congrArg toRatFuncNLR hps
    simpa [toRatFuncA, toRatFuncNLR, map_mul, IsLocalization.lift_eq] using this
  have ht' : toRatFuncA.{u} b * algebraMap ℚ[X] (RatFunc ℚ) t.1.1 = algebraMap ℚ[X] (RatFunc ℚ) q.1 := by
    have := congrArg toRatFuncNLR hqt
    simpa [toRatFuncA, toRatFuncNLR, map_mul, IsLocalization.lift_eq] using this
  have hpt : algebraMap ℚ[X] (RatFunc ℚ) (p.1 * t.1.1) = algebraMap ℚ[X] (RatFunc ℚ) (q.1 * s.1.1) := by
    calc algebraMap ℚ[X] (RatFunc ℚ) (p.1 * t.1.1)
        = (toRatFuncA.{u} a * algebraMap ℚ[X] (RatFunc ℚ) s.1.1) * algebraMap ℚ[X] (RatFunc ℚ) t.1.1 := by
            rw [map_mul, hs']
      _ = (toRatFuncA.{u} b * algebraMap ℚ[X] (RatFunc ℚ) t.1.1) * algebraMap ℚ[X] (RatFunc ℚ) s.1.1 := by
            rw [hab]; ring
      _ = algebraMap ℚ[X] (RatFunc ℚ) (q.1 * s.1.1) := by rw [map_mul, ht']
  have hpeq : p * t.1 = q * s.1 := Subtype.ext (IsFractionRing.injective ℚ[X] (RatFunc ℚ) hpt)
  have hmul : ULift.ringEquiv a * algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing t.1 =
      ULift.ringEquiv b * algebraMap nodeSubring NodeLocalRing t.1 * algebraMap nodeSubring NodeLocalRing s.1 := by
    rw [hps, hqt, ← map_mul, ← map_mul, hpeq]
  have hs_ne : algebraMap nodeSubring NodeLocalRing s.1 ≠ 0 := (IsLocalization.map_units NodeLocalRing s).ne_zero
  have ht_ne : algebraMap nodeSubring NodeLocalRing t.1 ≠ 0 := (IsLocalization.map_units NodeLocalRing t).ne_zero
  have : ULift.ringEquiv a * (algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing t.1) =
      ULift.ringEquiv b * (algebraMap nodeSubring NodeLocalRing s.1 * algebraMap nodeSubring NodeLocalRing t.1) := by
    linear_combination hmul
  exact mul_right_cancel₀ (mul_ne_zero hs_ne ht_ne) this

lemma toRatFuncA_xA : toRatFuncA.{u} xA = algebraMap ℚ[X] (RatFunc ℚ) (X ^ 2 - 1) := by
  change toRatFuncNLR (algebraMap nodeSubring NodeLocalRing xR) = _
  rw [toRatFuncNLR, IsLocalization.lift_eq]; rfl

lemma toRatFuncA_yA : toRatFuncA.{u} yA = algebraMap ℚ[X] (RatFunc ℚ) (X * (X ^ 2 - 1)) := by
  change toRatFuncNLR (algebraMap nodeSubring NodeLocalRing yR) = _
  rw [toRatFuncNLR, IsLocalization.lift_eq]; rfl

/-- Lift `C →+* ℚ` at the closed point `v₊` (`s ↦ 1`). -/
def evClosedC : Cring.{u} →+* ℚ :=
  letI : Algebra A.{u} ℚ := RingHom.toAlgebra evClosedA.{u}
  (nodePair.{u}.lift (1 : ℚ) ⟨by
    simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C, one_pow, map_add, map_one]
    change 1 - (evClosedA.{u} xA + 1) = 0
    rw [evClosedA_xA]; ring, by
    simp only [nodePair, map_add, aeval_X, map_one]
    exact isUnit_iff_ne_zero.mpr (by norm_num)⟩).toRingHom

/-- Lift `C →+* RatFunc ℚ` at `η₊` (`s ↦ t`). -/
def evGenPlusC : Cring.{u} →+* RatFunc ℚ :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  (nodePair.{u}.lift (algebraMap ℚ[X] (RatFunc ℚ) X) ⟨by
    simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C, map_add, map_one]
    change (algebraMap ℚ[X] (RatFunc ℚ) X) ^ 2 - (toRatFuncA.{u} xA + 1) = 0
    rw [toRatFuncA_xA, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add, ← map_sub]
    have : (X ^ 2 - (X ^ 2 - 1 + 1) : ℚ[X]) = 0 := by ring
    rw [this, map_zero], by
    simp only [nodePair, map_add, aeval_X, map_one]
    rw [← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have h1 : (X + 1 : ℚ[X]) = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
    have := congrArg (fun p : ℚ[X] => p.eval 0) h1
    norm_num at this⟩).toRingHom

/-- Lift `C →+* RatFunc ℚ` at `η₋` (`s ↦ -t`). -/
def evGenMinusC : Cring.{u} →+* RatFunc ℚ :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  (nodePair.{u}.lift (-algebraMap ℚ[X] (RatFunc ℚ) X) ⟨by
    simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C, neg_sq, map_add, map_one]
    change (algebraMap ℚ[X] (RatFunc ℚ) X) ^ 2 - (toRatFuncA.{u} xA + 1) = 0
    rw [toRatFuncA_xA, ← map_pow, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add, ← map_sub]
    have : (X ^ 2 - (X ^ 2 - 1 + 1) : ℚ[X]) = 0 := by ring
    rw [this, map_zero], by
    simp only [nodePair, map_add, aeval_X, map_one]
    rw [← map_neg, ← map_one (algebraMap ℚ[X] (RatFunc ℚ)), ← map_add]
    refine isUnit_iff_ne_zero.mpr fun h0 => ?_
    have h1 : (-X + 1 : ℚ[X]) = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
    have := congrArg (fun p : ℚ[X] => p.eval 0) h1
    norm_num at this⟩).toRingHom

lemma evGenPlusC_algebraMap (a : A.{u}) : evGenPlusC.{u} (algebraMap A Cring a) = toRatFuncA.{u} a :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  AlgHom.commutes _ a

lemma evGenMinusC_algebraMap (a : A.{u}) : evGenMinusC.{u} (algebraMap A Cring a) = toRatFuncA.{u} a :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  AlgHom.commutes _ a

/-- The closed point `v₊` of `V = Spec C`. -/
def vPlus : V.{u}.left := ⟨RingHom.ker evClosedC.{u}, RingHom.ker_isPrime _⟩

/-- The generic point `η₊` of `V = Spec C`. -/
def etaPlus : V.{u}.left := ⟨RingHom.ker evGenPlusC.{u}, RingHom.ker_isPrime _⟩

/-- The generic point `η₋` of `V = Spec C`. -/
def etaMinus : V.{u}.left := ⟨RingHom.ker evGenMinusC.{u}, RingHom.ker_isPrime _⟩

lemma etaBranch_le_vPlus (ε : ℚ) (hε : ε = 1 ∨ ε = -1)
    (evBranch : Cring.{u} →+* RatFunc ℚ)
    (hcomm : ∀ a : A.{u}, evBranch (algebraMap A Cring a) = toRatFuncA.{u} a)
    (hs : evBranch sC = algebraMap ℚ[X] (RatFunc ℚ) (C ε * X)) :
    RingHom.ker evBranch ≤ vPlus.{u}.asIdeal := by
  intro c hc
  change evClosedC.{u} c = 0
  change evBranch c = 0 at hc
  have : (RingHom.ker (Polynomial.evalRingHom ε)).IsPrime := RingHom.ker_isPrime _
  let M : Submonoid ℚ[X] := (RingHom.ker (Polynomial.evalRingHom ε)).primeCompl
  let evLoc : Localization M →+* ℚ :=
    IsLocalization.lift (S := Localization M) (M := M) (g := Polynomial.evalRingHom ε)
      (fun s => isUnit_iff_ne_zero.mpr (show (Polynomial.evalRingHom ε) s.1 ≠ 0 from s.2))
  let locToRF : Localization M →+* RatFunc ℚ :=
    IsLocalization.lift (S := Localization M) (M := M) (g := algebraMap ℚ[X] (RatFunc ℚ))
      (fun s => isUnit_iff_ne_zero.mpr fun h0 => s.2 (by
        have hs0 : s.1 = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
        simp [hs0]))
  have hloc_inj : Function.Injective locToRF := by
    intro a b hab
    obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj M a
    obtain ⟨⟨q, t⟩, hqt⟩ := IsLocalization.surj M b
    have ha' : locToRF a * algebraMap ℚ[X] (RatFunc ℚ) s.1 = algebraMap ℚ[X] (RatFunc ℚ) p := by
      have := congrArg locToRF hps
      simpa [locToRF, map_mul, IsLocalization.lift_eq] using this
    have hb' : locToRF b * algebraMap ℚ[X] (RatFunc ℚ) t.1 = algebraMap ℚ[X] (RatFunc ℚ) q := by
      have := congrArg locToRF hqt
      simpa [locToRF, map_mul, IsLocalization.lift_eq] using this
    have h1 : algebraMap ℚ[X] (RatFunc ℚ) (p * t.1) = algebraMap ℚ[X] (RatFunc ℚ) (q * s.1) := by
      calc algebraMap ℚ[X] (RatFunc ℚ) (p * t.1)
          = locToRF a * algebraMap ℚ[X] (RatFunc ℚ) s.1 * algebraMap ℚ[X] (RatFunc ℚ) t.1 := by
              rw [map_mul, ha']
        _ = locToRF b * algebraMap ℚ[X] (RatFunc ℚ) t.1 * algebraMap ℚ[X] (RatFunc ℚ) s.1 := by
              rw [hab]; ring
        _ = algebraMap ℚ[X] (RatFunc ℚ) (q * s.1) := by rw [map_mul, hb']
    have hpeq : p * t.1 = q * s.1 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) h1
    have hmul : a * algebraMap ℚ[X] (Localization M) s.1 * algebraMap ℚ[X] (Localization M) t.1 =
        b * algebraMap ℚ[X] (Localization M) t.1 * algebraMap ℚ[X] (Localization M) s.1 := by
      rw [hps, hqt, ← map_mul, ← map_mul, hpeq]
    have hs_u := IsLocalization.map_units (Localization M) s
    have ht_u := IsLocalization.map_units (Localization M) t
    exact (hs_u.mul ht_u).mul_right_cancel (by linear_combination hmul)
  have hev_eq : ∀ p : nodeSubring, p.1.eval ε = ev1 p := by
    intro p
    rcases hε with rfl | rfl
    · rfl
    · exact p.2.symm
  let AToLocNLR : NodeLocalRing →+* Localization M :=
    IsLocalization.lift (S := NodeLocalRing) (M := nodeMaxIdeal.primeCompl)
      (g := (algebraMap ℚ[X] (Localization M)).comp nodeSubring.subtype)
      (fun s => IsLocalization.map_units (Localization M) (⟨s.1.1, by
        change s.1.1.eval ε ≠ 0
        rw [hev_eq s.1]; exact s.2⟩ : M))
  let AToLoc : A.{u} →+* Localization M := AToLocNLR.comp ULift.ringEquiv.toRingHom
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  let : Algebra A.{u} (Localization M) := RingHom.toAlgebra AToLoc
  let CToLoc : Cring.{u} →+* Localization M :=
    (nodePair.{u}.lift (algebraMap ℚ[X] (Localization M) (C ε * X)) ⟨by
      simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C, map_add, map_one]
      change (algebraMap ℚ[X] (Localization M) (C ε * X)) ^ 2 - (AToLoc xA + 1) = 0
      have hx : AToLoc xA = algebraMap ℚ[X] (Localization M) (X ^ 2 - 1) :=
        IsLocalization.lift_eq _ xR
      rw [hx, ← map_pow, ← map_one (algebraMap ℚ[X] (Localization M)), ← map_add, ← map_sub]
      have hpoly : ((C ε * X) ^ 2 - (X ^ 2 - 1 + 1) : ℚ[X]) = 0 := by
        calc (C ε * X) ^ 2 - (X ^ 2 - 1 + 1)
            = C (ε * ε) * X ^ 2 - X ^ 2 := by rw [mul_pow, pow_two, map_mul]; ring
          _ = 0 := by rw [hε2, map_one]; ring
      rw [hpoly, map_zero], by
      simp only [nodePair, map_add, aeval_X, map_one]
      rw [← map_one (algebraMap ℚ[X] (Localization M)), ← map_add]
      exact IsLocalization.map_units (Localization M) (⟨C ε * X + 1, by
        change (C ε * X + 1 : ℚ[X]).eval ε ≠ 0
        simp only [eval_add, eval_mul, eval_C, eval_X, eval_one, hε2]
        norm_num⟩ : M)⟩).toRingHom
  have hcomp_rf : locToRF.comp CToLoc = evBranch := by
    let : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
    have hbase : locToRF.comp AToLoc = toRatFuncA.{u} := by
      ext a
      obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl (ULift.ringEquiv a)
      have hs_u : IsUnit (algebraMap ℚ[X] (RatFunc ℚ) s.1.1) := by
        have hs0 : s.1.1 ≠ 0 := fun h0 => s.2 (by simp [nodeMaxIdeal, ev1, h0])
        exact isUnit_iff_ne_zero.mpr fun h0 => hs0 (IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0))
      apply hs_u.mul_right_cancel
      have h1 := congrArg (locToRF.comp AToLocNLR) hps
      have h2 := congrArg toRatFuncNLR hps
      have h1p : locToRF (AToLocNLR (algebraMap nodeSubring NodeLocalRing p)) = algebraMap ℚ[X] (RatFunc ℚ) p.1 := by
        have hstep : AToLocNLR (algebraMap nodeSubring NodeLocalRing p) = algebraMap ℚ[X] (Localization M) p.1 :=
          IsLocalization.lift_eq _ p
        rw [hstep]
        exact IsLocalization.lift_eq _ p.1
      have h1s : locToRF (AToLocNLR (algebraMap nodeSubring NodeLocalRing s.1)) = algebraMap ℚ[X] (RatFunc ℚ) s.1.1 := by
        have hstep : AToLocNLR (algebraMap nodeSubring NodeLocalRing s.1) = algebraMap ℚ[X] (Localization M) s.1.1 :=
          IsLocalization.lift_eq _ s.1
        rw [hstep]
        exact IsLocalization.lift_eq _ s.1.1
      have h2p : toRatFuncNLR (algebraMap nodeSubring NodeLocalRing p) = algebraMap ℚ[X] (RatFunc ℚ) p.1 := by
        dsimp only [toRatFuncNLR]
        rw [IsLocalization.lift_eq]; rfl
      have h2s : toRatFuncNLR (algebraMap nodeSubring NodeLocalRing s.1) = algebraMap ℚ[X] (RatFunc ℚ) s.1.1 := by
        dsimp only [toRatFuncNLR]
        rw [IsLocalization.lift_eq]; rfl
      simp only [RingHom.comp_apply, map_mul] at h1 h2
      rw [h1p, h1s] at h1
      rw [h2p, h2s] at h2
      exact h1.trans h2.symm
    let alg1 : Cring.{u} →ₐ[A.{u}] RatFunc ℚ :=
      { toRingHom := locToRF.comp CToLoc
        commutes' := fun a => by
          change locToRF (CToLoc (algebraMap A Cring a)) = toRatFuncA a
          have : CToLoc (algebraMap A Cring a) = AToLoc a := AlgHom.commutes _ a
          rw [this]
          exact congrFun (congrArg DFunLike.coe hbase) a }
    let alg2 : Cring.{u} →ₐ[A.{u}] RatFunc ℚ :=
      { toRingHom := evBranch
        commutes' := hcomm }
    have halg : alg1 = alg2 := nodePair.{u}.hom_ext (by
      change locToRF (CToLoc sC) = evBranch sC
      rw [hs]
      simp [CToLoc, sC, locToRF, IsLocalization.lift_eq])
    exact congrArg AlgHom.toRingHom halg
  have hcomp_ev : evLoc.comp CToLoc = evClosedC.{u} := by
    let : Algebra A.{u} ℚ := RingHom.toAlgebra evClosedA.{u}
    have hbase : evLoc.comp AToLoc = evClosedA.{u} := by
      ext a
      obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj nodeMaxIdeal.primeCompl (ULift.ringEquiv a)
      have hs_u : IsUnit (ev1 s.1) := isUnit_iff_ne_zero.mpr s.2
      apply hs_u.mul_right_cancel
      have h1 := congrArg (evLoc.comp AToLocNLR) hps
      have h2 := congrArg evClosedNLR hps
      have h1p : evLoc (AToLocNLR (algebraMap nodeSubring NodeLocalRing p)) = ev1 p := by
        have hstep : AToLocNLR (algebraMap nodeSubring NodeLocalRing p) = algebraMap ℚ[X] (Localization M) p.1 :=
          IsLocalization.lift_eq _ p
        rw [hstep]
        exact (IsLocalization.lift_eq _ p.1).trans (hev_eq p)
      have h1s : evLoc (AToLocNLR (algebraMap nodeSubring NodeLocalRing s.1)) = ev1 s.1 := by
        have hstep : AToLocNLR (algebraMap nodeSubring NodeLocalRing s.1) = algebraMap ℚ[X] (Localization M) s.1.1 :=
          IsLocalization.lift_eq _ s.1
        rw [hstep]
        exact (IsLocalization.lift_eq _ s.1.1).trans (hev_eq s.1)
      have h2p : evClosedNLR (algebraMap nodeSubring NodeLocalRing p) = ev1 p := by
        dsimp only [evClosedNLR]; rw [IsLocalization.lift_eq]
      have h2s : evClosedNLR (algebraMap nodeSubring NodeLocalRing s.1) = ev1 s.1 := by
        dsimp only [evClosedNLR]; rw [IsLocalization.lift_eq]
      simp only [RingHom.comp_apply, map_mul] at h1 h2
      rw [h1p, h1s] at h1
      rw [h2p, h2s] at h2
      exact h1.trans h2.symm
    let alg1 : Cring.{u} →ₐ[A.{u}] ℚ :=
      { toRingHom := evLoc.comp CToLoc
        commutes' := fun a => by
          change evLoc (CToLoc (algebraMap A Cring a)) = evClosedA a
          have : CToLoc (algebraMap A Cring a) = AToLoc a := AlgHom.commutes _ a
          rw [this]
          exact congrFun (congrArg DFunLike.coe hbase) a }
    let alg2 : Cring.{u} →ₐ[A.{u}] ℚ :=
      { toRingHom := evClosedC.{u}
        commutes' := fun a => AlgHom.commutes _ a }
    have halg : alg1 = alg2 := nodePair.{u}.hom_ext (by
      change evLoc (CToLoc sC) = evClosedC sC
      have hL : evLoc (CToLoc sC) = 1 := by
        simp [CToLoc, sC, evLoc, IsLocalization.lift_eq, hε2]
      have hR : evClosedC.{u} sC = 1 := nodePair.{u}.lift_X _ _
      exact hL.trans hR.symm)
    exact congrArg AlgHom.toRingHom halg
  have h0 : locToRF (CToLoc c) = 0 := by
    rw [← RingHom.comp_apply, hcomp_rf]; exact hc
  have hc0 : CToLoc c = 0 := hloc_inj (h0.trans (map_zero _).symm)
  rw [← hcomp_ev, RingHom.comp_apply, hc0, map_zero]

lemma etaPlus_le_vPlus : etaPlus.{u}.asIdeal ≤ vPlus.{u}.asIdeal :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  etaBranch_le_vPlus 1 (Or.inl rfl) evGenPlusC.{u} (fun a => AlgHom.commutes _ a) (by
    simp [evGenPlusC, sC])

lemma etaMinus_le_vPlus : etaMinus.{u}.asIdeal ≤ vPlus.{u}.asIdeal :=
  letI : Algebra A.{u} (RatFunc ℚ) := RingHom.toAlgebra toRatFuncA.{u}
  etaBranch_le_vPlus (-1) (Or.inr rfl) evGenMinusC.{u} (fun a => AlgHom.commutes _ a) (by
    simp [evGenMinusC, sC])

/-- `Sieve.generate (Presieve.singleton fV)` is a Nisnevich covering sieve of `T`. -/
lemma fV_nisnevich_cover :
    Sieve.generate (Presieve.singleton fV.{u}) ∈ nisnevichTopology Xnode.{u} T.{u} := by
  intro x
  have : x.asIdeal.IsPrime := x.isPrime
  refine ⟨V.{u}, fV.{u}, ⟨V.{u}, 𝟙 V.{u}, fV.{u}, Presieve.singleton.mk, Category.id_comp _⟩, ?_⟩
  -- `x` is a prime ideal of `A`, so either `x = ⊥` or `x = maximalIdeal A`.
  have hx_cases : x.asIdeal = ⊥ ∨ x.asIdeal = IsLocalRing.maximalIdeal A.{u} := by
    by_cases h0 : x.asIdeal = ⊥
    · exact Or.inl h0
    · right
      have hdim : Ring.KrullDimLE 1 A.{u} := Ring.krullDimLE_iff.mpr (by rw [ringKrullDim_A]; rfl)
      have hmax : x.asIdeal.IsMaximal :=
        Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim x.asIdeal h0 x.isPrime
      exact IsLocalRing.eq_maximalIdeal hmax
  -- We need `s : Spec (T.left.residueField x) ⟶ V.left` with `s ≫ fV.left = T.left.fromSpecResidueField x`.
  -- By `Spec` adjunction, it suffices to give a ring hom `C →+* κ(x)` extending `A →+* κ(x)`,
  -- i.e. an element `r : κ(x)` with `nodePair.HasMap r`!
  let φA_hom : CommRingCat.of A.{u} ⟶ T.{u}.left.residueField x :=
    CommRingCat.ofHom (algebraMap A.{u} x.asIdeal.ResidueField) ≫
      (Scheme.Spec.residueFieldIso (CommRingCat.of A.{u}) x).inv
  let φA : A.{u} →+* T.{u}.left.residueField x := φA_hom.hom
  let : Algebra A.{u} (T.{u}.left.residueField x) := RingHom.toAlgebra φA
  have hφA_zero : ∀ a : A.{u}, φA a = 0 ↔ a ∈ x.asIdeal := by
    intro a
    change (Scheme.Spec.residueFieldIso (CommRingCat.of A.{u}) x).inv.hom
      (algebraMap A.{u} x.asIdeal.ResidueField a) = 0 ↔ a ∈ x.asIdeal
    have hinj : Function.Injective (Scheme.Spec.residueFieldIso (CommRingCat.of A.{u}) x).inv.hom :=
      (Scheme.Spec.residueFieldIso (CommRingCat.of A.{u}) x).commRingCatIsoToRingEquiv.symm.injective
    rw [← map_zero (Scheme.Spec.residueFieldIso (CommRingCat.of A.{u}) x).inv.hom,
      hinj.eq_iff, ← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
  have hex : ∃ r : T.{u}.left.residueField x, nodePair.{u}.HasMap r := by
    rcases hx_cases with hbot | hmax
    · have hx_ne : φA xA ≠ 0 := by
        rw [ne_eq, hφA_zero, hbot]
        simpa using xA_ne_zero
      let r : T.{u}.left.residueField x := φA yA * (φA xA)⁻¹
      have hr_sq : r ^ 2 = φA (xA + 1) := by
        have hy2 : φA yA ^ 2 = φA xA ^ 2 * φA (xA + 1) := by
          rw [← map_pow, yA_sq, map_mul, map_pow]
        calc r ^ 2 = φA yA ^ 2 * (φA xA ^ 2)⁻¹ := by simp [r, mul_pow, inv_pow]
          _ = φA xA ^ 2 * φA (xA + 1) * (φA xA ^ 2)⁻¹ := by rw [hy2]
          _ = φA (xA + 1) := by
              rw [mul_comm (φA xA ^ 2), mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hx_ne), mul_one]
      have hr_ne : r + 1 ≠ 0 := by
        intro h0
        have hr1 : r = -1 := eq_neg_of_add_eq_zero_left h0
        have hsq : (-1 : T.{u}.left.residueField x) ^ 2 = φA (xA + 1) := by rw [← hr1, hr_sq]
        simp only [neg_sq, one_pow, map_add, map_one] at hsq
        exact hx_ne (by linear_combination -hsq)
      refine ⟨r, ⟨?_, ?_⟩⟩
      · simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C]
        exact sub_eq_zero.mpr hr_sq
      · simp only [nodePair, map_add, aeval_X, map_one]
        exact isUnit_iff_ne_zero.mpr hr_ne
    · have hx0 : φA xA = 0 := (hφA_zero xA).mpr (hmax ▸ xA_mem_maxIdeal)
      have := charZero_residueField T.{u} x
      refine ⟨1, ⟨?_, ?_⟩⟩
      · simp only [nodePair, map_sub, map_pow, aeval_X, aeval_C, one_pow]
        change 1 - φA (xA + 1) = 0
        rw [map_add, map_one, hx0]; ring
      · simp only [nodePair, map_add, aeval_X, map_one]
        exact isUnit_iff_ne_zero.mpr (by norm_num)
  obtain ⟨r, hr⟩ := hex
  let φC : Cring.{u} →+* T.{u}.left.residueField x := (nodePair.{u}.lift r hr).toRingHom
  refine ⟨Spec.map (CommRingCat.ofHom φC), ?_⟩
  change Spec.map (CommRingCat.ofHom φC) ≫ Spec.map (CommRingCat.ofHom (algebraMap A.{u} Cring.{u})) =
    T.{u}.left.fromSpecResidueField x
  rw [← Spec.map_comp]
  have hcomp : CommRingCat.ofHom (algebraMap A.{u} Cring.{u}) ≫ CommRingCat.ofHom φC = φA_hom := by
    ext a
    exact (nodePair.{u}.lift r hr).commutes a
  rw [hcomp]
  exact (Spec.map_comp _ _).trans (Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField _ x)

/-! ### Part 5: Nonzero global section of `Q = cokernel alpha` and final contradiction -/

/-- The element `yA - xA * sC` in `C`. -/
def branchMinus : Cring.{u} := algebraMap A.{u} Cring.{u} yA - algebraMap A.{u} Cring.{u} xA * sC

/-- The element `yA + xA * sC` in `C`. -/
def branchPlus : Cring.{u} := algebraMap A.{u} Cring.{u} yA + algebraMap A.{u} Cring.{u} xA * sC

lemma branchMinus_mul_branchPlus : branchMinus.{u} * branchPlus.{u} = 0 := by
  calc branchMinus.{u} * branchPlus.{u}
      = algebraMap A Cring yA ^ 2 - algebraMap A Cring xA ^ 2 * sC ^ 2 := by
          simp only [branchMinus, branchPlus]; ring
    _ = algebraMap A Cring (yA ^ 2 - xA ^ 2 * (xA + 1)) := by
          rw [sC_sq]; simp only [map_sub, map_mul, map_pow]
    _ = 0 := by rw [yA_sq, sub_self, map_zero]

lemma branchPlus_sub_branchMinus :
    branchPlus.{u} - branchMinus.{u} = algebraMap A.{u} Cring.{u} (2 * xA) * sC := by
  simp only [branchPlus, branchMinus, map_mul, map_ofNat]
  ring

lemma mem_V_genOpen_iff (v : V.{u}.left) :
    V.{u}.hom.base v ∈ genOpen.{u}.1 ↔ algebraMap A Cring xA ∉ v.asIdeal := by
  change V.{u}.hom.base v ∈ genOpen.{u} ↔ _
  rw [mem_genOpen_iff]
  rfl

/-- The section `f₀ ∈ JSheaf(V)` equal to `1` on `D(branchPlus)` and `0` on `D(branchMinus)`. -/
def f0LC : LocallyConstant (V.{u}.hom.base ⁻¹' genOpen.1) (ULift.{u + 1} ℤ) :=
  ⟨fun v => if branchPlus.{u} ∉ v.1.asIdeal then ULift.up (1 : ℤ) else ULift.up (0 : ℤ), by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    have hdisj : ∀ v : V.{u}.hom.base ⁻¹' genOpen.1,
        branchPlus.{u} ∉ v.1.asIdeal ∨ branchMinus.{u} ∉ v.1.asIdeal := by
      intro v
      by_contra h
      push Not at h
      have hsub : branchPlus.{u} - branchMinus.{u} ∈ v.1.asIdeal := Ideal.sub_mem _ h.1 h.2
      rw [branchPlus_sub_branchMinus, map_mul, mul_assoc] at hsub
      have h2 : ¬ (algebraMap A Cring 2 ∈ v.1.asIdeal) :=
        fun h2 => v.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h2 (isUnit_two_A.map _))
      have hs : ¬ (sC.{u} ∈ v.1.asIdeal) :=
        fun hs => v.1.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hs isUnit_sC)
      rcases v.1.isPrime.mem_or_mem hsub with h2' | hxs
      · exact h2 h2'
      · rcases v.1.isPrime.mem_or_mem hxs with hx | hs'
        · exact ((mem_V_genOpen_iff v.1).mp v.2) hx
        · exact hs hs'
    have hexcl : ∀ v : V.{u}.hom.base ⁻¹' genOpen.1,
        ¬ (branchPlus.{u} ∉ v.1.asIdeal ∧ branchMinus.{u} ∉ v.1.asIdeal) := by
      rintro v ⟨h1, h2⟩
      have h0 : branchMinus.{u} * branchPlus.{u} ∈ v.1.asIdeal := by
        rw [branchMinus_mul_branchPlus]; exact Ideal.zero_mem _
      rcases v.1.isPrime.mem_or_mem h0 with hm | hp
      · exact h2 hm
      · exact h1 hp
    by_cases hc1 : c = (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ)
    · subst hc1
      have hset : (fun v : V.{u}.hom.base ⁻¹' genOpen.1 =>
          if branchPlus.{u} ∉ v.1.asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) ⁻¹'
            {ULift.up (1 : ℤ)} =
          Subtype.val ⁻¹' (PrimeSpectrum.basicOpen branchPlus.{u}).1 := by
        ext v
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        change (if branchPlus.{u} ∉ v.1.asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) =
          ULift.up (1 : ℤ) ↔ branchPlus.{u} ∉ v.1.asIdeal
        split_ifs with hp
        · simp [hp]
        · simp [hp]
      exact hset.symm ▸ (PrimeSpectrum.basicOpen branchPlus.{u}).2.preimage continuous_subtype_val
    · by_cases hc0 : c = (ULift.up (0 : ℤ) : ULift.{u + 1} ℤ)
      · subst hc0
        have hset : (fun v : V.{u}.hom.base ⁻¹' genOpen.1 =>
            if branchPlus.{u} ∉ v.1.asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) ⁻¹'
              {ULift.up (0 : ℤ)} =
            Subtype.val ⁻¹' (PrimeSpectrum.basicOpen branchMinus.{u}).1 := by
          ext v
          simp only [Set.mem_preimage, Set.mem_singleton_iff]
          change (if branchPlus.{u} ∉ v.1.asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) =
            ULift.up (0 : ℤ) ↔ branchMinus.{u} ∉ v.1.asIdeal
          constructor
          · intro h
            by_cases hp : branchPlus.{u} ∉ v.1.asIdeal
            · simp [hp] at h
            · exact (hdisj v).resolve_left hp
          · intro hm
            have hp : ¬ (branchPlus.{u} ∉ v.1.asIdeal) := fun hp => hexcl v ⟨hp, hm⟩
            simp [hp]
        exact hset.symm ▸ (PrimeSpectrum.basicOpen branchMinus.{u}).2.preimage continuous_subtype_val
      · have hset : (fun v : V.{u}.hom.base ⁻¹' genOpen.1 =>
            if branchPlus.{u} ∉ v.1.asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) ⁻¹'
              {c} = ∅ := by
          ext v
          simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
          split_ifs <;> intro h <;> exact absurd h.symm (by assumption)
        exact hset.symm ▸ isOpen_empty⟩

/-- `f0LC` viewed as a section of `JSheaf(V)`. -/
def f0 : JSheaf.{u}.obj.obj (op V.{u}) := (JEquiv V.{u}).symm f0LC.{u}

lemma JEquiv_map_f0 (W : Xnode.{u}.Etale) (g : W ⟶ V.{u}) (w : W.hom.base ⁻¹' genOpen.{u}.1) :
    JEquiv W (JSheaf.{u}.obj.map g.op f0.{u}) w =
      f0LC.{u} ⟨g.left.base w.1, by
        have hfl : g.left ≫ V.hom = W.hom := Over.w g.hom
        simpa [← hfl] using w.2⟩ := by
  rw [JEquiv_map, f0, AddEquiv.apply_symm_apply]

lemma etaPlus_mem_genOpen : V.{u}.hom.base etaPlus.{u} ∈ genOpen.{u}.1 := by
  rw [mem_V_genOpen_iff]
  change algebraMap A Cring xA ∉ RingHom.ker evGenPlusC.{u}
  rw [RingHom.mem_ker, evGenPlusC_algebraMap, toRatFuncA_xA]
  intro h0
  have h1 : (X ^ 2 - 1 : ℚ[X]) = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
  have := congrArg (fun p : ℚ[X] => p.eval 0) h1
  norm_num at this

lemma etaMinus_mem_genOpen : V.{u}.hom.base etaMinus.{u} ∈ genOpen.{u}.1 := by
  rw [mem_V_genOpen_iff]
  change algebraMap A Cring xA ∉ RingHom.ker evGenMinusC.{u}
  rw [RingHom.mem_ker, evGenMinusC_algebraMap, toRatFuncA_xA]
  intro h0
  have h1 : (X ^ 2 - 1 : ℚ[X]) = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
  have := congrArg (fun p : ℚ[X] => p.eval 0) h1
  norm_num at this

lemma f0_etaPlus :
    f0LC.{u} ⟨etaPlus.{u}, etaPlus_mem_genOpen.{u}⟩ = ULift.up 1 := by
  change (if branchPlus.{u} ∉ RingHom.ker evGenPlusC.{u} then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) = ULift.up 1
  rw [if_pos]
  rw [RingHom.mem_ker]
  have hbp : evGenPlusC.{u} branchPlus.{u} = algebraMap ℚ[X] (RatFunc ℚ) (2 * X * (X ^ 2 - 1)) := by
    simp only [branchPlus, map_add, map_mul, evGenPlusC_algebraMap, toRatFuncA_yA, toRatFuncA_xA]
    have hs : evGenPlusC.{u} sC = algebraMap ℚ[X] (RatFunc ℚ) X := by simp [evGenPlusC, sC]
    rw [hs]
    simp only [← map_mul, ← map_add]
    congr 1; ring
  rw [hbp]
  intro h0
  have h1 : (2 * X * (X ^ 2 - 1) : ℚ[X]) = 0 := IsFractionRing.injective ℚ[X] (RatFunc ℚ) (by simpa using h0)
  have := congrArg (fun p : ℚ[X] => p.eval 2) h1
  norm_num at this

lemma f0_etaMinus :
    f0LC.{u} ⟨etaMinus.{u}, etaMinus_mem_genOpen.{u}⟩ = ULift.up 0 := by
  change (if branchPlus.{u} ∉ RingHom.ker evGenMinusC.{u} then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) = ULift.up 0
  rw [if_neg]
  rw [not_not, RingHom.mem_ker]
  simp only [branchPlus, map_add, map_mul, evGenMinusC_algebraMap, toRatFuncA_yA, toRatFuncA_xA]
  have hs : evGenMinusC.{u} sC = -algebraMap ℚ[X] (RatFunc ℚ) X := by simp [evGenMinusC, sC]
  rw [hs]
  simp only [mul_neg, ← map_mul, ← sub_eq_add_neg, ← map_sub]
  have : (X * (X ^ 2 - 1) - (X ^ 2 - 1) * X : ℚ[X]) = 0 := by ring
  rw [this, map_zero]

/-- Pullback ring hom `A →+* Γ(W, ⊤)` for `W : Xnode.Etale`. -/
def pullA (W : Xnode.{u}.Etale) : A.{u} →+* Γ(W.left, ⊤) :=
  (Scheme.Γ.map W.hom.op).hom.comp (Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom

/-- Pullback ring hom `Cring →+* Γ(W, ⊤)` for `g : W ⟶ V`. -/
def pullC (W : Xnode.{u}.Etale) (g : W ⟶ V.{u}) : Cring.{u} →+* Γ(W.left, ⊤) :=
  (Scheme.Γ.map g.left.op).hom.comp (Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv.hom

lemma pullC_algebraMap (W : Xnode.{u}.Etale) (g : W ⟶ V.{u}) (a : A.{u}) :
    pullC W g (algebraMap A Cring a) = pullA W a := by
  have hnat := Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap A.{u} Cring.{u}))
  have h1 := congrArg (fun m => (Scheme.Γ.map g.left.op).hom (m.hom a)) hnat
  have h2 : (Scheme.Γ.map g.left.op).hom ((Scheme.Γ.map V.hom.op).hom
      ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom a)) =
      (Scheme.Γ.map (g.left ≫ V.hom).op).hom ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom a) := by
    rw [op_comp, Functor.map_comp]; rfl
  have h3 : (Scheme.Γ.map (g.left ≫ V.hom).op).hom ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom a) =
      (Scheme.Γ.map W.hom.op).hom ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom a) :=
    congrArg (fun m : W.left ⟶ Xnode.{u} => (Scheme.Γ.map m.op).hom ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom a))
      (Over.w g.hom)
  exact h1.trans (h2.trans h3)

/-- For any `W : Xnode.Etale` and `g₁, g₂ : W ⟶ V`, `g₁^* f₀ - g₂^* f₀` extends to `ZLoc(W)`. -/
lemma f0_descent_diff (W : Xnode.{u}.Etale) (g₁ g₂ : W ⟶ V.{u}) :
    ∃ h : ZLoc.{u}.obj.obj (op W),
      alpha.{u}.hom.app (op W) h =
        JSheaf.{u}.obj.map g₁.op f0.{u} - JSheaf.{u}.obj.map g₂.op f0.{u} := by
  let s₁ : Γ(W.left, ⊤) := pullC W g₁ sC
  let s₂ : Γ(W.left, ⊤) := pullC W g₂ sC
  let xW : Γ(W.left, ⊤) := pullA W xA
  have hsq1 : s₁ ^ 2 = xW + 1 :=
    calc s₁ ^ 2 = pullC W g₁ (sC ^ 2) := (map_pow (pullC W g₁) sC 2).symm
      _ = pullC W g₁ (algebraMap A Cring (xA + 1)) := congrArg (pullC W g₁) sC_sq
      _ = pullA W (xA + 1) := pullC_algebraMap W g₁ (xA + 1)
      _ = xW + 1 := by rw [map_add, map_one]
  have hsq2 : s₂ ^ 2 = xW + 1 :=
    calc s₂ ^ 2 = pullC W g₂ (sC ^ 2) := (map_pow (pullC W g₂) sC 2).symm
      _ = pullC W g₂ (algebraMap A Cring (xA + 1)) := congrArg (pullC W g₂) sC_sq
      _ = pullA W (xA + 1) := pullC_algebraMap W g₂ (xA + 1)
      _ = xW + 1 := by rw [map_add, map_one]
  have hprod : (s₁ - s₂) * (s₁ + s₂) = 0 := by
    calc (s₁ - s₂) * (s₁ + s₂) = s₁ ^ 2 - s₂ ^ 2 := by ring
      _ = (xW + 1) - (xW + 1) := by rw [hsq1, hsq2]
      _ = 0 := sub_self _
  have hu2s1 : IsUnit (2 * s₁) := by
    have hu2 : IsUnit (2 : Γ(W.left, ⊤)) := by
      have h := isUnit_two_A.map (pullA W)
      rwa [map_ofNat] at h
    have hus1 : IsUnit s₁ := isUnit_sC.map (pullC W g₁)
    exact hu2.mul hus1
  have hus1p1 : IsUnit (s₁ + 1) := by
    have h := isUnit_sC_add_one.map (pullC W g₁)
    rwa [map_add, map_one] at h
  have hus2p1 : IsUnit (s₂ + 1) := by
    have h := isUnit_sC_add_one.map (pullC W g₂)
    rwa [map_add, map_one] at h
  let Ueq : W.left.Opens := W.left.basicOpen (s₁ + s₂)
  let Uneg : W.left.Opens := W.left.basicOpen (s₁ - s₂)
  have hcov : ∀ w : W.left, w ∈ Ueq ∨ w ∈ Uneg := by
    intro w
    by_contra h
    push Not at h
    have h1 := (evalAtPoint_eq_zero_iff_not_mem_basicOpen W w (s₁ + s₂)).mpr h.1
    have h2 := (evalAtPoint_eq_zero_iff_not_mem_basicOpen W w (s₁ - s₂)).mpr h.2
    have h3 : evalAtPoint W w (2 * s₁) = 0 := by
      have : (2 * s₁ : Γ(W.left, ⊤)) = (s₁ + s₂) + (s₁ - s₂) := by ring
      rw [this, map_add, h1, h2, add_zero]
    exact (hu2s1.map (evalAtPoint W w)).ne_zero h3
  have hdisj : ∀ w : W.left, ¬ (w ∈ Ueq ∧ w ∈ Uneg) := by
    rintro w ⟨h1, h2⟩
    have h1' : evalAtPoint W w (s₁ + s₂) ≠ 0 := fun h0 => ((evalAtPoint_eq_zero_iff_not_mem_basicOpen W w _).mp h0) h1
    have h2' : evalAtPoint W w (s₁ - s₂) ≠ 0 := fun h0 => ((evalAtPoint_eq_zero_iff_not_mem_basicOpen W w _).mp h0) h2
    have h0 : evalAtPoint W w ((s₁ - s₂) * (s₁ + s₂)) = 0 := by rw [hprod, map_zero]
    rw [map_mul] at h0
    exact (mul_ne_zero h2' h1') h0
  have hUneg_gen : ∀ w : W.left, w ∈ Uneg → W.hom.base w ∈ genOpen.{u}.1 := by
    intro w hw
    have hw' : evalAtPoint W w (s₁ - s₂) ≠ 0 := fun h0 => ((evalAtPoint_eq_zero_iff_not_mem_basicOpen W w _).mp h0) hw
    have hsum0 : evalAtPoint W w (s₁ + s₂) = 0 := by
      have h0 : evalAtPoint W w ((s₁ - s₂) * (s₁ + s₂)) = 0 := by rw [hprod, map_zero]
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_left hw'
    have hs2_eq : evalAtPoint W w s₂ = -evalAtPoint W w s₁ := by
      rw [map_add] at hsum0; exact eq_neg_of_add_eq_zero_right hsum0
    have hprod_u : evalAtPoint W w (-xW) ≠ 0 := by
      have hcalc : evalAtPoint W w ((s₁ + 1) * (s₂ + 1)) = evalAtPoint W w (-xW) := by
        simp only [map_mul, map_add, map_one, map_neg, hs2_eq]
        have hsq : evalAtPoint W w s₁ ^ 2 = evalAtPoint W w xW + 1 := by
          rw [← map_pow, hsq1, map_add, map_one]
        linear_combination -hsq
      rw [← hcalc]
      exact ((hus1p1.mul hus2p1).map (evalAtPoint W w)).ne_zero
    have hxW_ne : evalAtPoint W w xW ≠ 0 := by
      rw [map_neg] at hprod_u; exact neg_ne_zero.mp hprod_u
    have hw_basic : w ∈ W.left.basicOpen xW := by
      by_contra hnot
      exact hxW_ne ((evalAtPoint_eq_zero_iff_not_mem_basicOpen W w xW).mpr hnot)
    have hpre : W.hom ⁻¹ᵁ genOpen.{u} = W.left.basicOpen xW :=
      Scheme.preimage_basicOpen W.hom ((Scheme.ΓSpecIso (CommRingCat.of A.{u})).inv.hom xA)
    exact (congrArg (fun U : W.left.Opens => w ∈ U) hpre).mpr hw_basic
  have hUeq_agree : ∀ w : W.hom.base ⁻¹' genOpen.1, w.1 ∈ Ueq →
      JEquiv W (JSheaf.{u}.obj.map g₁.op f0.{u}) w = JEquiv W (JSheaf.{u}.obj.map g₂.op f0.{u}) w := by
    intro w hw
    have hw' : evalAtPoint W w.1 (s₁ + s₂) ≠ 0 := fun h0 => ((evalAtPoint_eq_zero_iff_not_mem_basicOpen W w.1 _).mp h0) hw
    have hdiff0 : evalAtPoint W w.1 (s₁ - s₂) = 0 := by
      have h0 : evalAtPoint W w.1 ((s₁ - s₂) * (s₁ + s₂)) = 0 := by rw [hprod, map_zero]
      rw [map_mul] at h0
      exact (mul_eq_zero.mp h0).resolve_right hw'
    have hs_eq : evalAtPoint W w.1 s₁ = evalAtPoint W w.1 s₂ := sub_eq_zero.mp (by rwa [map_sub] at hdiff0)
    -- Both `g₁.left.base w.1` and `g₂.left.base w.1` are prime ideals of `C`!
    -- Show `branchPlus ∈ (g₁.left.base w.1).asIdeal ↔ branchPlus ∈ (g₂.left.base w.1).asIdeal`!
    have hbp_eq : evalAtPoint W w.1 (pullC W g₁ branchPlus.{u}) =
        evalAtPoint W w.1 (pullC W g₂ branchPlus.{u}) := by
      simp only [branchPlus, map_add, map_mul, pullC_algebraMap]
      change evalAtPoint W w.1 (pullA W yA) + evalAtPoint W w.1 (pullA W xA) * evalAtPoint W w.1 s₁ =
        evalAtPoint W w.1 (pullA W yA) + evalAtPoint W w.1 (pullA W xA) * evalAtPoint W w.1 s₂
      rw [hs_eq]
    have hiff : branchPlus.{u} ∉ (g₁.left.base w.1).asIdeal ↔ branchPlus.{u} ∉ (g₂.left.base w.1).asIdeal := by
      have h1 : branchPlus.{u} ∉ (g₁.left.base w.1).asIdeal ↔
          w.1 ∈ W.left.basicOpen (pullC W g₁ branchPlus.{u}) := by
        have hpre : g₁.left ⁻¹ᵁ (Spec (CommRingCat.of Cring.{u})).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u}) =
            W.left.basicOpen (pullC W g₁ branchPlus.{u}) :=
          Scheme.preimage_basicOpen g₁.left ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u})
        refine Iff.trans ?_ (congrArg (fun U : W.left.Opens => w.1 ∈ U) hpre).to_iff
        change branchPlus.{u} ∉ (g₁.left.base w.1).asIdeal ↔
          g₁.left.base w.1 ∈ (Spec (CommRingCat.of Cring.{u})).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u})
        rw [basicOpen_eq_of_affine]
        rfl
      have h2 : branchPlus.{u} ∉ (g₂.left.base w.1).asIdeal ↔
          w.1 ∈ W.left.basicOpen (pullC W g₂ branchPlus.{u}) := by
        have hpre : g₂.left ⁻¹ᵁ (Spec (CommRingCat.of Cring.{u})).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u}) =
            W.left.basicOpen (pullC W g₂ branchPlus.{u}) :=
          Scheme.preimage_basicOpen g₂.left ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u})
        refine Iff.trans ?_ (congrArg (fun U : W.left.Opens => w.1 ∈ U) hpre).to_iff
        change branchPlus.{u} ∉ (g₂.left.base w.1).asIdeal ↔
          g₂.left.base w.1 ∈ (Spec (CommRingCat.of Cring.{u})).basicOpen
            ((Scheme.ΓSpecIso (CommRingCat.of Cring.{u})).inv branchPlus.{u})
        rw [basicOpen_eq_of_affine]
        rfl
      rw [h1, h2, ← not_iff_not, ← evalAtPoint_eq_zero_iff_not_mem_basicOpen,
        ← evalAtPoint_eq_zero_iff_not_mem_basicOpen, hbp_eq]
    rw [JEquiv_map_f0, JEquiv_map_f0]
    change (if branchPlus.{u} ∉ (g₁.left.base w.1).asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ)) =
      (if branchPlus.{u} ∉ (g₂.left.base w.1).asIdeal then (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) else ULift.up (0 : ℤ))
    simp [hiff]
  let diffJ : LocallyConstant (W.hom.base ⁻¹' genOpen.1) (ULift.{u + 1} ℤ) :=
    JEquiv W (JSheaf.{u}.obj.map g₁.op f0.{u} - JSheaf.{u}.obj.map g₂.op f0.{u})
  let hfun : (W.hom.base ⁻¹' Set.univ) → ULift.{u + 1} ℤ := fun w =>
    if hw : w.1 ∈ Uneg then diffJ ⟨w.1, hUneg_gen w.1 hw⟩ else ULift.up (0 : ℤ)
  have hlc : IsLocallyConstant hfun := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro c
    rw [isOpen_iff_forall_mem_open]
    intro w hw
    by_cases hwn : w.1 ∈ Uneg
    · have hopen_d : IsOpen (diffJ ⁻¹' {c}) := diffJ.isLocallyConstant.isOpen_fiber c
      rw [isOpen_induced_iff] at hopen_d
      obtain ⟨D, hDopen, hDeq⟩ := hopen_d
      refine ⟨Subtype.val ⁻¹' (Uneg.1 ∩ D), ?_, (Uneg.2.inter hDopen).preimage continuous_subtype_val, ?_⟩
      · rintro y ⟨hyn, hyD⟩
        have hy_mem : (⟨y.1, hUneg_gen y.1 hyn⟩ : W.hom.base ⁻¹' genOpen.1) ∈ diffJ ⁻¹' {c} := by
          rw [← hDeq]; exact hyD
        exact (dif_pos (show y.1 ∈ Uneg from hyn)).trans hy_mem
      · refine ⟨hwn, ?_⟩
        have hw' : diffJ ⟨w.1, hUneg_gen w.1 hwn⟩ = c := (dif_pos hwn).symm.trans hw
        have : (⟨w.1, hUneg_gen w.1 hwn⟩ : W.hom.base ⁻¹' genOpen.1) ∈ diffJ ⁻¹' {c} := hw'
        rw [← hDeq] at this
        exact this
    · have hweq : w.1 ∈ Ueq := (hcov w.1).resolve_right hwn
      refine ⟨Subtype.val ⁻¹' Ueq.1, ?_, Ueq.2.preimage continuous_subtype_val, hweq⟩
      rintro y hy
      have hyn : y.1 ∉ Uneg := fun hyn => hdisj y.1 ⟨hy, hyn⟩
      exact (dif_neg hyn).trans ((dif_neg hwn).symm.trans hw)
  refine ⟨(ZEquiv W).symm (LocallyConstant.mk hfun hlc), ?_⟩
  apply (JEquiv W).injective
  apply LocallyConstant.ext
  intro w
  have hLHS : JEquiv W (alpha.{u}.hom.app (op W) ((ZEquiv W).symm (LocallyConstant.mk hfun hlc))) w =
      hfun ⟨w.1, trivial⟩ := by
    rw [JEquiv_apply_alpha, AddEquiv.apply_symm_apply]
    rfl
  rw [hLHS]
  by_cases hwn : w.1 ∈ Uneg
  · exact dif_pos hwn
  · have hweq : w.1 ∈ Ueq := (hcov w.1).resolve_right hwn
    refine (dif_neg hwn).trans ?_
    have h1 := hUeq_agree w hweq
    have h2 : diffJ w = JEquiv W (JSheaf.{u}.obj.map g₁.op f0.{u}) w -
        JEquiv W (JSheaf.{u}.obj.map g₂.op f0.{u}) w := by
      dsimp only [diffJ]
      rw [map_sub]
      rfl
    rw [h2, h1, sub_self]; rfl

/-- `alpha` is surjective on global sections at `T` (since `genOpen` is a single point `{⊥}`). -/
lemma alpha_app_T_surjective :
    Function.Surjective (alpha.{u}.hom.app (op T.{u})) := by
  intro g
  obtain ⟨η, hη⟩ := genOpen_nonempty.{u}
  refine ⟨(ZEquiv T.{u}).symm (LocallyConstant.const _ (JEquiv T.{u} g ⟨η, hη⟩)), ?_⟩
  apply (JEquiv T.{u}).injective
  apply LocallyConstant.ext
  rintro ⟨p, hp⟩
  have hp_bot : (p : PrimeSpectrum A.{u}) = ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    by_contra hne
    have hdim : Ring.KrullDimLE 1 A.{u} := Ring.krullDimLE_iff.mpr (by rw [ringKrullDim_A]; rfl)
    have hmax : p.asIdeal.IsMaximal :=
      Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim p.asIdeal hne p.isPrime
    have heq : p.asIdeal = IsLocalRing.maximalIdeal A.{u} := IsLocalRing.eq_maximalIdeal hmax
    have hnot : xA.{u} ∉ p.asIdeal := (mem_genOpen_iff p).mp hp
    rw [heq] at hnot
    exact hnot xA_mem_maxIdeal
  have hη_bot : (η : PrimeSpectrum A.{u}) = ⟨⊥, Ideal.isPrime_bot⟩ := by
    apply PrimeSpectrum.ext
    by_contra hne
    have hdim : Ring.KrullDimLE 1 A.{u} := Ring.krullDimLE_iff.mpr (by rw [ringKrullDim_A]; rfl)
    have hmax : η.asIdeal.IsMaximal :=
      Ring.krullDimLE_one_iff_of_noZeroDivisors.mp hdim η.asIdeal hne η.isPrime
    have heq : η.asIdeal = IsLocalRing.maximalIdeal A.{u} := IsLocalRing.eq_maximalIdeal hmax
    have hnot : xA.{u} ∉ η.asIdeal := (mem_genOpen_iff η).mp hη
    rw [heq] at hnot
    exact hnot xA_mem_maxIdeal
  have hsub : (⟨η, hη⟩ : T.{u}.hom.base ⁻¹' genOpen.1) = ⟨p, hp⟩ :=
    Subtype.ext (hη_bot.trans hp_bot.symm)
  rw [JEquiv_apply_alpha, AddEquiv.apply_symm_apply]
  change JEquiv T.{u} g ⟨η, hη⟩ = JEquiv T.{u} g ⟨p, hp⟩
  rw [hsub]

/-- `H^1(X_Nis, ZLoc)` is not a `Subsingleton`. -/
lemma not_subsingleton_H1_ZLoc :
    letI : HasExt.{u + 2} (Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}) := HasExt.standard _
    ¬ Subsingleton (ZLoc.{u}.H 1) := by
  let : HasExt.{u + 2} (Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}) := HasExt.standard _
  intro hsub
  let Q := cokernel alpha.{u}
  let π : JSheaf.{u} ⟶ Q := cokernel.π alpha.{u}
  let S : ShortComplex (Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}) :=
    ShortComplex.mk alpha.{u} π (cokernel.condition alpha.{u})
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel alpha.{u})
      mono_f := mono_alpha.{u}
      epi_g := coequalizer.π_epi }
  -- Step 1: From `Subsingleton (ZLoc.H 1)` and the covariant `Ext` exact sequence,
  -- `π.hom.app (op T)` is surjective.
  have hπ_surj : Function.Surjective (π.hom.app (op T.{u})) := by
    have hexact := Ext.covariant_sequence_exact₃' ZConst.{u} hS 0 1 (zero_add 1)
    rw [ShortComplex.ab_exact_iff_function_exact] at hexact
    intro q
    let q0 : Q.H 0 := (Sheaf.H.equiv₀ Q isTerminal_T).symm q
    have hδ0 : (hS.extClass.postcomp ZConst.{u} (zero_add 1)) q0 = 0 := Subsingleton.elim _ _
    obtain ⟨j0, hj0⟩ := (hexact q0).mp hδ0
    refine ⟨Sheaf.H.equiv₀ JSheaf.{u} isTerminal_T j0, ?_⟩
    rw [Sheaf.H.equiv₀_naturality (f := π) isTerminal_T j0]
    change Sheaf.H.equiv₀ Q isTerminal_T ((Ext.mk₀ π).postcomp ZConst.{u} (add_zero 0) j0) = q
    have hj0' : ((Ext.mk₀ π).postcomp ZConst.{u} (add_zero 0)) j0 = q0 := hj0
    rw [hj0', AddEquiv.apply_symm_apply]
  -- Step 2: Since `alpha.hom.app (op T)` is surjective and `alpha ≫ π = 0`, `π.hom.app (op T) = 0`,
  -- hence `Q.obj.obj (op T)` is subsingleton!
  have hQ_T_zero : ∀ q : Q.obj.obj (op T.{u}), q = 0 := by
    intro q
    obtain ⟨j, rfl⟩ := hπ_surj q
    obtain ⟨z, rfl⟩ := alpha_app_T_surjective j
    have h0 : (alpha.{u} ≫ π).hom.app (op T.{u}) z = 0 := by
      rw [cokernel.condition]; rfl
    exact h0
  -- Step 3: Glue `qV := π.hom.app (op V) f0` to a global section `q ∈ Q.obj (op T)`.
  let qV : Q.obj.obj (op V.{u}) := π.hom.app (op V.{u}) f0.{u}
  have hglue : ∃ q : Q.obj.obj (op T.{u}), Q.obj.map fV.{u}.op q = qV := by
    have hsheaf := (Presheaf.isSheaf_iff_isSheaf_forget (nisnevichTopology Xnode.{u}) Q.obj
      (forget AddCommGrpCat.{u + 1})).mp Q.property
    rw [isSheaf_iff_isSheaf_of_type] at hsheaf
    have hlift : ∀ {W : Xnode.{u}.Etale} {g : W ⟶ T.{u}},
        Sieve.generate (Presieve.singleton fV.{u}) g → ∃ h : W ⟶ V.{u}, h ≫ fV.{u} = g := by
      rintro W g ⟨_, h, _, hs, hfac⟩
      cases hs
      exact ⟨h, hfac⟩
    let sf : Presieve.FamilyOfElements (Q.obj ⋙ forget AddCommGrpCat.{u + 1})
        (Sieve.generate (Presieve.singleton fV.{u})).arrows :=
      fun W g hg => Q.obj.map (Classical.choose (hlift hg)).op qV
    have hsf_eq : ∀ {W : Xnode.{u}.Etale} (g : W ⟶ T.{u})
        (hg : Sieve.generate (Presieve.singleton fV.{u}) g) (h : W ⟶ V.{u}),
        h ≫ fV.{u} = g → sf g hg = Q.obj.map h.op qV := by
      intro W g hg h _
      change Q.obj.map (Classical.choose (hlift hg)).op (π.hom.app (op V.{u}) f0.{u}) =
        Q.obj.map h.op (π.hom.app (op V.{u}) f0.{u})
      have hL : Q.obj.map (Classical.choose (hlift hg)).op (π.hom.app (op V.{u}) f0.{u}) =
          π.hom.app (op W) (JSheaf.{u}.obj.map (Classical.choose (hlift hg)).op f0.{u}) :=
        (congrArg (fun m => m f0.{u}) (π.hom.naturality (Classical.choose (hlift hg)).op)).symm
      have hR : Q.obj.map h.op (π.hom.app (op V.{u}) f0.{u}) =
          π.hom.app (op W) (JSheaf.{u}.obj.map h.op f0.{u}) :=
        (congrArg (fun m => m f0.{u}) (π.hom.naturality h.op)).symm
      rw [hL, hR, ← sub_eq_zero, ← map_sub]
      obtain ⟨z, hz⟩ := f0_descent_diff W (Classical.choose (hlift hg)) h
      rw [← hz]
      have h0 : (alpha.{u} ≫ π).hom.app (op W) z = 0 := by rw [cokernel.condition]; rfl
      exact h0
    have hcompat : sf.Compatible := by
      intro W₁ W₂ Z g₁ g₂ f₁ f₂ hf₁ hf₂ _
      have h1 := hsf_eq f₁ hf₁ (Classical.choose (hlift hf₁)) (Classical.choose_spec (hlift hf₁))
      have h2 := hsf_eq f₂ hf₂ (Classical.choose (hlift hf₂)) (Classical.choose_spec (hlift hf₂))
      rw [h1, h2]
      have hc1 : (Q.obj ⋙ forget AddCommGrpCat.{u + 1}).map g₁.op
          (Q.obj.map (Classical.choose (hlift hf₁)).op qV) =
          Q.obj.map (g₁ ≫ Classical.choose (hlift hf₁)).op qV := by
        rw [op_comp, Q.obj.map_comp]; rfl
      have hc2 : (Q.obj ⋙ forget AddCommGrpCat.{u + 1}).map g₂.op
          (Q.obj.map (Classical.choose (hlift hf₂)).op qV) =
          Q.obj.map (g₂ ≫ Classical.choose (hlift hf₂)).op qV := by
        rw [op_comp, Q.obj.map_comp]; rfl
      rw [hc1, hc2]
      have hfac1 : (g₁ ≫ Classical.choose (hlift hf₁)) ≫ fV.{u} = g₁ ≫ f₁ := by
        rw [Category.assoc, Classical.choose_spec (hlift hf₁)]
      have hfac2 : (g₂ ≫ Classical.choose (hlift hf₂)) ≫ fV.{u} = g₁ ≫ f₁ := by
        exact isTerminal_T.hom_ext _ _
      have hmem : Sieve.generate (Presieve.singleton fV.{u}) (g₁ ≫ f₁) :=
        ⟨V.{u}, g₁ ≫ Classical.choose (hlift hf₁), fV.{u}, Presieve.singleton.mk, hfac1⟩
      exact (hsf_eq (g₁ ≫ f₁) hmem (g₁ ≫ Classical.choose (hlift hf₁)) hfac1).symm.trans
        (hsf_eq (g₁ ≫ f₁) hmem (g₂ ≫ Classical.choose (hlift hf₂)) hfac2)
    obtain ⟨q, hq, _⟩ := hsheaf (Sieve.generate (Presieve.singleton fV.{u})) fV_nisnevich_cover sf hcompat
    refine ⟨q, ?_⟩
    have hfV_mem : Sieve.generate (Presieve.singleton fV.{u}) fV.{u} :=
      ⟨V.{u}, 𝟙 V.{u}, fV.{u}, Presieve.singleton.mk, Category.id_comp _⟩
    have h1 := hq fV.{u} hfV_mem
    have h2 := hsf_eq fV.{u} hfV_mem (𝟙 V.{u}) (Category.id_comp _)
    rw [h2, op_id, Q.obj.map_id] at h1
    exact h1
  obtain ⟨q, hq⟩ := hglue
  have hqV0 : qV = 0 := by
    rw [← hq, hQ_T_zero q, map_zero]
  -- Step 4: Show `qV = π.hom.app (op V) f0 = 0` is impossible!
  -- Because `Q = cokernel alpha ≅ presheafToSheaf (cokernel alpha.hom)`, so `qV = 0` means
  -- `(cokernel.π alpha.hom).app (op V) f0` is locally zero in `nisnevichTopology X`!
  let π_pre : JSheaf.{u}.obj ⟶ cokernel alpha.{u}.hom := cokernel.π alpha.{u}.hom
  let isoQ : (presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).obj (cokernel alpha.{u}.hom) ≅ Q :=
    (PreservesCokernel.iso (presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}) alpha.{u}.hom) ≪≫
      cokernel.mapIso _ _
        (asIso ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app ZLoc.{u}))
        (asIso ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app JSheaf.{u}))
        (by
          have hn := (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.naturality alpha.{u}
          simpa using hn)
  have htoSh0 : (toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u})
      (π_pre.app (op V.{u}) f0.{u}) = 0 := by
    have hcomm : π_pre ≫ toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom) ≫ isoQ.hom.hom = π.hom := by
      have h1 : (presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map π_pre ≫ isoQ.hom =
          (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app JSheaf.{u} ≫ π := by
        dsimp only [isoQ, π_pre, π, Iso.trans_hom]
        exact (PreservesCokernel.π_iso_hom_assoc _ _ _).trans (by
          simpa using (cokernel.π_desc ((presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map alpha.{u}.hom)
            ((asIso ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app JSheaf.{u})).hom ≫
              cokernel.π alpha.{u}) _))
      have h2 := congrArg (fun m => (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).homEquiv _ _ m) h1
      simp only [Adjunction.homEquiv_unit, Functor.map_comp] at h2
      have htri : (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).unit.app JSheaf.{u}.obj ≫
          ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app JSheaf.{u}).hom =
          𝟙 JSheaf.{u}.obj :=
        (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).right_triangle_components JSheaf.{u}
      have hnat := (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).unit.naturality π_pre
      calc π_pre ≫ toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom) ≫ isoQ.hom.hom
          = (π_pre ≫ (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).unit.app (cokernel alpha.{u}.hom)) ≫ isoQ.hom.hom := by
              rw [Category.assoc]
        _ = ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).unit.app JSheaf.{u}.obj ≫
              ((presheafToSheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).map π_pre).hom) ≫ isoQ.hom.hom :=
              congrArg (· ≫ isoQ.hom.hom) hnat
        _ = (sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).unit.app JSheaf.{u}.obj ≫
              ((sheafificationAdjunction (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}).counit.app JSheaf.{u}).hom ≫ π.hom := by
              rw [Category.assoc]; exact h2
        _ = 𝟙 JSheaf.{u}.obj ≫ π.hom := by rw [← Category.assoc, htri]
        _ = π.hom := Category.id_comp _
    have h0 : isoQ.hom.hom.app (op V.{u}) ((toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u})
        (π_pre.app (op V.{u}) f0.{u})) = 0 :=
      (congrArg (fun m => m.app (op V.{u}) f0.{u}) hcomm).trans hqV0
    have hinv : isoQ.inv.hom.app (op V.{u}) (isoQ.hom.hom.app (op V.{u})
        ((toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u})
          (π_pre.app (op V.{u}) f0.{u}))) =
        (toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u})
          (π_pre.app (op V.{u}) f0.{u}) := by
      rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app]
      have hid : isoQ.hom.hom ≫ isoQ.inv.hom = 𝟙 _ := congrArg (fun m => m.hom) isoQ.hom_inv_id
      rw [hid]; rfl
    rw [← hinv, h0, map_zero]
  have heqSieve : Presheaf.equalizerSieve (F := cokernel alpha.{u}.hom)
      (π_pre.app (op V.{u}) f0.{u}) 0 ∈ nisnevichTopology Xnode.{u} V.{u} := by
    have : Presheaf.IsLocallyInjective (nisnevichTopology Xnode.{u})
        (toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)) :=
      ((nisnevichTopology Xnode.{u}).W_toSheafify _).isLocallyInjective
    refine (Presheaf.isLocallyInjective_iff_equalizerSieve_mem_imp (nisnevichTopology Xnode.{u})
        (toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom))).mp inferInstance _ _ ?_
    have htop : Presheaf.equalizerSieve
        ((toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u}) (π_pre.app (op V.{u}) f0.{u}))
        ((toSheafify (nisnevichTopology Xnode.{u}) (cokernel alpha.{u}.hom)).app (op V.{u}) 0) = ⊤ := by
      ext W g
      simp only [Presheaf.equalizerSieve, Sieve.top_apply, iff_true]
      rw [htoSh0, map_zero, map_zero, map_zero]
    exact htop.symm ▸ (nisnevichTopology Xnode.{u}).top_mem V.{u}
  -- Apply `heqSieve` at the closed point `vPlus ∈ V.left`!
  obtain ⟨W, h, hh_mem, s, hs⟩ := heqSieve vPlus.{u}
  let pt : Spec (V.{u}.left.residueField vPlus.{u}) :=
    (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum (V.{u}.left.residueField vPlus.{u}))
  let w : W.left := s.base pt
  have hhw : h.left.base w = vPlus.{u} := by
    have h1 := congrArg (fun m : Spec (V.{u}.left.residueField vPlus.{u}) ⟶ V.{u}.left => m.base pt) hs
    exact h1.trans (Scheme.fromSpecResidueField_apply vPlus.{u} pt)
  -- On `W`, `π_pre.app (op W) (JSheaf.map h.op f0) = 0`, so `JSheaf.map h.op f0 ∈ range (alpha.hom.app (op W))`!
  have hpre0 : π_pre.app (op W) (JSheaf.{u}.obj.map h.op f0.{u}) = 0 := by
    have h1 : (cokernel alpha.{u}.hom).map h.op (π_pre.app (op V.{u}) f0.{u}) = 0 := by
      simpa [Presheaf.equalizerSieve] using hh_mem
    have hnat := congrArg (fun m => m f0.{u}) (π_pre.naturality h.op)
    exact hnat.trans h1
  have hex_g : ∃ g : ZLoc.{u}.obj.obj (op W), alpha.{u}.hom.app (op W) g = JSheaf.{u}.obj.map h.op f0.{u} := by
    have hexact : (ShortComplex.mk (alpha.{u}.hom.app (op W)) (π_pre.app (op W))
        (by rw [← NatTrans.comp_app, cokernel.condition]; rfl)).Exact := by
      have hsc : (ShortComplex.mk alpha.{u}.hom π_pre (cokernel.condition alpha.{u}.hom)).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel alpha.{u}.hom)
      exact hsc.map ((evaluation Xnode.{u}.Etaleᵒᵖ AddCommGrpCat.{u + 1}).obj (op W))
    rw [ShortComplex.ab_exact_iff_function_exact] at hexact
    exact (hexact _).mp hpre0
  obtain ⟨g, hg⟩ := hex_g
  let gLC := ZEquiv W g
  -- Now `U_w := {y ∈ W | g y = g w}` is an open neighborhood of `w`, so `h.left '' U_w` is an open
  -- neighborhood of `vPlus` in `V`!
  let Uw : Set W.left := (fun y : W.left => gLC ⟨y, trivial⟩) ⁻¹' {gLC ⟨w, trivial⟩}
  have hUw_open : IsOpen Uw :=
    (gLC.isLocallyConstant.comp_continuous (Continuous.subtype_mk continuous_id _)).isOpen_fiber _
  have : Etale h.left := etale_left_of_hom h
  have himg_open : IsOpen (h.left.base '' Uw) := h.left.isOpenMap Uw hUw_open
  have hvPlus_mem : vPlus.{u} ∈ h.left.base '' Uw := ⟨w, rfl, hhw⟩
  -- Since `etaPlus ≤ vPlus` and `etaMinus ≤ vPlus`, both `etaPlus` and `etaMinus` belong to `h.left '' Uw`!
  have hetaP_mem : etaPlus.{u} ∈ h.left.base '' Uw := by
    have hcl : vPlus.{u} ∈ closure ({etaPlus.{u}} : Set V.{u}.left) :=
      (PrimeSpectrum.le_iff_mem_closure etaPlus.{u} vPlus.{u}).mp etaPlus_le_vPlus
    rw [mem_closure_iff] at hcl
    obtain ⟨y, hy1, hy2⟩ := hcl _ himg_open hvPlus_mem
    rw [Set.mem_singleton_iff] at hy2
    rwa [← hy2]
  have hetaM_mem : etaMinus.{u} ∈ h.left.base '' Uw := by
    have hcl : vPlus.{u} ∈ closure ({etaMinus.{u}} : Set V.{u}.left) :=
      (PrimeSpectrum.le_iff_mem_closure etaMinus.{u} vPlus.{u}).mp etaMinus_le_vPlus
    rw [mem_closure_iff] at hcl
    obtain ⟨y, hy1, hy2⟩ := hcl _ himg_open hvPlus_mem
    rw [Set.mem_singleton_iff] at hy2
    rwa [← hy2]
  obtain ⟨wP, hwP_Uw, hwP_eq⟩ := hetaP_mem
  obtain ⟨wM, hwM_Uw, hwM_eq⟩ := hetaM_mem
  have hwP_gen : W.hom.base wP ∈ genOpen.{u}.1 := by
    have hfl : h.left ≫ V.hom = W.hom := Over.w h.hom
    rw [← hfl]
    change V.hom.base (h.left.base wP) ∈ genOpen.{u}.1
    rw [hwP_eq]
    exact etaPlus_mem_genOpen.{u}
  have hwM_gen : W.hom.base wM ∈ genOpen.{u}.1 := by
    have hfl : h.left ≫ V.hom = W.hom := Over.w h.hom
    rw [← hfl]
    change V.hom.base (h.left.base wM) ∈ genOpen.{u}.1
    rw [hwM_eq]
    exact etaMinus_mem_genOpen.{u}
  have hvalP : gLC ⟨w, trivial⟩ = ULift.up 1 := by
    have h1 : gLC ⟨wP, trivial⟩ = gLC ⟨w, trivial⟩ := hwP_Uw
    have h2 : gLC ⟨wP, trivial⟩ = JEquiv W (JSheaf.{u}.obj.map h.op f0.{u}) ⟨wP, hwP_gen⟩ :=
      (JEquiv_apply_alpha W g ⟨wP, hwP_gen⟩).symm.trans
        (congrArg (fun f : JSheaf.{u}.obj.obj (op W) => JEquiv W f ⟨wP, hwP_gen⟩) hg)
    have h3 : JEquiv W (JSheaf.{u}.obj.map h.op f0.{u}) ⟨wP, hwP_gen⟩ = ULift.up 1 := by
      rw [JEquiv_map_f0]
      exact (congrArg f0LC.{u} (Subtype.ext hwP_eq)).trans f0_etaPlus
    exact h1.symm.trans (h2.trans h3)
  have hvalM : gLC ⟨w, trivial⟩ = ULift.up 0 := by
    have h1 : gLC ⟨wM, trivial⟩ = gLC ⟨w, trivial⟩ := hwM_Uw
    have h2 : gLC ⟨wM, trivial⟩ = JEquiv W (JSheaf.{u}.obj.map h.op f0.{u}) ⟨wM, hwM_gen⟩ :=
      (JEquiv_apply_alpha W g ⟨wM, hwM_gen⟩).symm.trans
        (congrArg (fun f : JSheaf.{u}.obj.obj (op W) => JEquiv W f ⟨wM, hwM_gen⟩) hg)
    have h3 : JEquiv W (JSheaf.{u}.obj.map h.op f0.{u}) ⟨wM, hwM_gen⟩ = ULift.up 0 := by
      rw [JEquiv_map_f0]
      exact (congrArg f0LC.{u} (Subtype.ext hwM_eq)).trans f0_etaMinus
    exact h1.symm.trans (h2.trans h3)
  have h10 : (ULift.up (1 : ℤ) : ULift.{u + 1} ℤ) = ULift.up 0 := hvalP.symm.trans hvalM
  have : (1 : ℤ) = 0 := congrArg ULift.down h10
  norm_num at this

lemma disproof_aux :
    ¬ (∀ (A : Type u) [CommRing A] [IsNoetherianRing A] [IsLocalRing A], ringKrullDim A = 1 →
      ∀ n : ℕ, Subsingleton (KCohomology (Spec (CommRingCat.of A)) n 1)) := by
  intro hmain
  have hK0 : Subsingleton (KCohomology (Spec (CommRingCat.of A.{u})) 0 1) :=
    hmain A.{u} ringKrullDim_A.{u} 0
  let : HasExt.{u + 2} (Sheaf (nisnevichTopology Xnode.{u}) AddCommGrpCat.{u + 1}) :=
    HasExt.standard _
  apply not_subsingleton_H1_ZLoc.{u}
  refine ⟨fun x y => ?_⟩
  let inv := CategoryTheory.inv constToZLoc.{u}
  have hxy : Sheaf.H.map phi.{u} 1 (Sheaf.H.map inv 1 x) =
      Sheaf.H.map phi.{u} 1 (Sheaf.H.map inv 1 y) :=
    hK0.elim _ _
  have h2 := congrArg (Sheaf.H.map psi.{u} 1) hxy
  simp only [← Sheaf.H.map_comp_apply, Category.assoc,
    phi_comp_psi, inv, CategoryTheory.IsIso.inv_hom_id, Sheaf.H.map_id_apply] at h2
  exact h2

end

end OMA.P_mo_86388

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_86388.main) :=
  OMA.P_mo_86388.disproof_aux
