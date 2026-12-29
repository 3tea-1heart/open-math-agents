import OMAStatements.S_wp_monomial_conjecture_on_noetherian_local_rings
import Mathlib

-- 改编自 lefttosolve2/open-math-agents (Apache-2.0)
-- reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R2.lean

/-!
# Noether 局部环的单项式猜想

先映入同维完备局部整环。维数至多一时直接用环本身。
H1、H2、H3 分别处理正特征、等特征零和混合特征，H4 用完备化把
一组正则参数推广到所有参数系。最后逐个参数消幂。若单项式落入指定理想，
参数理想便会生成整个模，与正则序列的定义矛盾。

完备化与低维引理亦改编自 lefttosolve2/open-math-agents 的
SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H1.R1。
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
-/

namespace OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4

open IsLocalRing Module
open scoped Pointwise

universe u

def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (p : ℕ),
    p.Prime → CharP B p → (2 : WithBot ℕ∞) ≤ ringKrullDim B →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs

def H2 : Prop :=
  (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    ((x.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList x).radical = maximalIdeal B) →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs) →
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B],
    CharZero B → CharZero (ResidueField B) → (2 : WithBot ℕ∞) ≤ ringKrullDim B →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs

def H3 : Prop :=
  (∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    ((x.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList x).radical = maximalIdeal B) →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs) →
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (p m : ℕ) [Fact p.Prime],
    1 ≤ m → CharZero B → CharP (ResidueField B) p →
    ringKrullDim B = ((m + 1 : ℕ) : WithBot ℕ∞) →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs

def H4 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    ((x.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList x).radical = maximalIdeal B) →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs

section Cancellation

open IsLocalRing RingTheory.Sequence
open scoped Pointwise

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma cancelPower (N : Submodule R M) (a : R) (t : ℕ)
    (reg : IsSMulRegular (M ⧸ N) a) (m : M)
    (h : a ^ t • m ∈ a ^ (t + 1) • (⊤ : Submodule R M) ⊔ N) :
    m ∈ a • (⊤ : Submodule R M) ⊔ N := by
  obtain ⟨v, hv, w, hw, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨u, hu, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hv
  refine Submodule.mem_sup.mpr ⟨a • u, Submodule.smul_mem_pointwise_smul _ _ _ hu,
    m - a • u, ?_, add_sub_cancel _ _⟩
  apply (isSMulRegular_quotient_iff_mem_of_smul_mem N _).mp (reg.pow t)
  rw [smul_sub, ← mul_smul, ← pow_succ, ← he, add_sub_cancel_left]
  exact hw

private lemma radicalPowers (xs : List R) (t : ℕ) :
    (Ideal.ofList (xs.map fun x => x ^ (t + 1))).radical = (Ideal.ofList xs).radical := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons, Ideal.ofList_cons, Ideal.ofList_cons, Ideal.radical_sup,
      ← Ideal.span_singleton_pow, Ideal.radical_pow _ (Nat.succ_ne_zero t), ih,
      ← Ideal.radical_sup]

variable [IsLocalRing R]

-- ys 收集已经消去幂次的参数，每一步把当前参数移到末位。
private lemma cancelList (cm : ∀ rs : List R,
        ((rs.length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList rs).radical = maximalIdeal R) →
        RingTheory.Sequence.IsRegular M rs)
    (xs ys : List R) (params : (((xs ++ ys).length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList (xs ++ ys)).radical = maximalIdeal R)) (t : ℕ) (m : M)
    (h : xs.prod ^ t • m ∈
      Ideal.ofList ((xs.map fun x => x ^ (t + 1)) ++ ys) • (⊤ : Submodule R M)) :
    m ∈ Ideal.ofList (xs ++ ys) • (⊤ : Submodule R M) := by
  induction xs generalizing ys with
  | nil => simpa using h
  | cons a xs ih =>
    let zs := (xs.map fun x => x ^ (t + 1)) ++ ys
    have p : (((zs ++ [a]).length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList (zs ++ [a])).radical = maximalIdeal R) := by
      constructor
      · rw [← params.1]
        simp only [zs, List.length_append, List.length_map, List.length_cons, List.length_nil]
        congr 1
        omega
      · rw [← params.2, Ideal.ofList_append, Ideal.ofList_singleton, sup_comm,
          List.cons_append, Ideal.ofList_cons, Ideal.radical_sup]
        unfold zs
        rw [Ideal.ofList_append, Ideal.radical_sup (Ideal.ofList (xs.map _)),
          radicalPowers, ← Ideal.radical_sup (Ideal.ofList xs), ← Ideal.ofList_append, ← Ideal.radical_sup]
    have reg := (isWeaklyRegular_singleton_iff _ a).mp
      ((isWeaklyRegular_append_iff M zs [a]).mp (cm _ p).toIsWeaklyRegular).2
    have eq : Ideal.ofList ((a :: xs) ++ ys) = Ideal.ofList (xs ++ (a :: ys)) := by
      simp only [Ideal.ofList_append, Ideal.ofList_cons]
      ac_rfl
    have q : (((xs ++ (a :: ys)).length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList (xs ++ (a :: ys))).radical = maximalIdeal R) :=
      ⟨by
        rw [← params.1]
        simp only [List.length_append, List.length_cons]
        congr 1
        omega,
        eq ▸ params.2⟩
    rw [eq]
    apply ih (a :: ys) q
    rw [List.prod_cons, mul_pow, mul_smul, List.map_cons, List.cons_append,
      Ideal.ofList_cons_smul] at h
    have h' := cancelPower _ a t reg (xs.prod ^ t • m) h
    rw [← Ideal.ofList_cons_smul] at h'
    have e : Ideal.ofList (a :: zs) =
        Ideal.ofList ((xs.map fun x => x ^ (t + 1)) ++ (a :: ys)) := by
      simp only [zs, Ideal.ofList_append, Ideal.ofList_cons]
      ac_rfl
    rwa [e] at h'

omit [IsLocalRing R] in
private lemma ofListOfFn {d : ℕ} (x : Fin d → R) :
    Ideal.ofList (List.ofFn x) = Ideal.span (Set.range x) :=
  congrArg Ideal.span (Set.ext (List.mem_ofFn' x))

theorem ofBalanced (cm : ∀ rs : List R,
        ((rs.length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList rs).radical = maximalIdeal R) →
        RingTheory.Sequence.IsRegular M rs) (d : ℕ)
    (hd : ringKrullDim R = d) (x : Fin d → R)
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal R) (t : ℕ) :
    (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1)) := by
  intro h
  have p : (((List.ofFn x ++ []).length : WithBot ℕ∞) = ringKrullDim R ∧ (Ideal.ofList (List.ofFn x ++ [])).radical = maximalIdeal R) := by
    rw [List.append_nil]
    exact ⟨by rw [List.length_ofFn, hd], by rw [ofListOfFn, hx]⟩
  apply (cm _ p).top_ne_smul
  refine le_antisymm (fun m _ => cancelList cm _ _ p t m ?_) le_top
  rw [List.append_nil, ← List.ofFn_comp', ofListOfFn, Fin.prod_ofFn]
  exact Submodule.smul_mem_smul h Submodule.mem_top


end Cancellation

private lemma exists_balanced_of_domain_dim_le_one
    (D : Type u) [CommRing D] [IsLocalRing D] [IsNoetherianRing D] [IsDomain D]
    (hdim : ringKrullDim D ≤ 1) :
    ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module D W), maximalIdeal D • (⊤ : Submodule D W) ≠ ⊤ ∧
      ∀ rs : List D,
        ((rs.length : WithBot ℕ∞) = ringKrullDim D ∧ (Ideal.ofList rs).radical = maximalIdeal D) →
        RingTheory.Sequence.IsRegular W rs := by
  refine ⟨D, inferInstance, inferInstance, ?_, ?_⟩
  · intro htop
    have h1 : (1 : D) ∈ maximalIdeal D • (⊤ : Submodule D D) := by rw [htop]; trivial
    have hle : maximalIdeal D • (⊤ : Submodule D D) ≤ maximalIdeal D := by
      rw [Submodule.smul_le]
      intro r hr x _
      exact Ideal.mul_mem_right x (maximalIdeal D) hr
    exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top
      (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
  · intro rs hrs
    have hlen : rs.length ≤ 1 := by
      have h1 : ((rs.length : ℕ) : WithBot ℕ∞) ≤ 1 := hrs.1.le.trans hdim
      have h2 : ((rs.length : ℕ) : ℕ∞) ≤ ((1 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp h1
      exact ENat.natCast_le_natCast.mp h2
    cases rs with
    | nil => exact RingTheory.Sequence.IsRegular.nil D D
    | cons x tl =>
      cases tl with
      | nil =>
        have hxne : x ≠ 0 := by
          intro hx0
          have hrad : (Ideal.ofList [x]).radical = ⊥ := by
            rw [hx0, Ideal.ofList_singleton, Ideal.span_singleton_eq_bot.mpr rfl]
            ext a
            simp only [Ideal.mem_radical_iff, Ideal.mem_bot]
            exact ⟨fun ⟨n, hn⟩ => eq_zero_of_pow_eq_zero hn, fun ha => ⟨1, by simp [ha]⟩⟩
          have hmax0 : maximalIdeal D = ⊥ := hrs.2.symm.trans hrad
          have hdim0 : ringKrullDim D ≤ 0 := by
            rw [ringKrullDim, Order.krullDim_eq_iSup_length]
            apply WithBot.coe_le_coe.mpr
            apply iSup_le
            intro l
            cases hll : l.length with
            | zero => exact le_rfl
            | succ m =>
              exfalso
              have hlt : (l ⟨0, by omega⟩).asIdeal < (l ⟨1, by omega⟩).asIdeal :=
                l.strictMono (by show (⟨0, _⟩ : Fin (l.length + 1)) < ⟨1, _⟩; exact Nat.zero_lt_one)
              have h1 : (l ⟨1, by omega⟩).asIdeal ≤ ⊥ :=
                hmax0 ▸ IsLocalRing.le_maximalIdeal (l ⟨1, by omega⟩).isPrime.ne_top
              exact not_lt_of_ge (h1.trans bot_le) (lt_of_le_of_lt bot_le hlt)
          have hbad : ((1 : ℕ) : WithBot ℕ∞) ≤ 0 := by
            have heq : (([x] : List D).length : WithBot ℕ∞) = ringKrullDim D := hrs.1
            simpa using heq.le.trans hdim0
          have hbad' : ((1 : ℕ) : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) := WithBot.coe_le_coe.mp hbad
          exact absurd (ENat.natCast_le_natCast.mp hbad') (by omega)
        refine ⟨⟨fun i hi => ?_⟩, ?_⟩
        · have hi0 : i = 0 := by simp at hi; omega
          subst hi0
          have hbot : (Ideal.ofList (List.take 0 [x]) • (⊤ : Submodule D D)) = ⊥ := by
            simp
          let e : (D ⧸ (Ideal.ofList (List.take 0 [x]) • (⊤ : Submodule D D))) ≃ₗ[D] D :=
            Submodule.quotEquivOfEqBot _ hbot
          have hregx : IsSMulRegular D x := fun a b hab => mul_left_cancel₀ hxne hab
          exact (e.symm.isSMulRegular_congr x).mp hregx
        · intro htop
          have h1 : (1 : D) ∈ Ideal.ofList [x] • (⊤ : Submodule D D) := by
            rw [← htop]; trivial
          have hle : Ideal.ofList [x] • (⊤ : Submodule D D) ≤ maximalIdeal D := by
            rw [Submodule.smul_le]
            intro r hr y _
            have hrm : r ∈ maximalIdeal D := hrs.2 ▸ Ideal.le_radical hr
            exact Ideal.mul_mem_right y (maximalIdeal D) hrm
          exact (IsLocalRing.maximalIdeal.isMaximal D).ne_top
            (Ideal.eq_top_of_isUnit_mem _ (hle h1) isUnit_one)
      | cons y tl' =>
        simp at hlen

-- reductions/SmallCohenMacaulayModules.exists_isBalancedBigCohenMacaulay.R1.H1.R1.lean
private lemma exists_homogeneous_aeval {R : Type*} [CommRing R]
    (s : Finset R) {I : Ideal R} (hI : Ideal.span (s : Set R) = I) :
    ∀ (n : ℕ) {a : R}, a ∈ I ^ n →
      ∃ P : MvPolynomial s R,
        (∀ m : s →₀ ℕ, MvPolynomial.coeff m P ≠ 0 → Finsupp.degree m = n) ∧
        MvPolynomial.aeval (Subtype.val : s → R) P = a := by
  classical
  intro n
  induction n with
  | zero =>
    intro a _
    refine ⟨MvPolynomial.C a, ?_, by simp⟩
    intro m hm
    have hm0 : m = 0 := by
      by_contra hne
      apply hm
      rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)]
    subst hm0
    simp
  | succ n ih =>
    intro a ha
    rw [pow_succ] at ha
    let S : Submodule R R :=
      { carrier := {x : R | ∃ P : MvPolynomial s R,
          (∀ m : s →₀ ℕ, MvPolynomial.coeff m P ≠ 0 → Finsupp.degree m = n + 1) ∧
          MvPolynomial.aeval (Subtype.val : s → R) P = x}
        add_mem' := by
          rintro x y ⟨Px, hPx, rfl⟩ ⟨Py, hPy, rfl⟩
          refine ⟨Px + Py, ?_, map_add _ _ _⟩
          intro m hm
          rw [MvPolynomial.coeff_add] at hm
          by_cases hx : MvPolynomial.coeff m Px = 0
          · rw [hx, zero_add] at hm
            exact hPy m hm
          · exact hPx m hx
        zero_mem' := ⟨0, fun m hm => absurd (by simp) hm, map_zero _⟩
        smul_mem' := by
          rintro r x ⟨Px, hPx, rfl⟩
          refine ⟨MvPolynomial.C r * Px, ?_, by simp [smul_eq_mul]⟩
          intro m hm
          rw [MvPolynomial.coeff_C_mul] at hm
          exact hPx m (right_ne_zero_of_mul hm) }
    change a ∈ S
    refine Submodule.mul_induction_on ha ?_ (fun _ _ hx hy => S.add_mem hx hy)
    intro x hx y hy
    obtain ⟨Px, hPx, rfl⟩ := ih hx
    rw [← hI] at hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro b hb
      refine ⟨Px * MvPolynomial.X ⟨b, hb⟩, ?_, by simp⟩
      intro m hm
      rw [MvPolynomial.coeff_mul_X'] at hm
      split_ifs at hm with hle
      · have hdeg := hPx (m - Finsupp.single ⟨b, hb⟩ 1) hm
        have hle' : Finsupp.single ⟨b, hb⟩ 1 ≤ m :=
          Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hle))
        have hadd : (m - Finsupp.single ⟨b, hb⟩ 1) + Finsupp.single ⟨b, hb⟩ 1 = m :=
          tsub_add_cancel_of_le hle'
        rw [← hadd, map_add, hdeg, Finsupp.degree_single]
      · exact absurd rfl hm
    · rw [mul_zero]; exact S.zero_mem
    · intro u v _ _ hu hv; rw [mul_add]; exact S.add_mem hu hv
    · intro r u _ hu; rw [smul_eq_mul, mul_left_comm]; exact S.smul_mem r hu

private lemma isNoetherianRing_adicCompletion (R : Type*) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) : IsNoetherianRing (AdicCompletion I R) := by
  classical
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  let e : MvPolynomial s R →ₐ[R] R := MvPolynomial.aeval (Subtype.val : s → R)
  have hJ_le : MvPolynomial.idealOfVars s R ≤ I.comap e.toRingHom := by
    rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    change e (MvPolynomial.X i) ∈ I
    rw [← hs]
    exact Ideal.subset_span (by simp [e])
  have hJ_pow : ∀ n : ℕ, MvPolynomial.idealOfVars s R ^ n ≤ (I ^ n).comap e.toRingHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, ← Ideal.map_le_iff_le_comap, Ideal.map_mul]
      exact Ideal.mul_mono (Ideal.map_le_iff_le_comap.mpr ih) (Ideal.map_le_iff_le_comap.mpr hJ_le)
  let q : ∀ n : ℕ, MvPolynomial s R ⧸ MvPolynomial.idealOfVars s R ^ n →+* R ⧸ I ^ n :=
    fun n => Ideal.quotientMap (I ^ n) e.toRingHom (hJ_pow n)
  let f : ∀ n : ℕ, MvPowerSeries s R →+* R ⧸ I ^ n :=
    fun n => (q n).comp (MvPowerSeries.truncTotalAlgHom s R n).toRingHom
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow I hle).comp (f n) = f m := by
    intro m n hle
    ext p
    change Ideal.Quotient.mk (I ^ m) (e (p.truncTotal n)) =
      Ideal.Quotient.mk (I ^ m) (e (p.truncTotal m))
    rw [Ideal.Quotient.eq, ← map_sub]
    exact hJ_pow m (MvPowerSeries.truncTotal_sub_truncTotal_mem_pow_idealOfVars hle le_rfl p)
  let Φ : MvPowerSeries s R →+* AdicCompletion I R := AdicCompletion.liftRingHom I f hf
  have hΦ_surj : Function.Surjective Φ := by
    intro x
    let y : ℕ → R := fun k => match k with
      | 0 => 0
      | k + 1 => Quotient.out (AdicCompletion.evalₐ I (k + 1) x)
    have hy_mk : ∀ k : ℕ, Ideal.Quotient.mk (I ^ k) (y k) = AdicCompletion.evalₐ I k x := by
      intro k
      cases k with
      | zero =>
        have hsub : Subsingleton (R ⧸ I ^ 0) :=
          Ideal.Quotient.subsingleton_iff.mpr (by simp)
        exact Subsingleton.elim _ _
      | succ k =>
        exact Quotient.out_eq (AdicCompletion.evalₐ I (k + 1) x)
    have hy_diff : ∀ k : ℕ, y (k + 1) - y k ∈ I ^ k := by
      intro k
      rw [← Ideal.Quotient.eq, hy_mk k]
      have hcompat :
          Ideal.Quotient.factorPow I (Nat.le_succ k) (AdicCompletion.evalₐ I (k + 1) x) =
            AdicCompletion.evalₐ I k x := by
        obtain ⟨r, hr⟩ := Submodule.Quotient.mk_surjective _ (x.val (k + 1))
        have hr' : x.val k = Submodule.Quotient.mk r := by
          rw [← x.property (Nat.le_succ k), ← hr]
          rfl
        have h1 : AdicCompletion.evalₐ I (k + 1) x = Ideal.Quotient.mk (I ^ (k + 1)) r := by
          rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _))]
          change Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val (k + 1)) = _
          rw [← hr]
          rfl
        have h2 : AdicCompletion.evalₐ I k x = Ideal.Quotient.mk (I ^ k) r := by
          rw [← AdicCompletion.factor_eval_eq_evalₐ I x (le_of_eq (Ideal.mul_top _))]
          change Ideal.Quotient.factor (le_of_eq (Ideal.mul_top _)) (x.val k) = _
          rw [hr']
          rfl
        rw [h1, h2]
        rfl
      rw [← hcompat, ← hy_mk (k + 1)]
      rfl
    have hP_ex : ∀ k : ℕ, ∃ P : MvPolynomial s R,
        (∀ m : s →₀ ℕ, MvPolynomial.coeff m P ≠ 0 → Finsupp.degree m = k) ∧
        e P = y (k + 1) - y k :=
      fun k => exists_homogeneous_aeval s hs k (hy_diff k)
    let P : ℕ → MvPolynomial s R := fun k => (hP_ex k).choose
    have hP_deg : ∀ (k : ℕ) (m : s →₀ ℕ), MvPolynomial.coeff m (P k) ≠ 0 → Finsupp.degree m = k :=
      fun k => (hP_ex k).choose_spec.1
    have hP_eval : ∀ k : ℕ, e (P k) = y (k + 1) - y k :=
      fun k => (hP_ex k).choose_spec.2
    let p : MvPowerSeries s R := fun m => MvPolynomial.coeff m (P (Finsupp.degree m))
    refine ⟨p, AdicCompletion.ext_evalₐ fun n => ?_⟩
    rw [AdicCompletion.evalₐ_liftRingHom]
    change Ideal.Quotient.mk (I ^ n) (e (p.truncTotal n)) = AdicCompletion.evalₐ I n x
    have htrunc : p.truncTotal n = ∑ k ∈ Finset.range n, P k := by
      ext m
      rw [MvPolynomial.coeff_sum]
      by_cases hm : Finsupp.degree m < n
      · rw [MvPowerSeries.coeff_truncTotal p hm]
        rw [Finset.sum_eq_single (Finsupp.degree m)]
        · rfl
        · intro k _ hk
          by_contra hne
          exact hk (hP_deg k m hne).symm
        · intro hnot
          exact absurd (Finset.mem_range.mpr hm) hnot
      · have hzero : MvPolynomial.coeff m (p.truncTotal n) = 0 :=
          MvPowerSeries.coeff_truncTotal_eq_zero p (not_lt.mp hm)
        rw [hzero]
        symm
        refine Finset.sum_eq_zero fun k hk => ?_
        by_contra hne
        have hdeg := hP_deg k m hne
        exact hm (hdeg ▸ Finset.mem_range.mp hk)
    rw [htrunc, map_sum]
    have htel : ∑ k ∈ Finset.range n, e (P k) = y n := by
      have hsum : ∑ k ∈ Finset.range n, e (P k) = ∑ k ∈ Finset.range n, (y (k + 1) - y k) :=
        Finset.sum_congr rfl fun k _ => hP_eval k
      rw [hsum, Finset.sum_range_sub y n]
      simp [y]
    rw [htel, hy_mk n]
  exact isNoetherianRing_of_surjective (MvPowerSeries s R) (AdicCompletion I R) Φ hΦ_surj

/- Section 2: Krull dimension preservation under completion and minimal prime quotient -/

private lemma ringKrullDim_eq_nat_of_local_noetherian
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ d : ℕ, ringKrullDim R = (d : WithBot ℕ∞) := by
  have hnbot : ringKrullDim R ≠ ⊥ := ringKrullDim_ne_bot
  have hntop : ringKrullDim R ≠ ⊤ := ringKrullDim_ne_top
  cases h : ringKrullDim R with
  | bot => exact absurd h hnbot
  | coe x =>
    cases x with
    | top => exact absurd h hntop
    | coe d => exact ⟨d, rfl⟩

private lemma exists_ltSeries_of_krullDim_eq_nat
    {α : Type*} [Preorder α] {n : ℕ} (h : Order.krullDim α = (n : WithBot ℕ∞)) :
    ∃ l : LTSeries α, l.length = n := by
  have hne : Nonempty α := by
    by_contra hmt
    rw [not_nonempty_iff] at hmt
    rw [Order.krullDim_eq_bot] at h
    exact WithBot.bot_ne_coe h
  rw [Order.krullDim_eq_iSup_length] at h
  have h' : (⨆ l : LTSeries α, (l.length : ℕ∞)) = (n : ℕ∞) := WithBot.coe_injective h
  by_contra hno
  have hle : ∀ l : LTSeries α, l.length < n := by
    intro l
    have h1 : (l.length : ℕ∞) ≤ (n : ℕ∞) :=
      h' ▸ le_iSup (fun p : LTSeries α => (p.length : ℕ∞)) l
    have h2 : l.length ≤ n := Nat.cast_le.mp h1
    exact lt_of_le_of_ne h2 (fun heq => hno ⟨l, heq⟩)
  cases n with
  | zero =>
    obtain ⟨a⟩ := hne
    exact Nat.not_lt_zero _ (hle (RelSeries.singleton _ a))
  | succ m =>
    have hsup : (⨆ l : LTSeries α, (l.length : ℕ∞)) ≤ (m : ℕ∞) :=
      iSup_le fun l => Nat.cast_le.mpr (Nat.lt_succ_iff.mp (hle l))
    rw [h'] at hsup
    exact Nat.not_succ_le_self m (Nat.cast_le.mp hsup)

private lemma ringKrullDim_adicCompletion_eq (A : Type*) [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] :
    ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim A := by
  classical
  let Â := AdicCompletion (maximalIdeal A) A
  have : IsNoetherianRing Â := isNoetherianRing_adicCompletion A (maximalIdeal A)
  have : Algebra.HasGoingDown A Â := Algebra.HasGoingDown.of_flat
  let ι : A →+* Â := algebraMap A Â
  obtain ⟨d, hd⟩ := ringKrullDim_eq_nat_of_local_noetherian A
  apply le_antisymm
  · rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Â),
      ← IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)]
    apply WithBot.coe_le_coe.mpr
    obtain ⟨s, hs_min, hs_card⟩ :=
      Ideal.exists_finset_card_eq_height_of_isNoetherianRing (maximalIdeal A)
    have hrad : (Ideal.span (s : Set A)).radical = maximalIdeal A := by
      apply le_antisymm
      · exact (Ideal.radical_mono hs_min.1.2).trans (IsLocalRing.maximalIdeal.isMaximal A).isPrime.radical.le
      · rw [Ideal.radical_eq_sInf]
        refine le_sInf fun P hP => ?_
        have : P.IsPrime := hP.2
        obtain ⟨Q, hQmin, hQP⟩ := Ideal.exists_minimalPrimes_le hP.1
        have hQmax : Q ≤ maximalIdeal A := IsLocalRing.le_maximalIdeal hQmin.1.1.ne_top
        have hQeq : Q = maximalIdeal A := by
          have := hs_min.2 ⟨hQmin.1.1, hQmin.1.2⟩ hQmax
          exact le_antisymm hQmax this
        exact hQeq ▸ hQP
    let s' : Finset Â := s.image ι
    have hrad' : (Ideal.span (s' : Set Â)).radical = maximalIdeal Â := by
      have hmap_span : Ideal.span (s' : Set Â) = (Ideal.span (s : Set A)).map ι := by
        rw [Ideal.map_span, Finset.coe_image]
      apply le_antisymm
      · rw [hmap_span]
        have hle : (Ideal.span (s : Set A)).map ι ≤ maximalIdeal Â := by
          rw [AdicCompletion.maximalIdeal_eq_map]
          exact Ideal.map_mono hs_min.1.2
        exact (Ideal.radical_mono hle).trans (IsLocalRing.maximalIdeal.isMaximal Â).isPrime.radical.le
      · rw [AdicCompletion.maximalIdeal_eq_map, Ideal.map_le_iff_le_comap]
        intro a ha
        rw [← hrad, Ideal.mem_radical_iff] at ha
        obtain ⟨n, hn⟩ := ha
        rw [Ideal.mem_comap, Ideal.mem_radical_iff, hmap_span]
        refine ⟨n, ?_⟩
        rw [← map_pow]
        exact Ideal.mem_map_of_mem ι hn
    have hmin' : maximalIdeal Â ∈ (Ideal.span (s' : Set Â)).minimalPrimes := by
      refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal Â).isPrime, ?_⟩, ?_⟩
      · exact hrad' ▸ Ideal.le_radical
      · intro Q hQ _
        have hQrad : (Ideal.span (s' : Set Â)).radical ≤ Q :=
          hQ.1.radical_le_iff.mpr hQ.2
        exact hrad' ▸ hQrad
    calc (maximalIdeal Â).height
        ≤ s'.card := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hmin'
      _ ≤ s.card := Nat.cast_le.mpr Finset.card_image_le
      _ = (maximalIdeal A).height := hs_card
  · rw [hd]
    obtain ⟨l, hl⟩ := exists_ltSeries_of_krullDim_eq_nat hd
    have hlast : (l (Fin.last l.length)).asIdeal = maximalIdeal A := by
      have hle : (l (Fin.last l.length)).asIdeal ≤ maximalIdeal A :=
        IsLocalRing.le_maximalIdeal (l (Fin.last l.length)).isPrime.ne_top
      by_contra hne
      have hlt : (l (Fin.last l.length)) <
          ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ :=
        lt_of_le_of_ne hle (fun h => hne (congrArg PrimeSpectrum.asIdeal h))
      let l' : LTSeries (PrimeSpectrum A) :=
        l.snoc ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩ hlt
      have hlen : (l'.length : WithBot ℕ∞) ≤ ringKrullDim A := by
        rw [ringKrullDim, Order.krullDim_eq_iSup_length]
        exact WithBot.coe_le_coe.mpr (le_iSup (fun p : LTSeries (PrimeSpectrum A) => (p.length : ℕ∞)) l')
      rw [hd] at hlen
      have hnat : l'.length ≤ d := Nat.cast_le.mp (WithBot.coe_le_coe.mp hlen)
      have hlen_eq : l'.length = l.length + 1 := RelSeries.snoc_length l _ hlt
      omega
    have hlift : ∀ (k : ℕ) (hk : k ≤ l.length),
        ∃ f : (i : Fin (k + 1)) → PrimeSpectrum Â,
          (∀ i : Fin k, f i.castSucc < f i.succ) ∧
          ∀ i : Fin (k + 1), (f i).asIdeal.comap ι =
            (l ⟨l.length - k + i.1, by have := i.2; omega⟩).asIdeal := by
      intro k hk
      induction k with
      | zero =>
        refine ⟨fun _ => ⟨maximalIdeal Â, (IsLocalRing.maximalIdeal.isMaximal Â).isPrime⟩,
          fun i => Fin.elim0 i, ?_⟩
        intro i
        have hidx : (⟨l.length - 0 + i.1, by have := i.2; omega⟩ : Fin (l.length + 1)) =
            Fin.last l.length := by
          ext; simp
        rw [hidx, hlast]
        exact IsLocalRing.maximalIdeal_comap ι
      | succ k ih =>
        obtain ⟨f, hstrict, hover⟩ := ih (Nat.le_of_succ_le hk)
        let Q0 : Ideal Â := (f 0).asIdeal
        have : Q0.IsPrime := (f 0).isPrime
        have hQ0_under : Q0.under A = (l ⟨l.length - k, by omega⟩).asIdeal := hover 0
        have hlt_p : (l ⟨l.length - (k + 1), by omega⟩).asIdeal < Q0.under A := by
          rw [hQ0_under]
          exact l.strictMono (show (⟨l.length - (k + 1), by omega⟩ : Fin (l.length + 1)) <
            ⟨l.length - k, by omega⟩ by simp [Fin.lt_def]; omega)
        obtain ⟨Qprev, hQprev_le, hQprev_prime, hQprev_over⟩ :=
          Algebra.HasGoingDown.exists_ideal_le_liesOver_of_lt
            (p := (l ⟨l.length - (k + 1), by omega⟩).asIdeal) (Q := Q0) hlt_p
        have hQprev_lt : Qprev < Q0 := by
          refine lt_of_le_of_ne hQprev_le fun heq => ne_of_lt hlt_p ?_
          have h1 : Qprev.comap ι = (l ⟨l.length - (k + 1), by omega⟩).asIdeal :=
            hQprev_over.over.symm
          change (l ⟨l.length - (k + 1), by omega⟩).asIdeal = Q0.comap ι
          rw [← h1, heq]
        refine ⟨Fin.cons ⟨Qprev, hQprev_prime⟩ f, ?_, ?_⟩
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hQprev_lt
          · intro j
            exact hstrict j
        · intro i
          refine Fin.cases ?_ ?_ i
          · exact hQprev_over.over.symm
          · intro j
            have hidx : (⟨l.length - (k + 1) + j.succ.1, by have := j.2; omega⟩ :
                Fin (l.length + 1)) = ⟨l.length - k + j.1, by have := j.2; omega⟩ := by
              ext; simp; omega
            rw [Fin.cons_succ, hover j, hidx]
    obtain ⟨f, hstrict, _⟩ := hlift l.length le_rfl
    let l' : LTSeries (PrimeSpectrum Â) :=
      { length := l.length
        toFun := f
        step := hstrict }
    rw [ringKrullDim, Order.krullDim_eq_iSup_length]
    apply WithBot.coe_le_coe.mpr
    calc (d : ℕ∞) = (l'.length : ℕ∞) := by simp [l', hl]
      _ ≤ ⨆ p : LTSeries (PrimeSpectrum Â), (p.length : ℕ∞) :=
          le_iSup (fun p : LTSeries (PrimeSpectrum Â) => (p.length : ℕ∞)) l'

private lemma exists_prime_quotient_same_dim
    (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    ∃ (P : Ideal R) (_ : P.IsPrime), ringKrullDim (R ⧸ P) = ringKrullDim R := by
  obtain ⟨d, hd⟩ := ringKrullDim_eq_nat_of_local_noetherian R
  obtain ⟨l, hl⟩ := exists_ltSeries_of_krullDim_eq_nat hd
  let P : Ideal R := (l 0).asIdeal
  have hP : P.IsPrime := (l 0).isPrime
  refine ⟨P, hP, le_antisymm (ringKrullDim_quotient_le P) ?_⟩
  let q : R →+* R ⧸ P := Ideal.Quotient.mk P
  have hker : RingHom.ker q = P := Ideal.mk_ker
  have hge : ∀ i : Fin (l.length + 1), P ≤ (l i).asIdeal := fun i =>
    l.monotone (Fin.zero_le i)
  let lQ : LTSeries (PrimeSpectrum (R ⧸ P)) :=
    { length := l.length
      toFun := fun i =>
        ⟨(l i).asIdeal.map q,
          Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rw [hker]; exact hge i)⟩
      step := fun i => by
        change (l i.castSucc).asIdeal.map q < (l i.succ).asIdeal.map q
        have hlt : (l i.castSucc).asIdeal < (l i.succ).asIdeal := l.step i
        refine lt_of_le_of_ne (Ideal.map_mono (le_of_lt hlt)) fun heq => ne_of_lt hlt ?_
        have h1 : ((l i.castSucc).asIdeal.map q).comap q = (l i.castSucc).asIdeal := by
          rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            hker, sup_eq_left.mpr (hge i.castSucc)]
        have h2 : ((l i.succ).asIdeal.map q).comap q = (l i.succ).asIdeal := by
          rw [Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
            hker, sup_eq_left.mpr (hge i.succ)]
        rw [← h1, ← h2, heq] }
  rw [hd, ringKrullDim, Order.krullDim_eq_iSup_length]
  apply WithBot.coe_le_coe.mpr
  calc (d : ℕ∞) = (lQ.length : ℕ∞) := by simp [lQ, hl]
    _ ≤ ⨆ p : LTSeries (PrimeSpectrum (R ⧸ P)), (p.length : ℕ∞) :=
        le_iSup (fun p : LTSeries (PrimeSpectrum (R ⧸ P)) => (p.length : ℕ∞)) lQ

/- Section 3: Completeness of quotients and local homomorphism pullback -/

private lemma maximalIdeal_quotient_eq_map (R : Type*) [CommRing R] [IsLocalRing R]
    (P : Ideal R) [P.IsPrime] [IsLocalRing (R ⧸ P)] :
    maximalIdeal (R ⧸ P) = (maximalIdeal R).map (Ideal.Quotient.mk P) := by
  have hle : RingHom.ker (Ideal.Quotient.mk P) ≤ maximalIdeal R := by
    rw [Ideal.mk_ker]
    exact IsLocalRing.le_maximalIdeal Ideal.IsPrime.ne_top'
  have hmax : ((maximalIdeal R).map (Ideal.Quotient.mk P)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hle
  exact (IsLocalRing.eq_maximalIdeal hmax).symm

private lemma isAdicComplete_quotient (R : Type*) [CommRing R] [IsNoetherianRing R]
    [IsLocalRing R] [IsAdicComplete (maximalIdeal R) R]
    (P : Ideal R) [P.IsPrime] [IsLocalRing (R ⧸ P)] :
    IsAdicComplete (maximalIdeal (R ⧸ P)) (R ⧸ P) := by
  have hmax : maximalIdeal (R ⧸ P) = (maximalIdeal R).map (algebraMap R (R ⧸ P)) :=
    maximalIdeal_quotient_eq_map R P
  rw [hmax, IsAdicComplete.map_algebraMap_iff, ← AdicCompletion.of_bijective_iff]
  refine ⟨?_, ?_⟩
  · rw [AdicCompletion.of_injective_iff]
    have hH : IsHausdorff (maximalIdeal (R ⧸ P)) (R ⧸ P) := inferInstance
    rw [hmax, IsHausdorff.map_algebraMap_iff] at hH
    exact hH
  · intro y
    have hmap_surj : Function.Surjective
        (AdicCompletion.map (maximalIdeal R) (Algebra.linearMap R (R ⧸ P))) :=
      AdicCompletion.map_surjective (maximalIdeal R) Ideal.Quotient.mk_surjective
    obtain ⟨z, rfl⟩ := hmap_surj y
    obtain ⟨r, rfl⟩ := (AdicCompletion.of_bijective (maximalIdeal R) R).2 z
    refine ⟨Ideal.Quotient.mk P r, ?_⟩
    exact (AdicCompletion.map_of (maximalIdeal R) (Algebra.linearMap R (R ⧸ P)) r).symm

private theorem completeDomain (A : Type) [CommRing A] [IsNoetherianRing A] [IsLocalRing A] :
    ∃ (B : Type) (_ : CommRing B) (_ : IsNoetherianRing B) (_ : IsLocalRing B)
      (_ : IsDomain B) (_ : IsAdicComplete (maximalIdeal B) B) (φ : A →+* B),
      ringKrullDim B = ringKrullDim A ∧ (maximalIdeal A).map φ = maximalIdeal B := by
  let Â : Type := AdicCompletion (maximalIdeal A) A
  have : IsNoetherianRing Â := isNoetherianRing_adicCompletion A (maximalIdeal A)
  obtain ⟨P, hP, hdimP⟩ := exists_prime_quotient_same_dim Â
  let B : Type := Â ⧸ P
  have : IsLocalRing B :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal B) B := isAdicComplete_quotient Â P
  refine ⟨B, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    (Ideal.Quotient.mk P).comp (algebraMap A Â), hdimP.trans (ringKrullDim_adicCompletion_eq A), ?_⟩
  rw [← Ideal.map_map, ← AdicCompletion.maximalIdeal_eq_map, ← maximalIdeal_quotient_eq_map Â P]

private theorem liftNonmem {A : Type} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]
    (d : ℕ) (hd : ringKrullDim A = d) (x : Fin d → A)
    (hx : (Ideal.span (Set.range x)).radical = maximalIdeal A) (t : ℕ)
    (hB : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
        [IsDomain B] [IsAdicComplete (maximalIdeal B) B], ringKrullDim B = d →
        ∀ y : Fin d → B, (Ideal.span (Set.range y)).radical = maximalIdeal B →
          (∏ i, y i) ^ t ∉ Ideal.span (Set.range fun i => y i ^ (t + 1))) :
    (∏ i, x i) ^ t ∉ Ideal.span (Set.range fun i => x i ^ (t + 1)) := by
  obtain ⟨B, _, _, _, _, _, φ, dim, mm⟩ := completeDomain A
  have hmap : (Ideal.span (Set.range (φ ∘ x))).radical = maximalIdeal B := by
    rw [Set.range_comp, ← Ideal.map_span]
    apply le_antisymm
    · apply (maximalIdeal.isMaximal B).isPrime.radical_le_iff.mpr
      rw [← mm]
      exact Ideal.map_mono (Ideal.le_radical.trans hx.le)
    · rw [← mm, Ideal.map_le_iff_le_comap, ← hx]
      intro z hz
      obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hz
      rw [Ideal.mem_comap, Ideal.mem_radical_iff]
      exact ⟨k, by rw [← map_pow]; exact Ideal.mem_map_of_mem φ hk⟩
  intro h
  apply hB B (dim.trans hd) (φ ∘ x) hmap
  have H := Ideal.mem_map_of_mem φ h
  rw [Ideal.map_span, ← Set.range_comp, map_pow, map_prod] at H
  simpa only [Function.comp_def, map_pow] using H


theorem main : H1 → H2 → H3 → H4 →
    type_of% @OMA.S_wp_monomial_conjecture_on_noetherian_local_rings.main := by
  intro h1 h2 h3 h4 A _ _ _ d hd x hx t
  apply liftNonmem d hd x hx t
  intro B _ _ _ _ _ hdimB y hy
  have hb : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      maximalIdeal B • (⊤ : Submodule B W) ≠ ⊤ ∧
      ∀ rs : List B,
        ((rs.length : WithBot ℕ∞) = ringKrullDim B ∧ (Ideal.ofList rs).radical = maximalIdeal B) →
        RingTheory.Sequence.IsRegular W rs := by
    by_cases low : d ≤ 1
    · apply exists_balanced_of_domain_dim_le_one B
      rw [hdimB]
      exact_mod_cast low
    have hd2 : 2 ≤ d := by omega
    have hdimB2 : (2 : WithBot ℕ∞) ≤ ringKrullDim B := by
      rw [hdimB]
      exact_mod_cast hd2
    rcases CharP.char_is_prime_or_zero B (ringChar B) with hp | hz
    · exact h1 B (ringChar B) hp (ringChar.charP B) hdimB2
    have : CharP B 0 := hz ▸ ringChar.charP B
    have hB : CharZero B := CharP.charP_to_charZero B
    obtain ⟨p, hchar⟩ := CharP.exists (ResidueField B)
    rcases CharP.char_is_prime_or_zero (ResidueField B) p with hp | rfl
    · have : Fact p.Prime := ⟨hp⟩
      exact h3 h4 B p (d - 1) (by omega) hB hchar
        (by rw [hdimB, Nat.sub_add_cancel (by omega : 1 ≤ d)])
    · exact h2 h4 B hB (CharP.charP_to_charZero _) hdimB2
  obtain ⟨W, _, _, _, hreg⟩ := hb
  exact ofBalanced hreg d hdimB y hy t

end OMA.R_wp_monomial_conjecture_on_noetherian_local_rings_R4
