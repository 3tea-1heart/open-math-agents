import OMAStatements.S_mo_272874
import Mathlib

-- Reduction mo-272874.R1: Third cohomology of simply connected symplectic 6-manifolds and smooth
-- complex projective 3-folds via the Kaehler/Darboux bridge, elliptic-curve blow-up rank induction,
-- and the structure theorem for finitely generated abelian groups.
-- Credit: @kkvirani
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- WHY THIS IS THE LITERATURE'S EXACT STRUCTURAL DECOMPOSITION.
-- The MathOverflow question (MO 272874) asks whether every finitely generated abelian group A of even
-- rank 2k and without 2-torsion occurs as H^3(M; Z) (equivalently H_3(M; Z) by Poincare duality) for
-- both a simply connected compact symplectic 6-manifold M and a simply connected smooth complex
-- projective 3-fold X. The problem naturally factors into three orthogonal pieces:
-- 1. Differential geometry (H1, classical): every smooth complex projective 3-fold is Kaehler (via
--    pullback of the Fubini-Study form), hence carries a closed non-degenerate 2-form and therefore
--    a smooth Darboux atlas by Darboux's theorem. Thus ProjectiveRealization A implies
--    SymplecticRealization A for every A, collapsing the conjunction to the projective side alone.
-- 2. Algebraic geometry (H2, classical): blowing up a smooth elliptic curve E subset X inside a simply
--    connected smooth projective 3-fold X preserves smoothness, projectivity, compactness, and simple
--    connectivity, while adding H^1(E; Z) ~= Z^2 to H^3(X; Z) by the blow-up formula. Iterating this
--    step k times adds Z^{2k} to any rank-0 realization, completely removing the free rank from the
--    open problem.
-- 3. Pure odd torsion (H3, the true open core): realizing every finite abelian group T of odd order
--    (rank 0, i.e., b_3 = 0) as H_3(X; Z) of a simply connected smooth complex projective 3-fold X.
--    For trivial T (order 1), CP^3 suffices (and H2 then realizes every free group Z^{2k} via blow-ups
--    of CP^3 along smooth curves of genus k); the genuine open obstruction is nontrivial odd torsion
--    such as T = Z/3Z with b_3 = 0.
--
-- WHAT THE GLUE PROVES UNCONDITIONALLY.
-- Using Mathlib's PID structure theorem (`Module.equiv_free_prod_directSum` over Z), the glue
-- decomposes an arbitrary finitely generated abelian group A of even finrank 2k and no 2-torsion into
-- an explicit additive equivalence `A ~=+ T x (Fin (2*k) -> Z)` where:
-- * T is a finite abelian group (direct sum of finitely many cyclic quotients `Z / (p_i^{e_i})` with
--   each `p_i` irreducible, hence nonzero, so each quotient has finite cardinality `|p_i|^{e_i}`),
-- * T has odd cardinality (`Odd (Fintype.card T)`), proved by Cauchy's theorem (`exists_prime_orderOf_dvd_card`
--   on `Multiplicative T`) from the no-2-torsion hypothesis on A,
-- * the free rank `r` equals `Module.finrank Z A` (since `Module.finrank Z T = 0` for finite `T`),
--   hence `r = 2 * k`.
-- The glue then inducts on `k` using H2 to transport `ProjectiveRealization T` (from H3) to
-- `ProjectiveRealization (T x (Fin (2*k) -> Z))`, transports along `A ~=+ T x (Fin (2*k) -> Z)` via
-- isomorphism invariance of `Realizes`, and finally applies H1 to obtain `SymplecticRealization A`.

namespace OMA.R_mo_272874_R1

open OMA.S_mo_272874
open scoped DirectSum

/-! ### Glue: isomorphism invariance, PID structure decomposition, odd cardinality, and rank induction -/

private lemma realizes_of_addEquiv {A B X : Type} [AddCommGroup A] [AddCommGroup B]
    [TopologicalSpace X] (e : A ≃+ B) (h : Realizes A X) : Realizes B X := by
  rcases h with ⟨hT2, hSC, hC, hSC1, ⟨iso⟩⟩
  exact ⟨hT2, hSC, hC, hSC1, ⟨e.symm.trans iso⟩⟩

private lemma projectiveRealization_of_addEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (h : ProjectiveRealization A) : ProjectiveRealization B := by
  rcases h with ⟨X, htop, hch, hman, hproj, hreal⟩
  exact ⟨X, htop, hch, hman, hproj, realizes_of_addEquiv e hreal⟩

private lemma finite_quot_int_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    Finite (ℤ ⧸ Ideal.span ({m} : Set ℤ)) := by
  have hm_pos : 0 < m.natAbs := Int.natAbs_pos.mpr hm
  let f : Fin m.natAbs → ℤ ⧸ Ideal.span ({m} : Set ℤ) :=
    fun i => Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) (i : ℤ)
  refine Finite.of_surjective f ?_
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  let r : ℤ := a % (m.natAbs : ℤ)
  have hr_nonneg : 0 ≤ r := Int.emod_nonneg a (by omega)
  have hr_lt : r < (m.natAbs : ℤ) := Int.emod_lt_of_pos a (by omega)
  refine ⟨⟨r.toNat, by omega⟩, ?_⟩
  change Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) ((r.toNat : ℤ)) =
    Ideal.Quotient.mk (Ideal.span ({m} : Set ℤ)) a
  rw [Int.toNat_of_nonneg hr_nonneg, Ideal.Quotient.eq]
  rw [Ideal.mem_span_singleton]
  have hdiv : (m.natAbs : ℤ) ∣ r - a := by
    refine ⟨-(a / (m.natAbs : ℤ)), ?_⟩
    have hmod := Int.emod_add_mul_ediv a (m.natAbs : ℤ)
    dsimp [r]
    linarith
  exact Int.natAbs_dvd.mp hdiv

private lemma odd_card_of_no_two_torsion {T : Type} [AddCommGroup T] [Fintype T]
    (h2 : ∀ t : T, t + t = 0 → t = 0) : Odd (Fintype.card T) := by
  rw [Nat.odd_iff]
  by_contra hne
  have hdvd : 2 ∣ Fintype.card (Multiplicative T) := by
    rw [Fintype.card_congr Multiplicative.toAdd]
    omega
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card (G := Multiplicative T) 2 hdvd
  have hsq : g ^ 2 = 1 := by
    have := pow_orderOf_eq_one g
    rwa [hg] at this
  have hne1 : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hg
    omega
  let t : T := Multiplicative.toAdd g
  have htt : t + t = 0 := by
    have hmul : g * g = 1 := by simpa [sq] using hsq
    have := congrArg Multiplicative.toAdd hmul
    simpa [t] using this
  have ht0 : t = 0 := h2 t htt
  exact hne1 (by simpa [t] using congrArg Multiplicative.ofAdd ht0)

private lemma finrank_prod_finite_right {r : ℕ} {T : Type} [AddCommGroup T] [Fintype T] :
    Module.finrank ℤ ((Fin r → ℤ) × T) = r := by
  apply Module.finrank_eq_of_rank_eq
  have hrank_pi : Module.rank ℤ (Fin r → ℤ) = (r : Cardinal) := by simp
  apply le_antisymm
  · rw [Module.rank_def]
    refine ciSup_le' ?_
    rintro ⟨s, hs⟩
    have hm : Fintype.card T ≠ 0 := Fintype.card_ne_zero
    have htmul : ∀ y : T, (Fintype.card T : ℤ) • y = 0 := by
      intro y
      have hpow : (Multiplicative.ofAdd y) ^ Fintype.card T = 1 := by
        have := pow_card_eq_one (x := Multiplicative.ofAdd y)
        rwa [Fintype.card_congr Multiplicative.toAdd] at this
      have hnsmul : (Fintype.card T) • y = 0 := by
        simpa only [toAdd_pow, toAdd_ofAdd, toAdd_one] using congrArg Multiplicative.toAdd hpow
      rw [natCast_zsmul]
      exact hnsmul
    have hfst : LinearIndependent ℤ (fun x : s => x.1.1) := by
      rw [linearIndependent_iff']
      intro t g hg x hx
      have hsum0 : ∑ i ∈ t, ((Fintype.card T : ℤ) * g i) • i.1 = (0 : (Fin r → ℤ) × T) := by
        apply Prod.ext
        · simp only [Prod.fst_sum, Prod.smul_fst, Prod.fst_zero, mul_smul]
          rw [← Finset.smul_sum, hg, smul_zero]
        · simp only [Prod.snd_sum, Prod.smul_snd, Prod.snd_zero]
          refine Finset.sum_eq_zero fun i _ => ?_
          rw [mul_comm, mul_smul, htmul, smul_zero]
      have hmul0 : (Fintype.card T : ℤ) * g x = 0 :=
        linearIndependent_iff'.mp hs.linearIndependent t (fun i => (Fintype.card T : ℤ) * g i)
          hsum0 x hx
      exact (mul_eq_zero.mp hmul0).resolve_left (Nat.cast_ne_zero.mpr hm)
    calc Cardinal.mk s ≤ Module.rank ℤ (Fin r → ℤ) := hfst.cardinal_le_rank
      _ = (r : Cardinal) := hrank_pi
  · have hinl : LinearIndependent ℤ (fun i : Fin r => (Pi.single i (1 : ℤ), (0 : T))) := by
      rw [linearIndependent_iff']
      intro t g hg i hi
      have hfst : (∑ j ∈ t, g j • (Pi.single j (1 : ℤ), (0 : T))).1 i = 0 := by
        rw [hg]; rfl
      simp only [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply,
        Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hi,
        ↓reduceIte] at hfst
      exact hfst
    simpa [Cardinal.mk_fin] using hinl.cardinal_le_rank

private lemma exists_odd_finite_prod_free (A : Type) [AddCommGroup A] [Module.Finite ℤ A]
    (heven : Even (Module.finrank ℤ A)) (h2 : ∀ a : A, a + a = 0 → a = 0) :
    ∃ (T : Type) (_ : AddCommGroup T) (_ : Fintype T) (k : ℕ),
      Odd (Fintype.card T) ∧ Nonempty (A ≃+ T × (Fin (2 * k) → ℤ)) := by
  classical
  obtain ⟨r, ι, hfinI, p, hp, e, ⟨iso⟩⟩ := Module.equiv_free_prod_directSum (R := ℤ) (M := A)
  let T := ⨁ i : ι, ℤ ⧸ (Submodule.span ℤ ({p i ^ e i} : Set ℤ))
  have : ∀ i : ι, Finite (ℤ ⧸ (Submodule.span ℤ ({p i ^ e i} : Set ℤ))) := fun i =>
    finite_quot_int_of_ne_zero (pow_ne_zero (e i) (hp i).ne_zero)
  have : Finite T := by
    let eqv : T ≃ (∀ i : ι, ℤ ⧸ (Submodule.span ℤ ({p i ^ e i} : Set ℤ))) :=
      DFinsupp.equivFunOnFintype
    exact Finite.of_equiv _ eqv.symm
  let : Fintype T := Fintype.ofFinite T
  have hiso' : A ≃ₗ[ℤ] (Fin r → ℤ) × T :=
    iso.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).prodCongr (LinearEquiv.refl ℤ T))
  have hr_eq : Module.finrank ℤ A = r := by
    rw [hiso'.finrank_eq, finrank_prod_finite_right]
  obtain ⟨k, hk⟩ := heven
  have hr2k : r = 2 * k := by omega
  have hT2 : ∀ t : T, t + t = 0 → t = 0 := by
    intro t htt
    let a : A := hiso'.symm (0, t)
    have haa : a + a = 0 := by
      apply hiso'.injective
      simp only [a, map_add, map_zero, LinearEquiv.apply_symm_apply, Prod.mk_add_mk, add_zero, htt]
      rfl
    have ha0 : a = 0 := h2 a haa
    have hpair : ((0 : Fin r → ℤ), t) = (0, 0) := by
      have := congrArg hiso' ha0
      simpa [a] using this
    exact congrArg Prod.snd hpair
  have hodd : Odd (Fintype.card T) := odd_card_of_no_two_torsion hT2
  subst hr2k
  have hadd : A ≃+ T × (Fin (2 * k) → ℤ) :=
    hiso'.toAddEquiv.trans AddEquiv.prodComm
  exact ⟨T, inferInstance, inferInstance, k, hodd, ⟨hadd⟩⟩

private def fin_two_mul_succ_equiv (k : ℕ) :
    (Fin (2 * k) → ℤ) × (Fin 2 → ℤ) ≃+ (Fin (2 * (k + 1)) → ℤ) :=
  { toFun := fun p i =>
      if h : i.1 < 2 * k then p.1 ⟨i.1, h⟩
      else p.2 ⟨i.1 - 2 * k, by have := i.isLt; omega⟩
    invFun := fun f =>
      (fun i => f ⟨i.1, by have := i.isLt; omega⟩,
       fun j => f ⟨2 * k + j.1, by have := j.isLt; omega⟩)
    left_inv := fun ⟨f, g⟩ => by
      ext i
      · simp [i.isLt]
      · have hnot : ¬ (2 * k + i.1 < 2 * k) := by omega
        simp [hnot]
    right_inv := fun f => by
      ext i
      by_cases h : i.1 < 2 * k
      · simp [h]
      · simp only [h, ↓reduceDIte]
        congr 1
        apply Fin.ext
        change 2 * k + (i.1 - 2 * k) = i.1
        omega
    map_add' := fun p q => by
      ext i
      by_cases h : i.1 < 2 * k <;> simp [h] }

/-- **Projective implies symplectic (Kaehler + Darboux).** Every smooth complex projective 3-fold
realizing an abelian group `A` as its third homology yields a compact simply connected symplectic
6-manifold realizing `A`.

This is a classical theorem of differential and complex geometry: a holomorphic embedding of a
compact complex 3-fold `X` into `CP^N` pulls back the Fubini-Study Kaehler 2-form to a closed
non-degenerate real 2-form on `X`, and Darboux's theorem produces a smooth atlas on `X` whose
transition derivatives preserve `standardForm`. Proving H1 eliminates the symplectic half of the
conjecture completely. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A], ProjectiveRealization A → SymplecticRealization A

/-- **Inductive rank step (blowing up a smooth elliptic curve).** If an abelian group `B` is
realized as `H_3(X; Z)` of a simply connected smooth complex projective 3-fold `X`, then
`B x (Fin 2 -> Z)` is also realized.

This is a classical theorem of algebraic geometry: blowing up a smooth elliptic curve `E` inside
a simply connected smooth projective 3-fold `X` preserves compactness, smoothness, projectivity,
and simple connectivity, while adding `H^1(E; Z) ~= Z^2` to `H^3(X; Z)` (and hence to `H_3(X; Z)`
by Poincare duality). Applying H2 inductively `k` times in the glue raises any rank-0 realization
to arbitrary even rank `2k`, removing the Betti number `b_3 = 2k` from the open core. -/
def H2 : Prop :=
  ∀ (B : Type) [AddCommGroup B],
    ProjectiveRealization B → ProjectiveRealization (B × (Fin 2 → ℤ))

/-- **Pure odd-torsion rank-0 core.** Every finite abelian group `T` of odd cardinality is realized
as `H_3(X; Z)` of a simply connected smooth complex projective 3-fold `X`.

This is the true open core of MathOverflow 272874: `b_3(X) = 0` (so `h^{3,0} = h^{2,1} = 0`) with
arbitrary prescribed odd-order torsion `T` in `H_3(X; Z) ~= H^3(X; Z)`. The trivial case `|T| = 1`
is realized by `CP^3` (which together with H2 already realizes every free group `Z^{2k}`), whereas
nontrivial odd-order groups such as `T = Z/3Z` have no known simply connected projective 3-fold
construction with `b_3 = 0`. -/
def H3 : Prop :=
  ∀ (T : Type) [AddCommGroup T] [Fintype T], Odd (Fintype.card T) → ProjectiveRealization T

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_272874.main := by
  intro h1 h2 h3 A _ _ heven h2tors
  obtain ⟨T, _, _, k, hodd, ⟨hadd⟩⟩ := exists_odd_finite_prod_free A heven h2tors
  have hproj_k : ∀ m : ℕ, ProjectiveRealization (T × (Fin (2 * m) → ℤ)) := by
    intro m
    induction m with
    | zero =>
      have hT : ProjectiveRealization T := h3 T hodd
      have e0 : T ≃+ T × (Fin 0 → ℤ) :=
        { toFun := fun t => (t, Fin.elim0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun ⟨t, f⟩ => Prod.ext rfl (funext fun i => Fin.elim0 i)
          map_add' := fun _ _ => Prod.ext rfl (funext fun i => Fin.elim0 i) }
      exact projectiveRealization_of_addEquiv e0 hT
    | succ m ih =>
      have hstep : ProjectiveRealization ((T × (Fin (2 * m) → ℤ)) × (Fin 2 → ℤ)) :=
        h2 (T × (Fin (2 * m) → ℤ)) ih
      have e_step : ((T × (Fin (2 * m) → ℤ)) × (Fin 2 → ℤ)) ≃+ T × (Fin (2 * (m + 1)) → ℤ) :=
        (AddEquiv.prodAssoc (M := T) (N := Fin (2 * m) → ℤ) (P := Fin 2 → ℤ)).trans
          ((AddEquiv.refl T).prodCongr (fin_two_mul_succ_equiv m))
      exact projectiveRealization_of_addEquiv e_step hstep
  have hprojA : ProjectiveRealization A := projectiveRealization_of_addEquiv hadd.symm (hproj_k k)
  exact ⟨h1 A hprojA, hprojA⟩

end OMA.R_mo_272874_R1
