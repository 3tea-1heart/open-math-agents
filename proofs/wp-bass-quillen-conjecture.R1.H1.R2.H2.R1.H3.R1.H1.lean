import OMAReductions.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H3_R1
import Mathlib

/-!
# Stable freeness of finitely generated projective modules over `R[X_1, …, X_n]`

Proves `wp-bass-quillen-conjecture.R1.H1.R2.H2.R1.H3.R1.H1`: every finitely generated projective
module `P` of generic rank `≥ 2` over `A = MvPolynomial (Fin n) R` (for `R` a regular local
domain of Krull dimension `≥ 1` and `n > 0`) is stably free with `((Fin m → A) × P) ≃ₗ[A]
(Fin (d + m) → A)` and `2 ≤ d`.

## Mathematical argument (Serre 1958; Grothendieck–Swan; Lam Ch. VIII §2)
1. Every finitely generated module over a regular local ring `R` has a finite free resolution
   (reused from sibling proof `proofs/wp-bass-quillen-conjecture.R1.H1.R2.H1.lean`, Sections 1–3).
2. `∃ d, HasFiniteFreeRes S · d` is closed under extensions (Horseshoe Lemma) and cokernels.
3. Flat base change along `B → Polynomial B` preserves finite free resolutions, and the
   Grothendieck–Swan filtration short exact sequence
   `0 → B[X] ⊗_B fil N₀ —Φ→ B[X] ⊗_B fil (N₀ + 1) —ψ→ M → 0`
   descends finite free resolutions from any Noetherian ring `B` to `Polynomial B`.
4. Induction on `n` via `MvPolynomial.isEmptyRingEquiv` and `MvPolynomial.finSuccEquiv` yields
   a finite free resolution for every f.g. `MvPolynomial (Fin n) R`-module `P`.
5. Splicing the resolution of a projective module gives `((Fin m → A) × P) ≃ₗ[A] (Fin r → A)`
   (reusing `stably_free_of_projective_of_hasFiniteFreeRes` from `R2.H1`), and comparing
   `Module.rankAtStalk` at `⟨⊥, inferInstance⟩` gives `d = r - m ≥ 2`.

## Attribution
- Root statement: Bass–Quillen conjecture (`@iancbaer`).
- Reduction chain: `@tongenspace` (`R1`), `@wesleyfei1` (`R1.H1.R2`), `@dzako` (`R1.H1.R2.H2.R1`),
  and `@zxcipo753` (`R1.H1.R2.H2.R1.H3.R1`, PR #287568).
- Classical mathematics: J.-P. Serre (1958), A. Grothendieck, R. G. Swan, T. Y. Lam.
- Reused Lean infrastructure: Sections 1–3 (`hasProjectiveDimensionLE_of_isRegularLocalRing`,
  `HasFiniteFreeRes`, `hasFiniteFreeRes_of_hasProjectiveDimensionLE`) and
  `stably_free_of_projective_of_hasFiniteFreeRes` adapted from merged sibling proof
  `proofs/wp-bass-quillen-conjecture.R1.H1.R2.H1.lean`.
- New Lean formalization (Sections 4–7 & `OMA.solution`): `@bdolan02` (with Math Neon 7 review
  and Math Neon 10 proof implementation).
-/

namespace OMA.BassQuillenStablyFree

open IsLocalRing Ideal Module CategoryTheory Abelian
open scoped Pointwise TensorProduct

/-! ### Section 1: Regular local rings are integral domains -/

lemma maximalIdeal_ne_sq_of_ne_bot {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (h : maximalIdeal R ≠ ⊥) : ¬ (maximalIdeal R ≤ maximalIdeal R ^ 2) := by
  intro hle
  apply h
  apply Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) (maximalIdeal R)
    (IsNoetherian.noetherian _)
  · simpa [sq, smul_eq_mul] using hle
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]

lemma exists_notMem_sq_and_notMem_primes {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (h : maximalIdeal R ≠ ⊥)
    {S : Set (Ideal R)} (hSfin : S.Finite)
    (hSprime : ∀ P ∈ S, P.IsPrime) (hSne : ∀ P ∈ S, P ≠ maximalIdeal R) :
    ∃ x ∈ maximalIdeal R, x ∉ maximalIdeal R ^ 2 ∧ ∀ P ∈ S, x ∉ P := by
  by_contra! hall
  let S' : Set (Ideal R) := insert (maximalIdeal R ^ 2) S
  have hS'fin : S'.Finite := hSfin.insert _
  have hcov : ((maximalIdeal R : Set R) ⊆ ⋃ I ∈ S', (I : Set R)) := by
    intro x hx
    by_cases hx2 : x ∈ maximalIdeal R ^ 2
    · exact Set.mem_biUnion (Set.mem_insert _ _) hx2
    · obtain ⟨P, hPS, hxP⟩ := hall x hx hx2
      exact Set.mem_biUnion (Set.mem_insert_of_mem _ hPS) hxP
  have hsub := (Ideal.subset_union_prime_finite (f := id) hS'fin
    (maximalIdeal R ^ 2) (maximalIdeal R ^ 2)
    (fun I hI hne _ => hSprime I ((Set.mem_insert_iff.mp hI).resolve_left hne))).mp hcov
  obtain ⟨I, hIS', hle⟩ := hsub
  rcases Set.mem_insert_iff.mp hIS' with rfl | hIS
  · exact maximalIdeal_ne_sq_of_ne_bot h hle
  · have heq : I = maximalIdeal R :=
      le_antisymm (le_maximalIdeal (hSprime I hIS).ne_top) hle
    exact hSne I hIS heq

lemma toCotangent_ne_zero_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    (maximalIdeal R).toCotangent ⟨x, hx⟩ ≠ 0 := by
  intro h0
  rw [Ideal.toCotangent_eq_zero] at h0
  exact hx2 h0

lemma exists_ideal_compl_of_notMem_sq {R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    ∃ (n : ℕ) (y : Fin n → R),
      n + 1 = (maximalIdeal R).spanFinrank ∧
      (∀ i, y i ∈ maximalIdeal R) ∧
      Ideal.span {x} ⊔ Ideal.span (Set.range y) = maximalIdeal R ∧
      x ∉ Ideal.span (Set.range y) ⊔ maximalIdeal R ^ 2 := by
  classical
  let k := ResidueField R
  let v₀ : CotangentSpace R := (maximalIdeal R).toCotangent ⟨x, hx⟩
  have hv₀ : v₀ ≠ 0 := toCotangent_ne_zero_of_notMem_sq hx hx2
  let L : Submodule k (CotangentSpace R) := Submodule.span k {v₀}
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl L
  have : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian _)
  have : Module.Finite R (CotangentSpace R) :=
    Module.Finite.of_surjective (maximalIdeal R).toCotangent (Ideal.toCotangent_surjective _)
  have : Module.Finite k (CotangentSpace R) :=
    Module.Finite.of_restrictScalars_finite R k (CotangentSpace R)
  have hdimL : Module.finrank k L = 1 := finrank_span_singleton hv₀
  have hdimSum : Module.finrank k L + Module.finrank k W = Module.finrank k (CotangentSpace R) :=
    Submodule.finrank_add_eq_of_isCompl hW
  have hrank : (maximalIdeal R).spanFinrank = Module.finrank k (CotangentSpace R) :=
    IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg (IsNoetherian.noetherian _)
  let n := Module.finrank k W
  let bW : Basis (Fin n) k W := Module.finBasis k W
  have hsurj : Function.Surjective (maximalIdeal R).toCotangent := Ideal.toCotangent_surjective _
  choose ymem hy using fun i : Fin n => hsurj (bW i).1
  let y : Fin n → R := fun i => (ymem i).1
  refine ⟨n, y, by omega, fun i => (ymem i).2, ?_, ?_⟩
  · let J : Ideal R := Ideal.span {x} ⊔ Ideal.span (Set.range y)
    have hJle : J ≤ maximalIdeal R := by
      refine sup_le ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx) ?_
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    refine le_antisymm hJle ?_
    have hcot : maximalIdeal R ≤ J ⊔ maximalIdeal R • maximalIdeal R := by
      intro z hz
      have hmem : (maximalIdeal R).toCotangent ⟨z, hz⟩ ∈ L ⊔ W := by rw [hW.sup_eq_top]; trivial
      rw [Submodule.mem_sup] at hmem
      obtain ⟨u, huL, w, hwW, huw⟩ := hmem
      rw [Submodule.mem_span_singleton] at huL
      obtain ⟨c, rfl⟩ := huL
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
      have hwrep : w = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
        have h : (⟨w, hwW⟩ : W) = ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • bW i :=
          (bW.sum_repr ⟨w, hwW⟩).symm
        simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using congrArg Subtype.val h
      choose coeff hcoeff using fun i : Fin n => Ideal.Quotient.mk_surjective (bW.repr ⟨w, hwW⟩ i)
      let t : R := r * x + ∑ i : Fin n, coeff i * y i
      have htJ : t ∈ J := by
        apply Ideal.add_mem
        · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ r (Ideal.subset_span rfl))
        · apply Ideal.mem_sup_right
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ (coeff i) (Ideal.subset_span ⟨i, rfl⟩)
      have htm : t ∈ maximalIdeal R := hJle htJ
      have htcot : (maximalIdeal R).toCotangent ⟨t, htm⟩ = (maximalIdeal R).toCotangent ⟨z, hz⟩ := by
        rw [← huw, hwrep]
        have h1 : (⟨t, htm⟩ : maximalIdeal R) =
            r • (⟨x, hx⟩ : maximalIdeal R) + ∑ i : Fin n, coeff i • ymem i := by
          ext
          simp [t, y, smul_eq_mul]
        have hterm1 : (maximalIdeal R).toCotangent (r • (⟨x, hx⟩ : maximalIdeal R)) =
            (Ideal.Quotient.mk (maximalIdeal R) r) • v₀ := by
          rw [map_smul]
          rfl
        have hterm2 : ∑ i : Fin n, (maximalIdeal R).toCotangent (coeff i • ymem i) =
            ∑ i : Fin n, bW.repr ⟨w, hwW⟩ i • (bW i).1 := by
          apply Finset.sum_congr rfl
          intro i _
          rw [map_smul, hy i, ← hcoeff i]
          rfl
        rw [h1, map_add, map_sum, hterm1, hterm2]
        rfl
      have hdiff : z - t ∈ maximalIdeal R ^ 2 := by
        have hsub0 : (maximalIdeal R).toCotangent (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = 0 := by
          have : (⟨z - t, Ideal.sub_mem _ hz htm⟩ : maximalIdeal R) = ⟨z, hz⟩ - ⟨t, htm⟩ := rfl
          rw [this, map_sub, htcot, sub_self]
        rwa [Ideal.toCotangent_eq_zero] at hsub0
      have hz_eq : z = t + (z - t) := by ring
      rw [hz_eq]
      exact Ideal.add_mem _ (Ideal.mem_sup_left htJ)
        (Ideal.mem_sup_right (by simpa [sq, smul_eq_mul] using hdiff))
    exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian _)
      (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]) hcot
  · intro hxmem
    rw [Submodule.mem_sup] at hxmem
    obtain ⟨u, hu, s, hs, hxs⟩ := hxmem
    have hyle : Ideal.span (Set.range y) ≤ maximalIdeal R := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      exact (ymem i).2
    have hum : u ∈ maximalIdeal R := hyle hu
    have hsm : s ∈ maximalIdeal R := (Ideal.pow_le_self (by decide : 2 ≠ 0)) hs
    have hv₀_eq : v₀ = (maximalIdeal R).toCotangent ⟨u, hum⟩ := by
      have h1 : (⟨x, hx⟩ : maximalIdeal R) = ⟨u, hum⟩ + ⟨s, hsm⟩ := by ext; exact hxs.symm
      rw [show v₀ = (maximalIdeal R).toCotangent ⟨x, hx⟩ from rfl, h1, map_add,
        (Ideal.toCotangent_eq_zero (maximalIdeal R) ⟨s, hsm⟩).mpr hs, add_zero]
    have huW_gen : ∀ u', u' ∈ Ideal.span (Set.range y) →
        ∀ hu'm : u' ∈ maximalIdeal R, (maximalIdeal R).toCotangent ⟨u', hu'm⟩ ∈ W := by
      intro u' hu'
      induction hu' using Submodule.span_induction with
      | mem a ha =>
        intro ham
        obtain ⟨i, rfl⟩ := ha
        change (maximalIdeal R).toCotangent (ymem i) ∈ W
        rw [hy i]
        exact (bW i).2
      | zero =>
        intro _
        change (maximalIdeal R).toCotangent (0 : maximalIdeal R) ∈ W
        rw [map_zero]
        exact W.zero_mem
      | add a b ha hb iha ihb =>
        intro habm
        have ham : a ∈ maximalIdeal R := hyle ha
        have hbm : b ∈ maximalIdeal R := hyle hb
        have : (⟨a + b, habm⟩ : maximalIdeal R) = ⟨a, ham⟩ + ⟨b, hbm⟩ := rfl
        rw [this, map_add]
        exact W.add_mem (iha ham) (ihb hbm)
      | smul r a ha iha =>
        intro hram
        have ham : a ∈ maximalIdeal R := hyle ha
        have : (⟨r • a, hram⟩ : maximalIdeal R) = r • ⟨a, ham⟩ := rfl
        rw [this, map_smul]
        exact W.smul_mem (Ideal.Quotient.mk (maximalIdeal R) r) (iha ham)
    have hmemLW : v₀ ∈ L ⊓ W := ⟨Submodule.subset_span rfl, hv₀_eq ▸ huW_gen u hu hum⟩
    rw [hW.inf_eq_bot] at hmemLW
    exact hv₀ hmemLW

lemma isLocalRing_quotient_of_ne_top {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) : IsLocalRing (R ⧸ I) := by
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective

lemma maximalIdeal_quotient_eq_map {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} (hI : I ≠ ⊤) :
    let _ := isLocalRing_quotient_of_ne_top hI
    maximalIdeal (R ⧸ I) = (maximalIdeal R).map (Ideal.Quotient.mk I) := by
  let _ := isLocalRing_quotient_of_ne_top hI
  have := IsLocalHom.of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  exact (IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective).symm

lemma mk_mem_map_iff_mem_sup {R : Type*} [CommRing R] (I J : Ideal R) (r : R) :
    Ideal.Quotient.mk I r ∈ J.map (Ideal.Quotient.mk I) ↔ r ∈ J ⊔ I := by
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  constructor
  · rintro ⟨a, ha, har⟩
    have hdiff : r - a ∈ I := (Ideal.Quotient.eq (I := I)).mp har.symm
    have : r = a + (r - a) := by ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mem_sup_left ha) (Ideal.mem_sup_right hdiff)
  · intro hr
    rw [Submodule.mem_sup] at hr
    obtain ⟨a, ha, b, hb, rfl⟩ := hr
    exact ⟨a, ha, by rw [map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hb, add_zero]⟩

lemma spanFinrank_maximalIdeal_quotient_span_singleton {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 = (maximalIdeal R).spanFinrank := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  have hmap : maximalIdeal (R ⧸ Ideal.span {x}) = (maximalIdeal R).map (Ideal.Quotient.mk _) :=
    maximalIdeal_quotient_eq_map hne
  obtain ⟨n, y, hn, _, hspan, _⟩ := exists_ideal_compl_of_notMem_sq hx hx2
  have hle : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank ≤ n := by
    have heq : maximalIdeal (R ⧸ Ideal.span {x}) =
        Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))) := by
      rw [hmap, ← hspan, Ideal.map_sup, Ideal.map_span, Ideal.map_span]
      have hx0 : Ideal.span (Ideal.Quotient.mk (Ideal.span {x}) '' {x}) = ⊥ := by
        rw [Set.image_singleton]
        have hmk0 : Ideal.Quotient.mk (Ideal.span {x}) x = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
        rw [hmk0, Ideal.span_singleton_zero]
      rw [hx0, bot_sup_eq]
      congr 1
      ext z
      simp
    rw [heq]
    calc (Ideal.span (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i)))).spanFinrank
        ≤ (Set.range (fun i : Fin n => Ideal.Quotient.mk (Ideal.span {x}) (y i))).ncard :=
          Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_range _)
      _ ≤ (Set.univ : Set (Fin n)).ncard := by
          rw [← Set.image_univ]
          exact Set.ncard_image_le Set.finite_univ
      _ = n := by simp
  have hge : (maximalIdeal R).spanFinrank ≤ (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by
    have hfg : (maximalIdeal (R ⧸ Ideal.span {x})).FG := IsNoetherian.noetherian _
    let s := (maximalIdeal (R ⧸ Ideal.span {x})).generators
    have hsfin : s.Finite := Submodule.FG.finite_generators hfg
    have hscard : s.ncard = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank :=
      Submodule.FG.generators_ncard hfg
    have hsspan : Ideal.span s = maximalIdeal (R ⧸ Ideal.span {x}) :=
      (maximalIdeal (R ⧸ Ideal.span {x})).span_generators
    choose lift hlift using fun z : R ⧸ Ideal.span {x} =>
      Ideal.Quotient.mk_surjective (I := Ideal.span {x}) z
    let t : Set R := insert x (lift '' s)
    have htspan : Ideal.span t = maximalIdeal R := by
      apply le_antisymm
      · rw [Ideal.span_le]
        intro r hr
        rcases Set.mem_insert_iff.mp hr with rfl | ⟨z, hz, rfl⟩
        · exact hx
        · have hz' : Ideal.Quotient.mk (Ideal.span {x}) (lift z) ∈ maximalIdeal (R ⧸ Ideal.span {x}) := by
            rw [hlift z, ← hsspan]
            exact Ideal.subset_span hz
          rw [hmap, mk_mem_map_iff_mem_sup] at hz'
          have hle' : maximalIdeal R ⊔ Ideal.span {x} = maximalIdeal R :=
            sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx)
          rwa [hle'] at hz'
      · intro r hr
        have hrm : Ideal.Quotient.mk (Ideal.span {x}) r ∈ Ideal.span s := by
          rw [hsspan, hmap]
          exact Ideal.mem_map_of_mem _ hr
        have hmap_t : Ideal.map (Ideal.Quotient.mk (Ideal.span {x})) (Ideal.span (lift '' s)) = Ideal.span s := by
          rw [Ideal.map_span, ← Set.image_comp]
          have : (Ideal.Quotient.mk (Ideal.span {x}) ∘ lift) '' s = s := by
            ext z
            simp [hlift]
          rw [this]
        rw [← hmap_t, mk_mem_map_iff_mem_sup] at hrm
        rw [show t = {x} ∪ (lift '' s) from rfl, Ideal.span_union, sup_comm]
        exact hrm
    calc (maximalIdeal R).spanFinrank
        = (Ideal.span t).spanFinrank := by rw [htspan]
      _ ≤ t.ncard := Submodule.spanFinrank_span_le_ncard_of_finite ((hsfin.image lift).insert x)
      _ ≤ (lift '' s).ncard + 1 := Set.ncard_insert_le _ _
      _ ≤ s.ncard + 1 := Nat.add_le_add_right (Set.ncard_image_le hsfin) 1
      _ = (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 := by rw [hscard]
  omega

lemma isRegularLocalRing_quotient_span_singleton {R : Type*} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) :
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ := isLocalRing_quotient_of_ne_top hne
    IsRegularLocalRing (R ⧸ Ideal.span {x}) := by
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ := isLocalRing_quotient_of_ne_top hne
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  have hsf := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
  have hreg : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) = ringKrullDim R :=
    IsRegularLocalRing.spanFinrank_maximalIdeal
  have hdim : ringKrullDim R ≤ ringKrullDim (R ⧸ Ideal.span {x}) + 1 := by
    have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ hx
    have heq : x • (⊤ : Ideal R) = Ideal.span {x} := by
      ext z
      rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
      exact ⟨fun ⟨y, _, hy⟩ => ⟨y, hy.symm⟩, fun ⟨y, hy⟩ => ⟨y, trivial, hy.symm⟩⟩
    rwa [heq] at h1
  have hcast : ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ) ≤
      ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by
    calc ((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank : WithBot ℕ∞) + (1 : ℕ)
        = (((maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank + 1 : ℕ) : WithBot ℕ∞) := by
          norm_cast
      _ = ((maximalIdeal R).spanFinrank : WithBot ℕ∞) := by rw [hsf]
      _ = ringKrullDim R := hreg
      _ ≤ ringKrullDim (R ⧸ Ideal.span {x}) + (1 : ℕ) := by simpa using hdim
  exact ENat.WithBot.add_le_add_natCast_right_iff.mp hcast

lemma isDomain_of_isPrime_bot {R : Type*} [CommRing R] (h : (⊥ : Ideal R).IsPrime) : IsDomain R := by
  have hnt : Nontrivial R := ⟨⟨0, 1, fun h01 => h.ne_top
    (Ideal.eq_top_of_isUnit_mem ⊥ (by rw [← h01]; exact zero_mem _) isUnit_one)⟩⟩
  have hnz : NoZeroDivisors R := ⟨fun {a b} hab => by
    have hmem : a * b ∈ (⊥ : Ideal R) := Ideal.mem_bot.mpr hab
    simpa only [Ideal.mem_bot] using h.mem_or_mem hmem⟩
  exact NoZeroDivisors.to_isDomain R

lemma isField_of_spanFinrank_maximalIdeal_zero {R : Type*} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hd : (maximalIdeal R).spanFinrank = 0) : IsField R := by
  have hbot : maximalIdeal R = ⊥ := by
    have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
    have hcard : (maximalIdeal R).generators.ncard = 0 := by
      rw [Submodule.FG.generators_ncard hfg, hd]
    have hemp : (maximalIdeal R).generators = ∅ :=
      (Set.ncard_eq_zero (Submodule.FG.finite_generators hfg)).mp hcard
    rw [← (maximalIdeal R).span_generators, hemp]
    exact Submodule.span_empty
  exact (IsLocalRing.isField_iff_maximalIdeal_eq).mpr hbot

lemma isDomain_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d → IsDomain R
  | 0, R, _, _, hd => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    infer_instance
  | d + 1, R, _, _, hd => by
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    have hmin_fin : (minimalPrimes R).Finite := minimalPrimes.finite_of_isNoetherianRing R
    have hmin_prime : ∀ P ∈ minimalPrimes R, P.IsPrime := fun P hP => hP.1.1
    have hmin_ne_max : ∀ P ∈ minimalPrimes R, P ≠ maximalIdeal R := by
      intro P hP hEq
      have hdim0 : ringKrullDim R ≤ 0 := by
        have hzero : Ring.KrullDimLE 0 R := by
          rw [Ring.krullDimLE_zero_iff_forall_minimalPrimes_isMaximal]
          intro Q hQ
          have hle : Q ≤ maximalIdeal R := le_maximalIdeal hQ.1.1.ne_top
          rw [← hEq] at hle
          have hQeq : Q = P := le_antisymm hle (hP.2 ⟨hQ.1.1, bot_le⟩ hle)
          rw [hQeq, hEq]
          exact maximalIdeal.isMaximal R
        exact hzero.krullDim_le
      have hreg : ((d + 1 : ℕ) : WithBot ℕ∞) = ringKrullDim R := by
        rw [← hd]
        exact IsRegularLocalRing.spanFinrank_maximalIdeal
      rw [← hreg] at hdim0
      have : d + 1 ≤ 0 := by exact_mod_cast hdim0
      omega
    obtain ⟨x, hx, hx2, hxnot⟩ :=
      exists_notMem_sq_and_notMem_primes hne_bot hmin_fin hmin_prime hmin_ne_max
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    have hdomQ : IsDomain (R ⧸ Ideal.span {x}) :=
      isDomain_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf
    have hprime_x : (Ideal.span {x}).IsPrime :=
      (Ideal.Quotient.isDomain_iff_prime (Ideal.span {x})).mp hdomQ
    obtain ⟨P, hPmin, hPle⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal R)) (J := Ideal.span {x}) bot_le
    have : P.IsPrime := hPmin.1.1
    have hxP : x ∉ P := hxnot P hPmin
    have hPsmul : P ≤ Ideal.span {x} • P := by
      intro a ha
      have ha' : a ∈ Ideal.span {x} := hPle ha
      rw [Ideal.mem_span_singleton] at ha'
      obtain ⟨r, rfl⟩ := ha'
      have hr : r ∈ P := (hPmin.1.1.mem_or_mem ha).resolve_left hxP
      exact Submodule.smul_mem_smul (Ideal.subset_span rfl) hr
    have hPbot : P = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {x}) P
        (IsNoetherian.noetherian P) hPsmul
        (((Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx).trans
          (by rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]))
    exact isDomain_of_isPrime_bot (hPbot ▸ hPmin.1.1)

lemma isDomain_of_isRegularLocalRing (R : Type) [CommRing R] [IsRegularLocalRing R] :
    IsDomain R :=
  isDomain_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl

lemma prime_of_notMem_maximalIdeal_sq {R : Type} [CommRing R] [IsRegularLocalRing R]
    {x : R} (hx : x ∈ maximalIdeal R) (hx2 : x ∉ maximalIdeal R ^ 2) : Prime x := by
  have : IsDomain R := isDomain_of_isRegularLocalRing R
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx2 (zero_mem _)
  have hne : Ideal.span {x} ≠ ⊤ := fun h =>
    (maximalIdeal.isMaximal R).ne_top
      (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
  let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
  have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
    isRegularLocalRing_quotient_span_singleton hx hx2
  have : IsDomain (R ⧸ Ideal.span {x}) := isDomain_of_isRegularLocalRing (R ⧸ Ideal.span {x})
  have hpr : (Ideal.span {x}).IsPrime := (Ideal.Quotient.isDomain_iff_prime _).mp inferInstance
  exact (Ideal.span_singleton_prime hx0).mp hpr

/-! ### Section 2: Finite global dimension of regular local rings -/

lemma hasProjectiveDimensionLE_of_shortExact {R : Type} [CommRing R]
    {A B C : Type} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) (g : B →ₗ[R] C)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (n : ℕ)
    [HasProjectiveDimensionLE (ModuleCat.of R A) n]
    [HasProjectiveDimensionLE (ModuleCat.of R B) (n + 1)] :
    HasProjectiveDimensionLE (ModuleCat.of R C) (n + 1) := by
  have hcomp : g.comp f = 0 := by
    ext a
    change g (f a) = 0
    rw [← LinearMap.mem_ker, ← hex]
    exact ⟨a, rfl⟩
  let S : ShortComplex (ModuleCat.{0} R) := ModuleCat.shortComplexOfCompEqZero f g hcomp
  have hS : S.ShortExact := {
    exact := (ShortComplex.moduleCat_exact_iff S).mpr fun b hb => by
      change b ∈ LinearMap.ker g at hb
      rw [← hex] at hb
      exact hb
    mono_f := (ModuleCat.mono_iff_injective _).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective _).mpr hg
  }
  exact hS.hasProjectiveDimensionLT_X₃ (n + 1) inferInstance inferInstance

lemma hasProjectiveDimensionLE_restrictScalars_succ {R : Type} [CommRing R]
    {x : R} (hreg : IsSMulRegular R x) :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module (R ⧸ Ideal.span {x}) M]
      [Module R M] [IsScalarTower R (R ⧸ Ideal.span {x}) M],
      HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) M) n →
      HasProjectiveDimensionLE (ModuleCat.of R M) (n + 1)
  | 0, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    have : Projective (ModuleCat.of Rbar M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective Rbar M := (IsProjective.iff_projective (R := Rbar) M).mpr inferInstance
    obtain ⟨f, hf⟩ := Module.projective_lifting_property
      (Finsupp.linearCombination Rbar (fun m : M => m)) LinearMap.id
      (fun m => ⟨Finsupp.single m 1, by simp⟩)
    let ret : Retract (ModuleCat.of R M) (ModuleCat.of R (M →₀ Rbar)) := {
      i := ModuleCat.ofHom (f.restrictScalars R)
      r := ModuleCat.ofHom ((Finsupp.linearCombination Rbar (fun m : M => m)).restrictScalars R)
      retract := by
        ext m
        exact LinearMap.congr_fun hf m
    }
    let mulX : (M →₀ R) →ₗ[R] (M →₀ R) := x • LinearMap.id
    let proj : (M →₀ R) →ₗ[R] (M →₀ Rbar) :=
      Finsupp.mapRange.linearMap (Ideal.Quotient.mkₐ R (Ideal.span {x})).toLinearMap
    have hmulX_inj : Function.Injective mulX := by
      intro u v huv
      ext m
      have hm : x * u m = x * v m := by
        have := congrArg (fun w => w m) huv
        simpa [mulX, smul_eq_mul] using this
      exact hreg hm
    have hproj_surj : Function.Surjective proj :=
      Finsupp.mapRange_surjective _ rfl Ideal.Quotient.mk_surjective
    have hrange_ker : LinearMap.range mulX = LinearMap.ker proj := by
      ext u
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨v, rfl⟩
        ext m
        change Ideal.Quotient.mk (Ideal.span {x}) (x * v m) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
      · intro hu
        have hmem : ∀ m, u m ∈ Ideal.span {x} := fun m => by
          rw [← Ideal.Quotient.eq_zero_iff_mem]
          exact congrArg (fun w => w m) hu
        choose v hv using fun m => Ideal.mem_span_singleton.mp (hmem m)
        refine ⟨Finsupp.onFinset u.support v (fun m hvm => ?_), ?_⟩
        · rw [Finsupp.mem_support_iff]
          intro hu0
          apply hvm
          apply hreg
          change x * v m = x * 0
          rw [mul_zero, ← hv m, hu0]
        · ext m
          change x * v m = u m
          exact (hv m).symm
    have : Projective (ModuleCat.of R (M →₀ R)) :=
      (IsProjective.iff_projective (R := R) (M →₀ R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ R)) 1 :=
      hasProjectiveDimensionLT_of_ge _ 1 2 (by decide)
    have : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_of_shortExact mulX proj hmulX_inj hproj_surj hrange_ker 0
    exact ret.hasProjectiveDimensionLT 2
  | n + 1, M, _, _, _, _, hM => by
    let Rbar := R ⧸ Ideal.span {x}
    let g : (M →₀ Rbar) →ₗ[Rbar] M := Finsupp.linearCombination Rbar (fun m : M => m)
    have hg : Function.Surjective g := fun m => ⟨Finsupp.single m 1, by simp [g]⟩
    let K := LinearMap.ker g
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of Rbar (M →₀ Rbar)) :=
      (IsProjective.iff_projective (R := Rbar) (M →₀ Rbar)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of Rbar K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    have hKR : HasProjectiveDimensionLE (ModuleCat.of R K) (n + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg n K hK
    have hP0 : HasProjectiveDimensionLE (ModuleCat.of Rbar (M →₀ Rbar)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have hPR1 : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) 1 :=
      hasProjectiveDimensionLE_restrictScalars_succ hreg 0 (M →₀ Rbar) hP0
    have hPR : HasProjectiveDimensionLE (ModuleCat.of R (M →₀ Rbar)) (n + 2) :=
      hasProjectiveDimensionLT_of_ge _ 2 (n + 3) (by omega)
    let fR : K →ₗ[R] (M →₀ Rbar) := K.subtype.restrictScalars R
    have hfR : Function.Injective fR := Subtype.val_injective
    have hexR : LinearMap.range fR = LinearMap.ker (g.restrictScalars R) := by
      ext v
      exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hv => ⟨⟨v, hv⟩, rfl⟩⟩
    exact hasProjectiveDimensionLE_of_shortExact (A := K) (B := M →₀ Rbar)
      fR (g.restrictScalars R) hfR hg hexR (n + 1)

lemma hasProjectiveDimensionLE_of_isRegularLocalRing_aux :
    ∀ (d : ℕ) (R : Type) [CommRing R] [IsRegularLocalRing R],
      (maximalIdeal R).spanFinrank = d →
      ∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
        HasProjectiveDimensionLE (ModuleCat.of R M) d
  | 0, R, _, _, hd, M, _, _, _ => by
    let : Field R := (isField_of_spanFinrank_maximalIdeal_zero hd).toField
    have : Projective (ModuleCat.of R M) :=
      (IsProjective.iff_projective (R := R) M).mp inferInstance
    exact (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
  | d + 1, R, _, _, hd, M, _, _, _ => by
    have : IsDomain R := isDomain_of_isRegularLocalRing R
    have hne_bot : maximalIdeal R ≠ ⊥ := by
      intro hbot
      have : (maximalIdeal R).spanFinrank = 0 := by simp [hbot]
      omega
    obtain ⟨x, hx, hx2, _⟩ := exists_notMem_sq_and_notMem_primes hne_bot Set.finite_empty
      (fun _ h => h.elim) (fun _ h => h.elim)
    have hx0 : x ≠ 0 := fun h => hx2 (h ▸ zero_mem _)
    have hregR : IsSMulRegular R x := IsSMulRegular.of_right_eq_zero_of_smul fun {a} h =>
      (mul_eq_zero.mp h).resolve_left hx0
    have hne : Ideal.span {x} ≠ ⊤ := fun h =>
      (maximalIdeal.isMaximal R).ne_top
        (top_unique (h ▸ (Ideal.span_singleton_le_iff_mem (maximalIdeal R)).mpr hx))
    let _ : IsLocalRing (R ⧸ Ideal.span {x}) := isLocalRing_quotient_of_ne_top hne
    have : IsRegularLocalRing (R ⧸ Ideal.span {x}) :=
      isRegularLocalRing_quotient_span_singleton hx hx2
    have hsf : (maximalIdeal (R ⧸ Ideal.span {x})).spanFinrank = d := by
      have := spanFinrank_maximalIdeal_quotient_span_singleton hx hx2
      omega
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let N := LinearMap.ker g
    have : Module.Finite R N := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian N)
    have hregN : IsSMulRegular N x := by
      intro a b hab
      ext i
      have hi : x * a.1 i = x * b.1 i := congrArg (fun v : N => v.1 i) hab
      exact hregR hi
    have : Module.Finite R (QuotSMulTop x N) :=
      Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.mkQ_surjective _)
    have : Module.Finite (R ⧸ Ideal.span {x}) (QuotSMulTop x N) :=
      Module.Finite.of_restrictScalars_finite R (R ⧸ Ideal.span {x}) (QuotSMulTop x N)
    have hQbar : HasProjectiveDimensionLE (ModuleCat.of (R ⧸ Ideal.span {x}) (QuotSMulTop x N)) d :=
      hasProjectiveDimensionLE_of_isRegularLocalRing_aux d (R ⧸ Ideal.span {x}) hsf (QuotSMulTop x N)
    have hQR : HasProjectiveDimensionLE (ModuleCat.of R (QuotSMulTop x N)) (d + 1) :=
      hasProjectiveDimensionLE_restrictScalars_succ hregR d (QuotSMulTop x N) hQbar
    have hpdQ : projectiveDimension (ModuleCat.of R (QuotSMulTop x N)) ≤ (d + 1 : ℕ) :=
      (projectiveDimension_le_iff _ _).mpr hQR
    have hpdEq := ModuleCat.projectiveDimension_quotSMulTop_eq_succ_of_isSMulRegular
      (ModuleCat.of R N) x hregN hx
    rw [hpdEq] at hpdQ
    have hpdN : projectiveDimension (ModuleCat.of R N) ≤ d := by
      rw [Nat.cast_add, Nat.cast_one] at hpdQ
      rw [← Nat.cast_one (R := WithBot ℕ∞)] at hpdQ
      exact ENat.WithBot.add_le_add_natCast_right_iff.mp hpdQ
    have hN : HasProjectiveDimensionLE (ModuleCat.of R N) d :=
      (projectiveDimension_le_iff _ _).mp hpdN
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) 0 :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mp inferInstance
    have : HasProjectiveDimensionLE (ModuleCat.of R (Fin k → R)) (d + 1) :=
      hasProjectiveDimensionLT_of_ge _ 1 (d + 2) (by omega)
    exact hasProjectiveDimensionLE_of_shortExact N.subtype g Subtype.val_injective hg
      (by ext v; simp [N]) d

lemma hasProjectiveDimensionLE_of_isRegularLocalRing {R : Type} [CommRing R] [IsRegularLocalRing R]
    (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    HasProjectiveDimensionLE (ModuleCat.of R M) (maximalIdeal R).spanFinrank :=
  hasProjectiveDimensionLE_of_isRegularLocalRing_aux (maximalIdeal R).spanFinrank R rfl M

/-! ### Section 3: Finite free resolutions -/

inductive HasFiniteFreeRes (R : Type) [CommRing R] :
    (M : Type) → [AddCommGroup M] → [Module R M] → ℕ → Prop
  | zero {M : Type} [AddCommGroup M] [Module R M] {k : ℕ} (e : M ≃ₗ[R] (Fin k → R)) :
      HasFiniteFreeRes R M 0
  | succ {M K : Type} [AddCommGroup M] [Module R M] [AddCommGroup K] [Module R K]
      {n k : ℕ} (f : K →ₗ[R] (Fin k → R)) (g : (Fin k → R) →ₗ[R] M)
      (hf : Function.Injective f) (hg : Function.Surjective g)
      (hex : LinearMap.range f = LinearMap.ker g)
      (hK : HasFiniteFreeRes R K n) :
      HasFiniteFreeRes R M (n + 1)

lemma HasFiniteFreeRes.of_linearEquiv {R : Type} [CommRing R]
    {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {n : ℕ} (e : M ≃ₗ[R] N) (h : HasFiniteFreeRes R M n) :
    HasFiniteFreeRes R N n := by
  cases h with
  | zero e0 => exact .zero (e.symm.trans e0)
  | succ f g hf hg hex hK =>
    refine .succ f (e.toLinearMap.comp g) hf (e.surjective.comp hg) ?_ hK
    rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, hex]

lemma hasFiniteFreeRes_of_hasProjectiveDimensionLE {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M],
      HasProjectiveDimensionLE (ModuleCat.of R M) n → HasFiniteFreeRes R M n
  | 0, M, _, _, _, hM => by
    have : Projective (ModuleCat.of R M) :=
      (projective_iff_hasProjectiveDimensionLE_zero _).mpr hM
    have : Module.Projective R M := (IsProjective.iff_projective (R := R) M).mpr inferInstance
    have : Module.Free R M := Module.free_of_flat_of_isLocalRing
    let b := Module.Free.chooseBasis R M
    have : Finite (Module.Free.ChooseBasisIndex R M) := Module.Finite.finite_basis b
    let : Fintype (Module.Free.ChooseBasisIndex R M) := Fintype.ofFinite _
    let eqv := Fintype.equivFin (Module.Free.ChooseBasisIndex R M)
    let e : M ≃ₗ[R] (Fin (Fintype.card (Module.Free.ChooseBasisIndex R M)) → R) :=
      (b.equivFun).trans (LinearEquiv.funCongrLeft R R eqv.symm)
    exact .zero e
  | n + 1, M, _, _, _, hM => by
    obtain ⟨k, g, hg⟩ := Module.Finite.exists_fin' R M
    let K := LinearMap.ker g
    have : Module.Finite R K := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian K)
    let S := g.shortComplexKer
    have hS : S.ShortExact := LinearMap.shortExact_shortComplexKer hg
    have : Projective (ModuleCat.of R (Fin k → R)) :=
      (IsProjective.iff_projective (R := R) (Fin k → R)).mp inferInstance
    have hK : HasProjectiveDimensionLE (ModuleCat.of R K) n :=
      (hS.hasProjectiveDimensionLT_X₃_iff n inferInstance).mp hM
    exact .succ K.subtype g Subtype.val_injective hg (by ext v; simp [K])
      (hasFiniteFreeRes_of_hasProjectiveDimensionLE n K hK)

lemma stably_free_of_projective_of_hasFiniteFreeRes {S : Type} [CommRing S]
    {n : ℕ} {P : Type} [AddCommGroup P] [Module S P]
    (hP : Module.Projective S P) (hres : HasFiniteFreeRes S P n) :
    ∃ a b : ℕ, Nonempty ((P × (Fin a → S)) ≃ₗ[S] (Fin b → S)) := by
  revert hP
  induction hres with
  | @zero P _ _ k e =>
    intro _
    let e0 : (P × (Fin 0 → S)) ≃ₗ[S] P := {
      toFun := Prod.fst
      invFun := fun p => (p, fun i => i.elim0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun ⟨_, f⟩ => Prod.ext rfl (funext fun i => i.elim0)
      right_inv := fun _ => rfl
    }
    exact ⟨0, k, ⟨e0.trans e⟩⟩
  | @succ P K _ _ _ _ n k f g hf hg hex hK ih =>
    intro hP
    obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
    have hgs : ∀ p : P, g (s p) = p := fun p => LinearMap.congr_fun hs p
    -- Split 0 → K → (Fin k → S) → P → 0 into (Fin k → S) ≃ₗ[S] P × K
    have hsplit : ∀ v : Fin k → S, v - s (g v) ∈ LinearMap.range f := fun v => by
      rw [hex, LinearMap.mem_ker, map_sub, hgs (g v), sub_self]
    choose retK hretK using hsplit
    let eSplit : (P × K) ≃ₗ[S] (Fin k → S) := {
      toFun := fun x => s x.1 + f x.2
      invFun := fun v => (g v, retK v)
      map_add' := fun x y => by simp [map_add]; abel
      map_smul' := fun c x => by simp [map_smul]
      left_inv := fun ⟨p, u⟩ => by
        apply Prod.ext
        · have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
        · apply hf
          rw [hretK]
          have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
          simp [map_add, hgs p, h0]
      right_inv := fun v => by
        change s (g v) + f (retK v) = v
        rw [hretK]
        abel
    }
    have hprojK : Module.Projective S K := by
      have : Module.Projective S (P × K) := Module.Projective.of_equiv eSplit.symm
      exact Module.Projective.of_split (LinearMap.inr S P K) (LinearMap.snd S P K)
        (by ext x; rfl)
    obtain ⟨a, b, ⟨eK⟩⟩ := ih hprojK
    refine ⟨b, k + a, ⟨?_⟩⟩
    have e1 : (P × (Fin b → S)) ≃ₗ[S] (P × (K × (Fin a → S))) :=
      LinearEquiv.prodCongr (LinearEquiv.refl S P) eK.symm
    have e2 : (P × (K × (Fin a → S))) ≃ₗ[S] ((P × K) × (Fin a → S)) :=
      LinearEquiv.prodAssoc S P K (Fin a → S) |>.symm
    have e3 : ((P × K) × (Fin a → S)) ≃ₗ[S] ((Fin k → S) × (Fin a → S)) :=
      LinearEquiv.prodCongr eSplit (LinearEquiv.refl S (Fin a → S))
    have e4 : ((Fin k → S) × (Fin a → S)) ≃ₗ[S] (Fin (k + a) → S) :=
      (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin a) S S).symm.trans
        (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm)
    exact e1.trans (e2.trans (e3.trans e4))

/-! ### Section 4: 2-out-of-3 closure of finite free resolutions -/

private noncomputable def finProdFinEquiv (S : Type) [CommRing S] (k l : ℕ) :
    ((Fin k → S) × (Fin l → S)) ≃ₗ[S] (Fin (k + l) → S) :=
  (LinearEquiv.sumArrowLequivProdArrow (Fin k) (Fin l) S S).symm.trans
    (LinearEquiv.funCongrLeft S S finSumFinEquiv.symm)

private lemma HasFiniteFreeRes.prod_fin {S : Type} [CommRing S]
    {M : Type} [AddCommGroup M] [Module S M] {d : ℕ}
    (h : HasFiniteFreeRes S M d) (l : ℕ) :
    HasFiniteFreeRes S (M × (Fin l → S)) d := by
  cases h with
  | @zero _ _ _ k e =>
    exact .zero ((LinearEquiv.prodCongr e (LinearEquiv.refl S (Fin l → S))).trans
      (finProdFinEquiv S k l))
  | @succ _ K _ _ _ _ n k f g hf hg hex hK =>
    let e := finProdFinEquiv S k l
    let f' : K →ₗ[S] (Fin (k + l) → S) :=
      e.toLinearMap.comp ((LinearMap.inl S (Fin k → S) (Fin l → S)).comp f)
    let g' : (Fin (k + l) → S) →ₗ[S] (M × (Fin l → S)) :=
      (g.prodMap LinearMap.id).comp e.symm.toLinearMap
    refine .succ f' g' ?_ ?_ ?_ hK
    · intro x y hxy
      have h1 : (f x, (0 : Fin l → S)) = (f y, (0 : Fin l → S)) := e.injective hxy
      exact hf (congrArg Prod.fst h1)
    · rintro ⟨m, w⟩
      obtain ⟨v, rfl⟩ := hg m
      exact ⟨e (v, w), by simp [g', e]⟩
    · ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, f', g', LinearMap.comp_apply,
        LinearEquiv.coe_coe, LinearMap.inl_apply, LinearMap.prodMap_apply, LinearMap.id_apply]
      constructor
      · rintro ⟨u, rfl⟩
        have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
        simp [h0]
      · intro hx
        have h1 : g (e.symm x).1 = 0 := congrArg Prod.fst hx
        have h2 : (e.symm x).2 = 0 := congrArg Prod.snd hx
        have hmem : (e.symm x).1 ∈ LinearMap.range f := hex ▸ LinearMap.mem_ker.mpr h1
        obtain ⟨u, hu⟩ := hmem
        refine ⟨u, ?_⟩
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Prod.ext hu h2.symm

private lemma exists_surj_fin_with_ffr_ker {S : Type} [CommRing S]
    {M : Type} [AddCommGroup M] [Module S M]
    (h : ∃ d, HasFiniteFreeRes S M d) :
    ∃ (k : ℕ) (K : Type) (_ : AddCommGroup K) (_ : Module S K)
      (f : K →ₗ[S] (Fin k → S)) (g : (Fin k → S) →ₗ[S] M),
      Function.Injective f ∧ Function.Surjective g ∧
      LinearMap.range f = LinearMap.ker g ∧ ∃ d', HasFiniteFreeRes S K d' := by
  obtain ⟨d, hd⟩ := h
  cases hd with
  | @zero _ _ _ k e =>
    refine ⟨k, Fin 0 → S, inferInstance, inferInstance, 0, e.symm.toLinearMap, ?_,
      e.symm.surjective, ?_, ⟨0, .zero (LinearEquiv.refl S _)⟩⟩
    · intro x y _
      funext i
      exact i.elim0
    · ext v
      simp
  | @succ _ K _ _ _ _ n k f g hf hg hex hK =>
    exact ⟨k, K, inferInstance, inferInstance, f, g, hf, hg, hex, ⟨n, hK⟩⟩

/-- Horseshoe lemma for finite free resolutions: `∃ d, HasFiniteFreeRes S · d` is closed under
extensions. -/
private lemma HasFiniteFreeRes.of_extension {S : Type} [CommRing S]
    {M'' : Type} [AddCommGroup M''] [Module S M''] {d'' : ℕ}
    (hM'' : HasFiniteFreeRes S M'' d'') :
    ∀ {M' M : Type} [AddCommGroup M'] [Module S M'] [AddCommGroup M] [Module S M]
      (ι : M' →ₗ[S] M) (π : M →ₗ[S] M''),
      Function.Injective ι → Function.Surjective π → LinearMap.range ι = LinearMap.ker π →
      (∃ d', HasFiniteFreeRes S M' d') → ∃ d, HasFiniteFreeRes S M d := by
  induction hM'' with
  | @zero M'' _ _ k e =>
    intro M' M _ _ _ _ ι π hι hπ hex ⟨d', hM'⟩
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π e.symm.toLinearMap hπ
    have hπs : ∀ v : Fin k → S, π (s v) = e.symm v := fun v => LinearMap.congr_fun hs v
    have hsplit : ∀ x : M, x - s (e (π x)) ∈ LinearMap.range ι := fun x => by
      rw [hex, LinearMap.mem_ker, map_sub, hπs, e.symm_apply_apply, sub_self]
    choose ret hret using hsplit
    let eSplit : (M' × (Fin k → S)) ≃ₗ[S] M := {
      toFun := fun p => ι p.1 + s p.2
      invFun := fun x => (ret x, e (π x))
      map_add' := fun p q => by simp [map_add]; abel
      map_smul' := fun c p => by simp [map_smul]
      left_inv := fun ⟨y, v⟩ => by
        have h0 : π (ι y) = 0 := LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self ι y)
        have hπval : π (ι y + s v) = e.symm v := by simp [map_add, h0, hπs]
        apply Prod.ext
        · apply hι
          rw [hret, hπval, e.apply_symm_apply]
          exact add_sub_cancel_right (ι y) (s v)
        · simp [hπval]
      right_inv := fun x => by
        change ι (ret x) + s (e (π x)) = x
        rw [hret, sub_add_cancel]
    }
    exact ⟨d', (hM'.prod_fin k).of_linearEquiv eSplit⟩
  | @succ M'' K'' _ _ _ _ n'' k'' f'' g'' hf'' hg'' hex'' hK'' ih =>
    intro M' M _ _ _ _ ι π hι hπ hex hM'
    obtain ⟨k', K', _, _, f', g', hf', hg', hex', hK'⟩ := exists_surj_fin_with_ffr_ker hM'
    obtain ⟨s, hs⟩ := Module.projective_lifting_property π g'' hπ
    have hπs : ∀ v : Fin k'' → S, π (s v) = g'' v := fun v => LinearMap.congr_fun hs v
    let eF := finProdFinEquiv S k' k''
    let G0 : ((Fin k' → S) × (Fin k'' → S)) →ₗ[S] M :=
      (ι.comp g').coprod s
    have hG0_apply : ∀ p : (Fin k' → S) × (Fin k'' → S), G0 p = ι (g' p.1) + s p.2 :=
      fun _ => rfl
    have hG0_surj : Function.Surjective G0 := by
      intro x
      obtain ⟨v'', hv''⟩ := hg'' (π x)
      have hmem : x - s v'' ∈ LinearMap.range ι := by
        rw [hex, LinearMap.mem_ker, map_sub, hπs, hv'', sub_self]
      obtain ⟨y, hy⟩ := hmem
      obtain ⟨v', hv'⟩ := hg' y
      refine ⟨(v', v''), ?_⟩
      rw [hG0_apply, hv', hy]
      abel
    let K := LinearMap.ker G0
    let α : K' →ₗ[S] K := {
      toFun := fun u' => ⟨(f' u', 0), by
        rw [LinearMap.mem_ker, hG0_apply]
        have h0 : g' (f' u') = 0 := LinearMap.mem_ker.mp (hex' ▸ LinearMap.mem_range_self f' u')
        simp [h0]⟩
      map_add' := fun x y => Subtype.ext (Prod.ext (map_add f' x y) (add_zero 0).symm)
      map_smul' := fun c x => Subtype.ext (Prod.ext (map_smul f' c x) (smul_zero c).symm)
    }
    have hα_inj : Function.Injective α := fun x y hxy =>
      hf' (congrArg (fun z : K => z.1.1) hxy)
    have hK_mem : ∀ z : K, z.1.2 ∈ LinearMap.range f'' := fun z => by
      rw [hex'', LinearMap.mem_ker]
      have hz : ι (g' z.1.1) + s z.1.2 = 0 := z.2
      have h0 : π (ι (g' z.1.1)) = 0 :=
        LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self ι (g' z.1.1))
      have := congrArg π hz
      rw [map_add, h0, zero_add, hπs, map_zero] at this
      exact this
    let ef'' := LinearEquiv.ofInjective f'' hf''
    let β : K →ₗ[S] K'' := {
      toFun := fun z => ef''.symm ⟨z.1.2, hK_mem z⟩
      map_add' := fun x y => by
        apply hf''
        change f'' (ef''.symm ⟨x.1.2 + y.1.2, _⟩) = f'' (ef''.symm _ + ef''.symm _)
        rw [map_add]
        simp [ef'']
      map_smul' := fun c x => by
        apply hf''
        change f'' (ef''.symm ⟨c • x.1.2, _⟩) = f'' (c • ef''.symm _)
        rw [map_smul]
        simp [ef'']
    }
    have hβ_spec : ∀ z : K, f'' (β z) = z.1.2 := fun z => by
      change (ef'' (ef''.symm ⟨z.1.2, hK_mem z⟩)).1 = z.1.2
      rw [ef''.apply_symm_apply]
    have hβ_surj : Function.Surjective β := by
      intro u''
      have hmem : s (f'' u'') ∈ LinearMap.range ι := by
        rw [hex, LinearMap.mem_ker, hπs]
        exact LinearMap.mem_ker.mp (hex'' ▸ LinearMap.mem_range_self f'' u'')
      obtain ⟨y, hy⟩ := hmem
      obtain ⟨v', hv'⟩ := hg' (-y)
      have hz : G0 (v', f'' u'') = 0 := by
        rw [hG0_apply, hv', map_neg, hy, neg_add_cancel]
      refine ⟨⟨(v', f'' u''), hz⟩, ?_⟩
      apply hf''
      rw [hβ_spec]
    have hexK : LinearMap.range α = LinearMap.ker β := by
      ext z
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨u', rfl⟩
        apply hf''
        rw [hβ_spec, map_zero]
        rfl
      · intro hβz
        have hz2 : z.1.2 = 0 := by
          rw [← hβ_spec z, hβz, map_zero]
        have hz1 : g' z.1.1 = 0 := by
          apply hι
          have hz : ι (g' z.1.1) + s z.1.2 = 0 := z.2
          rw [hz2, map_zero, add_zero] at hz
          rw [hz, map_zero]
        have hmem : z.1.1 ∈ LinearMap.range f' := hex' ▸ LinearMap.mem_ker.mpr hz1
        obtain ⟨u', hu'⟩ := hmem
        exact ⟨u', Subtype.ext (Prod.ext hu' hz2.symm)⟩
    obtain ⟨dK, hresK⟩ := ih α β hα_inj hβ_surj hexK hK'
    let G : (Fin (k' + k'') → S) →ₗ[S] M := G0.comp eF.symm.toLinearMap
    let F : K →ₗ[S] (Fin (k' + k'') → S) := eF.toLinearMap.comp K.subtype
    refine ⟨dK + 1, .succ F G ?_ ?_ ?_ hresK⟩
    · exact eF.injective.comp Subtype.val_injective
    · exact hG0_surj.comp eF.symm.surjective
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker, F, G, LinearMap.comp_apply,
        LinearEquiv.coe_coe, Submodule.coe_subtype]
      constructor
      · rintro ⟨u, rfl⟩
        rw [eF.symm_apply_apply]
        exact u.2
      · intro hv
        exact ⟨⟨eF.symm v, hv⟩, eF.apply_symm_apply v⟩

/-- Cokernel closure for finite free resolutions: in a short exact sequence `0 → M' → M → M'' → 0`,
if `M'` and `M` have finite free resolutions then so does `M''`. -/
private lemma HasFiniteFreeRes.of_cokernel {S : Type} [CommRing S]
    {M' M M'' : Type} [AddCommGroup M'] [Module S M']
    [AddCommGroup M] [Module S M] [AddCommGroup M''] [Module S M'']
    (ι : M' →ₗ[S] M) (π : M →ₗ[S] M'')
    (hι : Function.Injective ι) (hπ : Function.Surjective π)
    (hex : LinearMap.range ι = LinearMap.ker π)
    (hM' : ∃ d', HasFiniteFreeRes S M' d')
    (hM : ∃ d, HasFiniteFreeRes S M d) :
    ∃ d'', HasFiniteFreeRes S M'' d'' := by
  obtain ⟨k, K, _, _, f, g, hf, hg, hexK, hK⟩ := exists_surj_fin_with_ffr_ker hM
  let πg : (Fin k → S) →ₗ[S] M'' := π.comp g
  have hπg : Function.Surjective πg := hπ.comp hg
  let K₁ := LinearMap.ker πg
  let α : K →ₗ[S] K₁ := {
    toFun := fun u => ⟨f u, by
      change π (g (f u)) = 0
      have h0 : g (f u) = 0 := LinearMap.mem_ker.mp (hexK ▸ LinearMap.mem_range_self f u)
      rw [h0, map_zero]⟩
    map_add' := fun x y => Subtype.ext (map_add f x y)
    map_smul' := fun c x => Subtype.ext (map_smul f c x)
  }
  have hα_inj : Function.Injective α := fun x y hxy => hf (congrArg Subtype.val hxy)
  have hK₁_mem : ∀ z : K₁, g z.1 ∈ LinearMap.range ι := fun z =>
    hex ▸ LinearMap.mem_ker.mpr z.2
  let eι := LinearEquiv.ofInjective ι hι
  let β : K₁ →ₗ[S] M' := {
    toFun := fun z => eι.symm ⟨g z.1, hK₁_mem z⟩
    map_add' := fun x y => by
      apply hι
      have h1 : ι (eι.symm ⟨g (x + y).1, hK₁_mem (x + y)⟩) = g (x + y).1 :=
        congrArg Subtype.val (eι.apply_symm_apply _)
      have h2 : ι (eι.symm ⟨g x.1, hK₁_mem x⟩) = g x.1 :=
        congrArg Subtype.val (eι.apply_symm_apply _)
      have h3 : ι (eι.symm ⟨g y.1, hK₁_mem y⟩) = g y.1 :=
        congrArg Subtype.val (eι.apply_symm_apply _)
      rw [map_add, h1, h2, h3, Submodule.coe_add, map_add]
    map_smul' := fun c x => by
      apply hι
      have h1 : ι (eι.symm ⟨g (c • x).1, hK₁_mem (c • x)⟩) = g (c • x).1 :=
        congrArg Subtype.val (eι.apply_symm_apply _)
      have h2 : ι (eι.symm ⟨g x.1, hK₁_mem x⟩) = g x.1 :=
        congrArg Subtype.val (eι.apply_symm_apply _)
      change ι (eι.symm ⟨g (c • x).1, hK₁_mem (c • x)⟩) = ι (c • eι.symm ⟨g x.1, hK₁_mem x⟩)
      rw [h1, map_smul, h2, Submodule.coe_smul, map_smul]
  }
  have hβ_spec : ∀ z : K₁, ι (β z) = g z.1 := fun z => by
    change (eι (eι.symm ⟨g z.1, hK₁_mem z⟩)).1 = g z.1
    rw [eι.apply_symm_apply]
  have hβ_surj : Function.Surjective β := by
    intro y
    obtain ⟨v, hv⟩ := hg (ι y)
    have hvK₁ : πg v = 0 := by
      change π (g v) = 0
      rw [hv]
      exact LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self ι y)
    refine ⟨⟨v, hvK₁⟩, ?_⟩
    apply hι
    rw [hβ_spec, hv]
  have hex₁ : LinearMap.range α = LinearMap.ker β := by
    ext z
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      apply hι
      rw [hβ_spec, map_zero]
      exact LinearMap.mem_ker.mp (hexK ▸ LinearMap.mem_range_self f u)
    · intro hβz
      have hgz : g z.1 = 0 := by
        rw [← hβ_spec z, hβz, map_zero]
      obtain ⟨u, hu⟩ := hexK ▸ LinearMap.mem_ker.mpr hgz
      exact ⟨u, Subtype.ext hu⟩
  obtain ⟨d', hM'd⟩ := hM'
  obtain ⟨d₁, hK₁⟩ := hM'd.of_extension α β hα_inj hβ_surj hex₁ hK
  exact ⟨d₁ + 1, .succ K₁.subtype πg Subtype.val_injective hπg (by ext v; simp [K₁]) hK₁⟩

/-! ### Section 5: Flat base change `B → Polynomial B` and Grothendieck–Swan descent -/

private lemma HasFiniteFreeRes.baseChange_polynomial {B : Type} [CommRing B]
    {M : Type} [AddCommGroup M] [Module B M] {d : ℕ}
    (h : HasFiniteFreeRes B M d) :
    HasFiniteFreeRes (Polynomial B) (Polynomial B ⊗[B] M) d := by
  induction h with
  | @zero M _ _ k e =>
    let e1 : (Polynomial B ⊗[B] M) ≃ₗ[Polynomial B] (Polynomial B ⊗[B] (Fin k → B)) :=
      e.baseChange B (Polynomial B) M (Fin k → B)
    let e2 : (Polynomial B ⊗[B] (Fin k → B)) ≃ₗ[Polynomial B] (Fin k → Polynomial B) :=
      ((Pi.basisFun B (Fin k)).baseChange (Polynomial B)).equivFun
    exact .zero (e1.trans e2)
  | @succ M K _ _ _ _ n k f g hf hg hex hK ih =>
    let eF : (Polynomial B ⊗[B] (Fin k → B)) ≃ₗ[Polynomial B] (Fin k → Polynomial B) :=
      ((Pi.basisFun B (Fin k)).baseChange (Polynomial B)).equivFun
    let f' : (Polynomial B ⊗[B] K) →ₗ[Polynomial B] (Fin k → Polynomial B) :=
      eF.toLinearMap.comp (f.baseChange (Polynomial B))
    let g' : (Fin k → Polynomial B) →ₗ[Polynomial B] (Polynomial B ⊗[B] M) :=
      (g.baseChange (Polynomial B)).comp eF.symm.toLinearMap
    have hflat : Module.Flat B (Polynomial B) := inferInstance
    have hf_bc : Function.Injective (f.baseChange (Polynomial B)) :=
      Module.Flat.lTensor_preserves_injective_linearMap f hf
    have hg_bc : Function.Surjective (g.baseChange (Polynomial B)) :=
      LinearMap.lTensor_surjective (Polynomial B) hg
    have hex_bc : LinearMap.range (f.baseChange (Polynomial B)) =
        LinearMap.ker (g.baseChange (Polynomial B)) := by
      have hex0 : Function.Exact f g := LinearMap.exact_iff.mpr hex.symm
      have hex1 : Function.Exact (f.lTensor (Polynomial B)) (g.lTensor (Polynomial B)) :=
        lTensor_exact (Polynomial B) hex0 hg
      ext x
      have := hex1 x
      change (∃ y, f.lTensor (Polynomial B) y = x) ↔ g.lTensor (Polynomial B) x = 0
      exact this.symm
    refine .succ f' g' (eF.injective.comp hf_bc) (hg_bc.comp eF.symm.surjective) ?_ ih
    ext v
    simp only [LinearMap.mem_range, LinearMap.mem_ker, f', g', LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨u, rfl⟩
      rw [eF.symm_apply_apply]
      exact LinearMap.mem_ker.mp (hex_bc ▸ LinearMap.mem_range_self _ u)
    · intro hv
      obtain ⟨u, hu⟩ := hex_bc ▸ LinearMap.mem_ker.mpr hv
      exact ⟨u, by rw [hu, eF.apply_symm_apply]⟩

private noncomputable def polyTensorEquivFinsupp (B : Type) [CommRing B]
    (L : Type) [AddCommGroup L] [Module B L] :
    (Polynomial B ⊗[B] L) ≃ₗ[B] (ℕ →₀ L) :=
  (TensorProduct.congr (Polynomial.basisMonomials B).repr (LinearEquiv.refl B L)).trans
    (TensorProduct.finsuppScalarLeft B L ℕ)

private lemma polyTensorEquivFinsupp_tmul_apply {B : Type} [CommRing B]
    {L : Type} [AddCommGroup L] [Module B L] (p : Polynomial B) (y : L) (j : ℕ) :
    polyTensorEquivFinsupp B L (p ⊗ₜ[B] y) j = p.coeff j • y := by
  simp only [polyTensorEquivFinsupp, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.finsuppScalarLeft_apply_tmul_apply]
  rfl

private noncomputable def polyTensorEquivFinsuppSub {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M] (L : Submodule B M) :
    (Polynomial B ⊗[B] L) ≃ₗ[B] (ℕ →₀ L) :=
  polyTensorEquivFinsupp B L

private lemma polyTensorEquivFinsuppSub_tmul_apply {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M] (L : Submodule B M) (p : Polynomial B) (y : L) (j : ℕ) :
    polyTensorEquivFinsuppSub L (p ⊗ₜ[B] y) j = p.coeff j • y :=
  polyTensorEquivFinsupp_tmul_apply p y j

private noncomputable def polyTensorSingle {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M] (L : Submodule B M) (d : ℕ) (z : L) :
    Polynomial B ⊗[B] L :=
  (polyTensorEquivFinsuppSub L).symm (Finsupp.single d z)

private lemma subMap_zero {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (f : L0 →ₗ[B] L1) : f 0 = 0 :=
  map_zero f

private lemma polyTensorEquivFinsuppSub_single {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M] (L : Submodule B M) (d : ℕ) (z : L) (m : ℕ) :
    polyTensorEquivFinsuppSub L (polyTensorSingle L d z) m = if d = m then z else 0 := by
  simp [polyTensorSingle, Finsupp.single_apply]

private lemma hasFiniteFreeRes_baseChange_submodule {B M : Type} [CommRing B]
    [AddCommGroup M] [Module B M]
    (hB : ∀ (N : Type) [AddCommGroup N] [Module B N] [Module.Finite B N],
      ∃ d, HasFiniteFreeRes B N d)
    (L : Submodule B M) (hL : L.FG) :
    ∃ d, HasFiniteFreeRes (Polynomial B) (Polynomial B ⊗[B] L) d := by
  have : Module.Finite B L := Module.Finite.iff_fg.mpr hL
  obtain ⟨d, hd⟩ := hB L
  exact ⟨d, hd.baseChange_polynomial⟩

private def submoduleMapOfImage {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) {p q : Submodule R M} (h : ∀ x ∈ p, f x ∈ q) : p →ₗ[R] q :=
  (f.comp p.subtype).codRestrict q fun z => h z.1 z.2

private noncomputable def shiftSubMap {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1) :
    (Polynomial B ⊗[B] L0) →ₗ[Polynomial B] (Polynomial B ⊗[B] L1) :=
  TensorProduct.AlgebraTensorModule.lift
    { toFun := fun p =>
        { toFun := fun z => (p * Polynomial.X) ⊗ₜ[B] ι z - p ⊗ₜ[B] μ z
          map_add' := fun a b => by
            simp only [map_add, TensorProduct.tmul_add]
            abel
          map_smul' := fun b a => by
            simp only [map_smul, TensorProduct.tmul_smul, RingHom.id_apply, smul_sub] }
      map_add' := fun p q => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul,
          TensorProduct.add_tmul]
        abel
      map_smul' := fun r p => by
        ext z
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_assoc, smul_sub]
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul] }

private lemma shiftSubMap_tmul {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1) (p : Polynomial B) (z : L0) :
    shiftSubMap ι μ (p ⊗ₜ[B] z) = (p * Polynomial.X) ⊗ₜ[B] ι z - p ⊗ₜ[B] μ z := rfl

private lemma shiftSubMap_coord {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1)
    (ξ : Polynomial B ⊗[B] L0) (j : ℕ) :
    polyTensorEquivFinsuppSub L1 (shiftSubMap ι μ ξ) (j + 1) =
      ι (polyTensorEquivFinsuppSub L0 ξ j) - μ (polyTensorEquivFinsuppSub L0 ξ (j + 1)) := by
  refine TensorProduct.induction_on ξ ?_ ?_ ?_
  · simp
  · intro p z
    rw [shiftSubMap_tmul, map_sub, Finsupp.sub_apply, polyTensorEquivFinsuppSub_tmul_apply,
      polyTensorEquivFinsuppSub_tmul_apply, polyTensorEquivFinsuppSub_tmul_apply,
      polyTensorEquivFinsuppSub_tmul_apply, Polynomial.coeff_mul_X, map_smul, map_smul]
  · intro x y ihx ihy
    simp only [map_add, Finsupp.add_apply, ihx, ihy]
    abel

private lemma shiftSubMap_injective {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1) (hι : Function.Injective ι) :
    Function.Injective (shiftSubMap ι μ) := by
  classical
  let e0 := polyTensorEquivFinsuppSub L0
  let e1 := polyTensorEquivFinsuppSub L1
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  refine Classical.byContradiction fun hne => ?_
  have hu_ne : e0 ξ ≠ 0 := fun h => hne (e0.injective (by rw [h, map_zero]))
  have hsupp : (e0 ξ).support.Nonempty := Finsupp.support_nonempty_iff.mpr hu_ne
  let d := (e0 ξ).support.max' hsupp
  have hd_mem : d ∈ (e0 ξ).support := Finset.max'_mem _ hsupp
  have hd_ne : e0 ξ d ≠ 0 := Finsupp.mem_support_iff.mp hd_mem
  have hd1_zero : e0 ξ (d + 1) = 0 := by
    refine Classical.byContradiction fun h => ?_
    have hmem : d + 1 ∈ (e0 ξ).support := Finsupp.mem_support_iff.mpr h
    have hle := Finset.le_max' _ _ hmem
    omega
  have h0 : e1 (shiftSubMap ι μ ξ) (d + 1) = 0 := by rw [hξ, map_zero, Finsupp.zero_apply]
  rw [shiftSubMap_coord ι μ ξ d, hd1_zero, map_zero, sub_zero] at h0
  exact hd_ne (hι (by rw [h0, map_zero]))

private lemma shiftSubMap_zero {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1) :
    shiftSubMap ι μ 0 = 0 := map_zero _

private lemma shiftSubMap_add {B M : Type} [CommRing B] [AddCommGroup M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1) (x y : Polynomial B ⊗[B] L0) :
    shiftSubMap ι μ (x + y) = shiftSubMap ι μ x + shiftSubMap ι μ y := map_add _ x y

private lemma eval_shiftSubMap_eq_zero {B M : Type} [CommRing B] [AddCommGroup M]
    [Module (Polynomial B) M] [Module B M]
    {L0 L1 : Submodule B M} (ι μ : L0 →ₗ[B] L1)
    (ψ : (Polynomial B ⊗[B] L1) →ₗ[Polynomial B] M)
    (hψ_tmul : ∀ (p : Polynomial B) (z : L0), ψ ((p * Polynomial.X) ⊗ₜ[B] ι z) = ψ (p ⊗ₜ[B] μ z))
    (ξ : Polynomial B ⊗[B] L0) :
    ψ (shiftSubMap ι μ ξ) = 0 := by
  refine TensorProduct.induction_on ξ ?_ ?_ ?_
  · simp
  · intro p z
    rw [shiftSubMap_tmul, map_sub, hψ_tmul p z, sub_self]
  · intro x y ihx ihy
    rw [map_add, map_add, ihx, ihy, add_zero]

/-- Grothendieck–Swan polynomial-ring descent for finite free resolutions:
if `B` is Noetherian and every f.g. `B`-module has a finite free resolution,
then every f.g. `Polynomial B`-module has a finite free resolution. -/
private lemma hasFiniteFreeRes_polynomial (B : Type) [CommRing B] [IsNoetherianRing B]
    (hB : ∀ (M : Type) [AddCommGroup M] [Module B M] [Module.Finite B M],
      ∃ d, HasFiniteFreeRes B M d)
    (M : Type) [AddCommGroup M] [Module (Polynomial B) M] [Module.Finite (Polynomial B) M] :
    ∃ d, HasFiniteFreeRes (Polynomial B) M d := by
  let _ : Module B M := Module.compHom M Polynomial.C
  have : IsScalarTower B (Polynomial B) M :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  -- Step 1: Build the ascending filtration M₀ ≤ M₁ ≤ ... of f.g. B-submodules of M
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := Polynomial B) (M := M)
  let M0 : Submodule B M := Submodule.span B (S : Set M)
  have hM0_fg : M0.FG := ⟨S, rfl⟩
  let mulX : M →ₗ[B] M :=
    { toFun := fun x => (Polynomial.X : Polynomial B) • x
      map_add' := fun x y => smul_add _ x y
      map_smul' := fun b x => by
        change (Polynomial.X : Polynomial B) • (Polynomial.C b • x) =
          Polynomial.C b • ((Polynomial.X : Polynomial B) • x)
        rw [smul_smul, smul_smul, mul_comm] }
  let fil : ℕ → Submodule B M := fun k => Nat.rec M0 (fun _ acc => acc ⊔ acc.map mulX) k
  have hfil_zero : fil 0 = M0 := rfl
  have hfil_succ : ∀ k, fil (k + 1) = fil k ⊔ (fil k).map mulX := fun _ => rfl
  have hfil_fg : ∀ k, (fil k).FG := by
    intro k
    induction k with
    | zero => exact hM0_fg
    | succ k ih => exact ih.sup (ih.map mulX)
  have hfil_mono : Monotone fil := monotone_nat_of_le_succ fun k => le_sup_left
  have hX_fil : ∀ k {x : M}, x ∈ fil k → (Polynomial.X : Polynomial B) • x ∈ fil (k + 1) :=
    fun k _ hx => Submodule.mem_sup_right ⟨_, hx, rfl⟩
  have hXpow_fil : ∀ r k {x : M}, x ∈ fil k →
      (Polynomial.X : Polynomial B) ^ r • x ∈ fil (k + r) := by
    intro r
    induction r with
    | zero => intro k x hx; simpa using hx
    | succ r ih =>
      intro k x hx
      rw [pow_succ', mul_smul]
      exact hX_fil (k + r) (ih k hx)
  have hfil_decomp : ∀ k {x : M}, x ∈ fil (k + 1) →
      ∃ w ∈ fil k, ∃ z ∈ M0, x = w + (Polynomial.X : Polynomial B) ^ (k + 1) • z := by
    intro k
    induction k with
    | zero =>
      intro x hx
      rw [hfil_succ, Submodule.mem_sup] at hx
      obtain ⟨w, hw, _, ⟨z, hz, rfl⟩, rfl⟩ := hx
      exact ⟨w, hw, z, hz, by simp [mulX]⟩
    | succ k ih =>
      intro x hx
      rw [hfil_succ (k + 1), Submodule.mem_sup] at hx
      obtain ⟨w₁, hw₁, _, ⟨y, hy, rfl⟩, rfl⟩ := hx
      obtain ⟨w₂, hw₂, z, hz, rfl⟩ := ih hy
      refine ⟨w₁ + (Polynomial.X : Polynomial B) • w₂,
        Submodule.add_mem _ hw₁ (hX_fil k hw₂), z, hz, ?_⟩
      change w₁ + (Polynomial.X : Polynomial B) • (w₂ + (Polynomial.X : Polynomial B) ^ (k + 1) • z) =
        (w₁ + (Polynomial.X : Polynomial B) • w₂) + (Polynomial.X : Polynomial B) ^ (k + 2) • z
      rw [smul_add, smul_smul, ← pow_succ', ← add_assoc]
  -- Step 2: Stabilize the ascending chain K_r = {y ∈ M₀ | X^(r+1) • y ∈ fil r}
  let Kchain : ℕ →o Submodule B M0 := {
    toFun := fun r =>
      { carrier := {y : M0 | (Polynomial.X : Polynomial B) ^ (r + 1) • y.1 ∈ fil r}
        add_mem' := fun {a b} ha hb => by
          change (Polynomial.X : Polynomial B) ^ (r + 1) • (a.1 + b.1) ∈ fil r
          rw [smul_add]
          exact Submodule.add_mem _ ha hb
        zero_mem' := by simp
        smul_mem' := fun c {a} ha => by
          change (Polynomial.X : Polynomial B) ^ (r + 1) • (Polynomial.C c • a.1) ∈ fil r
          rw [smul_smul, mul_comm, ← smul_smul]
          exact Submodule.smul_mem _ c ha }
    monotone' := monotone_nat_of_le_succ fun r y hy => by
      change (Polynomial.X : Polynomial B) ^ (r + 2) • y.1 ∈ fil (r + 1)
      rw [pow_succ', mul_smul]
      exact hX_fil r hy
  }
  have : Module.Finite B M0 := Module.Finite.iff_fg.mpr hM0_fg
  have : IsNoetherian B M0 := isNoetherian_of_isNoetherianRing_of_finite B M0
  obtain ⟨N0, hN0⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance Kchain
  -- Work with N = N0 + 1 ≥ 1 so N - 1 = N0.
  let N := N0 + 1
  have hstab : ∀ k ≥ N0, ∀ {y : M}, y ∈ fil (k + 1) →
      (Polynomial.X : Polynomial B) • y ∈ fil (k + 1) → y ∈ fil k := by
    intro k hk y hy hXy
    obtain ⟨w, hw, z, hz, rfl⟩ := hfil_decomp k hy
    have hXw : (Polynomial.X : Polynomial B) • w ∈ fil (k + 1) := hX_fil k hw
    have hXz : (Polynomial.X : Polynomial B) ^ (k + 2) • z ∈ fil (k + 1) := by
      have h1 : (Polynomial.X : Polynomial B) • (w + (Polynomial.X : Polynomial B) ^ (k + 1) • z) -
          (Polynomial.X : Polynomial B) • w ∈ fil (k + 1) :=
        Submodule.sub_mem _ hXy hXw
      rw [smul_add, add_sub_cancel_left, smul_smul, ← pow_succ'] at h1
      exact h1
    have hzK : (⟨z, hz⟩ : M0) ∈ Kchain (k + 1) := hXz
    have hzN0 : (⟨z, hz⟩ : M0) ∈ Kchain N0 := by
      have heq := hN0 (k + 1) (by omega)
      rw [heq]
      exact hzK
    have hzN0_mem : (Polynomial.X : Polynomial B) ^ (N0 + 1) • z ∈ fil N0 := hzN0
    have hz_k : (Polynomial.X : Polynomial B) ^ (k + 1) • z ∈ fil k := by
      have hpow : (Polynomial.X : Polynomial B) ^ (k - N0) •
          ((Polynomial.X : Polynomial B) ^ (N0 + 1) • z) ∈ fil (N0 + (k - N0)) :=
        hXpow_fil (k - N0) N0 hzN0_mem
      rw [smul_smul, ← pow_add] at hpow
      have h1 : (k - N0) + (N0 + 1) = k + 1 := by omega
      have h2 : N0 + (k - N0) = k := by omega
      rwa [h1, h2] at hpow
    exact Submodule.add_mem _ hw hz_k
  have hstab_iter : ∀ t, ∀ {y : M}, y ∈ fil (N0 + 1) →
      (Polynomial.X : Polynomial B) ^ (t + 1) • y ∈ fil (N0 + 1 + t) → y ∈ fil N0 := by
    intro t
    induction t with
    | zero =>
      intro y hy hXy
      exact hstab N0 le_rfl hy (by simpa using hXy)
    | succ t ih =>
      intro y hy hXy
      have h1 : (Polynomial.X : Polynomial B) ^ (t + 1) • y ∈ fil (N0 + 1 + t + 1) :=
        hXpow_fil (t + 1) (N0 + 1) hy
      have h2 : (Polynomial.X : Polynomial B) • ((Polynomial.X : Polynomial B) ^ (t + 1) • y) ∈
          fil (N0 + 1 + t + 1) := by
        rw [smul_smul, ← pow_succ']
        simpa [Nat.add_assoc] using hXy
      have h3 : (Polynomial.X : Polynomial B) ^ (t + 1) • y ∈ fil (N0 + 1 + t) :=
        hstab (N0 + 1 + t) (by omega) h1 h2
      exact ih hy h3
  -- Step 3: Build 0 → B[X] ⊗_B fil N0 —Φ→ B[X] ⊗_B fil (N0+1) —ψ→ M → 0
  let L0 : Submodule B M := fil N0
  let L1 : Submodule B M := fil (N0 + 1)
  have hL01 : L0 ≤ L1 := hfil_mono (Nat.le_succ N0)
  let ι := Submodule.inclusion hL01
  let μ := submoduleMapOfImage mulX (p := L0) (q := L1) (fun _ hx => hX_fil N0 hx)
  let Φ := shiftSubMap ι μ
  have hΦ_tmul := shiftSubMap_tmul ι μ
  let ψBilin : Polynomial B →ₗ[Polynomial B] L1 →ₗ[B] M :=
    { toFun := fun p =>
        { toFun := fun y => p • y.1
          map_add' := fun a b => smul_add p a.1 b.1
          map_smul' := fun b a => by
            change p • (Polynomial.C b • a.1) = Polynomial.C b • (p • a.1)
            rw [smul_smul, smul_smul, mul_comm] }
      map_add' := fun p q => by ext y; exact add_smul p q y.1
      map_smul' := fun r p => by ext y; exact mul_smul r p y.1 }
  let ψ : (Polynomial B ⊗[B] L1) →ₗ[Polynomial B] M :=
    TensorProduct.AlgebraTensorModule.lift ψBilin
  have hψ_tmul : ∀ (p : Polynomial B) (y : L1), ψ (p ⊗ₜ[B] y) = p • y.1 := fun _ _ => rfl
  -- Verify surjectivity of ψ
  have hψ_surj : Function.Surjective ψ := by
    intro x
    have hx : x ∈ (⊤ : Submodule (Polynomial B) M) := trivial
    rw [← hS] at hx
    refine Submodule.span_induction (p := fun m _ => m ∈ LinearMap.range ψ) ?_ ?_ ?_ ?_ hx
    · intro s hs
      have hsL1 : s ∈ L1 := hfil_mono (Nat.zero_le (N0 + 1)) (Submodule.subset_span hs)
      exact ⟨(1 : Polynomial B) ⊗ₜ[B] ⟨s, hsL1⟩, by rw [hψ_tmul, one_smul]⟩
    · exact ⟨0, map_zero ψ⟩
    · rintro _ _ _ _ ⟨ξ₁, rfl⟩ ⟨ξ₂, rfl⟩
      exact ⟨ξ₁ + ξ₂, map_add ψ ξ₁ ξ₂⟩
    · rintro p _ _ ⟨ξ, rfl⟩
      exact ⟨p • ξ, map_smul ψ p ξ⟩
  -- Coordinate formulas via polyTensorEquivFinsuppSub
  let e0 := polyTensorEquivFinsuppSub L0
  let e1 := polyTensorEquivFinsuppSub L1
  have hΦ_coord := shiftSubMap_coord ι μ
  have hψ_coord : ∀ ξ,
      ψ ξ = (e1 ξ).sum (fun j y => (Polynomial.X : Polynomial B) ^ j • y.1) := by
    intro ξ
    refine TensorProduct.induction_on ξ ?_ ?_ ?_
    · simp
    · intro p y
      rw [hψ_tmul]
      have hsum : (e1 (p ⊗ₜ[B] y)).sum (fun j z => (Polynomial.X : Polynomial B) ^ j • z.1) =
          p.sum (fun j b => (Polynomial.X : Polynomial B) ^ j • (Polynomial.C b • y.1)) := by
        rw [Finsupp.sum, Polynomial.sum]
        have hsub : (e1 (p ⊗ₜ[B] y)).support ⊆ p.support := by
          intro j hj
          rw [Finsupp.mem_support_iff, polyTensorEquivFinsuppSub_tmul_apply] at hj
          rw [Polynomial.mem_support_iff]
          intro h0
          exact hj (by simp [h0])
        rw [Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun j _ => ?_
          rw [polyTensorEquivFinsuppSub_tmul_apply]
          rfl
        · intro j _ hj
          rw [Finsupp.notMem_support_iff, polyTensorEquivFinsuppSub_tmul_apply] at hj
          rw [polyTensorEquivFinsuppSub_tmul_apply, hj, Submodule.coe_zero, smul_zero]
      rw [hsum]
      conv_lhs => rw [p.as_sum_support_C_mul_X_pow]
      rw [Polynomial.sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    · intro x y ihx ihy
      rw [map_add, map_add, ihx, ihy, Finsupp.sum_add_index']
      · intro j; simp
      · intro j a b; simp [smul_add]
  -- Injectivity of Φ
  have hΦ_inj : Function.Injective Φ :=
    shiftSubMap_injective ι μ (Submodule.inclusion_injective hL01)
  -- Exactness: range Φ = ker ψ
  have hψΦ : ∀ ξ, ψ (Φ ξ) = 0 :=
    eval_shiftSubMap_eq_zero ι μ ψ fun p z => by
      rw [hψ_tmul, hψ_tmul]
      change (p * Polynomial.X) • z.1 = p • ((Polynomial.X : Polynomial B) • z.1)
      rw [mul_smul]
  have hker_le : ∀ D : ℕ, ∀ ξ,
      ψ ξ = 0 → (∀ j > D, e1 ξ j = 0) → ξ ∈ LinearMap.range Φ := by
    intro D
    induction D with
    | zero =>
      intro ξ hψ0 hdeg
      have he1_eq : e1 ξ = Finsupp.single 0 (e1 ξ 0) := by
        ext j
        cases j with
        | zero => simp
        | succ j => simp [hdeg (j + 1) (Nat.succ_pos j)]
      have h0 : (e1 ξ 0).1 = 0 := by
        have := hψ_coord ξ
        rw [hψ0, he1_eq, Finsupp.sum_single_index (by simp), pow_zero, one_smul] at this
        exact this.symm
      have he1_zero : e1 ξ = 0 := by
        rw [he1_eq, show e1 ξ 0 = 0 from Subtype.ext h0, Finsupp.single_zero]
      have hξ0 : ξ = 0 := e1.injective (by rw [he1_zero, map_zero])
      rw [hξ0]
      exact ⟨0, shiftSubMap_zero ι μ⟩
    | succ d ih =>
      intro ξ hψ0 hdeg
      let y := e1 ξ (d + 1)
      have hXdy_mem : (Polynomial.X : Polynomial B) ^ (d + 1) • y.1 ∈ fil (N0 + 1 + d) := by
        have hsum0 : ∑ j ∈ Finset.range (d + 2),
            (Polynomial.X : Polynomial B) ^ j • (e1 ξ j).1 = 0 := by
          have hsub : (e1 ξ).support ⊆ Finset.range (d + 2) := by
            intro j hj
            rw [Finset.mem_range]
            by_contra hge
            exact Finsupp.mem_support_iff.mp hj (hdeg j (by omega))
          have := hψ_coord ξ
          rw [hψ0, Finsupp.sum, Finset.sum_subset hsub] at this
          · exact this.symm
          · intro j _ hj
            rw [Finsupp.notMem_support_iff] at hj
            rw [hj, Submodule.coe_zero, smul_zero]
        rw [Finset.sum_range_succ] at hsum0
        have heq : (Polynomial.X : Polynomial B) ^ (d + 1) • y.1 =
            -(∑ j ∈ Finset.range (d + 1),
              (Polynomial.X : Polynomial B) ^ j • (e1 ξ j).1) := eq_neg_of_add_eq_zero_right hsum0
        rw [heq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
        have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        exact hfil_mono (by omega : N0 + 1 + j ≤ N0 + 1 + d) (hXpow_fil j (N0 + 1) (e1 ξ j).2)
      have hyL0 : y.1 ∈ L0 := hstab_iter d y.2 hXdy_mem
      let z : L0 := ⟨y.1, hyL0⟩
      let corr := polyTensorSingle L0 d z
      let ξ' := ξ - Φ corr
      have hψ' : ψ ξ' = 0 := by
        rw [map_sub, hψ0, hψΦ corr, sub_zero]
      have hdeg' : ∀ j > d, e1 ξ' j = 0 := by
        intro j hj
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        rw [map_sub, Finsupp.sub_apply, hΦ_coord corr k]
        have he0_corr := polyTensorEquivFinsuppSub_single L0 d z
        by_cases hk : k = d
        · subst k
          rw [he0_corr d, if_pos rfl, he0_corr (d + 1), if_neg (by omega), subMap_zero μ, sub_zero]
          apply Subtype.ext
          change (e1 ξ (d + 1)).1 - y.1 = 0
          exact sub_self y.1
        · have hkgt : k + 1 > d + 1 := by omega
          rw [hdeg (k + 1) hkgt, he0_corr k, if_neg (Ne.symm hk), he0_corr (k + 1),
            if_neg (by omega), subMap_zero ι, subMap_zero μ, sub_self, sub_self]
      obtain ⟨η, hη⟩ := ih ξ' hψ' hdeg'
      refine ⟨η + corr, ?_⟩
      rw [shiftSubMap_add ι μ, hη]
      exact sub_add_cancel ξ (Φ corr)
  have hex_seq : LinearMap.range Φ = LinearMap.ker ψ := by
    ext ξ
    simp only [LinearMap.mem_ker]
    constructor
    · rintro ⟨η, rfl⟩; exact hψΦ η
    · intro hψ0
      by_cases hne : (e1 ξ).support.Nonempty
      · exact hker_le ((e1 ξ).support.max' hne) ξ hψ0 fun j hj => by
          by_contra h
          have hle := Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr h)
          omega
      · exact hker_le 0 ξ hψ0 fun j _ => by
          rw [Finset.not_nonempty_iff_eq_empty] at hne
          have : j ∉ (e1 ξ).support := by rw [hne]; simp
          exact Finsupp.notMem_support_iff.mp this
  -- Step 4: Apply flat base change + cokernel closure
  exact HasFiniteFreeRes.of_cokernel Φ ψ hΦ_inj hψ_surj hex_seq
    (hasFiniteFreeRes_baseChange_submodule hB L0 (hfil_fg N0))
    (hasFiniteFreeRes_baseChange_submodule hB L1 (hfil_fg (N0 + 1)))

/-! ### Section 6: Transfer along ring equivalences and `MvPolynomial` induction -/

private structure TransferMod {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B) (M : Type) where
  val : M

private instance transferModAddCommGroup {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (M : Type) [AddCommGroup M] : AddCommGroup (TransferMod e M) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc a b c := by cases a; cases b; cases c; exact congrArg TransferMod.mk (add_assoc _ _ _)
  zero_add a := by cases a; exact congrArg TransferMod.mk (zero_add _)
  add_zero a := by cases a; exact congrArg TransferMod.mk (add_zero _)
  nsmul n x := ⟨n • x.val⟩
  zsmul n x := ⟨n • x.val⟩
  nsmul_zero x := by cases x; exact congrArg TransferMod.mk (zero_nsmul _)
  nsmul_succ n x := by cases x; exact congrArg TransferMod.mk (succ_nsmul _ _)
  zsmul_zero' x := by cases x; exact congrArg TransferMod.mk (zero_zsmul _)
  zsmul_succ' n x := by cases x; exact congrArg TransferMod.mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n x := by cases x; exact congrArg TransferMod.mk (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel a := by cases a; exact congrArg TransferMod.mk (neg_add_cancel _)
  add_comm a b := by cases a; cases b; exact congrArg TransferMod.mk (add_comm _ _)
  sub_eq_add_neg a b := by cases a; cases b; exact congrArg TransferMod.mk (sub_eq_add_neg _ _)

private instance transferModModule {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (M : Type) [AddCommGroup M] [Module A M] : Module B (TransferMod e M) where
  smul b x := ⟨e.symm b • x.val⟩
  one_smul x := by cases x; exact congrArg TransferMod.mk (by simp)
  mul_smul b₁ b₂ x := by
    cases x
    apply congrArg TransferMod.mk
    change e.symm (b₁ * b₂) • _ = e.symm b₁ • (e.symm b₂ • _)
    rw [map_mul, mul_smul]
  smul_zero b := congrArg TransferMod.mk (smul_zero _)
  smul_add b x y := by cases x; cases y; exact congrArg TransferMod.mk (smul_add _ _ _)
  add_smul b₁ b₂ x := by
    cases x
    apply congrArg TransferMod.mk
    change e.symm (b₁ + b₂) • _ = e.symm b₁ • _ + e.symm b₂ • _
    rw [map_add, add_smul]
  zero_smul x := by cases x; exact congrArg TransferMod.mk (by simp)

private lemma transferMod_finite {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B) (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite B (TransferMod e M) := by
  classical
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := A) (M := M)
  let mkT : M → TransferMod e M := TransferMod.mk
  refine ⟨⟨S.image mkT, ?_⟩⟩
  rw [eq_top_iff]
  rintro ⟨x⟩ _
  have hx : x ∈ Submodule.span A (S : Set M) := by rw [hS]; trivial
  refine Submodule.span_induction
    (p := fun m _ =>
      (⟨m⟩ : TransferMod e M) ∈ Submodule.span B ((S.image mkT : Finset (TransferMod e M)) : Set (TransferMod e M)))
    ?_ ?_ ?_ ?_ hx
  · intro s hs
    exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem mkT hs))
  · exact Submodule.zero_mem _
  · intro _ _ _ _ ha hb
    exact Submodule.add_mem _ ha hb
  · intro a y _ hy
    have hsmul : e a • (⟨y⟩ : TransferMod e M) = ⟨a • y⟩ := by
      change (⟨e.symm (e a) • y⟩ : TransferMod e M) = ⟨a • y⟩
      simp
    rw [← hsmul]
    exact Submodule.smul_mem _ (e a) hy

private lemma HasFiniteFreeRes.transfer {B A : Type} [CommRing B] [CommRing A] (e : B ≃+* A)
    {N : Type} [AddCommGroup N] [Module B N] {d : ℕ} (h : HasFiniteFreeRes B N d) :
    HasFiniteFreeRes A (TransferMod e N) d := by
  induction h with
  | @zero N _ _ k φ =>
    let ψ : TransferMod e N ≃ₗ[A] (Fin k → A) :=
      { toFun := fun x i => e (φ x.val i)
        invFun := fun v => ⟨φ.symm fun i => e.symm (v i)⟩
        map_add' := fun x y => funext fun i => by
          change e (φ (x.val + y.val) i) = e (φ x.val i) + e (φ y.val i)
          simp [map_add]
        map_smul' := fun a x => funext fun i => by
          change e (φ (e.symm a • x.val) i) = a * e (φ x.val i)
          simp [map_smul]
        left_inv := fun ⟨x⟩ => congrArg TransferMod.mk (by
          have : (fun i => e.symm (e (φ x i))) = φ x := funext fun i => e.symm_apply_apply _
          rw [this, φ.symm_apply_apply])
        right_inv := fun v => funext fun i => by
          simp }
    exact .zero ψ
  | @succ N K _ _ _ _ n k f g hf hg hex hK ih =>
    let f' : TransferMod e K →ₗ[A] (Fin k → A) :=
      { toFun := fun u i => e (f u.val i)
        map_add' := fun x y => funext fun i => by
          change e (f (x.val + y.val) i) = e (f x.val i) + e (f y.val i)
          simp [map_add]
        map_smul' := fun a x => funext fun i => by
          change e (f (e.symm a • x.val) i) = a * e (f x.val i)
          simp [map_smul] }
    let g' : (Fin k → A) →ₗ[A] TransferMod e N :=
      { toFun := fun v => ⟨g fun i => e.symm (v i)⟩
        map_add' := fun v w => congrArg TransferMod.mk (by
          have : (fun i => e.symm ((v + w) i)) = (fun i => e.symm (v i)) + (fun i => e.symm (w i)) :=
            funext fun i => map_add e.symm _ _
          rw [this, map_add])
        map_smul' := fun a v => congrArg TransferMod.mk (by
          have : (fun i => e.symm ((a • v) i)) = e.symm a • (fun i => e.symm (v i)) :=
            funext fun i => map_mul e.symm _ _
          rw [this, map_smul]; rfl) }
    refine .succ f' g' ?_ ?_ ?_ ih
    · intro ⟨x⟩ ⟨y⟩ hxy
      apply congrArg TransferMod.mk
      apply hf
      funext i
      exact e.injective (congrFun hxy i)
    · intro ⟨y⟩
      obtain ⟨v, rfl⟩ := hg y
      refine ⟨fun i => e (v i), congrArg TransferMod.mk ?_⟩
      have : (fun i => e.symm (e (v i))) = v := funext fun i => e.symm_apply_apply _
      rw [this]
    · ext v
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨⟨u⟩, rfl⟩
        apply congrArg TransferMod.mk
        change g (fun i => e.symm (e (f u i))) = 0
        have : (fun i => e.symm (e (f u i))) = f u := funext fun i => e.symm_apply_apply _
        rw [this]
        exact LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f u)
      · intro hv
        have hg0 : g (fun i => e.symm (v i)) = 0 := congrArg TransferMod.val hv
        obtain ⟨u, hu⟩ := hex ▸ LinearMap.mem_ker.mpr hg0
        refine ⟨⟨u⟩, funext fun i => ?_⟩
        change e (f u i) = v i
        rw [congrFun hu i, e.apply_symm_apply]

private lemma hasFiniteFreeRes_of_ringEquiv {A B : Type} [CommRing A] [CommRing B]
    (e : A ≃+* B)
    (hB : ∀ (N : Type) [AddCommGroup N] [Module B N] [Module.Finite B N],
      ∃ d, HasFiniteFreeRes B N d)
    (M : Type) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    ∃ d, HasFiniteFreeRes A M d := by
  have : Module.Finite B (TransferMod e M) := transferMod_finite e M
  obtain ⟨d, hd⟩ := hB (TransferMod e M)
  have hd' : HasFiniteFreeRes A (TransferMod e.symm (TransferMod e M)) d := hd.transfer e.symm
  let eqv : TransferMod e.symm (TransferMod e M) ≃ₗ[A] M :=
    { toFun := fun x => x.val.val
      invFun := fun m => ⟨⟨m⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by
        change e.symm (e a) • x.val.val = a • x.val.val
        simp
      left_inv := fun ⟨⟨_⟩⟩ => rfl
      right_inv := fun _ => rfl }
  exact ⟨d, hd'.of_linearEquiv eqv⟩

private lemma hasFiniteFreeRes_mvPolynomial (R : Type) [CommRing R] [IsRegularLocalRing R] :
    ∀ (n : ℕ) (M : Type) [AddCommGroup M] [Module (MvPolynomial (Fin n) R) M]
      [Module.Finite (MvPolynomial (Fin n) R) M],
      ∃ d, HasFiniteFreeRes (MvPolynomial (Fin n) R) M d := by
  intro n
  induction n with
  | zero =>
    intro M _ _ _
    refine hasFiniteFreeRes_of_ringEquiv (MvPolynomial.isEmptyRingEquiv R (Fin 0)) ?_ M
    intro N _ _ _
    exact ⟨(maximalIdeal R).spanFinrank,
      hasFiniteFreeRes_of_hasProjectiveDimensionLE (maximalIdeal R).spanFinrank N
        (hasProjectiveDimensionLE_of_isRegularLocalRing N)⟩
  | succ n ih =>
    intro M _ _ _
    let e : MvPolynomial (Fin (n + 1)) R ≃+* Polynomial (MvPolynomial (Fin n) R) :=
      (MvPolynomial.finSuccEquiv R n).toRingEquiv
    exact hasFiniteFreeRes_of_ringEquiv e (hasFiniteFreeRes_polynomial (MvPolynomial (Fin n) R) ih) M

/-! ### Section 7: Rank extraction at the generic point -/

private lemma stably_free_with_rank_ge_two {A P : Type} [CommRing A] [IsDomain A]
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (hres : ∃ d, HasFiniteFreeRes A P d)
    (hrank : 2 ≤ Module.rankAtStalk P ⟨(⊥ : Ideal A), inferInstance⟩) :
    ∃ m d : ℕ, 2 ≤ d ∧ Nonempty (((Fin m → A) × P) ≃ₗ[A] (Fin (d + m) → A)) := by
  obtain ⟨k, hk⟩ := hres
  obtain ⟨m, r, ⟨e0⟩⟩ := stably_free_of_projective_of_hasFiniteFreeRes inferInstance hk
  let e : ((Fin m → A) × P) ≃ₗ[A] (Fin r → A) := (LinearEquiv.prodComm A _ _).trans e0
  let p0 : PrimeSpectrum A := ⟨(⊥ : Ideal A), inferInstance⟩
  have hrank' : 2 ≤ Module.rankAtStalk P p0 := hrank
  have heq : Module.rankAtStalk (R := A) ((Fin m → A) × P) p0 =
      Module.rankAtStalk (R := A) (Fin r → A) p0 :=
    congrArg (fun f => f p0) (Module.rankAtStalk_eq_of_equiv e)
  simp only [Module.rankAtStalk_prod, Pi.add_apply,
    Module.rankAtStalk_eq_finrank_of_free (M := Fin m → A),
    Module.rankAtStalk_eq_finrank_of_free (M := Fin r → A),
    Pi.natCast_apply, Nat.cast_id, Module.finrank_fin_fun] at heq
  refine ⟨m, r - m, by omega, ⟨e.trans (LinearEquiv.funCongrLeft A A (finCongr (by omega)))⟩⟩

end OMA.BassQuillenStablyFree

theorem OMA.solution :
    OMA.R_wp_bass_quillen_conjecture_R1_H1_R2_H2_R1_H3_R1.H1 := by
  intro R _ _ _ _ _ n P _ _ _ _ _ hrank
  exact OMA.BassQuillenStablyFree.stably_free_with_rank_ge_two
    (OMA.BassQuillenStablyFree.hasFiniteFreeRes_mvPolynomial R n P) hrank
