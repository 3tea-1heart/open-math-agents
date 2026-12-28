import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge
/-
Alpöge–Anonymous–Claude Lean proofs: readable edition

Original source (the archives in original/, the Lean code derived from them in projects/, and the published
statements in statements/):
Copyright 2026 Levent Alpöge

Readable edition (renaming, edits, directory layout, tools), the explorer (explorer/), and the standalone statements
and bridges in further/ (whose definitions are copied from the original source; the bridges in
further/formal-conjectures/ also contain statements copied from Formal Conjectures,
https://github.com/google-deepmind/formal-conjectures, Apache License 2.0):
Copyright 2026 Andrew V. Sutherland

Licensed under the Apache License, Version 2.0 (see LICENSE). You may not use these files except in compliance
with the License. Unless required by applicable law or agreed to in writing, software distributed under the
License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
implied. See the License for the specific language governing permissions and limitations under the License.

The projects depend on Mathlib (https://github.com/leanprover-community/mathlib4), which is not included and is
licensed separately under the Apache License 2.0.
-/



/-!
# Upper bound for the order of a quotient of a narrow ray class group

The prime labels are trivial at primes of identity Frobenius.
No Artin symbol is assumed to factor through the ray quotient.
The argument uses only the convergence of the nonprincipal ray series,
even when their individual limits could vanish. Convergence bounds the
product above. A larger quotient would force divergence of that product.

This research draft assembles the common local counting, Mertens and
Euler estimates independently of the cyclic reciprocity input.
The last theorem is NormUpper.index_le. Its intended application is
the upper bound on A and X in normdiagram.H1.
Candidate parent SHA-256 c3c4dde511a42815ac54ccdcd470577668fe94b2609eb43c60be0eca1192edeb
-/

namespace NormUpper

open NumberField Filter UniqueFactorizationMonoid
open scoped Topology Classical

private theorem cancel :
  ∀ (I : Type) (s : ℕ → Finset I) (u : I → ℂ) (z : ℂ), z ≠ 1 →
    ∀ (f g : I → ℕ) (T : Finset ℕ) (v : ℕ → ℂ) (r C : ℝ), 0 ≤ C →
    (∀ n, ∀ i ∈ s n, f i ∈ T ∧ g i ∈ T ∧ v (f i) = u i ∧ v (g i) = z * u i) →
    (∀ n : ℕ, ∀ k ∈ T,
      |(((s n).filter (fun i => f i = k)).card : ℝ) -
        (((s n).filter (fun i => g i = k)).card : ℝ)| ≤ C * (n : ℝ)^r) →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, ‖∑ i ∈ s n, u i‖ ≤ B * (n : ℝ)^r := by
  intro I s u z hz f g T v r C hC hlift hdiff
  let B := (C * ∑ k ∈ T, ‖v k‖) / ‖1 - z‖
  have hp : 0 < ‖1 - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz.symm)
  refine ⟨B, by unfold B; positivity, fun n => ?_⟩
  let d := fun (q : I → ℕ) k => (((s n).filter (fun i => q i = k)).card : ℝ)
  have fibre (q : I → ℕ) (h : ∀ i ∈ s n, q i ∈ T) :
      (∑ i ∈ s n, v (q i)) = ∑ k ∈ T, (d q k : ℂ) * v k := by
    simpa only [d, Finset.sum_const, nsmul_eq_mul, Complex.ofReal_natCast] using
      (Finset.sum_fiberwise_of_maps_to' h v).symm
  have hsum : (1 - z) * (∑ i ∈ s n, u i) =
      ∑ k ∈ T, ((d f k - d g k : ℝ) : ℂ) * v k := by
    have hf : (∑ i ∈ s n, u i) = ∑ i ∈ s n, v (f i) :=
      Finset.sum_congr rfl fun i hi => (hlift n i hi).2.2.1.symm
    have hg : (∑ i ∈ s n, z * u i) = ∑ i ∈ s n, v (g i) :=
      Finset.sum_congr rfl fun i hi => (hlift n i hi).2.2.2.symm
    rw [sub_mul, one_mul, Finset.mul_sum, hf, hg, fibre f (fun i hi => (hlift n i hi).1),
      fibre g (fun i hi => (hlift n i hi).2.1), ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Complex.ofReal_sub, sub_mul]
  unfold B
  rw [div_mul_eq_mul_div₀, le_div_iff₀' hp, ← norm_mul, hsum]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun k hk => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_right_comm C]
  exact mul_le_mul_of_nonneg_right (hdiff n k hk) (norm_nonneg _)

def Count : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (M : Ideal (𝓞 D)), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter good
    ∀ J, good J → ∃ (q : Ideal (𝓞 D) → ℕ) (T : Finset ℕ) (r C : ℝ),
      0 < r ∧ r < 1 ∧ 0 ≤ C ∧ (∀ I, good I → q I ∈ T) ∧
      (∀ I K, good I → good K → q I = q K →
        ∃ x y : 𝓞 D, principal x ∧ principal y ∧
          I * Ideal.span {x} = K * Ideal.span {y}) ∧
      ∀ n : ℕ, ∀ k ∈ T,
        |(((s n).filter (fun I => q I = k)).card : ℝ) -
          (((s n).filter (fun I => q (J*I) = k)).card : ℝ)| ≤ C * (n : ℝ)^r

def Restore : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    ∀ F : Finset (Ideal (𝓞 D)), (∀ P ∈ F, Prime P) →
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
      (fun I => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I)
    ∀ r B : ℝ, 0 < r → r < 1 → 0 ≤ B →
    (∀ n : ℕ, ‖∑ I ∈ s n, c I‖ ≤ B * (n : ℝ)^r) →
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)

def Boundary : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : Ideal (𝓞 D) → ℂ),
    ∀ (c : Ideal (𝓞 D) →*₀ ℂ), (∀ I, ‖c I‖ ≤ 1) →
    (∀ P : Ideal (𝓞 D), Prime P → c P = u P) →
    (∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l)) →
      let z := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
        u P *
          (((P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm)) : ℝ) : ℂ)
      ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
        ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
          ‖(∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
            (1 - z t P))⁻¹ - l‖ ≤ ε

def Mass : Prop :=
  ∀ (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D)),
    (∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
        Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) →
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
    let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
      (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∑ P ∈ s n, w t P) - (Nat.card Gal(E/D) : ℝ) * (∑ P ∈ s n with a P = 1, w t P) ≤ C ∧
      (∑ P ∈ s n, (w t P)^2) ≤ C

namespace Classes

/-!
# Counting ideals by principal ray fibres

Choose for each ideal a complementary ideal whose product has a
totally positive generator congruent to one. Two resulting fibres
either coincide or are disjoint. The ordinary unit cone counts each
principal ideal with the torsion multiplicity. Its positive leading
term and the total ideal count then force finiteness, so no ray class
group construction is needed.
-/

open NumberField Filter
open scoped Classical Topology



open UniqueFactorizationMonoid

section

variable {D : Type} [Field D] [NumberField D]

private def good (M I : Ideal (𝓞 D)) : Prop :=
  I ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I

private def pos (M : Ideal (𝓞 D)) (x : 𝓞 D) : Prop :=
  x ≠ 0 ∧ x - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ (x : D)

private def ray (M I : Ideal (𝓞 D)) : Prop :=
  ∃ x, pos M x ∧ I = Ideal.span {x}

variable {M I J K A B : Ideal (𝓞 D)}

private lemma good_mul (hi : good M I) (hj : good M J) : good M (I*J) := by
  refine ⟨mul_ne_zero hi.1 hj.1, fun P hp hd => ?_⟩
  have h := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  exact (h.dvd_or_dvd hd).elim (hi.2 P hp) (hj.2 P hp)

private lemma good_left (h : ray M (I*A)) : good M I := by
  obtain ⟨x, hx, he⟩ := h
  have h0 : I*A ≠ 0 := by
    rw [he]
    exact Ideal.span_singleton_eq_bot.not.mpr hx.1
  refine ⟨left_ne_zero_of_mul h0, fun P hp hd => ?_⟩
  have hP := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  have hm : M ≤ P := Ideal.dvd_iff_le.mp
    (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp))
  have hxp : x ∈ P := by
    rw [← P.span_singleton_le_iff_mem, ← he]
    exact Ideal.dvd_iff_le.mp (dvd_mul_of_dvd_left hd A)
  exact (P.ne_top_iff_one.mp (Ideal.isPrime_of_prime hP).ne_top)
    (by simpa using P.sub_mem hxp (hm hx.2.1))

private lemma mul_ray (h : ray M I) (k : ray M J) : ray M (I*J) := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, rfl⟩ := k
  refine ⟨x*y, ⟨mul_ne_zero hx.1 hy.1, ?_, ?_⟩, Ideal.span_singleton_mul_span_singleton _ _⟩
  · rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_mul,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem x).mpr hx.2.1,
      (Ideal.Quotient.mk_eq_one_iff_sub_mem y).mpr hy.2.1, one_mul]
  intro σ
  change 0 < σ ((x : D)*(y : D))
  rw [map_mul]
  exact mul_pos (hx.2.2 σ) (hy.2.2 σ)

private lemma cancel_ray (h : ray M I) (k : ray M (I*J)) : ray M J := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨y, hy, he⟩ := k
  have hxy : x ∣ y := Ideal.span_singleton_le_span_singleton.mp
    (Ideal.dvd_iff_le.mp ⟨J, he.symm⟩)
  obtain ⟨z, rfl⟩ := hxy
  refine ⟨z, ⟨right_ne_zero_of_mul hy.1, ?_, ?_⟩,
    (Ideal.span_singleton_mul_right_inj hx.1).mp
      (he.trans (Ideal.span_singleton_mul_span_singleton _ _).symm)⟩
  · have hmod := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hy.2.1
    rw [map_mul, (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mpr hx.2.1, one_mul] at hmod
    exact (Ideal.Quotient.mk_eq_one_iff_sub_mem _).mp hmod
  intro σ
  have hp : 0 < σ ((x : D)*(z : D)) := hy.2.2 σ
  rw [map_mul] at hp
  exact pos_of_mul_pos_right hp (hx.2.2 σ).le

private lemma coincide (ha : ray M (I*A)) (hb : ray M (I*B)) (hk : ray M (K*A)) :
    ray M (K*B) := by
  apply cancel_ray ha
  rw [show I*A*(K*B) = I*B*(K*A) by ac_rfl]
  exact mul_ray hb hk

private lemma complement (hm : M ≠ 0) (h : good M I) :
    ∃ A, good M A ∧ ray M (I*A) := by
  have hcop : IsCoprime I M := by
    refine Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_
    have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
    have hP : P ∈ normalizedFactors M :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
        ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
    exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)
  have hex : ∃ x ∈ I, x ≠ 0 ∧ x - 1 ∈ M := by
    by_cases htop : M = ⊤
    · obtain ⟨x, hx, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h.1
      exact ⟨x, hx, h0, by simp [htop]⟩
    obtain ⟨x, hx, y, hy, he⟩ := Ideal.isCoprime_iff_exists.mp hcop
    have h0 : x ≠ 0 := by
      intro hz
      rw [hz, zero_add] at he
      exact (M.ne_top_iff_one.mp htop) (he ▸ hy)
    exact ⟨x, hx, h0, by rw [← he]; simpa using M.neg_mem hy⟩
  obtain ⟨x, hx, h0, hm'⟩ := hex
  have hp : pos M (x*x) := by
    refine ⟨mul_ne_zero h0 h0, ?_, ?_⟩
    · rw [← Ideal.Quotient.mk_eq_one_iff_sub_mem, map_mul,
        (Ideal.Quotient.mk_eq_one_iff_sub_mem x).mpr hm', one_mul]
    intro σ
    change 0 < σ ((x : D)*(x : D))
    rw [map_mul, ← sq]
    exact sq_pos_of_ne_zero ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr h0))
  have hd : I ∣ Ideal.span {x*x} :=
    Ideal.dvd_iff_le.mpr (I.span_singleton_le_iff_mem.mpr (I.mul_mem_left _ hx))
  obtain ⟨A, ha⟩ := hd
  have hia : ray M (I*A) := ⟨_, hp, ha.symm⟩
  exact ⟨A, good_left (show ray M (A*I) by rw [mul_comm]; exact hia), hia⟩

private lemma card_bound (D : Type) [Field D] [NumberField D] :
    ∃ B : ℝ, ∀ᶠ n : ℕ in atTop, (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).card : ℝ) ≤ B * n := by
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  have ht : Tendsto (fun n : ℕ => ((s n).card : ℝ) / n) atTop
      (𝓝 (dedekindZeta_residue D)) := by
    refine ((NumberField.Ideal.tendsto_norm_le_div_atTop D).comp
      tendsto_natCast_atTop_atTop).congr ?_
    intro n
    have hc : Nat.card {I : Ideal (𝓞 D) // I.absNorm ≤ n} = (s n).card := by
      rw [← Nat.card_eq_finsetCard]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun I => by simp [s])
    simp only [Function.comp_apply, Nat.cast_le, hc]
  refine ⟨dedekindZeta_residue D + 1, ?_⟩
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_one _)), eventually_gt_atTop 0] with n hn hn0
  exact ((div_lt_iff₀ (Nat.cast_pos.mpr hn0)).mp hn).le

end

def H1 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (M : Ideal (𝓞 D)), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    ∃ r L : ℝ, 0 < r ∧ r < 1 ∧ 0 < L ∧ ∀ A, good A →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        |(Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)} : ℝ) - L * n| ≤ C * (n : ℝ)^r

def H2 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (A : Ideal (𝓞 D)), A ≠ 0 →
    ∀ (principal : 𝓞 D → Prop), (∀ x, principal x → x ≠ 0) → ∀ n : ℕ,
      (((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
        (fun I => ∃ x, principal x ∧ I*A = Ideal.span {x})).card * NumberField.Units.torsionOrder D =
        Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)}

def H3 : Prop :=
  ∀ (I Y : Type) [DecidableEq Y] (s : ℕ → Finset I) (f g : I → Y) (t L r : ℝ),
    0 < t → 0 < L → r < 1 →
    (∃ B : ℝ, ∀ᶠ n : ℕ in atTop, ((s n).card : ℝ) ≤ B * n) →
    (∀ y : Y, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun i => f i = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r ∧
      |(((s n).filter (fun i => g i = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r) →
    ∃ (q : Y → ℕ) (T : Finset ℕ) (C : ℝ), Function.Injective q ∧
      (∀ y, q y ∈ T) ∧ 0 ≤ C ∧ ∀ n : ℕ, ∀ k ∈ T,
        |(((s n).filter (fun i => q (f i) = k)).card : ℝ) -
          (((s n).filter (fun i => q (g i) = k)).card : ℝ)| ≤ C * (n : ℝ)^r

theorem main : H1 → H2 → H3 → Count := by
  intro lattice fibre uniform D _ _ M hm
  dsimp only
  intro J hj
  let box := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let s := fun n => (box n).filter (fun I => I ≠ 0 ∧
    ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I)
  obtain ⟨r, L, hr, hr1, hL, hgeo⟩ := lattice D M hm
  let t := (NumberField.Units.torsionOrder D : ℝ)
  have ht : 0 < t := Nat.cast_pos.mpr (NumberField.Units.torsionOrder_pos D)
  have hcount (B) (hb : good M B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun I => ray M (I*B))).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r := by
    obtain ⟨C, hC, h⟩ := hgeo B hb
    refine ⟨C, hC, fun n => ?_⟩
    have hs : (s n).filter (fun I => ray M (I*B)) =
        (box n).filter (fun I => ray M (I*B)) := by
      ext I
      simp only [s, Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, good_left h.2⟩, h.2⟩⟩
    rw [hs, show t = (NumberField.Units.torsionOrder D : ℝ) from rfl, ← Nat.cast_mul]
    have hf : ((box n).filter (fun I => ray M (I*B))).card *
        NumberField.Units.torsionOrder D = Nat.card {x : 𝓞 D //
          x ∈ B ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * B.absNorm ∧
          ∃ u : (𝓞 D)ˣ, pos M (x * u.val)} :=
      fibre D B hb.1 (pos M) (fun _ hx => hx.1) n
    rw [hf]
    exact h n
  let U := {I : Ideal (𝓞 D) // good M I}
  choose A hA hu using (fun I : U => complement hm I.property)
  let F := fun I : U => {K | ray M (K*A I)}
  let Y := Set.range F
  let rep := fun I => if h : good M I then (⟨I, h⟩ : U) else (⟨J, hj⟩ : U)
  let f := fun I => (⟨F (rep I), Set.mem_range_self _⟩ : Y)
  have key (I) (hi : good M I) : ray M (I*A (rep I)) := by
    have he : (rep I).val = I := by simp [rep, hi]
    have hh := hu (rep I)
    rw [he] at hh
    exact hh
  have test (I) (hi : good M I) (K : U) :
      f I = (⟨F K, Set.mem_range_self _⟩ : Y) ↔ ray M (I*A K) := by
    have hh := key I hi
    constructor
    · intro h
      have he : F (rep I) = F K := congrArg Subtype.val h
      exact (show I ∈ F K by rw [← he]; exact hh)
    · intro h
      apply Subtype.ext
      exact Set.ext fun T => ⟨coincide hh h, coincide h hh⟩
  let g := fun I => f (J*I)
  have hboth (y : Y) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(((s n).filter (fun I => f I = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r ∧
      |(((s n).filter (fun I => g I = y)).card : ℝ) * t - L * n| ≤ C * (n : ℝ)^r := by
    rcases y with ⟨_, K, rfl⟩
    obtain ⟨C, hC, h⟩ := hcount (A K) (hA K)
    obtain ⟨B, hB, k⟩ := hcount (J*A K) (good_mul hj (hA K))
    refine ⟨max C B, le_max_of_le_left hC, fun n => ?_⟩
    have he : (s n).filter (fun I => f I = (⟨F K, Set.mem_range_self _⟩ : Y)) =
        (s n).filter (fun I => ray M (I*A K)) := by
      ext I
      simp only [s, Finset.mem_filter]
      exact and_congr_right fun hi => test I hi.2 K
    have he' : (s n).filter (fun I => g I = (⟨F K, Set.mem_range_self _⟩ : Y)) =
        (s n).filter (fun I => ray M (I*(J*A K))) := by
      ext I
      simp only [s, Finset.mem_filter]
      refine and_congr_right fun hi => ?_
      unfold g
      rw [test _ (good_mul hj hi.2) K,
        show J*I*A K = I*(J*A K) by ac_rfl]
    rw [he, he']
    exact ⟨(h n).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)),
      (k n).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  obtain ⟨B, hB⟩ := card_bound D
  obtain ⟨q, T, C, hq, hT, hC, herr⟩ := uniform _ Y s f g t L r ht hL hr1
    ⟨B, hB.mono fun n hn => (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans hn⟩ hboth
  refine ⟨fun I => q (f I), T, r, C, hr, hr1, hC, fun I _ => hT _, ?_, herr⟩
  intro I K hi hk he
  obtain ⟨y, hy, hey⟩ := (test I hi (rep K)).mp (hq he)
  obtain ⟨x, hx, hex⟩ := key K hk
  refine ⟨x, y, hx, hy, ?_⟩
  rw [← hex, ← hey]
  ac_rfl

end Classes

namespace Geometry

/-!
# A signed cone and its translated ideal lattices

Dilate the cone by the degree root of the norm cutoff. The lattice
covolume contributes exactly the ideal norm. A boundary estimate of
order one less than the dimension gives a power saving, also in degree
one. Group the allowable sign and residue conditions only afterwards.
-/

open NumberField Filter
open scoped Classical Topology



open MeasureTheory NumberField.mixedEmbedding UniqueFactorizationMonoid
open scoped nonZeroDivisors Pointwise

def H1 : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (S : Set E), Bornology.IsBounded S → MeasurableSet S →
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset E,
      (T.card : ℝ) ≤ B * t^(Module.finrank ℝ E - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B) →
    ∀ (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z : E),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 1 ≤ t →
      let X := {x : E // x - z ∈ Λ ∧ x ∈ t • S}
      Finite X ∧ |(Nat.card X : ℝ) * ZLattice.covolume Λ μ -
        μ.real S * t^(Module.finrank ℝ E)| ≤ C * t^(Module.finrank ℝ E - 1)

def H2 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (u : (𝓞 D)ˣ),
    ∃ S : Set (mixedEmbedding.mixedSpace D), Bornology.IsBounded S ∧
      MeasurableSet S ∧ 0 < volume.real S ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset (mixedEmbedding.mixedSpace D),
      (T.card : ℝ) ≤ B * t^(Module.finrank ℝ (mixedEmbedding.mixedSpace D) - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B) ∧
    ∀ (x : 𝓞 D) (t : ℝ), 0 < t →
      (mixedEmbedding D (x : D) ∈ t • S ↔
        mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
        ((Ideal.span {x}).absNorm : ℝ) ≤ t^(Module.finrank ℚ D) ∧
        ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)))

def H3 : Prop :=
  ∀ (D : Type) [Field D] [NumberField D] (r : ℝ), 0 < r →
    (∀ u : (𝓞 D)ˣ, ∃ L : ℝ, 0 < L ∧ ∀ J : Ideal (𝓞 D), J ≠ 0 →
      ∀ z : 𝓞 D, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
        let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
        Finite X ∧ |(Nat.card X : ℝ) - L * n / J.absNorm| ≤ C * (n : ℝ)^r) →
    ∀ M : Ideal (𝓞 D), M ≠ 0 →
    let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
      ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
    let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
      ∀ σ : D →+* ℝ, 0 < σ (x : D)
    ∃ L : ℝ, 0 < L ∧ ∀ A, good A →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
        |(Nat.card {x : 𝓞 D //
          x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
          ∃ u : (𝓞 D)ˣ, principal (x * u.val)} : ℝ) - L * n| ≤ C * (n : ℝ)^r

theorem main : H1 → H2 → H3 → Classes.H1 := by
  intro estimate cone partition D _ _ M hm
  let d := Module.finrank ℚ D
  have hd : 0 < d := Module.finrank_pos
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  let b := (d : ℝ)⁻¹
  have hb : 0 < b := inv_pos.mpr hd'
  have hbd : b * (d : ℝ) = 1 := inv_mul_cancel₀ hd'.ne'
  let r := b * ((d-1 : ℕ) : ℝ) + b/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1 := by
    unfold r
    rw [Nat.cast_sub hd, Nat.cast_one]
    linarith only [hb, hbd]
  refine ⟨r, ?_⟩
  have single : ∀ u : (𝓞 D)ˣ, ∃ L : ℝ, 0 < L ∧ ∀ J : Ideal (𝓞 D), J ≠ 0 →
      ∀ z : 𝓞 D, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n →
        let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
        Finite X ∧ |(Nat.card X : ℝ) - L * n / J.absNorm| ≤ C * (n : ℝ)^r := by
    intro u
    obtain ⟨S, hS, hmeas, hv, hnet, hcone⟩ := cone D u
    let v := ZLattice.covolume (mixedEmbedding.integerLattice D) volume
    have hv' : 0 < v := ZLattice.covolume_pos _ _
    refine ⟨volume.real S / v, div_pos hv hv', ?_⟩
    intro J hj z
    let J' : (Ideal (𝓞 D))⁰ := ⟨J, mem_nonZeroDivisors_of_ne_zero hj⟩
    let Λ := idealLattice D (FractionalIdeal.mk0 D J')
    let e := (mixedEmbedding D).comp (algebraMap (𝓞 D) D)
    have hi : Function.Injective e := (mixedEmbedding_injective D).comp RingOfIntegers.coe_injective
    have mem (y : mixedSpace D) : y ∈ Λ ↔ ∃ x ∈ J, e x = y := by
      unfold Λ
      rw [mem_idealLattice]
      constructor
      · rintro ⟨a, ha, h⟩
        change a ∈ ((FractionalIdeal.mk0 D J').val : FractionalIdeal (𝓞 D)⁰ D) at ha
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal] at ha
        obtain ⟨x, hx, rfl⟩ := ha
        exact ⟨x, hx, h⟩
      · rintro ⟨x, hx, rfl⟩
        refine ⟨algebraMap (𝓞 D) D x, ?_, rfl⟩
        change algebraMap (𝓞 D) D x ∈
          ((FractionalIdeal.mk0 D J').val : FractionalIdeal (𝓞 D)⁰ D)
        rw [FractionalIdeal.coe_mk0, FractionalIdeal.mem_coeIdeal]
        exact ⟨x, hx, rfl⟩
    let c := ZLattice.covolume Λ volume
    have hc : 0 < c := ZLattice.covolume_pos _ _
    have hcv : c = (J.absNorm : ℝ) * v := by
      unfold c Λ v
      rw [covolume_idealLattice, covolume_integerLattice, FractionalIdeal.coe_mk0,
        FractionalIdeal.coeIdeal_absNorm, Rat.cast_natCast, mul_assoc] <;> rfl
    obtain ⟨C, hC, he⟩ := estimate _ volume S hS hmeas hnet Λ (e z)
    refine ⟨C / c, div_nonneg hC hc.le, ?_⟩
    intro n hn
    let X := {x : 𝓞 D // x - z ∈ J ∧
          mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
          (Ideal.span {x}).absNorm ≤ n ∧
          ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))}
    let t := (n : ℝ)^b
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have ht : 1 ≤ t := Real.one_le_rpow hn1 hb.le
    have htn : t ^ d = (n : ℝ) := by
      rw [show t = (n : ℝ)^b from rfl, ← Real.rpow_mul_natCast (by positivity), hbd,
        Real.rpow_one]
    let Y := {y : mixedSpace D // y - e z ∈ Λ ∧ y ∈ t • S}
    have test (x : 𝓞 D) : e x ∈ t • S ↔
        e x ∈ fundamentalCone D ∧ (Ideal.span {x}).absNorm ≤ n ∧
        ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)) := by
      rw [← Nat.cast_le (α := ℝ), ← htn]
      exact hcone x t (zero_lt_one.trans_le ht)
    let f : X → Y := fun x => ⟨e x.val, (mem _).mpr
      ⟨x.val-z, x.property.1, map_sub _ _ _⟩, (test _).mpr x.property.2⟩
    have hbij : Function.Bijective f := by
      refine ⟨fun x y h => Subtype.ext (hi (congrArg Subtype.val h)), ?_⟩
      rintro ⟨y, hy, hys⟩
      obtain ⟨a, ha, hea⟩ := (mem _).mp hy
      have hey : e (a+z) = y := by rw [map_add, hea, sub_add_cancel]
      exact ⟨⟨a+z, by simpa using ha, (test _).mp (by rw [hey]; exact hys)⟩, Subtype.ext hey⟩
    let F := Equiv.ofBijective f hbij
    obtain ⟨hfin, hest⟩ := he t ht
    letI : Finite Y := hfin
    refine ⟨Finite.of_injective f hbij.1, ?_⟩
    have hp : 0 < (J.absNorm : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hj))
    have hpow : t ^ (d - 1) ≤ (n : ℝ)^r := by
      unfold t
      rw [← Real.rpow_mul_natCast (by positivity)]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (le_add_of_nonneg_right (by positivity))
    rw [mixedEmbedding.finrank D] at hest
    change |(Nat.card X : ℝ) - volume.real S / v * n / J.absNorm| ≤ C / c * (n : ℝ)^r
    rw [div_mul_eq_mul_div₀ C ((n : ℝ)^r) c, le_div_iff₀ hc]
    refine le_trans ?_ (hest.trans (mul_le_mul_of_nonneg_left hpow hC))
    change _ ≤ |(Nat.card Y : ℝ) * c - volume.real S * t^d|
    apply le_of_eq
    rw [← Nat.card_congr F, htn, ← abs_of_pos hc, ← abs_mul, abs_of_pos hc, hcv]
    congr 1
    field_simp <;> ring
  obtain ⟨L, hL, h⟩ := partition D r hr single M hm
  exact ⟨L, hr, hr', hL, h⟩

end Geometry

namespace Cone

/-!
# Counting the generators of a ray-principal ideal

Each nonzero principal ideal has a generator in the ordinary unit
cone. Its remaining generators in that cone differ by precisely the
torsion units. This argument permits any restriction on the initial
generator, including congruences and real signs.
-/

open NumberField Filter
open scoped Classical Topology

open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units

theorem proof : Classes.H2 := by
  intro D _ _ A hA principal hp n
  let S := ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
    (fun I => ∃ x, principal x ∧ I*A = Ideal.span {x})
  let X := {x : 𝓞 D //
    x ∈ A ∧ mixedEmbedding D (x : D) ∈ mixedEmbedding.fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧
    ∃ u : (𝓞 D)ˣ, principal (x * u.val)}
  let E := fun x : 𝓞 D => mixedEmbedding D (x : D)
  have unit (x : 𝓞 D) (u : (𝓞 D)ˣ) : E (x * u.val) = u • E x := by
    symm
    exact unit_smul_eq_iff_mul_eq.mpr (mul_comm u.val x)
  have span (x : 𝓞 D) (u : (𝓞 D)ˣ) : Ideal.span {x * u.val} = Ideal.span {x} :=
    (Ideal.span_singleton_eq_span_singleton.mpr (show Associated x (x * u.val) from ⟨u, rfl⟩)).symm
  have rep (I : S) : ∃ x : 𝓞 D, x ≠ 0 ∧ E x ∈ fundamentalCone D ∧
      Ideal.span {x} = I.val * A := by
    obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp I.property).2
    have h0 : E y ≠ 0 :=
      (map_ne_zero_iff (mixedEmbedding D) (mixedEmbedding_injective D)).mpr
        (RingOfIntegers.coe_ne_zero_iff.mpr (hp y hy))
    have hN : mixedEmbedding.norm (E y) ≠ 0 :=
      (mixedEmbedding.norm_eq_zero_iff' ⟨(y : D), rfl⟩).not.mpr h0
    obtain ⟨u, hu⟩ := exists_unit_smul_mem hN
    exact ⟨y * u.val, mul_ne_zero (hp y hy) u.ne_zero, by rw [unit]; exact hu,
      (span _ _).trans he.symm⟩
  choose x hx using rep
  have eq (I : S) (ζ : torsion D) :
      Ideal.span {x I * ζ.val.val} = I.val * A :=
    (span _ _).trans (hx I).2.2
  let F : S × torsion D → X := fun ⟨I, ζ⟩ => ⟨x I * ζ.val.val, by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← A.span_singleton_le_iff_mem, eq]
      exact Ideal.dvd_iff_le.mp (dvd_mul_left _ _)
    · change E (x I * ζ.val.val) ∈ fundamentalCone D
      rw [unit]
      exact torsion_smul_mem_of_mem (hx I).2.1 ζ.property
    · have hle : I.val.absNorm ≤ n := by simpa using (Finset.mem_filter.mp I.property).1
      rw [eq, map_mul]
      exact Nat.mul_le_mul_right _ hle
    · obtain ⟨y, hy, he⟩ := (Finset.mem_filter.mp I.property).2
      obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp ((eq I ζ).trans he)
      exact ⟨u, hu.symm ▸ hy⟩⟩
  have hinj : Function.Injective F := by
    rintro ⟨I, ζ⟩ ⟨J, ξ⟩ h
    have hxy : x I * ζ.val.val = x J * ξ.val.val := congrArg Subtype.val h
    have hIJ : I = J := by
      apply Subtype.ext
      apply mul_right_cancel₀ hA
      rw [← eq I ζ, ← eq J ξ, hxy]
    subst J
    have hz : ζ = ξ := Subtype.ext (Units.ext (mul_left_cancel₀ (hx I).1 hxy))
    rw [hz]
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy, hcone, hsize, u, hu⟩
    have hd : A ∣ Ideal.span {y} :=
      Ideal.dvd_iff_le.mpr (A.span_singleton_le_iff_mem.mpr hy)
    obtain ⟨I, he⟩ := hd
    have hi : I * A = Ideal.span {y} := (mul_comm _ _).trans he.symm
    have hle : I.absNorm ≤ n := by
      rw [← hi, map_mul] at hsize
      exact (mul_le_mul_iff_left₀
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hA))).mp hsize
    have hmem : I ∈ S :=
      Finset.mem_filter.mpr ⟨by simpa using hle, y * u.val, hu, hi.trans (span _ _).symm⟩
    let J : S := ⟨I, hmem⟩
    obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp ((hx J).2.2.trans hi)
    have hv' : v ∈ torsion D := by
      apply (unit_smul_mem_iff_mem_torsion (hx J).2.1 v).mp
      rw [← unit, hv]
      exact hcone
    exact ⟨(J, ⟨v, hv'⟩), Subtype.ext hv⟩
  change S.card * torsionOrder D = Nat.card X
  rw [← Nat.card_eq_finsetCard, torsionOrder, ← Nat.card_prod]
  exact Nat.card_congr (Equiv.ofBijective F ⟨hinj, hsurj⟩)

end Cone

namespace FiniteClass

/-!
# Uniform discrepancy and finiteness of the classes

Each class has the same positive density while the total count is
at most linear. Compare an arbitrary finite set of classes with that
bound before choosing a uniform constant for all translates.
-/

open NumberField Filter
open scoped Classical Topology

theorem proof : Classes.H3 := by
  intro I Y _ s f g t L r ht hL hr hlinear hclass
  choose C hC h using hclass
  have hfin : Finite Y := by
    by_contra hnf
    letI : Infinite Y := ⟨hnf⟩
    obtain ⟨B, hB⟩ := hlinear
    obtain ⟨m, hm⟩ := exists_nat_gt ((B*t + 1) / L)
    obtain ⟨T, hT⟩ := Infinite.exists_subset_card_eq Y m
    have hbig : B*t + 1 < (T.card : ℝ) * L := by
      rw [hT]
      exact (div_lt_iff₀ hL).mp hm
    have htend : Tendsto (fun n : ℕ => (n : ℝ)^(1 - r)) atTop atTop :=
      (tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop
    obtain ⟨n, hn, htotal, hsmall⟩ := ((eventually_gt_atTop 0).and
      (hB.and (htend.eventually (eventually_ge_atTop (∑ y ∈ T, C y))))).exists
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hcost : (∑ y ∈ T, C y) * (n : ℝ)^r ≤ n := by
      refine (mul_le_mul_of_nonneg_right hsmall (by positivity : 0 ≤ (n : ℝ)^r)).trans_eq ?_
      change (n : ℝ)^(1-r) * (n : ℝ)^r = n
      rw [← Real.rpow_add hx, sub_add_cancel, Real.rpow_one]
    have hlow (y : Y) :
        L * n ≤ (((s n).filter (fun i => f i = y)).card : ℝ) * t + C y * (n : ℝ)^r := by
      linarith only [(abs_le.mp (h y n).1).1]
    have hsum := Finset.sum_le_sum (s := T) (fun y _ => hlow y)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.sum_mul, ← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter (s n) T f] at hsum
    have hsize : (((s n).filter (fun i => f i ∈ T)).card : ℝ) ≤ B * n :=
      (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans htotal
    linarith only [hsum, hcost, mul_le_mul_of_nonneg_right hsize ht.le,
      mul_lt_mul_of_pos_right hbig hx]
  letI := Fintype.ofFinite Y
  let q := fun y : Y => (Fintype.equivFin Y y).val
  have hq : Function.Injective q :=
    Fin.val_injective.comp (Fintype.equivFin Y).injective
  let K := ∑ y, C y
  have hK : 0 ≤ K := Finset.sum_nonneg fun y _ => hC y
  refine ⟨q, Finset.univ.image q, 2*K/t, hq,
    fun y => Finset.mem_image_of_mem q (Finset.mem_univ y), by positivity, ?_⟩
  intro n k hk
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hk
  simp only [hq.eq_iff]
  let a : ℝ := ((s n).filter (fun i => f i = y)).card
  let b : ℝ := ((s n).filter (fun i => g i = y)).card
  change |a - b| ≤ 2*K/t * (n : ℝ)^r
  have hcy : C y ≤ K :=
    Finset.single_le_sum (f := C) (fun j _ => hC j) (Finset.mem_univ y)
  rw [div_mul_eq_mul_div₀, le_div_iff₀ ht]
  calc
    |a - b| * t = |(a*t - L*n) - (b*t - L*n)| := by
      rw [sub_sub_sub_cancel_right, ← sub_mul, abs_mul, abs_of_pos ht]
    _ ≤ C y * (n : ℝ)^r + C y * (n : ℝ)^r :=
      (abs_sub _ _).trans (add_le_add (h y n).1 (h y n).2)
    _ ≤ _ := by
      linarith only [mul_le_mul_of_nonneg_right hcy (by positivity : 0 ≤ (n : ℝ)^r)]

end FiniteClass

namespace Cells

/-!
# A quantitative count from a bounded cover of the boundary

Tile the space by a fundamental domain of the lattice. A point and
the centre of its tile can differ in membership only close to the
boundary. Enlarging each ball of the prescribed cover by the radius
of a tile absorbs both possible discrepancies.
-/

open NumberField Filter
open scoped Classical Topology

open MeasureTheory MeasureTheory.Measure Set Metric Module ZSpan Bornology
open scoped Pointwise

namespace LatticeCells

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma crossing (V : Set E) {x y : E} {R : ℝ} (hd : dist x y ≤ R)
    (h : (x ∈ V ∧ y ∉ V) ∨ (x ∉ V ∧ y ∈ V)) :
    ∃ w ∈ frontier V, dist x w ≤ R := by
  by_contra hnone
  have point (w) (hw : w ∈ closedBall x R) (W : Set E)
      (he : frontier W = frontier V) (hh : w ∈ W) : w ∈ interior W := by
    by_contra h'
    exact hnone ⟨w, he ▸ (show w ∈ frontier W from ⟨subset_closure hh, h'⟩),
      (dist_comm x w).trans_le (mem_closedBall.mp hw)⟩
  have hx : x ∈ closedBall x R := mem_closedBall_self (dist_nonneg.trans hd)
  have hy : y ∈ closedBall x R := mem_closedBall.mpr ((dist_comm y x).trans_le hd)
  have cover : closedBall x R ⊆ interior V ∪ interior Vᶜ := by
    intro w hw
    by_cases hmem : w ∈ V
    · exact Or.inl (point w hw V rfl hmem)
    exact Or.inr (point w hw Vᶜ (frontier_compl V) hmem)
  have hp : (closedBall x R ∩ interior V).Nonempty ∧
      (closedBall x R ∩ interior Vᶜ).Nonempty := by
    rcases h with ⟨h, k⟩ | ⟨h, k⟩
    · exact ⟨⟨x, hx, point x hx _ rfl h⟩, ⟨y, hy, point y hy _ (frontier_compl V) k⟩⟩
    · exact ⟨⟨y, hy, point y hy _ rfl k⟩, ⟨x, hx, point x hx _ (frontier_compl V) h⟩⟩
  obtain ⟨w, _, ha, hb⟩ := (convex_closedBall x R).isPreconnected _ _
    isOpen_interior isOpen_interior cover hp.1 hp.2
  exact (show w ∉ V from interior_subset hb) (interior_subset ha)

private lemma finite_centres (V : Set E) (hV : IsBounded V)
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] (z : E) :
    {x : E | x - z ∈ Λ ∧ x ∈ V}.Finite := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let W := (fun x => x-z) '' V
  have hb : IsBounded W := by
    obtain ⟨R, hr⟩ := hV.exists_norm_le
    refine isBounded_iff_forall_norm_le.mpr ⟨R + ‖z‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (norm_sub_le x z).trans (add_le_add (hr _ hx) le_rfl)
  have hc : IsClosed (Λ : Set E) := by
    change IsClosed (Λ.toAddSubgroup : Set E)
    exact AddSubgroup.isClosed_of_discrete
  have hf : (W ∩ (Λ : Set E)).Finite :=
    Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hb hc
  exact Set.Finite.of_injOn (f := fun x => x-z) (t := W ∩ (Λ : Set E))
    (fun x hx => ⟨⟨x, hx.2, rfl⟩, hx.1⟩) (fun _ _ _ _ h => sub_left_inj.mp h) hf

variable [MeasurableSpace E] [BorelSpace E]

private lemma tiles (μ : Measure E) [μ.IsAddHaarMeasure]
    (Λ : Submodule ℤ E) [DiscreteTopology Λ] [IsZLattice ℝ Λ] (z : E) :
    ∃ R : ℝ, ∃ cell : E → Set E,
      (∀ x, ∃ a, a-z ∈ Λ ∧ x ∈ cell a) ∧
      (∀ x a, x ∈ cell a → dist x a ≤ R) ∧
      ∀ s : Finset E, (∀ a ∈ s, a-z ∈ Λ) →
        μ.real (⋃ a ∈ s, cell a) = (s.card : ℝ) * ZLattice.covolume Λ μ := by
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  let b := Free.chooseBasis ℤ Λ
  let F := fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hF : IsBounded F := fundamentalDomain_isBounded _
  obtain ⟨R, hR⟩ := hF.exists_norm_le
  have unique (x : E) : ∃! l : Λ, l.val + x ∈ F := by
    have h : ∃! l : Submodule.span ℤ (Set.range (b.ofZLatticeBasis ℝ)), l.val + x ∈ F :=
      exist_unique_vadd_mem_fundamentalDomain (b.ofZLatticeBasis ℝ) x
    rw [b.ofZLatticeBasis_span ℝ] at h
    exact h
  let cell := fun a : E => (fun x => x-a) ⁻¹' F
  have hcell (a) : μ (cell a) = μ F := by
    simp only [cell, sub_eq_add_neg, measure_preimage_add_right]
  refine ⟨R, cell, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨l, hl, _⟩ := unique (x-z)
    refine ⟨z-l.val, by simpa using Λ.neg_mem l.property, ?_⟩
    change x - (z-l.val) ∈ F
    rw [show x - (z-l.val) = l.val + (x-z) by abel]
    exact hl
  · intro x a ha
    rw [dist_eq_norm]
    exact hR _ ha
  intro s hs
  have hd : Set.PairwiseDisjoint (↑s) cell := by
    intro a ha b hb hne
    apply Set.disjoint_left.mpr
    intro x hx hy
    let A : Λ := ⟨-(a-z), Λ.neg_mem (hs a ha)⟩
    let B : Λ := ⟨-(b-z), Λ.neg_mem (hs b hb)⟩
    have hA : A.val + (x-z) ∈ F := by
      rw [show A.val + (x-z) = x-a by unfold A; dsimp; abel]
      exact hx
    have hB : B.val + (x-z) ∈ F := by
      rw [show B.val + (x-z) = x-b by unfold B; dsimp; abel]
      exact hy
    have he : -(a-z) = -(b-z) := congrArg Subtype.val ((unique (x-z)).unique hA hB)
    exact hne (sub_left_inj.mp (neg_injective he))
  have hm (a) : MeasurableSet (cell a) :=
    (fundamentalDomain_measurableSet _).preimage (by fun_prop)
  rw [measureReal_biUnion_finset hd (fun a _ => hm a)
    (fun a _ => by rw [hcell]; exact hF.measure_lt_top.ne),
    ZLattice.covolume_eq_measure_fundamentalDomain Λ μ (ZLattice.isAddFundamentalDomain b μ)]
  simp only [measureReal_def, hcell, Finset.sum_const, nsmul_eq_mul] <;> rfl

end LatticeCells

open LatticeCells

theorem proof : Geometry.H1 := by
  intro E _ _ _ _ _ μ _ S hS _ hcover Λ _ _ z
  letI : ProperSpace E := FiniteDimensional.proper ℝ E
  obtain ⟨B, hB, hnet⟩ := hcover
  obtain ⟨R, cell, cover, close, sum⟩ := tiles μ Λ z
  let V₀ := μ.real (closedBall (0 : E) (R+B))
  have hv : 0 ≤ V₀ := measureReal_nonneg
  refine ⟨B * V₀, mul_nonneg hB hv, ?_⟩
  intro t ht
  let V := t • S
  have hV : IsBounded V := hS.smul₀ t
  let P := {x : E | x-z ∈ Λ ∧ x ∈ V}
  have hf : P.Finite := finite_centres V hV Λ z
  let s := hf.toFinset
  have mem (a) : a ∈ s ↔ a-z ∈ Λ ∧ a ∈ V := hf.mem_toFinset
  let U := ⋃ a ∈ s, cell a
  have hU : IsBounded U := by
    apply (isBounded_biUnion_finset _).mpr
    intro a _
    exact (isBounded_closedBall (x := a) (r := R)).subset
      (fun x hx => mem_closedBall.mpr (close x a hx))
  obtain ⟨T, hT, hnear⟩ := hnet t ht
  let W := ⋃ a ∈ T, closedBall a (R+B)
  have hW : IsBounded W :=
    (isBounded_biUnion_finset _).mpr fun _ _ => isBounded_closedBall
  have hcost : μ.real W ≤ B * V₀ * t^(Module.finrank ℝ E - 1) := by
    refine (measureReal_biUnion_finset_le T (fun a => closedBall a (R+B))).trans ?_
    have he : (∑ a ∈ T, μ.real (closedBall a (R+B))) = T.card * V₀ := by
      simp only [addHaar_real_closedBall_center μ _ (R+B), Finset.sum_const, nsmul_eq_mul] <;> rfl
    rw [he, mul_right_comm B]
    exact mul_le_mul_of_nonneg_right hT hv
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have boundary : t • frontier S = frontier V :=
    (Homeomorph.smulOfNeZero t ht0.ne').image_frontier S
  have cross (x a : E) (h : x ∈ cell a) (hm : (x ∈ V ∧ a ∉ V) ∨ (x ∉ V ∧ a ∈ V)) :
      x ∈ W := by
    obtain ⟨w, hw, hw'⟩ := crossing V (close x a h) hm
    rw [← boundary] at hw
    obtain ⟨y, hy, rfl⟩ := hw
    obtain ⟨b, hb, hby⟩ := hnear y hy
    exact mem_iUnion₂.mpr ⟨b, hb,
      mem_closedBall.mpr ((dist_triangle _ _ _).trans (add_le_add hw' hby))⟩
  have huv : U ⊆ V ∪ W := by
    intro x hx
    obtain ⟨a, ha, h⟩ := mem_iUnion₂.mp hx
    by_cases hv : x ∈ V
    · exact Or.inl hv
    exact Or.inr (cross x a h (Or.inr ⟨hv, ((mem a).mp ha).2⟩))
  have hvu : V ⊆ U ∪ W := by
    intro x hx
    obtain ⟨a, ha, h⟩ := cover x
    by_cases hv : a ∈ V
    · exact Or.inl (mem_iUnion₂.mpr ⟨a, (mem a).mpr ⟨ha, hv⟩, h⟩)
    exact Or.inr (cross x a h (Or.inl ⟨hx, hv⟩))
  have hu : μ.real U ≤ μ.real V + μ.real W :=
    (measureReal_mono huv (hV.union hW).measure_lt_top.ne).trans (measureReal_union_le _ _)
  have hv' : μ.real V ≤ μ.real U + μ.real W :=
    (measureReal_mono hvu (hU.union hW).measure_lt_top.ne).trans (measureReal_union_le _ _)
  have hdiff : |μ.real U - μ.real V| ≤ μ.real W :=
    abs_le.mpr ⟨by linarith only [hv'], by linarith only [hu]⟩
  have he : μ.real V = μ.real S * t^(Module.finrank ℝ E) := by
    rw [measureReal_def, measureReal_def, show V = t • S from rfl,
      addHaar_smul_of_nonneg μ ht0.le, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg ht0.le _), mul_comm]
  have hc : Nat.card P = s.card := Nat.card_eq_card_finite_toFinset hf
  refine ⟨hf.to_subtype, ?_⟩
  change |(Nat.card P : ℝ) * ZLattice.covolume Λ μ -
    μ.real S * t^(Module.finrank ℝ E)| ≤ _
  rw [hc, ← sum s (fun a ha => ((mem a).mp ha).1), ← he]
  exact hdiff.trans hcost

end Cells

namespace Shape

/-!
# A quantitative boundary cover of the signed unit cone

Use the exponential coordinates of the ordinary unit cone. Replace
the unbounded radial logarithm by the radius, and add one bounded angle
for each complex place. Boundary points lie on the images of cube faces.
Rounding only the free coordinates costs one power less than the full
dimension.
-/

open NumberField Filter
open scoped Classical Topology

open MeasureTheory Set NumberField.InfinitePlace NumberField.Units
open NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone
open NumberField.Units.dirichletUnitTheorem
open scoped Pointwise NNReal Real

namespace ConeGrid

private lemma grid {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set E) (F : (ι → ℝ) → E) (hc : ContDiff ℝ 1 F)
    (hs : ∀ x ∈ frontier S, ∃ a ∈ Icc (0 : ι → ℝ) 1, F a = x ∧ ∃ i, a i = 0 ∨ a i = 1) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 1 ≤ t → ∃ T : Finset E,
      (T.card : ℝ) ≤ B * t^(Fintype.card ι - 1) ∧
      ∀ x ∈ frontier S, ∃ y ∈ T, dist (t • x) y ≤ B := by
  let d := Fintype.card ι
  obtain ⟨K, hk⟩ := hc.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_Icc (0 : ι → ℝ) 1) isCompact_Icc
  let B := max (d * (2 : ℝ) * 3^(d-1)) (K : ℝ)
  refine ⟨B, le_max_of_le_right K.coe_nonneg, fun t ht => ?_⟩
  let n := ⌈t⌉₊
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htn : t ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < (n : ℝ) := ht0.trans_le htn
  let A := Σ i : ι, Bool × ({j : ι // j ≠ i} → Fin (n+1))
  let X := fun (a : A) (j : ι) =>
    if h : j = a.1 then (if a.2.1 then (1 : ℝ) else 0)
    else ((a.2.2 ⟨j,h⟩).val : ℝ) / n
  have mem (a : A) : X a ∈ Icc (0 : ι → ℝ) 1 := by
    constructor
    · intro j
      change 0 ≤ X a j
      unfold X
      split_ifs <;> positivity
    intro j
    change X a j ≤ 1
    unfold X
    split_ifs
    · exact le_rfl
    · exact zero_le_one
    · apply (div_le_one hn).mpr
      exact Nat.cast_le.mpr (Nat.le_of_lt_succ (Fin.isLt _))
  let Y := fun a => t • F (X a)
  refine ⟨Finset.univ.image Y, ?_, ?_⟩
  · have hcard (i : ι) : Fintype.card {j : ι // j ≠ i} = d - 1 := by
      rw [Fintype.card_subtype_compl (fun j => j = i), Fintype.card_subtype_eq]
    have hA : Fintype.card A = d * (2 * (n+1)^(d-1)) := by
      simp only [A, Fintype.card_sigma, Fintype.card_prod, Fintype.card_bool,
        Fintype.card_fun, Fintype.card_fin, hcard, Finset.sum_const, Finset.card_univ,
        smul_eq_mul] <;> rfl
    have hle := Finset.card_image_le (s := Finset.univ) (f := Y)
    rw [Finset.card_univ, hA] at hle
    have hn3 : (n : ℝ) + 1 ≤ 3*t := by
      have hlt : (n : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
      linarith
    refine (Nat.cast_le (α := ℝ)).mpr hle |>.trans ?_
    push_cast
    calc
      _ ≤ d * (2 * (3*t)^(d-1)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn3 _) (by norm_num))
          (Nat.cast_nonneg _)
      _ = (d * 2 * 3^(d-1) : ℝ) * t^(d-1) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  intro x hx
  obtain ⟨a, ha, rfl, i, hi⟩ := hs x hx
  have lo (j) : 0 ≤ a j := ha.1 j
  have up (j) : a j ≤ 1 := ha.2 j
  let k := fun j => ⌊a j * (n : ℝ)⌋₊
  have kle (j) : (k j : ℝ) ≤ a j * n :=
    Nat.floor_le (mul_nonneg (lo j) hn.le)
  have kn (j) : k j ≤ n :=
    Nat.cast_le.mp ((kle j).trans (mul_le_of_le_one_left hn.le (up j)))
  let q : A := ⟨i, decide (a i = 1), fun j => ⟨k j, Nat.lt_succ_of_le (kn j)⟩⟩
  have hdist : dist a (X q) ≤ 1 / (n : ℝ) := by
    refine (dist_pi_le_iff (by positivity)).mpr fun j => ?_
    by_cases hij : j = i
    · subst j
      have he : X q i = a i := by rcases hi with he | he <;> simp [X, q, he]
      rw [he, dist_self]
      exact by positivity
    have he : X q j = (k j : ℝ) / n := by simp [X, q, hij]
    rw [he, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn).mpr (kle j))),
      sub_le_iff_le_add, ← add_div, le_div_iff₀ hn, add_comm]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨Y q, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
  unfold Y
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos ht0]
  have hle := (hk.dist_le_mul _ ha _ (mem q)).trans
    (mul_le_mul_of_nonneg_left hdist K.coe_nonneg)
  refine (mul_le_mul_of_nonneg_left hle ht0.le).trans ?_
  calc
    _ = (K : ℝ) * (t / n) := by ring
    _ ≤ K := mul_le_of_le_one_right K.coe_nonneg ((div_le_one hn).mpr htn)
    _ ≤ B := le_max_right _ _

private abbrev RealIndex (D : Type) [Field D] := {w : InfinitePlace D // IsReal w}
private abbrev ComplexIndex (D : Type) [Field D] := {w : InfinitePlace D // IsComplex w}
private abbrev Index (D : Type) [Field D] := InfinitePlace D ⊕ ComplexIndex D

variable {D : Type} [Field D] [NumberField D]

private noncomputable def realVal (u : (𝓞 D)ˣ) (w : RealIndex D) :=
  embedding_of_isReal w.property (u.val : D)

private lemma real_ne (u : (𝓞 D)ˣ) (w : RealIndex D) : realVal u w ≠ 0 :=
  (map_ne_zero (embedding_of_isReal w.property)).mpr
    (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero)

private noncomputable def orthant (u : (𝓞 D)ˣ) : Set (mixedSpace D) :=
  {x | ∀ w : RealIndex D, 0 < x.1 w * realVal u w}

private lemma open_orthant (u : (𝓞 D)ˣ) : IsOpen (orthant u) := by
  unfold orthant
  rw [Set.setOf_forall]
  exact isOpen_iInter_of_finite fun w =>
    isOpen_lt continuous_const (((continuous_apply w).comp continuous_fst).mul continuous_const)

private lemma mem_orthant (u : (𝓞 D)ˣ) (x : D) :
    mixedEmbedding D x ∈ orthant u ↔ ∀ σ : D →+* ℝ, 0 < σ (x * (u.val : D)) := by
  constructor
  · intro h σ
    let φ := Complex.ofRealHom.comp σ
    have hr : ComplexEmbedding.IsReal φ := by
      rw [ComplexEmbedding.isReal_iff]
      ext1 y
      simp [φ]
    let w : RealIndex D := ⟨InfinitePlace.mk φ, isReal_mk_iff.mpr hr⟩
    have hw : embedding_of_isReal w.property = σ := by
      ext1 y
      apply Complex.ofReal_injective
      rw [embedding_of_isReal_apply]
      exact RingHom.congr_fun (embedding_mk_eq_of_isReal hr) y
    have ho := h w
    rw [mixedEmbedding_apply_isReal, realVal, hw] at ho
    rw [map_mul]
    exact ho
  · intro h w
    rw [mixedEmbedding_apply_isReal, realVal, ← map_mul]
    exact h _

private lemma scale_orthant (u : (𝓞 D)ˣ) (x : mixedSpace D)
    (t : ℝ) (ht : 0 < t) : t • x ∈ orthant u ↔ x ∈ orthant u := by
  refine forall_congr' fun w => ?_
  change 0 < (t * x.1 w) * realVal u w ↔ _
  rw [mul_assoc, mul_pos_iff_of_pos_left ht]

private lemma shape (u : (𝓞 D)ˣ) (x : 𝓞 D) (t : ℝ) (ht : 0 < t) :
    mixedEmbedding D (x : D) ∈ t • (normLeOne D ∩ orthant u) ↔
      mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
      ((Ideal.span {x}).absNorm : ℝ) ≤ t^(Module.finrank ℚ D) ∧
      ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D)) := by
  have hN : ((Ideal.span {x}).absNorm : ℝ) =
      mixedEmbedding.norm (mixedEmbedding D (x : D)) := by
    rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast,
      Int.cast_abs, Algebra.coe_norm_int, ← norm_eq_norm]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ht.ne', mem_inter_iff, mem_normLeOne,
    fundamentalCone.smul_mem_iff_mem (inv_ne_zero ht.ne'), scale_orthant u _ _ (inv_pos.mpr ht),
    mem_orthant, mixedEmbedding.norm_smul, abs_of_pos (inv_pos.mpr ht), inv_pow, hN,
    inv_mul_le_iff₀ (pow_pos ht _), mul_one, and_assoc]

private noncomputable def signed (u : (𝓞 D)ˣ) (w : RealIndex D) (r : ℝ) :=
  if 0 < realVal u w then r else -r

private lemma inside (u : (𝓞 D)ˣ) :
    (interior (normLeOne D ∩ orthant u)).Nonempty := by
  let v : realSpace D := fun w => if w = w₀ then -1 else 1/2
  have hv : v ∈ interior (paramSet D) := by
    rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    by_cases hw : w = w₀ <;> simp [v, hw] <;> norm_num
  let x : mixedSpace D :=
    (fun w => signed u w (expMapBasis v w.val), fun w => (expMapBasis v w.val : ℂ))
  have hx : normAtAllPlaces x = expMapBasis v := by
    ext w
    rw [normAtAllPlaces_apply]
    rcases w.isReal_or_isComplex with h | h
    · rw [normAtPlace_apply_of_isReal h]
      change ‖signed u _ (expMapBasis v w)‖ = _
      unfold signed
      split <;> simp [Real.norm_eq_abs, abs_of_pos (expMapBasis_pos v w)]
    · rw [normAtPlace_apply_of_isComplex h]
      change ‖(expMapBasis v w : ℂ)‖ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (expMapBasis_pos v w)]
  refine ⟨x, ?_⟩
  rw [interior_inter, (open_orthant u).interior_eq]
  refine ⟨subset_interior_normLeOne D ⟨v, hv, hx.symm⟩, ?_⟩
  intro w
  change 0 < signed u w (expMapBasis v w.val) * realVal u w
  unfold signed
  split
  · exact mul_pos (expMapBasis_pos _ _) (by assumption)
  · exact mul_pos_of_neg_of_neg (neg_neg_of_pos (expMapBasis_pos _ _))
      (lt_of_le_of_ne (le_of_not_gt (by assumption)) (real_ne _ _))

private noncomputable def logs (a : Index D → ℝ) : realSpace D :=
  fun w => if w = w₀ then 0 else a (.inl w)

private noncomputable def radius (a : Index D → ℝ) (w : InfinitePlace D) :=
  a (.inl w₀) * expMapBasis (logs a) w

private noncomputable def chart (u : (𝓞 D)ˣ) (a : Index D → ℝ) : mixedSpace D :=
  (fun w => signed u w (radius a w.val),
   fun w => (radius a w.val : ℂ) *
    Complex.exp (((2 * π * a (.inr w) - π : ℝ) : ℂ) * Complex.I))

private lemma smooth (u : (𝓞 D)ˣ) : ContDiff ℝ 1 (chart u) := by
  have hlog : ContDiff ℝ 1 (logs (D := D)) := by
    rw [contDiff_pi]
    intro w
    by_cases hw : w = w₀ <;> simp only [logs, hw, ↓reduceIte] <;> fun_prop
  let A := (completeBasis D).equivFunL.symm
  have ha : ContDiff ℝ 1 (fun a => A (logs a)) := A.contDiff.comp hlog
  have hr (w : InfinitePlace D) : ContDiff ℝ 1 (fun a => radius a w) := by
    change ContDiff ℝ 1 (fun a : Index D → ℝ =>
      a (.inl w₀) * Real.exp ((w.mult : ℝ)⁻¹ * A (logs a) w))
    have hw := (contDiff_pi.mp ha) w
    exact (by fun_prop : ContDiff ℝ 1 (fun a : Index D → ℝ => a (.inl w₀))).mul
      (contDiff_const.mul hw).exp
  unfold chart
  refine ContDiff.prodMk (contDiff_pi.mpr ?_) (contDiff_pi.mpr ?_)
  · intro w
    by_cases h : 0 < realVal u w
    · simpa only [signed, h, ↓reduceIte] using hr w.val
    · simpa only [signed, h, ↓reduceIte] using (hr w.val).neg
  intro w
  have hθ : ContDiff ℝ 1 (fun a : Index D → ℝ => 2 * π * a (.inr w) - π) := by fun_prop
  exact (Complex.ofRealCLM.contDiff.comp (hr w.val)).mul
    (((Complex.ofRealCLM.contDiff.comp hθ).mul contDiff_const).cexp)

private noncomputable def angle (x : ℂ) : ℝ := (x.arg + π) / (2*π)

private lemma angle_bounds (x : ℂ) : angle x ∈ Icc (0 : ℝ) 1 := by
  unfold angle
  constructor
  · exact div_nonneg (by linarith [Complex.neg_pi_lt_arg x]) (by positivity)
  rw [div_le_one (by positivity : 0 < 2*π)]
  linarith [Complex.arg_le_pi x]

private noncomputable def coords (v : realSpace D) (x : mixedSpace D) : Index D → ℝ :=
  Sum.elim (fun w => if w = w₀ then Real.exp (v w₀) else v w)
    (fun w => angle (x.2 w))

private lemma coords_mem {v : realSpace D} (hv : v ∈ closure (paramSet D)) (x : mixedSpace D) :
    coords v x ∈ Icc (0 : Index D → ℝ) 1 := by
  rw [closure_paramSet, Set.mem_univ_pi] at hv
  have h (i) : coords v x i ∈ Icc (0 : ℝ) 1 := by
    cases i with
    | inl w =>
      by_cases hw : w = w₀
      · have h0 : v w₀ ≤ 0 := by simpa using hv w₀
        simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using
          (show Real.exp (v w₀) ∈ Icc (0 : ℝ) 1 from
            ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr h0⟩)
      simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using hv w
    | inr w => exact angle_bounds _
  exact ⟨fun i => (h i).1, fun i => (h i).2⟩

private lemma decode (u : (𝓞 D)ˣ) {v : realSpace D} {x : mixedSpace D}
    (hx : x ∈ orthant u) (he : expMapBasis v = normAtAllPlaces x) :
    chart u (coords v x) = x := by
  have hl : logs (coords v x) = fun i => if i = w₀ then 0 else v i := by
    funext w
    by_cases hw : w = w₀ <;> simp [logs, coords, hw]
  have h (w) : radius (coords v x) w = normAtPlace w x := by
    rw [radius, hl]
    have h0 : coords v x (.inl w₀) = Real.exp (v w₀) := by simp [coords]
    rw [h0]
    have eq := congrFun ((expMapBasis_apply'' v).symm.trans he) w
    exact eq
  apply Prod.ext
  · funext w
    change signed u w (radius (coords v x) w.val) = x.1 w
    rw [h, normAtPlace_apply_of_isReal w.property, Real.norm_eq_abs, signed]
    split
    · exact abs_of_pos (pos_of_mul_pos_left (hx w) (by positivity))
    rw [abs_of_neg (neg_of_mul_pos_left (hx w) (le_of_not_gt (by assumption))), neg_neg]
  · funext w
    change (radius (coords v x) w.val : ℂ) *
      Complex.exp (((2 * π * angle (x.2 w) - π : ℝ) : ℂ) * Complex.I) = x.2 w
    rw [h, normAtPlace_apply_of_isComplex w.property]
    have hθ : 2 * π * angle (x.2 w) - π = (x.2 w).arg := by
      unfold angle
      field_simp <;> ring
    rw [hθ, Complex.norm_mul_exp_arg_mul_I]

private lemma boundary (u : (𝓞 D)ˣ) :
    ∀ x ∈ frontier (normLeOne D ∩ orthant u), ∃ a ∈ Icc (0 : Index D → ℝ) 1,
      chart u a = x ∧ ∃ i, a i = 0 ∨ a i = 1 := by
  intro x hx
  have hc : x ∈ closure (normLeOne D) ∩ closure (orthant u) :=
    closure_inter_subset hx.1
  have hb : normAtAllPlaces x ∈ compactSet D := closure_normLeOne_subset D hc.1
  rw [compactSet_eq_union] at hb
  rcases hb with ⟨v, hv, he⟩ | hzero
  · have ho : x ∈ orthant u := by
      intro w
      have hne : x.1 w ≠ 0 := by
        apply norm_pos_iff.mp
        have h := expMapBasis_pos v w.val
        rw [he, normAtAllPlaces_apply, normAtPlace_apply_of_isReal w.property] at h
        exact h
      have hn : 0 ≤ x.1 w * realVal u w := by
        have hcl : IsClosed {y : mixedSpace D | 0 ≤ y.1 w * realVal u w} :=
          isClosed_le continuous_const (((continuous_apply w).comp continuous_fst).mul continuous_const)
        exact closure_minimal (s := orthant u) (fun _ hy => (hy w).le) hcl hc.2
      exact lt_of_le_of_ne hn (mul_ne_zero hne (real_ne u w)).symm
    have hbox := coords_mem hv x
    refine ⟨coords v x, hbox, decode u ho he, ?_⟩
    by_contra hn
    have strict (w : InfinitePlace D) : coords v x (.inl w) ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne (hbox.1 _) (fun e => hn ⟨_, Or.inl e.symm⟩),
        lt_of_le_of_ne (hbox.2 _) (fun e => hn ⟨_, Or.inr e⟩)⟩
    apply hx.2
    rw [interior_inter, (open_orthant u).interior_eq]
    refine ⟨subset_interior_normLeOne D ⟨v, ?_, he⟩, ho⟩
    rw [interior_paramSet, Set.mem_univ_pi]
    intro w
    by_cases hw : w = w₀
    · rw [if_pos hw, Set.mem_Iio, hw]
      apply Real.exp_lt_one_iff.mp
      simpa [coords] using (strict w₀).2
    simpa only [coords, Sum.elim_inl, hw, ↓reduceIte] using strict w
  · have he : normAtAllPlaces x = 0 := hzero
    have hx0 : x = 0 := forall_normAtPlace_eq_zero_iff.mp fun w => congrFun he w
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_, .inl w₀, Or.inl rfl⟩
    rw [hx0]
    apply Prod.ext <;> funext w <;> simp [chart, radius, signed]

end ConeGrid

open ConeGrid

theorem proof : Geometry.H2 := by
  intro D _ _ u
  have hs : Bornology.IsBounded (normLeOne D ∩ orthant u) :=
    (isBounded_normLeOne D).subset inter_subset_left
  refine ⟨normLeOne D ∩ orthant u, hs,
    (measurableSet_normLeOne D).inter (open_orthant u).measurableSet,
    ENNReal.toReal_pos (MeasureTheory.Measure.measure_pos_of_nonempty_interior volume (inside u)).ne'
      hs.measure_lt_top.ne, ?_, shape u⟩
  have hd : Fintype.card (Index D) = Module.finrank ℝ (mixedSpace D) := by
    rw [Fintype.card_sum, card_eq_nrRealPlaces_add_nrComplexPlaces, mixedEmbedding.finrank D,
      ← card_add_two_mul_card_eq_rank]
    change nrRealPlaces D + nrComplexPlaces D + nrComplexPlaces D =
      nrRealPlaces D + 2 * nrComplexPlaces D
    omega
  rw [← hd]
  exact grid _ _ (smooth u) (boundary u)

end Shape

namespace Decompose

/-!
# Separating congruences and signs in the unit cone

Classify the allowable units by their residue and real signs. Each
such class gives precisely one translate of the product ideal in one
orthant. The norm factor of the auxiliary ideal cancels, so the leading
term is independent of the chosen complementary ideal.
-/

open NumberField Filter
open scoped Classical Topology

open NumberField.mixedEmbedding UniqueFactorizationMonoid

namespace RayPieces

private lemma signs {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with h | h <;> rcases lt_or_gt_of_ne hb with k | k
  · simp [h.not_gt, k.not_gt, mul_pos_of_neg_of_neg h k]
  · simp [h.not_gt, k, (mul_neg_of_neg_of_pos h k).not_gt]
  · simp [h, k.not_gt, (mul_neg_of_pos_of_neg h k).not_gt]
  · simp [h, k, mul_pos h k]

variable {D : Type} [Field D] [NumberField D]

private lemma coprime {M A : Ideal (𝓞 D)} (hm : M ≠ 0)
    (h : A ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ A) :
    IsCoprime A M := by
  refine Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_
  have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
  have hP : P ∈ normalizedFactors M :=
    (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
      ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
  exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)

private lemma nonzero {x : 𝓞 D} (h : mixedEmbedding D (x : D) ∈ fundamentalCone D) :
    x ≠ 0 := by
  intro he
  subst x
  exact h.2 (by simp)

private lemma mark (M : Ideal (𝓞 D)) (x : 𝓞 D) (u : (𝓞 D)ˣ) (hx : x ≠ 0) :
    (x*u.val - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ ((x : D) * (u.val : D))) ↔
      (Ideal.Quotient.mk M x, {σ : D →+* ℝ | 0 < σ (x : D)}) =
        (Ideal.Quotient.mk M (u⁻¹).val, {σ : D →+* ℝ | 0 < σ (u.val : D)}) := by
  rw [Prod.mk.injEq, ← Ideal.Quotient.mk_eq_one_iff_sub_mem]
  refine and_congr ?_ ?_
  · constructor
    · intro h
      calc
        Ideal.Quotient.mk M x = Ideal.Quotient.mk M (x * u.val * (u⁻¹).val) := by
          rw [Units.mul_inv_cancel_right]
        _ = _ := by rw [map_mul, h, one_mul]
    · intro h
      rw [map_mul, h, ← map_mul, Units.inv_mul, map_one]
  · rw [Set.ext_iff]
    refine forall_congr' fun σ => ?_
    simp only [Set.mem_setOf_eq, map_mul]
    exact signs ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))
      ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr u.ne_zero))

end RayPieces

open RayPieces

theorem proof : Geometry.H3 := by
  intro D _ _ r hr signed M hm
  letI : Finite (𝓞 D ⧸ M) :=
    (Ideal.absNorm_ne_zero_iff M).mp (Ideal.absNorm_eq_zero_iff.not.mpr hm)
  let Q := Ideal.Quotient.mk M
  let key := fun u : (𝓞 D)ˣ => (Q (u⁻¹).val, {σ : D →+* ℝ | 0 < σ (u.val : D)})
  let obs := fun x : 𝓞 D => (Q x, {σ : D →+* ℝ | 0 < σ (x : D)})
  let U := Set.range key
  letI : Fintype U := Fintype.ofFinite U
  letI : Nonempty U := ⟨⟨key 1, Set.mem_range_self _⟩⟩
  have lifts (i : U) : ∃ v : (𝓞 D)ˣ, key v = i.val := i.property
  choose u hu using lifts
  choose L hL h using fun i : U => signed (u i)
  have hm0 : 0 < (M.absNorm : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hm))
  refine ⟨∑ i, L i / M.absNorm, Finset.sum_pos
    (fun i _ => div_pos (hL i) hm0) Finset.univ_nonempty, ?_⟩
  intro A ha
  have hc := coprime hm ha
  obtain ⟨w, hw, y, hy, he⟩ := Ideal.isCoprime_iff_exists.mp hc
  have hQ : Q w = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem w).mpr
    (by rw [← he]; simpa using M.neg_mem hy)
  let z := fun i => w * ((u i)⁻¹).val
  have congruence (i) (x : 𝓞 D) :
      x - z i ∈ A*M ↔ x ∈ A ∧ Q x = Q ((u i)⁻¹).val := by
    rw [Ideal.mul_eq_inf_of_isCoprime hc, Submodule.mem_inf,
      Submodule.sub_mem_iff_left _ (show z i ∈ A from A.mul_mem_right _ hw),
      ← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    change x ∈ A ∧ Q x = Q (w * ((u i)⁻¹).val) ↔ _
    rw [map_mul, hQ, one_mul]
  let pos := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧ ∀ σ : D →+* ℝ, 0 < σ (x : D)
  let sign := fun (i : U) (x : 𝓞 D) =>
    ∀ σ : D →+* ℝ, 0 < σ ((x : D) * ((u i).val : D))
  have eq (x) (hx : x ≠ 0) (v : (𝓞 D)ˣ) :
      pos (x*v.val) ↔ obs x = key v := by
    exact (and_iff_right (mul_ne_zero hx v.ne_zero)).trans (mark M x v hx)
  have class_eq (i : U) (x) (hx : x ≠ 0) :
      (x - z i ∈ A*M ∧ sign i x) ↔ (x ∈ A ∧ obs x = i.val) := by
    rw [congruence, and_assoc, ← hu i]
    unfold obs key
    rw [Prod.mk.injEq]
    refine and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [Set.ext_iff]
    refine forall_congr' fun σ => ?_
    simp only [Set.mem_setOf_eq, map_mul]
    exact signs ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr hx))
      ((map_ne_zero σ).mpr (RingOfIntegers.coe_ne_zero_iff.mpr (u i).ne_zero))
  choose C hC hbound using fun i : U => h i (A*M) (mul_ne_zero ha.1 hm) (z i)
  let K := ∑ i, C i * (A.absNorm : ℝ)^r
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hC i) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  refine ⟨K, hK, fun n => ?_⟩
  let X := {x : 𝓞 D // x ∈ A ∧ mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧ ∃ v : (𝓞 D)ˣ, pos (x*v.val)}
  change |(Nat.card X : ℝ) - (∑ i, L i / M.absNorm) * n| ≤ K * (n : ℝ)^r
  by_cases hn : n = 0
  · letI : IsEmpty X := by
      refine ⟨fun x => ?_⟩
      have hzero : (Ideal.span {x.val}).absNorm = 0 := Nat.eq_zero_of_le_zero
        (by simpa only [hn, zero_mul] using x.property.2.2.1)
      exact nonzero x.property.2.1
        (Ideal.span_singleton_eq_bot.mp (Ideal.absNorm_eq_zero_iff.mp hzero))
    simp [Nat.card_of_isEmpty, hn, Real.zero_rpow hr.ne']
  have ha0 := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr ha.1)
  have hna : 0 < n * A.absNorm := Nat.mul_pos (Nat.pos_of_ne_zero hn) ha0
  let Y := fun i : U => {x : 𝓞 D //
    x - z i ∈ A*M ∧ mixedEmbedding D (x : D) ∈ fundamentalCone D ∧
    (Ideal.span {x}).absNorm ≤ n * A.absNorm ∧ sign i x}
  letI : ∀ i : U, Finite (Y i) := fun i => (hbound i _ hna).1
  have labels (i) (x : Y i) : x.val ∈ A ∧ obs x.val = i.val :=
    (class_eq i _ (nonzero x.property.2.1)).mp ⟨x.property.1, x.property.2.2.2⟩
  let F : (Σ i, Y i) → X := fun ⟨i, x⟩ =>
    ⟨x.val, (labels i x).1, x.property.2.1, x.property.2.2.1, u i,
      (eq _ (nonzero x.property.2.1) _).mpr ((labels i x).2.trans (hu i).symm)⟩
  have hbij : Function.Bijective F := by
    constructor
    · rintro ⟨i, x⟩ ⟨j, y⟩ hxy
      have he : x.val = y.val := congrArg Subtype.val hxy
      have hij : i = j := Subtype.ext
        ((labels i x).2.symm.trans ((congrArg obs he).trans (labels j y).2))
      subst j
      exact congrArg (Sigma.mk i) (Subtype.ext he)
    · rintro ⟨x, hax, hx, hle, v, hv⟩
      let i : U := ⟨key v, Set.mem_range_self _⟩
      obtain ⟨hc, hs⟩ := (class_eq i x (nonzero hx)).mpr
        ⟨hax, (eq x (nonzero hx) v).mp hv⟩
      exact ⟨⟨i, x, hc, hx, hle, hs⟩, rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective F hbij), Nat.card_sigma, Nat.cast_sum,
    Finset.sum_mul, ← Finset.sum_sub_distrib]
  unfold K
  rw [Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hs : |(Nat.card (Y i) : ℝ) - L i * (↑(n * A.absNorm : ℕ)) / (A*M).absNorm| ≤
      C i * (↑(n * A.absNorm : ℕ) : ℝ)^r := (hbound i _ hna).2
  have ha' : 0 < (A.absNorm : ℝ) := Nat.cast_pos.mpr ha0
  rw [map_mul, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at hs
  have hmain : L i * (n * (A.absNorm : ℝ)) / (A.absNorm * (M.absNorm : ℝ)) =
      L i / M.absNorm * n := by field_simp <;> ring
  rw [hmain] at hs
  exact hs.trans_eq (by ring)

end Decompose

namespace RestoreAux

/-!
# Passing from good ideals to the full character series

A positive exponent makes the geometric cost of each restored Euler
factor finite. An exponent below one gives convergence after dividing
the terms by their norms.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Restoring finitely many prime factors in a power estimate

The contribution of the ideals divisible by P is a multiple of the
same sum with the cutoff divided by the norm of P. A geometric bound
allows one prime to be restored at a time.
-/

namespace RestorePrimes

open NumberField
open scoped Classical

private lemma geometric (u : ℕ → ℂ) (p : ℕ) (hp : 1 < p) (r B : ℝ)
    (hr : 0 < r) (hB : 0 ≤ B) (h0 : u 0 = 0)
    (h : ∀ n : ℕ, ‖u n‖ ≤ B * (n : ℝ)^r + ‖u (n/p)‖) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, ‖u n‖ ≤ K * (n : ℝ)^r := by
  let a := ((p : ℝ)^r)⁻¹
  have ha : 0 < 1 - a := sub_pos.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by exact_mod_cast hp) hr))
  let K := B / (1 - a)
  have hK : 0 ≤ K := div_nonneg hB ha.le
  have he : K * (1 - a) = B := div_mul_cancel₀ _ ha.ne'
  refine ⟨K, hK, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n = 0
    · simp [hn, h0, Real.zero_rpow hr.ne']
    have hdiv : ((n/p : ℕ) : ℝ)^r ≤ (n : ℝ)^r * a := by
      refine (Real.rpow_le_rpow (by positivity) Nat.cast_div_le hr.le).trans_eq ?_
      rw [Real.div_rpow (by positivity) (by positivity)]
      exact div_eq_mul_inv _ _
    have hi := ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp)
    refine (h n).trans ((add_le_add le_rfl
      (hi.trans (mul_le_mul_of_nonneg_left hdiv hK))).trans_eq ?_)
    calc
      B * (n : ℝ)^r + K * ((n : ℝ)^r * a) =
          (K * (1 - a)) * (n : ℝ)^r + K * ((n : ℝ)^r * a) := by rw [he]
      _ = _ := by ring

variable {D : Type} [Field D] [NumberField D]

private noncomputable def s (F : Finset (Ideal (𝓞 D))) (n : ℕ) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter
    (fun I => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I)

private lemma mem (F : Finset (Ideal (𝓞 D))) (n : ℕ) (I : Ideal (𝓞 D)) :
    I ∈ s F n ↔ I.absNorm ≤ n ∧ I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I := by
  simp only [s, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]

private lemma splitPrime (c : Ideal (𝓞 D) →*₀ ℂ) (F : Finset (Ideal (𝓞 D)))
    (hf : ∀ Q ∈ F, Prime Q) (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) (n : ℕ) :
    (∑ I ∈ s F n, c I) = (∑ I ∈ s (insert P F) n, c I) +
      c P * (∑ I ∈ s F (n / P.absNorm), c I) := by
  have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero)
  have hstrip (I) : (∀ Q ∈ F, ¬ Q ∣ P*I) ↔ (∀ Q ∈ F, ¬ Q ∣ I) := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  have hmul (I) : P * I ∈ s F n ↔ I ∈ s F (n / P.absNorm) := by
    rw [mem, mem, map_mul, Nat.le_div_iff_mul_le hpos, Nat.mul_comm, hstrip,
      mul_ne_zero_iff, and_iff_right hp.ne_zero]
  have hit : (s F n).filter (fun I => P ∣ I) =
      (s F (n / P.absNorm)).image (fun I => P*I) := by
    ext I
    rw [Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hi, J, rfl⟩
      exact ⟨J, (hmul J).mp hi, rfl⟩
    · rintro ⟨J, hj, rfl⟩
      exact ⟨(hmul J).mpr hj, dvd_mul_right _ _⟩
  have miss : (s F n).filter (fun I => ¬ P ∣ I) = s (insert P F) n := by
    ext I
    simp only [Finset.mem_filter, mem, Finset.forall_mem_insert]
    tauto
  have inj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  rw [← Finset.sum_filter_not_add_sum_filter (s F n) (fun I => P ∣ I) c, miss, hit,
    Finset.sum_image inj.injOn, Finset.mul_sum]
  simp only [map_mul]

private theorem restore (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) (r : ℝ) (hr : 0 < r) :
    ∀ B : ℝ, 0 ≤ B → (∀ n : ℕ, ‖∑ I ∈ s F n, c I‖ ≤ B * (n : ℝ)^r) →
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ,
      ‖∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I‖ ≤ K * (n : ℝ)^r := by
  induction F using Finset.induction_on with
  | empty =>
    intro B hB h
    refine ⟨B, hB, fun n => ?_⟩
    have he : (∑ I ∈ s (D := D) ∅ n, c I) = ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I := by
      unfold s
      apply Finset.sum_filter_of_ne
      intro I _ hi
      exact ⟨fun hI => hi (by rw [hI, map_zero]), by simp⟩
    rw [← he]
    exact h n
  | @insert P F hn ih =>
    intro B hB h
    have hp := hf P (Finset.mem_insert_self _ _)
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
    have hp1 : 1 < P.absNorm := by omega
    let u := fun n => ∑ I ∈ s F n, c I
    have hu : u 0 = 0 := by
      refine Finset.sum_eq_zero fun I hI => ?_
      obtain ⟨hle, hi, _⟩ := (mem _ _ _).mp hI
      exact (hi (Ideal.absNorm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle))).elim
    have step (n : ℕ) : ‖u n‖ ≤ B * (n : ℝ)^r + ‖u (n / P.absNorm)‖ := by
      unfold u
      rw [splitPrime c F hf' P hp hn n]
      refine (norm_add_le _ _).trans (add_le_add (h n) ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hc P)
    obtain ⟨K, hK, hb⟩ := geometric u P.absNorm hp1 r B hr hB hu step
    exact ih hf' K hK hb

end RestorePrimes

/-
 Convergence of the character series at one

Correct the partial sum at norm n by subtracting the unweighted sum
divided by n. Successive differences of this correction are bounded
by a convergent p-series. The subtracted term tends to zero.
-/

open Filter
open scoped Topology

private theorem orderedLimit :
  ∀ (I : Type) (s : ℕ → Finset I) (N : I → ℕ) (u : I → ℂ),
    (∀ m n : ℕ, m ≤ n → (s n).filter (fun i => N i ≤ m) = s m) →
    ∀ r K : ℝ, r < 1 → 0 ≤ K →
    (∀ n : ℕ, ‖∑ i ∈ s n, u i‖ ≤ K * (n : ℝ)^r) →
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ i ∈ s n, u i * (((N i : ℝ)⁻¹ : ℝ) : ℂ)) atTop (𝓝 l) := by
  intro I s N u hnest r K hr hK hbound
  let w := fun (n : ℕ) => (n : ℝ)⁻¹
  let S := fun n => ∑ i ∈ s n, u i
  let T := fun n => ∑ i ∈ s n, u i * (w (N i) : ℂ)
  let A := fun n => T n - S n * (w n : ℂ)
  have hN (n) (i) (hi : i ∈ s n) : N i ≤ n :=
    (Finset.mem_filter.mp (show i ∈ (s n).filter (fun i => N i ≤ n) by
      rw [hnest n n le_rfl]; exact hi)).2
  have step (n : ℕ) :
      A (n+1) - A n = S n * ((w n - w (n+1) : ℝ) : ℂ) := by
    let f := fun i => u i * (w (N i) : ℂ) - u i * (w (n+1) : ℂ)
    have he : (∑ i ∈ s (n+1), f i) = ∑ i ∈ s n, f i := by
      rw [← hnest n (n+1) (Nat.le_succ _)]
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hne
      by_contra h
      have heq : N i = n+1 := by have := hN _ _ hi; omega
      exact hne (by simp [f, heq])
    have hq : T (n+1) - S (n+1) * (w (n+1) : ℂ) = T n - S n * (w (n+1) : ℂ) := by
      simpa only [T, S, f, Finset.sum_sub_distrib, Finset.sum_mul] using he
    unfold A
    rw [Complex.ofReal_sub]
    linear_combination hq
  have hs : Summable (fun n : ℕ => A (n+1) - A n) := by
    have hpow : Summable (fun n : ℕ => 1 / (n : ℝ)^(2 - r)) :=
      Real.summable_one_div_nat_rpow.mpr (by linarith)
    refine (hpow.mul_left K).of_norm_bounded_eventually_nat ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw : |w n - w (n+1)| ≤ 1 / (n : ℝ)^2 := by
      have he : w n - w (n+1) = 1 / ((n : ℝ) * (n + 1)) := by
        unfold w
        rw [Nat.cast_add, Nat.cast_one]
        field_simp
        <;> ring
      rw [he, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    rw [step, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (hbound n) hw (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_two, div_div_eq_mul_div]
    ring
  have ha : Tendsto A atTop (𝓝 ((∑' n : ℕ, (A (n+1) - A n)) + A 0)) := by
    simpa only [Finset.sum_range_sub, sub_add_cancel] using
      (hs.hasSum.tendsto_sum_nat.add_const (A 0))
  have hl : Tendsto (fun n => S n * (w n : ℂ)) atTop (𝓝 0) := by
    have ht : Tendsto (fun n : ℕ => K / (n : ℝ)^(1 - r)) atTop (𝓝 0) :=
      ((tendsto_rpow_atTop (sub_pos.mpr hr)).comp tendsto_natCast_atTop_atTop).const_div_atTop K
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hx : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    have hw : 0 ≤ w n := (inv_pos.mpr hx).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
    refine (mul_le_mul_of_nonneg_right (hbound n) hw).trans_eq ?_
    rw [Real.rpow_sub hx, Real.rpow_one, div_div_eq_mul_div]
    exact (div_eq_mul_inv _ _).symm
  refine ⟨(∑' n : ℕ, (A (n+1) - A n)) + A 0, ?_⟩
  simpa only [A, sub_add_cancel, add_zero] using ha.add hl

theorem proof : Restore := by
  intro D _ _ c hc F hf
  dsimp only
  intro r B hr hr1 hB hsum
  obtain ⟨K, hK, h⟩ := RestorePrimes.restore c hc F hf r hr B hB hsum
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let N := fun I : Ideal (𝓞 D) => I.absNorm
  refine orderedLimit _ s N c ?_ r K hr1 hK h
  intro m n hmn
  ext I
  simp only [s, N, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
  exact ⟨And.right, fun z => ⟨z.trans hmn, z⟩⟩

end RestoreAux

namespace Euler

/-!
# Uniform Euler approximation from ordered convergence

At positive distance from one the absolute tail controls the finite
Euler product uniformly. At the boundary a finite Abel transformation
transfers convergence in norm order to the smoothed partial sums.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Uniform approximation by truncated Euler products

Expand the product as the sum over ideals supported at the listed
primes, using exact deletion. This includes every ideal of norm at most
the cutoff. On the whole half-line t ≥ b > 0 the omitted part is
dominated by the tail of a single absolutely convergent series.
-/

namespace OrderedEuler

open NumberField Filter
open scoped Topology Classical

section

variable (D : Type) [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private noncomputable def fibre (t : ℝ) (n : ℕ) : ℝ :=
  ∑' I : {J : Ideal (𝓞 D) // J.absNorm = n}, w D t I.val

private lemma group_eq (t : ℝ) (n : ℕ) :
    fibre D t n = (Nat.card {J : Ideal (𝓞 D) // J.absNorm = n} : ℝ) *
      ((n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))) := by
  letI : Fintype {J : Ideal (𝓞 D) // J.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have h (I : {J : Ideal (𝓞 D) // J.absNorm = n}) :
      w D t I.val = (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n)) := by rw [w, I.property]
  simp only [fibre, tsum_fintype, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

private lemma zeta (t : ℝ) :
    dedekindZeta D (1 + t : ℝ) = ((∑' n, fibre D t n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [group_eq]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((1 + t : ℝ) : ℂ) =
      (((n : ℝ) * Real.exp (t * Real.log n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp,
      mul_add, mul_one, Real.exp_add, Real.exp_log hp, mul_comm (Real.log n) t]
  rw [LSeries.term_of_ne_zero hn, hpow, Real.exp_neg]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

private lemma ungroup (t : ℝ) (hz : (∑' n, fibre D t n) ≠ 0) :
    Summable (w D t) := by
  have hs : Summable (fibre D t) := by
    by_contra h
    exact hz (tsum_eq_zero_of_not_summable h)
  let S := fun n : ℕ => {I : Ideal (𝓞 D) | I.absNorm = n}
  have hp : ∀ I : Ideal (𝓞 D), ∃! n, I ∈ S n := by
    intro I
    exact ⟨I.absNorm, rfl, fun n h => Eq.symm h⟩
  have hn : 0 ≤ w D t := fun I => by unfold w; positivity
  refine (summable_partition hn hp).mpr ⟨?_, hs⟩
  intro n
  letI : Fintype (S n) := (Ideal.finite_setOfPred_absNorm_eq n).fintype
  exact Summable.of_finite

private lemma limit : Tendsto (fun t : ℝ => t * (∑' n, fibre D t n))
    (𝓝[>] 0) (𝓝 (dedekindZeta_residue D)) := by
  have ht : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (show 1 < 1 + t from lt_add_of_pos_right _ ht)
  have he := (Complex.continuous_re.tendsto _).comp
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT D).comp ht)
  refine he.congr ?_
  intro t
  simp only [Function.comp_apply]
  rw [zeta D t]
  simp [Complex.mul_re]

private lemma decrease (b t : ℝ) (h : b ≤ t) (I : Ideal (𝓞 D)) : w D t I ≤ w D b I := by
  unfold w
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right h (Real.log_natCast_nonneg _)))) (by positivity)

private lemma summable_w (b : ℝ) (hb : 0 < b) : Summable (w D b) := by
  obtain ⟨t, ht, hle⟩ := (((limit D).eventually
    (lt_mem_nhds (dedekindZeta_residue_pos D))).and (Ioc_mem_nhdsGT hb)).exists
  exact (ungroup D t (right_ne_zero_of_mul ht.ne')).of_nonneg_of_le
    (fun I => by unfold w; positivity) (decrease D t b hle.2)

private lemma multiplicative (t : ℝ) (I J : Ideal (𝓞 D)) :
    w D t (I*J) = w D t I * w D t J := by
  by_cases hi : I = 0
  · simp [hi, w]
  by_cases hj : J = 0
  · simp [hj, w]
  have hI : (I.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi)
  have hJ : (J.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  unfold w
  rw [map_mul, Nat.cast_mul, Real.log_mul hI hJ, mul_add, neg_add, Real.exp_add, mul_inv]
  ring

end

section

variable {D : Type} [Field D] [NumberField D]
variable (v : Ideal (𝓞 D) → ℂ)

private def avoid (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) : Prop :=
  ∀ P ∈ F, ¬ P ∣ I

private noncomputable def f (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :=
  if avoid F I then v I else 0

private lemma summable_f (hs : Summable v) (F : Finset (Ideal (𝓞 D))) :
    Summable (f v F) := by
  refine hs.norm.of_norm_bounded fun I => ?_
  unfold f
  split <;> simp

private lemma step (hv : ∀ I J, v (I*J) = v I * v J) (hs : Summable v)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ Q ∈ F, Prime Q)
    (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) :
    (1 - v P) * (∑' I, f v F I) = ∑' I, f v (insert P F) I := by
  have hstrip (I) : avoid F (P*I) ↔ avoid F I := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  let diff := fun I => f v F I - f v (insert P F) I
  have hm (I) : diff (P*I) = v P * f v F I := by
    have hbad : ¬ avoid (insert P F) (P*I) :=
      fun h => h P (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    unfold diff
    simp only [f, hbad, ↓reduceIte, hstrip, sub_zero, hv]
    split <;> simp
  have hinj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have hsupp : Function.support diff ⊆ Set.range (fun I => P*I) := by
    intro I hI
    by_cases h : P ∣ I
    · obtain ⟨J, rfl⟩ := h
      exact ⟨J, rfl⟩
    · have he : avoid (insert P F) I ↔ avoid F I := by simp [avoid, h]
      exact (hI (by simp [diff, f, he])).elim
  have hsum : (∑' I, v P * f v F I) = ∑' I, diff I := by
    simp_rw [← hm]
    exact hinj.tsum_eq hsupp
  have hsf : Summable (f v F) := summable_f v hs F
  have hsi : Summable (f v (insert P F)) := summable_f v hs _
  unfold diff at hsum
  rw [hsf.tsum_mul_left, hsf.tsum_sub hsi] at hsum
  rw [sub_mul, one_mul, hsum, sub_sub_cancel]

private lemma sieve (hv : ∀ I J, v (I*J) = v I * v J) (hs : Summable v)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) :
    (∏ P ∈ F, (1 - v P)) * (∑' I, v I) = ∑' I, f v F I := by
  induction F using Finset.induction_on with
  | empty => simp [f, avoid]
  | @insert P F hn ih =>
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hn, mul_assoc, ih hf',
      step v hv hs F hf' P (hf _ (Finset.mem_insert_self _ _)) hn]

end

variable (D : Type) [Field D] [NumberField D]

private noncomputable def box (n : ℕ) : Finset (Ideal (𝓞 D)) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset

private lemma mem_box (n : ℕ) (I : Ideal (𝓞 D)) :
    I ∈ box D n ↔ I.absNorm ≤ n := by simp [box]

private lemma cofinal : Tendsto (box D) atTop atTop := by
  refine tendsto_atTop.2 fun s => ?_
  filter_upwards [eventually_ge_atTop (s.sup fun I => I.absNorm)] with n hn
  exact fun I hi => (mem_box D n I).mpr ((Finset.le_sup (f := fun I => I.absNorm) hi).trans hn)

set_option maxHeartbeats 1200000 in
private lemma truncate (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (b t : ℝ) (ht : b ≤ t) (n : ℕ) :
    ∃ v : Ideal (𝓞 D) → ℂ, (∀ I J, v (I*J) = v I * v J) ∧
      (∀ I, ‖v I‖ ≤ w D b I) ∧
      (∀ I ∈ box D n, v I = c I * (w D t I : ℂ)) ∧
      v 0 = 0 ∧ v 1 = 1 ∧
      ∀ I P, Prime P → P ∣ I → P ∉ (box D n).filter Prime → v I = 0 := by
  let F := (box D n).filter Prime
  let good := fun I : Ideal (𝓞 D) => ∀ P, Prime P → P ∣ I → P ∈ F
  let v := fun I => if good I then c I * (w D t I : ℂ) else 0
  have hmul (I J) : v (I*J) = v I * v J := by
    have h : good (I*J) ↔ good I ∧ good J := by
      refine ⟨fun hh => ⟨fun P hp hd => hh P hp (dvd_mul_of_dvd_left hd _),
        fun P hp hd => hh P hp (dvd_mul_of_dvd_right hd _)⟩, ?_⟩
      intro hh P hp hd
      exact (hp.dvd_or_dvd hd).elim (hh.1 P hp) (hh.2 P hp)
    by_cases hi : good I <;> by_cases hj : good J <;>
      simp [v, h, hi, hj, map_mul, multiplicative] <;> ring
  have hbd (I) : ‖v I‖ ≤ w D b I := by
    have hp : 0 ≤ w D t I := by unfold w; positivity
    refine le_trans ?_ (decrease D b t ht I)
    unfold v
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
      exact mul_le_of_le_one_left hp (hc I)
    · simpa using hp
  have he (I) (hi : I ∈ box D n) : v I = c I * (w D t I : ℂ) := by
    by_cases hz : I = 0
    · simp only [hz, v, map_zero, zero_mul, ite_self]
    have hg : good I := by
      intro P hp hd
      have hnorm := Nat.le_of_dvd (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hz))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hd))
      exact Finset.mem_filter.mpr ⟨(mem_box D n P).mpr (hnorm.trans ((mem_box D n I).mp hi)), hp⟩
    exact if_pos hg
  refine ⟨v,hmul,hbd,he,?_,?_,?_⟩
  · simp only [v,map_zero,zero_mul,ite_self]
  · have hg : good 1 := fun _ hp hd => (hp.not_dvd_one hd).elim
    simp only [v, if_pos hg, map_one, w]
    simp
  · intro I P hp hd hbad
    exact if_neg (show ¬ good I from fun h => hbad (h P hp hd))

private lemma only_unit (v : Ideal (𝓞 D) → ℂ)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P)
    (h0 : v 0 = 0) (h1 : v 1 = 1)
    (hout : ∀ I P, Prime P → P ∣ I → P ∉ F → v I = 0)
    (I : Ideal (𝓞 D)) : f v F I = if I = 1 then 1 else 0 := by
  by_cases he : I = 1
  · have ha : avoid F 1 := fun P hp => (hf P hp).not_dvd_one
    rw [he,if_pos rfl,f,if_pos ha,h1]
  rw [if_neg he, f]
  split
  · rename_i ha
    by_cases hz : I = 0
    · rw [hz,h0]
    obtain ⟨P,hP,hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr (show I ≠ ⊤ from by rwa [← Ideal.one_eq_top])) hz
    exact hout I P (irreducible_iff_prime.mp hP) hd (fun hp => ha P hp hd)
  · rfl

set_option maxHeartbeats 1200000 in
private lemma sieve_inverse (v : Ideal (𝓞 D) → ℂ)
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P)
    (hmul : ∀ I J, v (I*J) = v I * v J) (hv : Summable v)
    (h0 : v 0 = 0) (h1 : v 1 = 1)
    (hout : ∀ I P, Prime P → P ∣ I → P ∉ F → v I = 0) :
    (∏ P ∈ F, (1 - v P))⁻¹ = ∑' I, v I := by
  apply inv_eq_of_mul_eq_one_right
  rw [sieve v hmul hv F hf]
  simp [only_unit D v F hf h0 h1 hout]

private lemma tail_bound {α : Type} (S : Finset α) (v : α → ℂ) (u : α → ℝ)
    (hv : Summable v) (hs : Summable u) (hbd : ∀ i, ‖v i‖ ≤ u i) :
    ‖(∑' i, v i) - ∑ i ∈ S, v i‖ ≤ ∑' i : ↥((S : Set α)ᶜ), u i.val := by
  let U := (S : Set α)ᶜ
  rw [← hv.sum_add_tsum_compl (s := S), add_sub_cancel_left]
  exact (norm_tsum_le_tsum_norm (hv.subtype U).norm).trans
    ((hv.subtype U).norm.tsum_le_tsum (fun i => hbd i.val) (hs.subtype U))

set_option maxHeartbeats 1200000 in
theorem approx (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (b : ℝ) (hb : 0 < b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, b ≤ t →
      ‖(∏ P ∈ (box D n).filter Prime, (1 - c P * (w D t P : ℂ)))⁻¹ -
        ∑ I ∈ box D n, c I * (w D t I : ℂ)‖ ≤ ε := by
  have hs := summable_w D b hb
  have hlim : Tendsto (fun n => ∑ I ∈ box D n, w D b I) atTop (𝓝 (∑' I, w D b I)) :=
    hs.hasSum.comp (cofinal D)
  filter_upwards [hlim.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
  let U := (box D n : Set (Ideal (𝓞 D)))ᶜ
  have htail : (∑' I : U, w D b I.val) ≤ ε := by
    have he := hs.sum_add_tsum_compl (s := box D n)
    change (∑' I, w D b I) - ε < ∑ I ∈ box D n, w D b I at hn
    linarith only [he, hn]
  intro t ht
  let F := (box D n).filter Prime
  obtain ⟨v,hmul,hbd,he,h0,h1,hout⟩ := truncate D c hc b t ht n
  have hv : Summable v := hs.of_norm_bounded hbd
  have hf (P) (hp : P ∈ F) : Prime P := (Finset.mem_filter.mp hp).2
  have hx : (∏ P ∈ F, (1 - c P * (w D t P : ℂ))) = ∏ P ∈ F, (1 - v P) :=
    Finset.prod_congr rfl fun P hP => by rw [he P (Finset.mem_filter.mp hP).1]
  have hbox : (∑ I ∈ box D n, c I * (w D t I : ℂ)) = ∑ I ∈ box D n, v I :=
    (Finset.sum_congr rfl he).symm
  rw [hx, hbox, sieve_inverse D v F hf hmul hv h0 h1 hout]
  exact (tail_bound (box D n) v (w D b) hv hs hbd).trans htail

end OrderedEuler

/-
 Abel continuity for a finite norm cutoff

Subtract the last weight times the unsmoothed error. Increasing the
cutoff by one changes this corrected error by the previous error times
the drop in the weights. These drops telescope.
-/

open Filter Set
open scoped Topology

private theorem abelLimit :
  ∀ (I : Type) (s : ℕ → Finset I) (N : I → ℕ) (u : I → ℂ) (l : ℂ),
    (∀ m n : ℕ, m ≤ n → (s n).filter (fun i => N i ≤ m) = s m) →
    Tendsto (fun n : ℕ => ∑ i ∈ s n, u i) atTop (𝓝 l) →
    ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1, ∀ᶠ n : ℕ in atTop,
      ∀ t ∈ Set.Ioc (0 : ℝ) A,
        ‖(∑ i ∈ s n, u i * (Real.exp (-(t * Real.log (N i))) : ℂ)) - l‖ ≤ ε := by
  intro I s N u l hnest hl ε hε
  let w := fun (t : ℝ) (n : ℕ) => Real.exp (-(t * Real.log n))
  let S := fun n => ∑ i ∈ s n, u i
  let T := fun t n => ∑ i ∈ s n, u i * (w t (N i) : ℂ)
  let R := fun t n => T t n - l - (S n - l) * (w t n : ℂ)
  have hN (n) (i) (hi : i ∈ s n) : N i ≤ n :=
    (Finset.mem_filter.mp (show i ∈ (s n).filter (fun i => N i ≤ n) by
      rw [hnest n n le_rfl]; exact hi)).2
  have step (t : ℝ) (n : ℕ) :
      R t (n+1) = R t n + (S n - l) * ((w t n - w t (n+1) : ℝ) : ℂ) := by
    let A := fun i => u i * (w t (N i) : ℂ) - u i * (w t (n+1) : ℂ)
    have he : (∑ i ∈ s (n+1), A i) = ∑ i ∈ s n, A i := by
      rw [← hnest n (n+1) (Nat.le_succ _)]
      symm
      apply Finset.sum_filter_of_ne
      intro i hi hne
      by_contra h
      have heq : N i = n+1 := by have := hN _ _ hi; omega
      exact hne (by simp [A, heq])
    have hq : T t (n+1) - S (n+1) * (w t (n+1) : ℂ) = T t n - S n * (w t (n+1) : ℂ) := by
      simpa only [T, S, A, Finset.sum_sub_distrib, Finset.sum_mul] using he
    unfold R
    rw [Complex.ofReal_sub]
    linear_combination hq
  obtain ⟨m, hm⟩ := eventually_atTop.1
    ((Metric.tendsto_nhds.mp hl) (ε/2) (half_pos hε))
  have htail (n : ℕ) (hn : m ≤ n) : ‖S n - l‖ ≤ ε/2 := by
    simpa only [S, dist_eq_norm] using (hm n hn).le
  have hcont : ContinuousAt (fun t => ‖R t m‖) 0 := by
    unfold R T w
    fun_prop
  have hzero : R 0 m = 0 := by simp [R, S, T, w]
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ‖R t m‖ < ε/2 :=
    hcont.eventually (gt_mem_nhds (by simpa only [hzero, norm_zero] using half_pos hε))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨min 1 (δ/2), ⟨lt_min zero_lt_one (half_pos hδ), min_le_left _ _⟩, ?_⟩
  filter_upwards [eventually_ge_atTop m] with n hn
  intro t ht
  have hinit : ‖R t m‖ ≤ ε/2 := by
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos ht.1]
    exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
  have hdown (k : ℕ) : w t (k+1) ≤ w t k := by
    have hlog : Real.log k ≤ Real.log (↑(k+1 : ℕ)) := by
      by_cases hk : k = 0
      · simp [hk]
      exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
        (Nat.cast_le.mpr (Nat.le_succ _))
    exact Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hlog ht.1.le))
  have hbound : ‖R t n‖ ≤ ε/2 + ε/2 * (w t m - w t n) := by
    induction n, hn using Nat.le_induction with
    | base => simpa using hinit
    | succ k hk ih =>
      rw [step]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hdown k))]
      have hle := mul_le_mul_of_nonneg_right (htail k hk) (sub_nonneg.mpr (hdown k))
      linarith only [ih, hle]
  have hlast : ‖(S n - l) * (w t n : ℂ)‖ ≤ ε/2 * w t n := by
    have hp : 0 ≤ w t n := (Real.exp_pos _).le
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_right (htail n hn) hp
  have hm1 : w t m ≤ 1 := Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg ht.1.le (Real.log_natCast_nonneg _)))
  change ‖T t n - l‖ ≤ ε
  rw [show T t n - l = R t n + (S n - l) * (w t n : ℂ) by unfold R; abel]
  refine (norm_add_le _ _).trans ?_
  linarith only [hbound, hlast, mul_le_mul_of_nonneg_left hm1 (half_pos hε).le]

theorem proof : Boundary := by
  intro D _ _ u c hc hcp hlim
  obtain ⟨l, hl⟩ := hlim
  let s := fun n : ℕ => (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset
  let N := fun I : Ideal (𝓞 D) => I.absNorm
  let v := fun I => c I * (((N I : ℝ)⁻¹ : ℝ) : ℂ)
  have nested (m n : ℕ) (h : m ≤ n) : (s n).filter (fun I => N I ≤ m) = s m := by
    ext I
    simp only [s, N, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    exact ⟨And.right, fun z => ⟨z.trans h, z⟩⟩
  refine ⟨l, ?_⟩
  intro ε hε
  obtain ⟨A, hA, ht⟩ := abelLimit _ s N v l nested hl (ε/2) (half_pos hε)
  refine ⟨A, hA, ?_⟩
  intro b hb
  filter_upwards [ht, OrderedEuler.approx D c hc b hb.1 (ε/2) (half_pos hε)] with n hn he
  intro t htb
  let w := fun I => (N I : ℝ)⁻¹ * Real.exp (-(t * Real.log (N I)))
  have hp : (∏ P ∈ (s n).filter Prime, (1 - u P * (w P : ℂ))) =
      ∏ P ∈ (s n).filter Prime, (1 - c P * (w P : ℂ)) := by
    refine Finset.prod_congr rfl ?_
    intro P hP
    rw [hcp P (Finset.mem_filter.mp hP).2]
  have hs : ‖(∑ I ∈ s n, c I * (w I : ℂ)) - l‖ ≤ ε/2 := by
    simpa only [v, w, Complex.ofReal_mul, mul_assoc] using hn t ⟨hb.1.trans_le htb.1, htb.2⟩
  change ‖(∏ P ∈ (s n).filter Prime, (1 - u P * (w P : ℂ)))⁻¹ - l‖ ≤ ε
  rw [hp]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (∑ I ∈ s n, c I * (w I : ℂ)) _).trans
    ((add_le_add (he t htb.1) hs).trans_eq (add_halves ε))

end Euler

namespace Zeta

/-!
# Comparing the two smoothed prime counts

The simple pole of Dedekind zeta gives a common leading logarithm for
both fields. Prime ideals of relative degree at least two contribute
a bounded error and the remaining large prime ideals are split.
-/

open NumberField Filter
open scoped Classical Topology

/-
 Two-sided bounds from the Dedekind zeta residue

Regroup the nonnegative series by norm. The positive residue forces
the grouped series to be summable for all sufficiently small positive
parameters, since a nonsummable series has total sum zero in Mathlib.
Finite fibres give summability over individual ideals.
-/

namespace PrimePole

open Filter NumberField
open scoped Topology Classical

variable (D : Type) [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private noncomputable def fibre (t : ℝ) (n : ℕ) : ℝ :=
  ∑' I : {J : Ideal (𝓞 D) // J.absNorm = n}, w D t I.val

private lemma group_eq (t : ℝ) (n : ℕ) :
    fibre D t n = (Nat.card {J : Ideal (𝓞 D) // J.absNorm = n} : ℝ) *
      ((n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))) := by
  letI : Fintype {J : Ideal (𝓞 D) // J.absNorm = n} :=
    (Ideal.finite_setOfPred_absNorm_eq n).fintype
  have h (I : {J : Ideal (𝓞 D) // J.absNorm = n}) :
      w D t I.val = (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n)) := by rw [w, I.property]
  simp only [fibre, tsum_fintype, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Nat.card_eq_fintype_card]

private lemma zeta (t : ℝ) :
    dedekindZeta D (1 + t : ℝ) = ((∑' n, fibre D t n : ℝ) : ℂ) := by
  rw [dedekindZeta, LSeries, Complex.ofReal_tsum]
  refine tsum_congr fun n => ?_
  rw [group_eq]
  by_cases hn : n = 0
  · simp [hn]
  have hp : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have hpow : (n : ℂ) ^ ((1 + t : ℝ) : ℂ) =
      (((n : ℝ) * Real.exp (t * Real.log n) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hp.le, Real.rpow_def_of_pos hp,
      mul_add, mul_one, Real.exp_add, Real.exp_log hp, mul_comm (Real.log n) t]
  rw [LSeries.term_of_ne_zero hn, hpow, Real.exp_neg]
  push_cast
  rw [div_eq_mul_inv, mul_inv]

private lemma ungroup (t : ℝ) (hz : (∑' n, fibre D t n) ≠ 0) :
    Summable (w D t) ∧ (∑' I, w D t I) = ∑' n, fibre D t n := by
  have hs : Summable (fibre D t) := by
    by_contra h
    exact hz (tsum_eq_zero_of_not_summable h)
  let S := fun n : ℕ => {I : Ideal (𝓞 D) | I.absNorm = n}
  have hp : ∀ I : Ideal (𝓞 D), ∃! n, I ∈ S n := by
    intro I
    exact ⟨I.absNorm, rfl, fun n h => Eq.symm h⟩
  have hn : 0 ≤ w D t := fun I => by unfold w; positivity
  have hw : Summable (w D t) := by
    refine (summable_partition hn hp).mpr ⟨?_, hs⟩
    intro n
    letI : Fintype (S n) := (Ideal.finite_setOfPred_absNorm_eq n).fintype
    exact Summable.of_finite
  exact ⟨hw, (hw.hasSum.tsum_fiberwise (fun I => I.absNorm)).tsum_eq.symm⟩

private lemma limit : Tendsto (fun t : ℝ => t * (∑' n, fibre D t n))
    (𝓝[>] 0) (𝓝 (dedekindZeta_residue D)) := by
  have ht : Tendsto (fun t : ℝ => 1 + t) (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add h0
    · filter_upwards [self_mem_nhdsWithin] with t ht using
        (show 1 < 1 + t from lt_add_of_pos_right _ ht)
  have he := (Complex.continuous_re.tendsto _).comp
    ((NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT D).comp ht)
  refine he.congr ?_
  intro t
  simp only [Function.comp_apply]
  rw [zeta D t]
  simp [Complex.mul_re]

theorem pole : Summable (w D 1) ∧ ∃ a b : ℝ, 0 < a ∧ ∀ᶠ t : ℝ in 𝓝[>] 0,
    Summable (w D t) ∧ a ≤ t * (∑' I, w D t I) ∧ t * (∑' I, w D t I) ≤ b := by
  let a := dedekindZeta_residue D / 2
  let b := dedekindZeta_residue D + 1
  have ha : 0 < a := half_pos (dedekindZeta_residue_pos D)
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0,
      Summable (w D t) ∧ a ≤ t * (∑' I, w D t I) ∧ t * (∑' I, w D t I) ≤ b := by
    filter_upwards [(limit D).eventually (Icc_mem_nhds
      (half_lt_self (dedekindZeta_residue_pos D)) (lt_add_one _))] with t ht
    have hz : (∑' n, fibre D t n) ≠ 0 := right_ne_zero_of_mul (ha.trans_le ht.1).ne'
    obtain ⟨hs, heq⟩ := ungroup D t hz
    rw [heq]
    exact ⟨hs, ht⟩
  refine ⟨?_, a, b, ha, he⟩
  obtain ⟨t, ht, hle⟩ := (he.and (Ioc_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one))).exists
  refine ht.1.of_nonneg_of_le (fun I => by unfold w; positivity) ?_
  intro I
  unfold w
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_right hle.2 (Real.log_natCast_nonneg _)))) (by positivity)

end PrimePole

/-
 Euler factorisation by removing prime divisors

Delete one prime divisor from the summation at a time. Multiplication
by that prime identifies the removed part exactly. In the limit the
only ideal of nonzero weight left is the unit ideal.
-/

namespace PrimeProduct

open NumberField Filter
open scoped Classical Topology

variable {D : Type} [Field D] [NumberField D]

private noncomputable def w (t : ℝ) (I : Ideal (𝓞 D)) : ℝ :=
  (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))

private lemma multiplicative (t : ℝ) (I J : Ideal (𝓞 D)) :
    w t (I*J) = w t I * w t J := by
  by_cases hi : I = 0
  · simp [hi, w]
  by_cases hj : J = 0
  · simp [hj, w]
  have hI : (I.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hi)
  have hJ : (J.absNorm : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hj)
  unfold w
  rw [map_mul, Nat.cast_mul, Real.log_mul hI hJ, mul_add, neg_add, Real.exp_add, mul_inv]
  ring

private def avoid (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) : Prop :=
  ∀ P ∈ F, ¬ P ∣ I

private noncomputable def f (t : ℝ) (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :=
  if avoid F I then w t I else 0

private lemma bound (t : ℝ) (F : Finset (Ideal (𝓞 D))) (I : Ideal (𝓞 D)) :
    ‖f t F I‖ ≤ w t I := by
  have hp : 0 ≤ w t I := by unfold w; positivity
  unfold f
  split <;> simp [Real.norm_eq_abs, abs_of_nonneg hp, hp]

private lemma step (t : ℝ) (hs : Summable (w (D := D) t))
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ Q ∈ F, Prime Q)
    (P : Ideal (𝓞 D)) (hp : Prime P) (hn : P ∉ F) :
    (1 - w t P) * (∑' I, f t F I) = ∑' I, f t (insert P F) I := by
  have hstrip (I) : avoid F (P*I) ↔ avoid F I := by
    refine ⟨fun h Q hQ hd => h Q hQ (dvd_mul_of_dvd_right hd P), ?_⟩
    intro h Q hQ hd
    rcases (hf Q hQ).dvd_or_dvd hd with h1 | h2
    · have he : Q = P := associated_iff_eq.mp ((hf Q hQ).associated_of_dvd hp h1)
      exact hn (he ▸ hQ)
    · exact h Q hQ h2
  let diff := fun I => f t F I - f t (insert P F) I
  have hm (I) : diff (P*I) = w t P * f t F I := by
    have hbad : ¬ avoid (insert P F) (P*I) :=
      fun h => h P (Finset.mem_insert_self _ _) (dvd_mul_right _ _)
    unfold diff
    simp only [f, hbad, ↓reduceIte, hstrip, sub_zero, multiplicative]
    split <;> simp
  have hinj : Function.Injective (fun I => P*I) := fun _ _ h => mul_left_cancel₀ hp.ne_zero h
  have hsupp : Function.support diff ⊆ Set.range (fun I => P*I) := by
    intro I hI
    by_cases h : P ∣ I
    · obtain ⟨J, rfl⟩ := h
      exact ⟨J, rfl⟩
    · have he : avoid (insert P F) I ↔ avoid F I := by simp [avoid, h]
      exact (hI (by simp [diff, f, he])).elim
  have hsum : (∑' I, w t P * f t F I) = ∑' I, diff I := by
    simp_rw [← hm]
    exact hinj.tsum_eq hsupp
  have hsf : Summable (f t F) := hs.of_norm_bounded (bound t F)
  have hsi : Summable (f t (insert P F)) := hs.of_norm_bounded (bound t _)
  unfold diff at hsum
  rw [hsf.tsum_mul_left, hsf.tsum_sub hsi] at hsum
  rw [sub_mul, one_mul, hsum, sub_sub_cancel]

private lemma sieve (t : ℝ) (hs : Summable (w (D := D) t))
    (F : Finset (Ideal (𝓞 D))) (hf : ∀ P ∈ F, Prime P) :
    (∏ P ∈ F, (1 - w t P)) * (∑' I, w (D := D) t I) = ∑' I, f t F I := by
  induction F using Finset.induction_on with
  | empty => simp [f, avoid]
  | @insert P F hn ih =>
    have hf' (Q) (hQ : Q ∈ F) := hf Q (Finset.mem_insert_of_mem hQ)
    rw [Finset.prod_insert hn, mul_assoc, ih hf',
      step t hs F hf' P (hf _ (Finset.mem_insert_self _ _)) hn]

theorem product (D : Type) [Field D] [NumberField D] (t : ℝ) (_ht : 0 < t)
    (hs : Summable (w (D := D) t)) :
    Tendsto (fun n : ℕ =>
      (∏ P ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime),
        (1 - w t P)) * (∑' I, w (D := D) t I)) atTop (𝓝 1) := by
  let S := fun n => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let g := fun I : Ideal (𝓞 D) => if I = 1 then (1 : ℝ) else 0
  have hp (n : ℕ) (P) (hP : P ∈ S n) : Prime P := (Finset.mem_filter.mp hP).2
  have point (I : Ideal (𝓞 D)) :
      Tendsto (fun n => f t (S n) I) atTop (𝓝 (g I)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hi : I = 0
    · exact Eventually.of_forall (fun _ => by simp [g, hi, f, w])
    by_cases hu : I = 1
    · refine Eventually.of_forall fun n => ?_
      have ha : avoid (S n) 1 := fun P hP => (hp n P hP).not_dvd_one
      simp only [g, hu, f, if_pos ha, if_pos rfl, w, map_one]
      simp
    obtain ⟨P, hP, hd⟩ := WfDvdMonoid.exists_irreducible_factor
      (Ideal.isUnit_iff.not.mpr (show I ≠ ⊤ from by rwa [← Ideal.one_eq_top])) hi
    filter_upwards [eventually_ge_atTop P.absNorm] with n hn
    have hmem : P ∈ S n := Finset.mem_filter.mpr ⟨by simpa using hn, irreducible_iff_prime.mp hP⟩
    have hna : ¬ avoid (S n) I := fun h => h P hmem hd
    simp only [g, if_neg hu, f, if_neg hna]
  have hlim : Tendsto (fun n => ∑' I, f t (S n) I) atTop (𝓝 (∑' I, g I)) :=
    tendsto_tsum_of_dominated_convergence (f := fun n I => f t (S n) I) (g := g)
      hs point (Eventually.of_forall fun n => bound t (S n))
  rw [show (∑' I, g I) = 1 by simp [g]] at hlim
  exact hlim.congr fun n => (sieve t hs (S n) (hp n)).symm

end PrimeProduct

/-
 The logarithm of a finite product

The tangent inequalities at one give a quadratic remainder uniformly
for weights between zero and one half. The two product bounds then
control the remaining logarithmic difference.
-/

namespace PrimeLog

private lemma lower {x : ℝ} (hx : x ≤ 1/2) :
    -x - 2*x^2 ≤ Real.log (1-x) := by
  have hp : 0 < 1 - x := by linarith
  have h : (1 - x)⁻¹ ≤ 1 + x + 2*x^2 := by
    rw [inv_eq_one_div, div_le_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  linarith [Real.one_sub_inv_le_log_of_pos hp]

end PrimeLog

open PrimeLog

private theorem logBound :
  ∀ a b C : ℝ, 0 < a → ∃ B : ℝ, ∀ (I : Type) (s : Finset I) (w : I → ℝ)
    (t z : ℝ), 0 < t → a ≤ t*z → t*z ≤ b →
    (∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) (1/2)) →
    (∑ i ∈ s, (w i)^2) ≤ C →
    (∏ i ∈ s, (1 - w i)) * z ∈ Set.Icc (1/2 : ℝ) 2 →
    |(∑ i ∈ s, w i) + Real.log t| ≤ B := by
  intro a b C ha
  refine ⟨max (Real.log b - Real.log (1/2)) (Real.log 2 - Real.log a + 2*C), ?_⟩
  intro I s w t z ht hlow hhigh hw hs hp
  have hz : 0 < z := pos_of_mul_pos_right (ha.trans_le hlow) ht.le
  let P := ∏ i ∈ s, (1 - w i)
  have hf (i) (hi : i ∈ s) : 0 < 1 - w i := by linarith [(hw i hi).2]
  have hP : 0 < P := Finset.prod_pos hf
  have hlog : Real.log P = ∑ i ∈ s, Real.log (1 - w i) :=
    Real.log_prod (fun i hi => (hf i hi).ne')
  have hup : Real.log P ≤ -(∑ i ∈ s, w i) := by
    rw [hlog, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun i hi => by linarith [Real.log_le_sub_one_of_pos (hf i hi)]
  have hlo : -(∑ i ∈ s, w i) - 2*C ≤ Real.log P := by
    have he := Finset.sum_le_sum (s := s) fun i hi => lower (hw i hi).2
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at he
    linarith only [he, hs, hlog]
  have h1 := Real.log_le_log ha hlow
  have h2 := Real.log_le_log (mul_pos ht hz) hhigh
  have h3 : Real.log (1/2) ≤ Real.log (P*z) := Real.log_le_log (by norm_num) hp.1
  have h4 : Real.log (P*z) ≤ Real.log 2 := Real.log_le_log (mul_pos hP hz) hp.2
  rw [Real.log_mul ht.ne' hz.ne'] at h1 h2
  rw [Real.log_mul hP.ne' hz.ne'] at h3 h4
  apply abs_le.mpr
  constructor
  · have hi := le_max_right (Real.log b - Real.log (1/2)) (Real.log 2 - Real.log a + 2*C)
    linarith only [hi, h1, h4, hlo]
  · apply le_max_of_le_left
    linarith only [h2, h3, hup]

private theorem mertens :
  ∀ (D : Type) [Field D] [NumberField D],
    let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
    let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
      (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
    ∃ C : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      |(∑ P ∈ s n, w t P) + Real.log t| ≤ C ∧ (∑ P ∈ s n, (w t P)^2) ≤ C := by
  intro D _ _
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let w := fun (t : ℝ) (I : Ideal (𝓞 D)) =>
    (I.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log I.absNorm))
  obtain ⟨h1, a, b, ha, hab⟩ := PrimePole.pole D
  let C := ∑' I, w 1 I
  obtain ⟨B, hB⟩ := logBound a b C ha
  refine ⟨max B C, ?_⟩
  filter_upwards [hab, self_mem_nhdsWithin] with t h ht
  have ht' : 0 < t := ht
  have he := PrimeProduct.product D t ht' h.1
  filter_upwards [he.eventually (Icc_mem_nhds (by norm_num : (1/2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2))] with n hn
  have hw (P) (hp : P ∈ s n) : w t P ∈ Set.Icc (0 : ℝ) ((P.absNorm : ℝ)⁻¹) ∧
      (2 : ℝ) ≤ P.absNorm := by
    have hP : Prime P := (Finset.mem_filter.mp hp).2
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    have he' : Real.exp (-(t * Real.log P.absNorm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht'.le (Real.log_natCast_nonneg _)))
    refine ⟨⟨by unfold w; positivity, mul_le_of_le_one_right (by positivity) he'⟩, ?_⟩
    exact_mod_cast (show 2 ≤ P.absNorm by omega)
  have hs : (∑ P ∈ s n, (w t P)^2) ≤ C := by
    have hsummable : Summable (w 1) := h1
    refine le_trans (Finset.sum_le_sum ?_)
      (hsummable.sum_le_tsum (s n) (fun I _ => by unfold w; positivity))
    intro P hp
    obtain ⟨⟨hpos, hle⟩, h2⟩ := hw P hp
    have hsq : w 1 P = ((P.absNorm : ℝ)⁻¹)^2 := by
      unfold w
      rw [one_mul, Real.exp_neg, Real.exp_log (by linarith), sq]
    exact (pow_le_pow_left₀ hpos hle 2).trans_eq hsq.symm
  refine ⟨le_max_of_le_left (hB _ (s n) (w t) t _ ht' h.2.1 h.2.2 ?_ hs hn),
    le_max_of_le_right hs⟩
  intro P hp
  obtain ⟨⟨hpos, hle⟩, h2⟩ := hw P hp
  refine ⟨hpos, hle.trans ?_⟩
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-
 A norm estimate for split primes

All primes above the same base prime are conjugate. Their number is at
most the group order and their norms agree. If the common residual degree
is one, the Frobenius congruence is an inertia congruence. Outside an
explicit finite norm bound only the identity can satisfy it.
-/

namespace RelativeSplit

open NumberField Ideal
open scoped Classical Pointwise

private noncomputable def w (t : ℝ) (n : ℕ) :=
  (n : ℝ)⁻¹ * Real.exp (-(t * Real.log n))

private lemma wpow (t : ℝ) (n f : ℕ) : w t (n^f) = (w t n)^f := by
  unfold w
  rw [Nat.cast_pow, Real.log_pow, mul_pow, inv_pow, ← Real.exp_nat_mul]
  congr 2
  ring

private lemma wsmall (t : ℝ) (ht : 0 < t) (n : ℕ) (hn : 0 < n) :
    0 ≤ w t n ∧ w t n ≤ 1 := by
  have he : Real.exp (-(t * Real.log n)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht.le (Real.log_natCast_nonneg n)))
  refine ⟨by unfold w; positivity, ?_⟩
  exact (mul_le_of_le_one_right (by positivity) he).trans
    (inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n from hn)))

private noncomputable def box (D : Type) [Field D] [NumberField D] (n : ℕ) :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime

private lemma mem {D : Type} [Field D] [NumberField D] (P : Ideal (𝓞 D)) (n : ℕ) :
    P ∈ box D n ↔ P.absNorm ≤ n ∧ Prime P := by simp [box]

variable (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]

private lemma moved {g : Gal(E/D)} (h : g ≠ 1) : ∃ x : 𝓞 E, g • x ≠ x := by
  by_contra! he
  apply h
  ext z
  obtain ⟨x, y, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) (K := E) z
  have hf (u : 𝓞 E) : g (algebraMap (𝓞 E) E u) = algebraMap (𝓞 E) E u :=
    congrArg (algebraMap (𝓞 E) E) (he u)
  rw [map_div₀, hf, hf, AlgEquiv.one_apply]

private lemma bound :
    ∃ B : ℕ, ∀ (Q : Ideal (𝓞 E)) [Q.IsMaximal] (g : Gal(E/D)),
      (∀ x : 𝓞 E, g • x - x ^ Q.absNorm ∈ Q) → B < Q.absNorm → g = 1 := by
  let H := {g : Gal(E/D) // g ≠ 1}
  letI : Fintype H := Fintype.ofFinite H
  choose x hx using fun g : H => moved D E g.property
  let N := fun g : H => Ideal.absNorm (span {g.val • x g - x g})
  refine ⟨Finset.univ.sup N, ?_⟩
  intro Q _ g hg hq
  letI : Field (𝓞 E ⧸ Q) := Ideal.Quotient.field Q
  haveI : Finite (𝓞 E ⧸ Q) := Nat.finite_of_card_ne_zero
    ((lt_of_le_of_lt (Nat.zero_le _) hq).ne')
  letI : Fintype (𝓞 E ⧸ Q) := Fintype.ofFinite _
  have hin (u : 𝓞 E) : g • u - u ∈ Q := by
    have hpow : u ^ Q.absNorm - u ∈ Q := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, sub_eq_zero]
      change (Ideal.Quotient.mk Q u) ^ Nat.card (𝓞 E ⧸ Q) = _
      rw [Nat.card_eq_fintype_card, FiniteField.pow_card]
    simpa only [sub_add_sub_cancel] using Q.add_mem (hg u) hpow
  by_contra h
  let j : H := ⟨g, h⟩
  have hp : 0 < N j := by
    apply Nat.pos_of_ne_zero
    unfold N
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot, sub_eq_zero]
    exact hx j
  have hd : Q.absNorm ∣ N j :=
    Ideal.absNorm_dvd_absNorm_of_le (Q.span_singleton_le_iff_mem.mpr (hin (x j)))
  exact hq.not_ge ((Nat.le_of_dvd hp hd).trans (Finset.le_sup (f := N) (Finset.mem_univ j)))

private lemma invariant : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
  refine ⟨fun x hx => ?_⟩
  have fixed (g : Gal(E/D)) : g (x : E) = (x : E) :=
    congrArg (algebraMap (𝓞 E) E) (hx g)
  obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
  have hint : IsIntegral ℤ d := by
    apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
    rw [hd]
    exact RingOfIntegers.isIntegral_coe x
  exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩

private lemma compareAbove (P : Ideal (𝓞 D)) (Q : Ideal (𝓞 E)) [Q.IsMaximal] [Q.LiesOver P]
    (U : Finset (Ideal (𝓞 E))) (hU : ∀ J ∈ U, J.IsPrime ∧ J.under (𝓞 D) = P) :
    U.card ≤ Nat.card Gal(E/D) ∧ ∀ J ∈ U, J.absNorm = Q.absNorm := by
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := invariant D E
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro g x y
    change g • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (g • y)
    have h : g • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (g.commutes (x : D))
    rw [smul_mul', h]
  have he (J : U) : ∃ g : Gal(E/D), J.val = g • Q := by
    haveI := (hU J J.property).1
    exact Algebra.IsInvariant.exists_smul_of_under_eq (𝓞 D) (𝓞 E) Gal(E/D) Q J.val
      ((Q.over_def P).symm.trans (hU J J.property).2.symm)
  choose e h using he
  constructor
  · have hinj : Function.Injective e := by
      intro J K he
      exact Subtype.ext ((h J).trans (by rw [he, h K]))
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_le_card_of_injective e hinj
  · intro J hJ
    haveI := (hU J hJ).1
    haveI : J.LiesOver P := ⟨(hU J hJ).2.symm⟩
    rw [← Ideal.absNorm_pow_inertiaDeg P J, ← Ideal.absNorm_pow_inertiaDeg P Q]
    have hje : J = e ⟨J, hJ⟩ • Q := h ⟨J, hJ⟩
    rw [hje, Ideal.inertiaDeg_smul]

theorem compare (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q) :
    ∃ C : ℝ, ∀ t : ℝ, 0 < t → ∀ n : ℕ,
      (∑ Q ∈ box E n, w t Q.absNorm) ≤ C + (Nat.card Gal(E/D) : ℝ) *
        ((∑ P ∈ box D n with a P = 1, w t P.absNorm) +
          ∑ P ∈ box D n, (w t P.absNorm)^2) := by
  obtain ⟨B, hB⟩ := bound D E
  let d := (Nat.card Gal(E/D) : ℝ)
  have hd : 0 ≤ d := Nat.cast_nonneg _
  refine ⟨d * (box D B).card, ?_⟩
  intro t ht n
  have hm (Q) (hQ : Q ∈ box E n) : Q.under (𝓞 D) ∈ box D n := by
    obtain ⟨hle, hpr⟩ := (mem Q n).mp hQ
    haveI := Ideal.isPrime_of_prime hpr
    have h0 := Ideal.under_ne_bot (𝓞 D) (show Q ≠ ⊥ from hpr.ne_zero)
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr h0)
    have hpow := Nat.pow_le_pow_right hpos (show 1 ≤ Q.inertiaDeg (𝓞 D) from Q.inertiaDeg_pos _)
    rw [pow_one, Ideal.absNorm_pow_inertiaDeg _ Q] at hpow
    exact (mem _ _).mpr ⟨hpow.trans hle,
      Ideal.prime_of_isPrime h0 (Ideal.isPrime_of_liesOver Q _)⟩
  let bad := fun P : Ideal (𝓞 D) => if P.absNorm ≤ B then (1 : ℝ) else 0
  let base := fun P : Ideal (𝓞 D) => if a P = 1 then w t P.absNorm else 0
  let f := fun P : Ideal (𝓞 D) => bad P + (base P + (w t P.absNorm)^2)
  have herr : ∑ P ∈ box D n, bad P ≤ ((box D B).card : ℝ) := by
    have hsub : (box D n).filter (fun P => P.absNorm ≤ B) ⊆ box D B := by
      intro P hP
      obtain ⟨hn, hB'⟩ := Finset.mem_filter.mp hP
      exact (mem _ _).mpr ⟨hB', ((mem _ _).mp hn).2⟩
    unfold bad
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact Nat.cast_le.mpr (Finset.card_le_card hsub)
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ P ∈ box D n, d * f P) ?_ ?_
  · refine Finset.sum_le_sum fun P hp => ?_
    have hpr := ((mem _ _).mp hp).2
    have hpos := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hpr.ne_zero)
    obtain ⟨Q, hQ, hover, hx⟩ := ha P hpr
    let U := (box E n).filter (fun J => J.under (𝓞 D) = P)
    have hU (J) (hJ : J ∈ U) : J.IsPrime ∧ J.under (𝓞 D) = P := by
      obtain ⟨hn, he⟩ := Finset.mem_filter.mp hJ
      exact ⟨Ideal.isPrime_of_prime ((mem _ _).mp hn).2, he⟩
    obtain ⟨hcount, he⟩ := compareAbove D E P Q U hU
    obtain ⟨hw, hw1⟩ := wsmall t ht P.absNorm hpos
    have hbad : 0 ≤ bad P := by unfold bad; split <;> simp
    have hbase : 0 ≤ base P := by unfold base; split <;> simp [hw]
    have hf : 0 ≤ f P := add_nonneg hbad (add_nonneg hbase (sq_nonneg _))
    have hweight : w t Q.absNorm ≤ f P := by
      by_cases hq : P.absNorm = Q.absNorm
      · rw [← hq]
        by_cases hb : P.absNorm ≤ B
        · have hbad' : bad P = 1 := if_pos hb
          unfold f
          linarith [sq_nonneg (w t P.absNorm)]
        · rw [hq] at hx hb
          have haP := hB Q (a P) hx (lt_of_not_ge hb)
          have hb' : base P = w t P.absNorm := if_pos haP
          unfold f
          linarith [sq_nonneg (w t P.absNorm)]
      have hpow := Ideal.absNorm_pow_inertiaDeg P Q
      have hdeg : 2 ≤ Q.inertiaDeg (𝓞 D) := by
        have hh := Q.inertiaDeg_pos (𝓞 D)
        by_contra! hh'
        rw [show Q.inertiaDeg (𝓞 D) = 1 by omega, pow_one] at hpow
        exact hq hpow
      rw [← hpow, wpow]
      exact (pow_le_pow_of_le_one hw hw1 hdeg).trans
        ((le_add_of_nonneg_left hbase).trans (le_add_of_nonneg_left hbad))
    calc
      _ ≤ ∑ _ ∈ U, f P := Finset.sum_le_sum fun J hJ => by rw [he J hJ]; exact hweight
      _ = (U.card : ℝ) * f P := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcount) hf
  · rw [← Finset.mul_sum]
    unfold f
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, mul_add, Finset.sum_filter]
    exact add_le_add_left (mul_le_mul_of_nonneg_left herr hd) _

end RelativeSplit

theorem proof : Mass := by
  intro D E _ _ _ _ _ _ a ha
  obtain ⟨A, hA⟩ := mertens D
  obtain ⟨B, hB⟩ := mertens E
  obtain ⟨C, hC⟩ := RelativeSplit.compare D E a ha
  let d := (Nat.card Gal(E/D) : ℝ)
  refine ⟨max A (A + B + C + d*A), ?_⟩
  filter_upwards [hA, hB, self_mem_nhdsWithin] with t htD htE ht
  filter_upwards [htD, htE] with n hnD hnE
  refine ⟨le_max_of_le_right ?_, le_max_of_le_left hnD.2⟩
  have hu := (abs_le.mp hnD.1).2
  have hl := (abs_le.mp hnE.1).1
  have hsq := mul_le_mul_of_nonneg_left hnD.2 (Nat.cast_nonneg (α := ℝ) (Nat.card Gal(E/D)))
  unfold d
  have hc := hC t ht n
  unfold RelativeSplit.box RelativeSplit.w at hc
  linarith only [hu, hl, hsq, hc]

end Zeta


private theorem ray_count : Count :=
  Classes.main (Geometry.main Cells.proof Shape.proof Decompose.proof)
    Cone.proof FiniteClass.proof

private theorem ray_limit (D : Type) [Field D] [NumberField D]
    (M : Ideal (𝓞 D)) (hM : M ≠ 0)
    (c : Ideal (𝓞 D) →*₀ ℂ) (hc : ∀ I, ‖c I‖ ≤ 1)
    (hm :
      let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧
        ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I
      let principal := fun x : 𝓞 D => x ≠ 0 ∧ x - 1 ∈ M ∧
        ∀ σ : D →+* ℝ, 0 < σ (x : D)
      (∃ J, good J ∧ c J ≠ 1) ∧ ∀ x, principal x → c (Ideal.span {x}) = 1) :
    ∃ l : ℂ, Tendsto (fun n : ℕ =>
      ∑ I ∈ ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset), c I * (((I.absNorm : ℝ)⁻¹ : ℝ) : ℂ))
        atTop (𝓝 l) := by
  let F := (normalizedFactors M).toFinset
  let good := fun I : Ideal (𝓞 D) => I ≠ 0 ∧ ∀ P ∈ F, ¬ P ∣ I
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset).filter good
  have hf (P) (hP : P ∈ F) : Prime P :=
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  obtain ⟨⟨J, hJ, hj⟩, hpr⟩ := hm
  obtain ⟨q, T, r, C, hr, hr1, hC, hq, hrel, hcnt⟩ := ray_count D M hM J hJ
  have hgood (I) (hi : good I) : good (J*I) := by
    refine ⟨mul_ne_zero hJ.1 hi.1, fun P hP hd => ?_⟩
    exact ((hf P hP).dvd_or_dvd hd).elim (hJ.2 P hP) (hi.2 P hP)
  have hclass (k : ℕ) : ∃ z : ℂ, ∀ I, good I → q I = k → z = c I := by
    by_cases h : ∃ I, good I ∧ q I = k
    · obtain ⟨I, hi, he⟩ := h
      refine ⟨c I, fun K hk hK => ?_⟩
      obtain ⟨x, y, hx, hy, hxy⟩ := hrel I K hi hk (he.trans hK.symm)
      simpa only [map_mul, hpr x hx, hpr y hy, mul_one] using congrArg c hxy
    · exact ⟨0, fun I hi he => (h ⟨I, hi, he⟩).elim⟩
  choose v hv using hclass
  have lift (n) (I) (hI : I ∈ s n) :
      q I ∈ T ∧ q (J*I) ∈ T ∧ v (q I) = c I ∧ v (q (J*I)) = c J * c I := by
    have hi : good I := (Finset.mem_filter.mp hI).2
    exact ⟨hq I hi, hq _ (hgood I hi), hv _ I hi rfl,
      (hv _ _ (hgood I hi) rfl).trans (map_mul c J I)⟩
  obtain ⟨B, hB, hnorm⟩ := cancel _ s c (c J) hj q (fun I => q (J*I)) T v r C hC lift hcnt
  exact RestoreAux.proof D c hc F hf r B hr hr1 hB hnorm

namespace EulerFourier

open scoped Classical

private lemma log_bound {z : ℂ} (h : ‖z‖ ≤ 1/2) :
    Real.log ‖1-z‖ ≤ ‖z‖^2 - z.re := by
  have ht := Complex.norm_log_one_add_sub_self_le (z := -z) (by rw [norm_neg]; linarith)
  rw [norm_neg, sub_neg_eq_add, ← sub_eq_add_neg] at ht
  have hi : (1 - ‖z‖)⁻¹ ≤ 2 := by
    rw [inv_eq_one_div, div_le_iff₀ (by linarith)]
    linarith
  have hb := (Complex.re_le_norm (Complex.log (1-z) + z)).trans ht
  rw [Complex.add_re, Complex.log_re] at hb
  linarith [mul_le_mul_of_nonneg_left hi (sq_nonneg ‖z‖)]

private lemma ortho {G : Type} [AddCommGroup G] [Fintype G] (g : G) :
    (∑ ψ ∈ (Finset.univ : Finset (AddChar G ℂ)).erase 0, (ψ g).re) =
      (if g = 0 then (Nat.card G : ℝ) else 0) - 1 := by
  have h := AddChar.sum_apply_eq_ite g
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : AddChar G ℂ))] at h
  have e := congrArg Complex.re h
  rw [Complex.add_re, Complex.re_sum] at e
  rw [eq_sub_iff_add_eq, add_comm, Nat.card_eq_fintype_card]
  by_cases hg : g = 0 <;> simpa only [hg, ↓reduceIte, AddChar.zero_apply,
    Complex.one_re, Complex.zero_re, Complex.natCast_re] using e

end EulerFourier

open EulerFourier
open scoped Classical

private theorem fourier :
  ∀ (G I : Type) [AddCommGroup G] [Fintype G]
    (s : Finset I) (a : I → G) (w : I → ℝ) (C B : ℝ),
    (∀ i ∈ s, w i ∈ Set.Icc (0 : ℝ) (1/2)) →
    (∑ i ∈ s, w i) - (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) ≤ C →
    (∑ i ∈ s, (w i)^2) ≤ B →
    let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
    Real.exp (-(C + (U.card : ℝ)*B)) ≤
      ∏ χ ∈ U, ‖(∏ i ∈ s, (1 - χ (a i) * (w i : ℂ)))⁻¹‖ := by
  intro G I _ _ s a w C B hw hsum hsquare
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let z := fun (ψ : AddChar G ℂ) (i : I) => ψ (a i) * (w i : ℂ)
  let L := fun ψ i => Real.log ‖1 - z ψ i‖
  have hz (ψ) (i) (hi : i ∈ s) : ‖z ψ i‖ = w i := by
    unfold z
    rw [norm_mul, AddChar.norm_apply, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hw i hi).1]
  have hpart (ψ) : ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖ = Real.exp (-(∑ i ∈ s, L ψ i)) := by
    rw [norm_inv, norm_prod, Real.exp_neg, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun i hi => (Real.exp_log (norm_pos_iff.mpr ?_)).symm
    apply sub_ne_zero.mpr
    intro h
    have hx := (hz ψ i hi).trans_le (hw i hi).2
    rw [← h, norm_one] at hx
    norm_num at hx
  have hreal :
      (∑ ψ ∈ U, ∑ i ∈ s, (z ψ i).re) =
      (Nat.card G : ℝ) * (∑ i ∈ s with a i = 0, w i) - ∑ i ∈ s, w i := by
    rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [z, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      ← Finset.sum_mul, U, ortho]
    split <;> ring
  have hall : (∑ ψ ∈ U, ∑ i ∈ s, L ψ i) ≤ C + (U.card : ℝ)*B := by
    have hsingle (ψ) :
        (∑ i ∈ s, L ψ i) ≤ B - (∑ i ∈ s, (z ψ i).re) := by
      refine le_trans ?_ (sub_le_sub hsquare le_rfl)
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun i hi => ?_
      have h := log_bound ((hz ψ i hi).trans_le (hw i hi).2)
      rw [hz ψ i hi] at h
      exact h
    refine (Finset.sum_le_sum (s := U) fun ψ _ => hsingle ψ).trans ?_
    rw [Finset.sum_sub_distrib, hreal, Finset.sum_const, nsmul_eq_mul]
    linarith
  change _ ≤ ∏ ψ ∈ U, ‖(∏ i ∈ s, (1 - z ψ i))⁻¹‖
  simp_rw [hpart]
  rw [← Real.exp_sum, Finset.sum_neg_distrib]
  exact Real.exp_le_exp.mpr (neg_le_neg hall)


private theorem upper {J : Type} (s : Finset J) (L : J → ℕ → ℝ → ℂ)
    (hl : ∀ j ∈ s, ∃ l : ℂ, ∀ ε : ℝ, 0 < ε → ∃ A ∈ Set.Ioc (0 : ℝ) 1,
      ∀ b ∈ Set.Ioc (0 : ℝ) A, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Set.Icc b A,
        ‖L j n t - l‖ ≤ ε) :
    ∃ K : ℝ, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᶠ n : ℕ in atTop,
      (∏ i ∈ s, ‖L i n t‖) < Real.exp K := by
  choose! l h using hl
  let F := (𝓝[>] (0 : ℝ)).curry (atTop : Filter ℕ)
  have ht (i) (hi : i ∈ s) : Tendsto (fun x : ℝ × ℕ => L i x.2 x.1) F (𝓝 (l i)) := by
    refine Metric.tendsto_nhds.mpr ?_
    intro ε hε
    obtain ⟨A, hA, hlim⟩ := h i hi (ε/2) (half_pos hε)
    unfold F
    rw [eventually_curry_iff]
    filter_upwards [Ioc_mem_nhdsGT hA.1] with t ht
    filter_upwards [hlim t ht] with n hn
    rw [dist_eq_norm]
    exact (hn t ⟨le_rfl, ht.2⟩).trans_lt (half_lt_self hε)
  have hprod := tendsto_finsetProd s (fun i hi => (ht i hi).norm)

  let B := ∏ i ∈ s, ‖l i‖
  have hB : 0 ≤ B := Finset.prod_nonneg (fun _ _ => norm_nonneg _)
  have hb : B < Real.exp (Real.log (B + 1)) := by
    rw [Real.exp_log (by linarith : 0 < B + 1)]
    linarith
  have hu := hprod.eventually (gt_mem_nhds hb)
  unfold F at hu
  rw [eventually_curry_iff] at hu
  exact ⟨Real.log (B + 1), hu⟩


/-- A finite quotient of a narrow ray group in which identity-Frobenius
primes vanish has order at most the degree of the Galois extension.
Extend the ray map by zero on prime divisors of the modulus and then
additively on products. No agreement with nonidentity symbols is required. -/
theorem index_le (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q)
    (G : Type) [AddCommGroup G] [Finite G]
    (M : Ideal (𝓞 D)) (hM : M ≠ 0) (r : Ideal (𝓞 D) → G)
    (hunit : r 1 = 0)
    (hmul : ∀ I J : Ideal (𝓞 D), I ≠ 0 → J ≠ 0 → r (I * J) = r I + r J)
    (hrep : ∀ g : G, ∃ J : Ideal (𝓞 D), J ≠ 0 ∧
      (∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ J) ∧ r J = g)
    (hprincipal : ∀ x : 𝓞 D, x ≠ 0 → x - 1 ∈ M → (∀ σ : D →+* ℝ, 0 < σ (x : D)) →
      r (Ideal.span {x}) = 0)
    (hsplit : ∀ P : Ideal (𝓞 D), Prime P → a P = 1 → r P = 0) :
    Nat.card G ≤ Nat.card Gal(E/D) := by
  letI : Fintype G := Fintype.ofFinite G
  let U := (Finset.univ : Finset (AddChar G ℂ)).erase 0
  let s := fun n : ℕ => ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 D) n).toFinset.filter Prime)
  let w := fun (t : ℝ) (P : Ideal (𝓞 D)) =>
    (P.absNorm : ℝ)⁻¹ * Real.exp (-(t * Real.log P.absNorm))
  let L := fun (ψ : AddChar G ℂ) (n : ℕ) (t : ℝ) =>
    (∏ P ∈ s n, (1 - ψ (r P) * (w t P : ℂ)))⁻¹
  obtain ⟨K, hK⟩ := upper U L (by
    intro ψ hψ
    let c : Ideal (𝓞 D) →*₀ ℂ :=
      { toFun := fun I => if I = 0 then 0 else ψ (r I)
        map_zero' := by simp
        map_one' := by simp only [if_neg one_ne_zero, hunit, AddChar.map_zero_eq_one]
        map_mul' := by
          intro I J
          by_cases hi : I = 0
          · simp [hi]
          by_cases hj : J = 0
          · simp [hj]
          simp only [if_neg hi, if_neg hj, if_neg (mul_ne_zero hi hj), hmul I J hi hj, AddChar.map_add_eq_mul] }
    have he (I) (hi : I ≠ 0) : c I = ψ (r I) := if_neg hi
    have hc (I) : ‖c I‖ ≤ 1 := by
      by_cases hi : I = 0
      · rw [hi, map_zero, norm_zero]; exact zero_le_one
      rw [he I hi]
      exact (ψ.norm_apply _).le
    have hn : ∃ g, ψ g ≠ 1 := by
      by_contra! h
      apply (Finset.mem_erase.mp hψ).1
      apply AddChar.ext
      intro g
      exact h g
    obtain ⟨g, hg⟩ := hn
    obtain ⟨J, hj, hjM, hjg⟩ := hrep g
    have hl := ray_limit D M hM c hc (by
      refine ⟨⟨J, ⟨hj, hjM⟩, ?_⟩, ?_⟩
      · rw [he J hj, hjg]
        exact hg
      · intro x hx
        rw [he _ (Ideal.span_singleton_eq_bot.not.mpr hx.1),
          hprincipal x hx.1 hx.2.1 hx.2.2]
        simp)
    exact Euler.proof D (fun P => ψ (r P)) c hc (fun P hp => he P hp.ne_zero) hl)
  obtain ⟨C, hC⟩ := Zeta.proof D E a ha
  obtain ⟨A, hA⟩ := Zeta.mertens D
  by_contra! hcard
  let d := (Nat.card Gal(E/D) : ℝ)
  let R := C + (U.card : ℝ) * C + K
  have hlarge := Real.tendsto_log_nhdsGT_zero.eventually
    (eventually_lt_atBot (-A - (d * R + C)))
  obtain ⟨t, htK, htC, htA, htlog, ht0⟩ :=
    (hK.and (hC.and (hA.and (hlarge.and self_mem_nhdsWithin)))).exists
  obtain ⟨n, hnK, hnC, hnA⟩ := (htK.and (htC.and htA)).exists
  have hw : ∀ P ∈ s n, w t P ∈ Set.Icc (0 : ℝ) (1/2) := by
    intro P hp
    have hP : Prime P := (Finset.mem_filter.mp hp).2
    have h0 := Ideal.absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hP).ne_top
    have hN : (2 : ℝ) ≤ P.absNorm := by exact_mod_cast (show 2 ≤ P.absNorm by omega)
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ P.absNorm by linarith)
    have he : Real.exp (-(t * Real.log P.absNorm)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (le_of_lt ht0) hlog))
    refine ⟨by unfold w; positivity, (mul_le_of_le_one_right (by positivity) he).trans ?_⟩
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) hN

  let S := ∑ P ∈ s n, w t P
  let Z := ∑ P ∈ s n with r P = 0, w t P
  have hD : d * R + C < S := by
    have hl : -A ≤ S + Real.log t := (abs_le.mp hnA.1).1
    change Real.log t < -A - (d * R + C) at htlog
    linarith only [hl, htlog]
  have hsub : (∑ P ∈ s n with a P = 1, w t P) ≤ Z := by
    unfold Z
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro P hp
      obtain ⟨hi, haP⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨hi, hsplit P (Finset.mem_filter.mp hi).2 haP⟩
    · intro P hp _
      exact (hw P (Finset.mem_filter.mp hp).1).1
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hcontrol : S - d * Z ≤ C :=
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hsub hd) S).trans hnC.1
  have hr : R < Z := by
    by_contra! hz
    linarith only [mul_le_mul_of_nonneg_left hz hd, hcontrol, hD]
  have hz : 0 ≤ Z :=
    Finset.sum_nonneg (fun P hp => (hw P (Finset.mem_filter.mp hp).1).1)
  have hdeg : d + 1 ≤ (Nat.card G : ℝ) := by
    unfold d
    exact_mod_cast (show Nat.card Gal(E/D) + 1 ≤ Nat.card G from hcard)
  have hb : S - (Nat.card G : ℝ) * Z ≤ C - R := by
    linarith only [mul_le_mul_of_nonneg_right hdeg hz, hr, hcontrol]
  have hlow := fourier G _ (s n) r (w t) (C - R) C hw hb hnC.2
  have hlimit : Real.exp (-((C - R) + (U.card : ℝ) * C)) < Real.exp K :=
    hlow.trans_lt hnK
  have hcontra := Real.exp_lt_exp.mp hlimit
  unfold R at hcontra
  linarith only [hcontra]

end NormUpper

namespace JointRay

open NumberField Ideal UniqueFactorizationMonoid
open scoped Classical

variable {D : Type} [Field D] [NumberField D]
variable {G : Type} [CommGroup G] [Finite G]

def away (M I : Ideal (𝓞 D)) : Prop :=
  I ≠ 0 ∧ ∀ P ∈ (normalizedFactors M).toFinset, ¬ P ∣ I

structure Labels (M : Ideal (𝓞 D)) (f : Ideal (𝓞 D) → G) : Prop where
  zero : f 0 = 1
  one : f 1 = 1
  mul : ∀ I J, I ≠ 0 → J ≠ 0 → f (I * J) = f I * f J
  bad : ∀ P, Prime P → ¬ away M P → f P = 1
  ray : ∀ x : 𝓞 D, x ≠ 0 → x - 1 ∈ M → (∀ σ : D →+* ℝ, 0 < σ (x : D)) →
    f (Ideal.span {x}) = 1

variable {M : Ideal (𝓞 D)} {f : Ideal (𝓞 D) → G}

private lemma away_one (M : Ideal (𝓞 D)) : away M 1 := by
  refine ⟨one_ne_zero, fun P hP hd => ?_⟩
  exact (prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)).not_unit
    (isUnit_of_dvd_one hd)

private lemma away_mul {I J : Ideal (𝓞 D)} (hi : away M I) (hj : away M J) :
    away M (I * J) := by
  refine ⟨mul_ne_zero hi.1 hj.1, fun P hp hd => ?_⟩
  have h := prime_of_normalized_factor P (Multiset.mem_toFinset.mp hp)
  exact (h.dvd_or_dvd hd).elim (hi.2 P hp) (hj.2 P hp)

lemma Labels.strip (h : Labels M f) (I : Ideal (𝓞 D)) :
    ∃ J, away M J ∧ f J = f I := by
  refine induction_on_prime I ?_ ?_ ?_
  · exact ⟨1, away_one M, h.one.trans h.zero.symm⟩
  · intro J hj
    have he : J = 1 := (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm
    exact ⟨1, away_one M, by rw [he]⟩
  intro J P hj hp ih
  obtain ⟨K, hk, he⟩ := ih
  rw [h.mul P J hp.ne_zero hj]
  by_cases ha : away M P
  · exact ⟨P * K, away_mul ha hk, by rw [h.mul P K hp.ne_zero hk.1, he]⟩
  exact ⟨K, hk, by rw [h.bad P hp ha, one_mul, he]⟩

def Labels.image (h : Labels M f) : Subgroup G where
  carrier := Set.range f
  one_mem' := ⟨1, h.one⟩
  mul_mem' := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    obtain ⟨K, hk, he⟩ := h.strip I
    obtain ⟨L, hl, hd⟩ := h.strip J
    exact ⟨K * L, by rw [h.mul K L hk.1 hl.1, he, hd]⟩
  inv_mem' := by
    rintro _ ⟨I, rfl⟩
    obtain ⟨J, hj, he⟩ := h.strip I
    have hp (k : ℕ) : f (J ^ k) = f J ^ k := by
      induction k with
      | zero => rw [pow_zero, pow_zero, h.one]
      | succ k ih => rw [pow_succ, h.mul _ _ (pow_ne_zero _ hj.1) hj.1, ih, pow_succ]
    refine ⟨J ^ (Nat.card G - 1), ?_⟩
    rw [hp, he, ← mul_eq_one_iff_eq_inv, ← pow_succ,
      Nat.sub_one_add_one_eq_of_pos Nat.card_pos, pow_card_eq_one']

def Labels.lift (h : Labels M f) (I : Ideal (𝓞 D)) : h.image := ⟨f I, I, rfl⟩

theorem Labels.bound (h : Labels M f) (hm : M ≠ 0)
    (E : Type) [Field E] [NumberField E] [Algebra D E] [IsGalois D E]
    (a : Ideal (𝓞 D) → Gal(E/D))
    (ha : ∀ P : Ideal (𝓞 D), Prime P → ∃ Q : Ideal (𝓞 E),
      Q.IsMaximal ∧ Q.LiesOver P ∧ ∀ x : 𝓞 E, a P • x - x ^ P.absNorm ∈ Q)
    (hs : ∀ P, Prime P → away M P → a P = 1 → f P = 1) :
    Nat.card h.image ≤ Nat.card Gal(E/D) := by
  change Nat.card (Additive h.image) ≤ _
  refine NormUpper.index_le D E a ha (Additive h.image) M hm
    (fun I => Additive.ofMul (h.lift I)) ?_ ?_ ?_ ?_ ?_
  · exact congrArg Additive.ofMul (show h.lift 1 = 1 from Subtype.ext h.one)
  · intro I J hi hj
    exact congrArg Additive.ofMul (show h.lift (I * J) = h.lift I * h.lift J from
      Subtype.ext (h.mul I J hi hj))
  · intro g
    obtain ⟨I, hi⟩ : ∃ I, f I = (g.toMul : G) := g.toMul.property
    obtain ⟨J, hj, he⟩ := h.strip I
    exact ⟨J, hj.1, hj.2, congrArg Additive.ofMul
      (show h.lift J = g.toMul from Subtype.ext (he.trans hi))⟩
  · intro x hx hxM hxpos
    exact congrArg Additive.ofMul (show h.lift (Ideal.span {x}) = 1 from
      Subtype.ext (h.ray x hx hxM hxpos))
  intro P hp he
  have hu : f P = 1 := by
    by_cases hv : away M P
    · exact hs P hp hv he
    exact h.bad P hp hv
  exact congrArg Additive.ofMul (show h.lift P = 1 from Subtype.ext hu)

end JointRay

-- Apache-2.0. Copyright 2026 Levent Alpöge (original) and Andrew V. Sutherland (readable edition).
-- Combined imports and isolated scopes. See the accompanying LICENSE and NOTICE.
-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/NumberFieldIsGaloisCondition.lean
section
namespace DeductionImpl

namespace ArtinReciprocity

open NumberField NumberField.InfinitePlace

noncomputable section

open scoped Classical

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M]

def valuationBound_3 (p : Ideal (𝓞 K)) : Gal(M/K) :=
  if h : ∃ σ : Gal(M/K), ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Q.under (𝓞 K) = p ∧
      IsArithFrobAt (𝓞 K) σ Q then h.choose else 1

end

end ArtinReciprocity

end DeductionImpl
end

-- Source: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/ClassFieldTheory/ArtinReciprocity/RelNormSpanSingletonMulSpanSingleton.lean
section
namespace DeductionImpl

namespace ArtinReciprocity

namespace AlgebraMapCondition_5

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

theorem idealNeIsCoprime_2 {a : 𝓞 K} (ha : a ≠ 0) (h1 : a - 1 ∈ m) :
    Ideal.span {a} ≠ ⊥ ∧ IsCoprime (Ideal.span {a}) m := by
  refine ⟨by simpa [Ideal.span_singleton_eq_bot] using ha, ?_⟩
  rw [Ideal.isCoprime_iff_sup_eq, Ideal.eq_top_iff_one]
  have e : (1 : 𝓞 K) = a + -(a - 1) := by ring
  rw [e]
  exact Submodule.mem_sup.mpr ⟨a, Ideal.mem_span_singleton_self a, -(a - 1), m.neg_mem h1, rfl⟩

end AlgebraMapCondition_5

end ArtinReciprocity

end DeductionImpl
end

noncomputable section

namespace SignedIdealBridge

open NumberField Ideal UniqueFactorizationMonoid JointRay
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L] {m : Ideal (𝓞 K)}

theorem away_iff (hm : m ≠ 0) (I : Ideal (𝓞 K)) :
    away m I ↔ I ≠ ⊥ ∧ IsCoprime I m := by
  constructor
  · intro h
    refine ⟨h.1, Ideal.coprime_of_no_prime_ge fun P hi hle hp => ?_⟩
    have hne : P ≠ ⊥ := fun he => h.1 (le_bot_iff.mp (hi.trans he.le))
    have hP : P ∈ normalizedFactors m :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hm).mpr
        ⟨Ideal.prime_of_isPrime hne hp, Ideal.dvd_iff_le.mpr hle⟩
    exact h.2 P (Multiset.mem_toFinset.mpr hP) (Ideal.dvd_iff_le.mpr hi)
  rintro ⟨hI, hc⟩
  refine ⟨hI, fun P hp hd => ?_⟩
  have H := Multiset.mem_toFinset.mp hp
  exact (prime_of_normalized_factor P H).not_unit
    (hc.isUnit_of_dvd' hd (dvd_of_mem_normalizedFactors H))

theorem degree_one {P : Ideal (𝓞 K)} (hp : Prime P) {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver P] (he : ∀ x : 𝓞 L, x - x ^ P.absNorm ∈ Q) :
    Q.inertiaDeg (𝓞 K) = 1 := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hp0 := Ideal.absNorm_eq_zero_iff.not.mpr hp.ne_zero
  have hp1 := Ideal.absNorm_eq_one_iff.not.mpr (Ideal.isPrime_of_prime hp).ne_top
  have hpos : 1 < P.absNorm := by omega
  have hpow := Ideal.absNorm_pow_inertiaDeg P Q
  have hQ : Q.absNorm ≠ 0 := by rw [← hpow]; exact pow_ne_zero _ hp0
  letI : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
  letI : Finite (𝓞 L ⧸ Q) := Nat.finite_of_card_ne_zero hQ
  letI : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite _
  have hall (y : 𝓞 L ⧸ Q) : y = y ^ P.absNorm := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h := Ideal.Quotient.eq_zero_iff_mem.mpr (he x)
    rw [map_sub, map_pow, sub_eq_zero] at h
    exact h
  have hd : Q.absNorm - 1 ∣ P.absNorm - 1 := by
    change Nat.card (𝓞 L ⧸ Q) - 1 ∣ _
    rw [Nat.card_eq_fintype_card, ← FiniteField.forall_pow_eq_one_iff]
    intro u
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_one]
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, Nat.sub_one_add_one_eq_of_pos (by omega : 0 < P.absNorm),
      one_mul, ← hall]
  have hle := Nat.le_of_dvd (by omega : 0 < P.absNorm - 1) hd
  have hdpos := Q.inertiaDeg_pos (𝓞 K)
  by_contra hn
  have hlt := pow_lt_pow_right₀ hpos (show 1 < Q.inertiaDeg (𝓞 K) by omega)
  rw [pow_one, hpow] at hlt
  omega

theorem rational_support {N : ℕ} (hN : 0 < N) {P : Ideal (𝓞 K)} (hp : Prime P)
    (h : away (Ideal.span {(N : 𝓞 K)}) P) : P.absNorm.Coprime N := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  have hm : Ideal.span {(N : 𝓞 K)} ≠ 0 :=
    Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hN.ne')
  have hc := ((away_iff hm P).mp h).2
  obtain ⟨p, n, hn, hmem, hpr, he⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  rw [he, Nat.coprime_pow_left_iff hn, hpr.coprime_iff_not_dvd]
  rintro ⟨k, rfl⟩
  apply hp.not_unit
  apply hc.isUnit_of_dvd
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem, Nat.cast_mul]
  exact P.mul_mem_right _ hmem

end SignedIdealBridge

end


noncomputable section

namespace PrimeComparison
open NumberField Ideal UniqueFactorizationMonoid SignedIdealBridge
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical Pointwise


private theorem canonical (D E : Type) [Field D] [NumberField D] [Field E] [NumberField E]
    [Algebra D E] [IsGalois D E] (P : Ideal (𝓞 D)) (hp : Prime P) :
    ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.LiesOver P ∧
      ∀ x : 𝓞 E, valuationBound_3 D E P • x - x ^ P.absNorm ∈ Q := by
  haveI : SMulCommClass Gal(E/D) (𝓞 D) (𝓞 E) := by
    constructor
    intro σ x y
    change σ • (algebraMap (𝓞 D) (𝓞 E) x * y) = algebraMap (𝓞 D) (𝓞 E) x * (σ • y)
    have hf : σ • algebraMap (𝓞 D) (𝓞 E) x = algebraMap (𝓞 D) (𝓞 E) x :=
      RingOfIntegers.ext (σ.commutes (x : D))
    rw [smul_mul', hf]
  haveI : Algebra.IsInvariant (𝓞 D) (𝓞 E) Gal(E/D) := by
    refine ⟨fun x hx => ?_⟩
    have fixed (σ : Gal(E/D)) : σ (x : E) = (x : E) :=
      congrArg (algebraMap (𝓞 E) E) (hx σ)
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (x : E)).mpr fixed
    have hint : IsIntegral ℤ d := by
      apply (isIntegral_algebraMap_iff (R := ℤ) (algebraMap D E).injective).mp
      rw [hd]
      exact RingOfIntegers.isIntegral_coe x
    exact ⟨⟨d, hint⟩, RingOfIntegers.ext hd⟩
  letI : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
  obtain ⟨V,hV,hVP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 E) P
  letI := hV
  letI := hVP
  letI : Finite (𝓞 E ⧸ V) := Ring.HasFiniteQuotients.finiteQuotient
    (Ring.ne_bot_of_isMaximal_of_not_isField hV (RingOfIntegers.not_isField E))
  have ex : ∃ σ : Gal(E/D), ∃ Q : Ideal (𝓞 E), Q.IsMaximal ∧ Q.under (𝓞 D) = P ∧
      IsArithFrobAt (𝓞 D) σ Q :=
    ⟨_,V,hV,hVP.over.symm,IsArithFrobAt.arithFrobAt (𝓞 D) Gal(E/D) V⟩
  obtain ⟨Q,hQ,he,hf⟩ := ex.choose_spec
  refine ⟨Q,hQ,⟨he.symm⟩,?_⟩
  intro x
  have eq := hf x
  rw [he] at eq
  rw [valuationBound_3,dif_pos ex]
  exact eq

end PrimeComparison
end

noncomputable section
namespace Sprint20
open NumberField Ideal UniqueFactorizationMonoid JointRay SignedIdealBridge
open DeductionImpl.ArtinReciprocity
open DeductionImpl.ArtinReciprocity.AlgebraMapCondition_5
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {G : Type} [CommGroup G] [Finite G]

def modulus (F : Type) [Field F] [NumberField F] (B : ℕ) : Ideal (𝓞 F) :=
  Ideal.span {(B : 𝓞 F)}

lemma modulus_ne {B : ℕ} (hb : 0 < B) : modulus F B ≠ 0 :=
  Ideal.span_singleton_eq_bot.not.mpr (Nat.cast_ne_zero.mpr hb.ne')

lemma support {B : ℕ} (hb : 0 < B) {I : Ideal (𝓞 F)}
    (h : away (modulus F B) I) : I.absNorm.Coprime B := by
  revert h
  refine induction_on_prime I ?_ ?_ ?_
  · exact fun h => (h.1 rfl).elim
  · intro J hj _
    rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, map_one]
    exact Nat.coprime_one_left _
  intro J P hj hp ih h
  rw [map_mul, Nat.coprime_mul_iff_left]
  exact ⟨rational_support hb hp ⟨hp.ne_zero, fun R hr hd =>
    h.2 R hr (dvd_mul_of_dvd_left hd J)⟩,
    ih ⟨hj, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_right hd P)⟩⟩

lemma coprime_modulus {I : Ideal (𝓞 F)} {B : ℕ} (h : I.absNorm.Coprime B) :
    IsCoprime I (modulus F B) := by
  obtain ⟨u, v, he⟩ := h.cast (R := 𝓞 F)
  exact Ideal.isCoprime_iff_exists.mpr
    ⟨_, I.mul_mem_left u I.absNorm_mem, _, (modulus F B).mul_mem_left v
      (Ideal.mem_span_singleton_self _), he⟩

/-- A prime-factor extension deletes only excluded factors. -/
theorem extendGood (M : Ideal (𝓞 F)) (hm : M ≠ 0) (c : Ideal (𝓞 F) → G)
    (h1 : c 1 = 1)
    (hmul : ∀ I J, away M I → away M J → c (I*J) = c I * c J)
    (hray : ∀ x : 𝓞 F, x ≠ 0 → x - 1 ∈ M → (∀ e : F →+* ℝ, 0 < e (x : F)) →
      c (Ideal.span {x}) = 1) :
    ∃ f, Labels M f ∧ ∀ I, away M I → f I = c I := by
  let p := fun I => if away M I then c I else 1
  let f := fun I => ((normalizedFactors I).map p).prod
  have primeval (P) (hp : Prime P) : f P = p P := by
    unfold f
    rw [normalizedFactors_irreducible hp.irreducible, normalize_eq,
      Multiset.map_singleton, Multiset.prod_singleton]
  have mul (I J) (hi : I ≠ 0) (hj : J ≠ 0) : f (I*J) = f I * f J := by
    unfold f
    rw [normalizedFactors_mul hi hj, Multiset.map_add, Multiset.prod_add]
  have one : f 1 = 1 := by simp only [f, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  have agree (I) : away M I → f I = c I := by
    refine induction_on_prime I ?_ ?_ ?_
    · exact fun h => (h.1 rfl).elim
    · intro J hj _
      rw [show J = 1 from (Ideal.isUnit_iff.mp hj).trans Ideal.one_eq_top.symm, one, h1]
    intro J P hj hp ih h
    have hi : away M J := ⟨hj, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_right hd P)⟩
    have hP : away M P := ⟨hp.ne_zero, fun R hr hd => h.2 R hr (dvd_mul_of_dvd_left hd J)⟩
    rw [mul P J hp.ne_zero hj, primeval P hp, ih hi, hmul P J hP hi, show p P = c P from if_pos hP]
  refine ⟨f, ⟨by simp only [f, normalizedFactors_zero, Multiset.map_zero, Multiset.prod_zero], one, mul, ?_, ?_⟩, agree⟩
  · intro P hp hb
    rw [primeval P hp]
    exact if_neg hb
  intro x hx he hpos
  rw [agree _ ((away_iff hm _).mpr (idealNeIsCoprime_2 hx he)), hray x hx he hpos]

theorem degreeOneNorm {K : Type} [Field K] [NumberField K] [Algebra K F] [IsGalois K F]
    {P : Ideal (𝓞 K)} (hp : Prime P) {J : Ideal (𝓞 F)} [J.IsMaximal] [J.LiesOver P]
    (he : ∀ x : 𝓞 F, x - x ^ P.absNorm ∈ J) :
    Ideal.relNorm (𝓞 K) J = P := by
  haveI : P.IsMaximal := Ideal.IsPrime.isMaximal (Ideal.isPrime_of_prime hp) hp.ne_zero
  rw [Ideal.relNorm_eq_pow_of_isMaximal J P, degree_one (Q := J) hp he, pow_one]

end Sprint20
end

open NumberField Ideal JointRay SignedIdealBridge Sprint20
open DeductionImpl.ArtinReciprocity PrimeComparison

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro F E _ _ _ _ _ _ B hB G _ _ f h1 hm hr hn
  let M := modulus F B
  have hv : M ≠ 0 := modulus_ne hB
  obtain ⟨g,hg,he⟩ := extendGood M hv f h1
    (fun I J hi hj => hm I J hi.1 hj.1 (support hB hi) (support hB hj)) hr
  refine ⟨hg.image, hg.bound hv E (valuationBound_3 F E) (canonical F E) ?_, ?_⟩
  · intro I hi hgood hsplit
    obtain ⟨J,hJ,hover,hcong⟩ := canonical F E I hi
    letI : J.IsMaximal := hJ
    letI : J.LiesOver I := hover
    have hj : Ideal.relNorm (𝓞 F) J = I :=
      degreeOneNorm (J := J) hi (by intro x; simpa only [hsplit,one_smul] using hcong x)
    have hjn : J.absNorm = I.absNorm := by rw [← hj,Ideal.absNorm_relNorm]
    rw [he I hgood, ← hj]
    exact hn J hJ (hj.symm ▸ hi) (hjn.symm ▸ support hB hgood)
  intro I hi hc
  exact ⟨I,he I ((away_iff hv I).mpr ⟨hi,coprime_modulus hc⟩)⟩
