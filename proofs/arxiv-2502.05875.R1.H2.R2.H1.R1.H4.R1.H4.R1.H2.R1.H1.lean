import OMAReductions.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1_H2_R1

/-!
# Full marked sections in one family of simply laced diagrams

Subdivide every edge of the complete graph on T and add a single leaf
at the least vertex i. Add to each original simple root the midpoints
of the actual incident bonds of order three with that vertex as larger
endpoint. These are star roots with the original Gram matrix.

Reflect first at the new leaf and then at i. The image of i becomes
the simple root at that leaf. Every other image has the same private
coordinate as before and may acquire the simple root at i. This
proves that the map preserves and detects the positive cone.

There are no extra positive roots in the section. A positive root
in its span pulls back to a vector of norm squared two. A suitable
simple reflection decreases the square of its height by at least one,
unless the root is already simple. The descent reuses the geometric
representation and full-section argument from the parent proof.

The theoretical researcher developed the family and marked embedding.
The independent researcher contributed the geometric representation.
-/

open OMA.S_arxiv_2502_05875

/-!
Geometric representation adapted from the team's proof of
arxiv-2502.05875.R1.H2.R2.H3.R1.H2, based on the earlier
arxiv-2502.05875.R1.H2.R2.H1.R1.H2.
The independent researcher developed the Tits representation.
We retain here its sign conclusion for real roots.
-/
noncomputable section
namespace Tits234
open CoxeterSystem Finset OMA.S_arxiv_2502_05875

private lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

private lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
private lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
private lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

omit [Fintype B] in
private lemma cEntry_nonpos_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  rw [if_neg h]
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h2 : 2 ≤ M i j := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j h
      omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

private def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

private lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

private lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

private def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

private lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

private lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

private lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

private lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

private lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

private lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

private lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

private lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
private lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

private lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

private lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

private def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

private lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

omit [Fintype B] [DecidableEq B] in
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
private lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
private lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

private lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  classical
  by_cases hm : M i j = 0
  · have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
private lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

private theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

omit [Fintype B] [DecidableEq B] in
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

private lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

private lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

private lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  classical
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

private def bilinForm (M : CoxeterMatrix B) (v y : B → ℝ) : ℝ :=
  ∑ i : B, v i * bilin M i y

private lemma bilinForm_sRefl (M : CoxeterMatrix B) (k : B) (v y : B → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : B, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring

private theorem bilinForm_titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (v y : B → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]

private lemma bilinForm_single_self (M : CoxeterMatrix B) (i : B) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]

private lemma bilinForm_root {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]

private lemma bilinForm_zero_left (M : CoxeterMatrix B) (y : B → ℝ) :
    bilinForm M 0 y = 0 := by
  unfold bilinForm
  simp

end TitsRep
section Signs
open scoped Classical
variable {I : Type}

private lemma coe_simple (i : I) : ⇑(simpleRoot i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [simpleRoot_eq_single, Finsupp.single_apply, Pi.single_apply, eq_comm]

private lemma entry (M : CoxeterMatrix I) (i j : I) : cartan M j i = 2 * cEntry M i j := by
  rw [cEntry_symm]
  by_cases e : j = i
  · subst j
    rw [cartan_diag, cEntry_self, mul_one]
  simp only [cartan, cEntry, if_neg e]
  split <;> ring

private lemma coe_reflect [Fintype I] (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    ⇑(reflect M v i) = sRefl M i v := by
  have E : v.sum (fun j z => z * cartan M j i) = 2 * bilin M i v := by
    rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i) (fun _ => zero_mul _), bilin, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  rw [reflect, Finsupp.coe_sub, Finsupp.coe_smul, coe_simple, E, sRefl_apply]

private lemma coe_word [Fintype I] (M : CoxeterMatrix I) (w : List I) (v : RootSpace I) :
    ⇑(w.foldl (reflect M) v) =
      titsRep M.toCoxeterSystem (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons, ih, List.reverse_cons, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, map_mul, Module.End.mul_apply, titsRep_simple, coe_reflect]

theorem word_sign [Fintype I] (M : CoxeterMatrix I) (w : List I) (i : I) :
    (∀ j, 0 ≤ (w.foldl (reflect M) (simpleRoot i)) j) ∨
    (∀ j, (w.foldl (reflect M) (simpleRoot i)) j ≤ 0) := by
  have h := titsRep_root_pos_or_neg M.toCoxeterSystem
    (M.toCoxeterSystem.wordProd w.reverse) i
  rw [coe_word, coe_simple]
  rcases h with p | n
  · exact .inl p.1
  exact .inr fun j => neg_nonneg.mp (n.1 j)
end Signs
end Tits234
end

open OMA.S_arxiv_2502_05875

noncomputable section
namespace Split234
open OMA.S_arxiv_2502_05875
open scoped Classical
section Polar
variable {T : Type} (D : CoxeterMatrix T)

theorem e_apply (i j : T) [DecidableEq T] :
    simpleRoot i j = if i = j then 1 else 0 := by
  have he : simpleRoot i = Finsupp.single i (1 : ℝ) := by unfold simpleRoot; congr
  rw [he, Finsupp.single_apply]

theorem cartan_symm (i j : T) : cartan D i j = cartan D j i := by
  unfold cartan
  rw [D.symmetric i j]

theorem cartan_self (i : T) : cartan D i i = 2 := by
  simp [cartan, Real.cos_pi]

def IsReal (v : RootSpace T) : Prop :=
  ∃ (i : T) (w : List T), w.foldl (reflect D) (simpleRoot i) = v

lemma isReal_e (i : T) : IsReal D (simpleRoot i) := ⟨i, [], rfl⟩

lemma isReal_s {v : RootSpace T} (hv : IsReal D v) (i : T) :
    IsReal D (reflect D v i) := by
  obtain ⟨j,w,rfl⟩ := hv
  exact ⟨j,w ++ [i],by rw [List.foldl_append]; rfl⟩

variable [Fintype T]

def form (v w : RootSpace T) : ℝ := ∑ i, v i * ∑ j, cartan D i j * w j

lemma form_symm (v w : RootSpace T) : form D v w = form D w v := by
  unfold form
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [cartan_symm D j i]
  ring

lemma form_add (x y z : RootSpace T) : form D (x+y) z = form D x z + form D y z := by
  simp only [form,Finsupp.add_apply,add_mul,Finset.sum_add_distrib]

lemma form_sub (x y z : RootSpace T) : form D (x-y) z = form D x z - form D y z := by
  simp only [form,Finsupp.sub_apply,sub_mul,Finset.sum_sub_distrib]

lemma form_smul (t : ℝ) (x y : RootSpace T) : form D (t • x) y = t * form D x y := by
  simp only [form,Finsupp.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

lemma form_e (v : RootSpace T) (i : T) :
    form D (simpleRoot i) v = ∑ j, cartan D i j * v j := by
  simp [form,e_apply]

lemma form_ee (i j : T) : form D (simpleRoot i) (simpleRoot j) = cartan D i j := by
  rw [form_e]
  simp [e_apply]

def turn (b v : RootSpace T) : RootSpace T := v - form D v b • b

theorem turn_e (i : T) (v : RootSpace T) : turn D (simpleRoot i) v = reflect D v i := by
  unfold turn reflect
  rw [form_symm,form_e,Finsupp.sum_fintype v (fun j z => z * cartan D j i) (fun _ => zero_mul _)]
  have he : ∀ j, cartan D i j * v j = v j * cartan D j i :=
    fun j => by rw [cartan_symm D i j,mul_comm]
  simp_rw [he]

lemma turn_turn {b : RootSpace T} (hb : form D b b = 2) (v : RootSpace T) :
    turn D b (turn D b v) = v := by
  unfold turn
  rw [form_sub,form_smul,hb]
  module

lemma turn_pres {b : RootSpace T} (hb : form D b b = 2) (v w : RootSpace T) :
    form D (turn D b v) (turn D b w) = form D v w := by
  unfold turn
  rw [form_sub,form_smul,form_symm D v,form_symm D b (_ - _),form_sub,form_sub,
    form_smul,form_smul,hb,form_symm D w v,form_symm D b v]
  ring

theorem s_twice (i : T) (v : RootSpace T) : reflect D (reflect D v i) i = v := by
  simp only [← turn_e]
  exact turn_turn D (by rw [form_ee,cartan_self]) v

lemma conjugate (i : T) (a v : RootSpace T) :
    turn D (reflect D a i) v = reflect D (turn D a (reflect D v i)) i := by
  have h : form D (simpleRoot i) (simpleRoot i) = 2 := by rw [form_ee,cartan_self]
  have e : form D (reflect D v i) a = form D v (reflect D a i) := by
    rw [← turn_e,← turn_e,← turn_pres D h v (turn D (simpleRoot i) a),turn_turn D h a]
  unfold turn
  rw [e,← turn_e D i (_ - _)]
  unfold turn
  rw [form_sub,form_smul]
  have k := s_twice D i v
  rw [← turn_e D i (reflect D v i)] at k
  unfold turn at k
  have ha : reflect D a i = a - form D a (simpleRoot i) • simpleRoot i := (turn_e D i a).symm
  generalize form D v (reflect D a i) = r
  rw [ha]
  conv_lhs => lhs; rw [← k]
  module

theorem real_norm {a : RootSpace T} (ha : IsReal D a) : form D a a = 2 := by
  obtain ⟨i,w,rfl⟩ := ha
  induction w using List.reverseRecOn with
  | nil => rw [List.foldl_nil,form_ee,cartan_self]
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,← turn_e,
      turn_pres D (by rw [form_ee,cartan_self]),ih]

theorem real_turn {a v : RootSpace T} (ha : IsReal D a) (hv : IsReal D v) :
    IsReal D (turn D a v) := by
  obtain ⟨i,w,rfl⟩ := ha
  induction w using List.reverseRecOn generalizing v with
  | nil => rw [List.foldl_nil,turn_e]; exact isReal_s D hv i
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,conjugate]
    exact isReal_s D (ih (isReal_s D hv j)) j
end Polar

end Split234
end

noncomputable section
namespace Split234
open OMA.S_arxiv_2502_05875
open scoped Classical
section Flat
variable {T U : Type} [Fintype T] [Fintype U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U)

lemma choose_wall (x : RootSpace T) (nx : ∀ i, 0 ≤ x i) (hx : form D x x = 2) :
    ∃ i : T, 1 ≤ (∑ j, x j) * form D x (simpleRoot i) := by
  let h := ∑ j, x j
  have hp : 0 < h := by
    obtain ⟨i,hi⟩ : ∃ i, 0 < x i := by
      by_contra! p
      have ex : x = 0 := Finsupp.ext fun i => le_antisymm (p i) (nx i)
      simp [ex,form] at hx
    exact Finset.sum_pos' (fun j _ => nx j) ⟨i,Finset.mem_univ _,hi⟩
  by_contra! p
  have bound : h * form D x x ≤ h := by
    unfold form
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [mul_left_comm]
    have m := p i
    rw [form_symm,form_e] at m
    exact mul_le_of_le_one_right (nx i) m.le
  rw [hx] at bound
  linarith

lemma height_step (x : RootSpace T) (i : T) :
    (∑ j, (reflect D x i) j) = (∑ j, x j) - form D x (simpleRoot i) := by
  rw [← turn_e]
  simp [turn,e_apply,Finset.sum_sub_distrib]

lemma axis_case (x : RootSpace T) (i : T) (nx : ∀ j, 0 ≤ x j)
    (hx : form D x x = 2) (nn : ∀ j, (reflect D x i) j ≤ 0) :
    IsReal D x := by
  have e : x = x i • simpleRoot i := by
    ext j
    by_cases h : i = j
    · subst j; simp [e_apply]
    have m := nn j
    rw [← turn_e] at m
    simp [turn,e_apply,h] at m
    simpa [e_apply,h] using le_antisymm m (nx j)
  have f : form D (x i • simpleRoot i) (x i • simpleRoot i) = 2 := by rw [← e,hx]
  rw [form_smul,form_symm,form_smul,form_ee,cartan_self] at f
  have t : x i = 1 := by nlinarith [nx i]
  rw [e,t,one_smul]
  exact isReal_e D i

variable (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (iso : ∀ x y, form M (f x) (f y) = form D x y)
    (real : ∀ i, IsReal M (f (simpleRoot i)))
    (pos : ∀ a, (∀ j, 0 ≤ f a j) ↔ ∀ i, 0 ≤ a i)

include iso in
lemma intertwine (x : RootSpace T) (i : T) :
    f (reflect D x i) = turn M (f (simpleRoot i)) (f x) := by
  rw [← turn_e,turn,turn,iso,map_sub,map_smul]

include iso real in
lemma send_real {x : RootSpace T} (h : IsReal D x) : IsReal M (f x) := by
  obtain ⟨i,w,rfl⟩ := h
  induction w using List.reverseRecOn with
  | nil => exact real i
  | append_singleton w j ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil,intertwine D M f iso]
    exact real_turn M (real j) ih

include iso real pos in
theorem pull_real (n : ℕ) (x : RootSpace T) (nx : ∀ i, 0 ≤ x i)
    (hx : IsReal M (f x)) (h : (∑ i, x i)^2 ≤ (n : ℝ)) : IsReal D x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have norm : form D x x = 2 := (iso x x).symm.trans (real_norm M hx)
    obtain ⟨i,step⟩ := choose_wall D x nx norm
    have root : IsReal M (f (reflect D x i)) := by
      rw [intertwine D M f iso]
      exact real_turn M (real i) hx
    have sign : (∀ j, 0 ≤ (reflect D x i) j) ∨ ∀ j, (reflect D x i) j ≤ 0 := by
      obtain ⟨k,w,eq⟩ := root
      have sg := Tits234.word_sign M w k
      rw [eq] at sg
      rcases sg with a | b
      · exact Or.inl ((pos _).mp a)
      right
      have z : ∀ j, 0 ≤ f (-(reflect D x i)) j := by
        intro j
        rw [map_neg,Finsupp.neg_apply]
        exact neg_nonneg.mpr (b j)
      intro j
      exact neg_nonneg.mp ((pos _).mp z j)
    rcases sign with pn | mn
    · have hp : 0 ≤ ∑ j, x j := Finset.sum_nonneg fun j _ => nx j
      have yp : 0 ≤ ∑ j, (reflect D x i) j := Finset.sum_nonneg fun j _ => pn j
      have bp : 0 ≤ form D x (simpleRoot i) := by
        by_contra! neg
        nlinarith [mul_nonpos_of_nonneg_of_nonpos hp neg.le]
      have ht := height_step D x i
      have decrease : (∑ j, (reflect D x i) j)^2 + 1 ≤ (n : ℝ) := by
        nlinarith [mul_nonneg yp bp,
          congrArg (fun t : ℝ => t * ((∑ j, (reflect D x i) j) + ∑ j, x j)) ht]
      have nz : 0 < n := by
        by_contra! hn
        have en : n = 0 := by omega
        rw [en,Nat.cast_zero] at decrease
        nlinarith [sq_nonneg (∑ j, (reflect D x i) j)]
      have q := ih (n-1) (by omega) _ pn root (by
        rw [Nat.cast_sub (by omega),Nat.cast_one]
        linarith)
      have ret := isReal_s D q i
      rwa [s_twice] at ret
    exact axis_case D x i nx norm mn

include iso real pos in
theorem exact_section (x : RootSpace T) :
    f x ∈ positiveRoots M ↔ x ∈ positiveRoots D := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_nat_gt ((∑ j, x j)^2)
    have nn := (pos x).mp h.1
    exact ⟨nn,pull_real D M f iso real pos n x nn h.2 hn.le⟩
  exact fun h => ⟨(pos x).mpr h.1,send_real D M f iso real h.2⟩

end Flat

end Split234
end

noncomputable section
namespace Split234
open OMA.S_arxiv_2502_05875
open scoped Classical
section Extend
variable {T U : Type} [Fintype T] [Fintype U]
    (D : CoxeterMatrix T) (M : CoxeterMatrix U)

lemma expansion (x : RootSpace T) : ∑ r : T, x r • simpleRoot r = x := by
  ext j
  simp [Finsupp.finsetSum_apply,e_apply]

lemma pairing_sum (f : RootSpace T →ₗ[ℝ] RootSpace U) (x : RootSpace T) (v : RootSpace U) :
    form M (f x) v = ∑ r, x r * form M (f (simpleRoot r)) v := by
  conv_lhs => rw [← expansion x,map_sum]
  have a (s : Finset T) :
      form M (∑ r ∈ s, f (x r • simpleRoot r)) v =
        ∑ r ∈ s, x r * form M (f (simpleRoot r)) v := by
    induction s using Finset.induction_on with
    | empty => simp [form]
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,form_add,ih,map_smul,form_smul]
  exact a Finset.univ

theorem extend_gram (f : RootSpace T →ₗ[ℝ] RootSpace U)
    (g : ∀ r s, form M (f (simpleRoot r)) (f (simpleRoot s)) = cartan D r s)
    (x y : RootSpace T) : form M (f x) (f y) = form D x y := by
  rw [pairing_sum,form]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [form_symm M,pairing_sum]
  apply congrArg (x r * ·)
  exact Finset.sum_congr rfl fun s _ => by rw [g,cartan_symm D r s,mul_comm]

end Extend

end Split234
end

noncomputable section
namespace Leaf235
open OMA.S_arxiv_2502_05875 Split234
open scoped Classical
variable {T : Type} [LinearOrder T]

abbrev Edge (T : Type) [LinearOrder T] := {e : T × T // e.1 < e.2}
abbrev Space (T : Type) [LinearOrder T] := Option (T ⊕ Edge T)
abbrev base (i : T) : Space T := some (.inl i)
abbrev hub (e : Edge T) : Space T := some (.inr e)
def link (i : T) (a b : Space T) : Bool :=
  a.elim (decide (b = some (.inl i))) fun u =>
    u.elim (fun t => b.elim false fun v =>
      v.elim (fun _ => false) fun e => decide (t = e.val.1 ∨ t = e.val.2)) (fun _ => false)

def board (i : T) : CoxeterMatrix (Space T) where
  M := Matrix.of fun a b => if a=b then 1 else if link i a b || link i b a then 3 else 2
  isSymm := by
    ext a b
    simp only [Matrix.transpose_apply,Matrix.of_apply]
    by_cases h : a = b
    · subst b; rfl
    rw [if_neg h,if_neg (Ne.symm h),Bool.or_comm]
  diagonal := fun a => by simp
  off_diagonal := fun a b h => by simp [h];split <;> decide

abbrev r (T : Type) [LinearOrder T] : RootSpace (Space T) := simpleRoot none
abbrev y (t : T) : RootSpace (Space T) := simpleRoot (base t)
abbrev z (e : Edge T) : RootSpace (Space T) := simpleRoot (hub e)
variable [Fintype T]

lemma value (i : T) (a b : Space T) : form (board i) (simpleRoot a) (simpleRoot b) =
    if a=b then 2 else if link i a b || link i b a then -1 else 0 := by
  rw [form_ee,cartan]
  simp only [board,Matrix.of_apply]
  split_ifs <;> norm_num [Real.cos_pi_div_three,Real.cos_pi_div_two,Real.cos_pi] <;> contradiction

lemma yy (i t u : T) : form (board i) (y t) (y u) = if t=u then 2 else 0 := by
  simp [y,value,link,base]

lemma yz (i t : T) (e : Edge T) :
    form (board i) (y t) (z e) = if t=e.val.1 ∨ t=e.val.2 then -1 else 0 := by
  simp [y,z,value,link,base,hub]

lemma zz (i : T) (e d : Edge T) :
    form (board i) (z e) (z d) = if e=d then 2 else 0 := by
  simp [z,value,link,hub]

lemma ry (i t : T) : form (board i) (r T) (y t) = if t=i then -1 else 0 := by
  simp [r,y,value,link,base]

lemma rz (i : T) (e : Edge T) : form (board i) (r T) (z e) = 0 := by
  simp [r,z,value,link,hub]

lemma sumL {K : Type} (i : T) (f : K → RootSpace (Space T)) (S : Finset K)
    (a : RootSpace (Space T)) : form (board i) (∑ j ∈ S, f j) a =
        ∑ j ∈ S, form (board i) (f j) a := by
  induction S using Finset.induction_on with
  | empty => simp [form]
  | insert j S h ih =>
    rw [Finset.sum_insert h,Finset.sum_insert h,form_add,ih]

lemma sumR {K : Type} (i : T) (f : K → RootSpace (Space T)) (S : Finset K)
    (a : RootSpace (Space T)) : form (board i) a (∑ j ∈ S, f j) =
        ∑ j ∈ S, form (board i) a (f j) := by
  rw [form_symm,sumL]
  exact Finset.sum_congr rfl fun _ _ => form_symm _ _ _

end Leaf235
end

noncomputable section
namespace Leaf235
open OMA.S_arxiv_2502_05875 Split234
open scoped Classical
variable {T : Type} [LinearOrder T]

variable [Fintype T] (i : T) (D : CoxeterMatrix T)

def arms (t : T) := (Finset.univ : Finset (Edge T)).filter fun e => e.val.2=t ∧ D e.val.1 t=3

lemma mem_arms (t : T) (e : Edge T) :
    e ∈ arms D t ↔ e.val.2=t ∧ D e.val.1 t=3 := by simp [arms]

def star (t : T) : RootSpace (Space T) := y t + ∑ e ∈ arms D t, z e

theorem real_star (t : T) : IsReal (board i) (star D t) := by
  suffices ∀ S : Finset (Edge T), S ⊆ arms D t →
      IsReal (board i) (y t + ∑ e ∈ S, z e) from this _ (Finset.Subset.refl _)
  intro S
  induction S using Finset.induction_on with
  | empty => intro _;rw [Finset.sum_empty,add_zero];exact isReal_e _ _
  | @insert a S ha ih =>
    intro h
    obtain ⟨eq,_⟩ := (mem_arms D t a).mp (h (Finset.mem_insert_self _ _))
    have pair : form (board i) (y t + ∑ e ∈ S, z e) (z a) = -1 := by
      rw [form_add,yz,if_pos (Or.inr eq.symm),sumL,
        Finset.sum_eq_zero (fun e he => (zz i e a).trans (if_neg (fun g : e = a => ha (g ▸ he)))),add_zero]
    have s := isReal_s _ (ih (Finset.Subset.trans (Finset.subset_insert _ _) h)) (hub a)
    rw [← turn_e,turn,show simpleRoot (hub a) = z a by rfl,pair,neg_smul,
      one_smul,sub_neg_eq_add] at s
    rw [Finset.sum_insert ha,add_comm (z a),← add_assoc]
    exact s

theorem cross_star {t u : T} (h : t < u) :
    form (board i) (star D t) (star D u) = if D t u=3 then -1 else 0 := by
  have Y : form (board i) (y t) (star D u) = if D t u=3 then -1 else 0 := by
    rw [star,form_symm,form_add,yy,if_neg h.ne',zero_add,sumL]
    let e : Edge T := ⟨(t,u),h⟩
    rw [arms,Finset.sum_filter,Finset.sum_eq_single e]
    · rw [form_symm,yz,if_pos (Or.inl rfl)]
      simp [e]
    · intro d _ de
      split
      next hd =>
        rw [form_symm,yz,if_neg]
        rintro (a|a)
        · exact de (Subtype.ext (Prod.ext a.symm hd.1))
        exact h.ne (a.trans hd.1)
      rfl
    · simp
  rw [star,form_add,Y,sumL,Finset.sum_eq_zero,add_zero]
  intro d hd
  obtain ⟨dt,_⟩ := (mem_arms D t d).mp hd
  rw [form_symm,star,form_add,yz,if_neg,sumL,Finset.sum_eq_zero,add_zero]
  · intro l hl
    have lu := ((mem_arms D u l).mp hl).1
    rw [zz,if_neg]
    rintro rfl
    exact h.ne (dt.symm.trans lu)
  rintro (d1|d2)
  · have := d.property
    rw [← d1,dt] at this
    exact lt_asymm h this
  exact h.ne' (d2.trans dt)

end Leaf235
end

noncomputable section
namespace Leaf235
open OMA.S_arxiv_2502_05875 Split234
open scoped Classical
variable {T : Type} [LinearOrder T]

variable [Fintype T] (i : T) (D : CoxeterMatrix T)

def image (t : T) : RootSpace (Space T) :=
  turn (board i) (y i) (turn (board i) (r T) (star D t))

lemma real_image (t : T) : IsReal (board i) (image i D t) := by
  unfold image y r
  rw [turn_e,turn_e]
  exact isReal_s _ (isReal_s _ (real_star i D t) _) _

theorem image_gram (nz : ∀ a b, D a b ≠ 0) (sm : ∀ a b, D a b ≤ 3) (t u : T) :
    form (board i) (image i D t) (image i D u) = cartan D t u := by
  have cmp (a b : T) (lt : a < b) : form (board i) (star D a) (star D b) = cartan D a b := by
    have h := D.off_diagonal a b lt.ne
    have u1 := nz a b
    have u2 := sm a b
    rw [cross_star i D lt,cartan]
    rcases (show D a b = 2 ∨ D a b = 3 by omega) with hb|hb <;>
      norm_num [hb,Real.cos_pi_div_two,Real.cos_pi_div_three]
  unfold image
  rw [turn_pres _ (show form (board i) (y i) (y i) = 2 by simp [yy]),
    turn_pres _ (show form (board i) (r T) (r T) = 2 by rw [form_ee,cartan_self])]
  rcases lt_trichotomy t u with h|rfl|h
  · exact cmp t u h
  · rw [real_norm _ (real_star i D t),cartan_self]
  rw [form_symm,cmp u t h,cartan_symm]

lemma image_mark (lo : ∀ t, i ≤ t) : image i D i = r T := by
  have empty : arms D i = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    have eq := ((mem_arms D i e).mp he).1
    have l := e.property
    rw [eq] at l
    exact (not_lt_of_ge (lo _)) l
  have yr := (form_symm (board i) (y i) (r T)).trans (ry i i)
  have byy : form (board i) (y i) (y i) = 2 := by simp [yy]
  simp only [image,star,empty,Finset.sum_empty,add_zero,turn,form_sub,form_smul,
    yr,↓reduceIte,ry,byy]
  module

lemma image_other (lo : ∀ t, i ≤ t) {t : T} (ne : t ≠ i) :
    image i D t = star D t + (if D i t = 3 then y i else 0) := by
  have lt := lt_of_le_of_ne (lo t) ne.symm
  have t0 : form (board i) (star D t) (r T) = 0 := by
    rw [form_symm,star,form_symm,form_add,form_symm _ (y t),ry,if_neg ne,
      sumL,Finset.sum_eq_zero,add_zero]
    intro e _
    rw [form_symm,rz]
  have first : star D i = y i := by
    have e : arms D i = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      have l := e.property
      rw [((mem_arms D i e).mp he).1] at l
      exact (not_lt_of_ge (lo _)) l
    rw [star,e,Finset.sum_empty,add_zero]
  have a := cross_star i D lt
  rw [first,form_symm] at a
  rw [image,turn,turn,t0,zero_smul,sub_zero,a]
  split <;> simp

end Leaf235
end

noncomputable section
namespace Leaf235
open OMA.S_arxiv_2502_05875 Split234
open scoped Classical
variable {T : Type} [LinearOrder T]

variable [Fintype T] (i : T) (D : CoxeterMatrix T)

def key (t : T) : Space T := if t=i then none else base t

lemma star_key (s t : T) : star D s (key i t) = if t=i then 0 else if s=t then 1 else 0 := by
  by_cases h : t=i <;> simp [key,h,star,y,z,base,hub,e_apply]

lemma image_key (lo : ∀ t, i ≤ t) (s t : T) :
    image i D s (key i t) = if s=t then 1 else 0 := by
  by_cases h : s=i
  · subst s;rw [image_mark _ _ lo]
    by_cases q : t=i
    · subst t;simp [key,r,e_apply]
    simp [key,q,base,r,e_apply,Ne.symm q]
  rw [image_other _ _ lo h,Finsupp.add_apply,star_key]
  by_cases q : t=i
  · subst t
    split_ifs <;> simp_all [key,y,base,e_apply]
  have z : y i (key i t) = 0 := by simp [key,q,y,base,e_apply,Ne.symm q]
  rw [if_neg q]
  split_ifs <;> simp [z]

lemma pos_image (lo : ∀ t, i ≤ t) (t : T) (a : Space T) :
    0 ≤ image i D t a := by
  have E (u : Space T) : 0 ≤ simpleRoot u a := by rw [e_apply];split <;> norm_num
  by_cases h : t=i
  · subst t;rw [image_mark _ _ lo];exact E _
  rw [image_other _ _ lo h,star,Finsupp.add_apply,Finsupp.add_apply,Finsupp.finsetSum_apply]
  refine add_nonneg (add_nonneg (E _) (Finset.sum_nonneg fun e _ => E _)) ?_
  split
  · exact E _
  · simp

def lift : RootSpace T →ₗ[ℝ] RootSpace (Space T) where
  toFun x := ∑ t, x t • image i D t
  map_add' x y := by simp [Finsupp.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' t x := by simp [Finsupp.smul_apply,smul_smul,Finset.smul_sum]

lemma lift_basis (s : T) : lift i D (simpleRoot s) = image i D s := by
  change (∑ t, simpleRoot s t • image i D t) = _
  simp [e_apply]

lemma lift_read (lo : ∀ t, i ≤ t) (x : RootSpace T) (s : T) :
    lift i D x (key i s) = x s := by
  change (∑ t, x t • image i D t) (key i s) = x s
  simp [Finsupp.finsetSum_apply,Finsupp.smul_apply,image_key i D lo]

theorem lift_nonneg (lo : ∀ t, i ≤ t) (x : RootSpace T) :
    (∀ a, 0 ≤ lift i D x a) ↔ ∀ s, 0 ≤ x s := by
  refine ⟨fun h s => by rw [← lift_read i D lo x s];exact h _,?_⟩
  intro h a
  change 0 ≤ (∑ t, x t • image i D t) a
  rw [Finsupp.finsetSum_apply]
  exact Finset.sum_nonneg fun t _ => by
    rw [Finsupp.smul_apply,smul_eq_mul]
    exact mul_nonneg (h t) (pos_image i D lo t a)

end Leaf235
end

noncomputable section
namespace Leaf235
open OMA.S_arxiv_2502_05875 Split234
open scoped Classical
variable {T : Type} [LinearOrder T]

variable [Fintype T] (i : T) (D : CoxeterMatrix T)

def readBack : RootSpace (Space T) →ₗ[ℝ] RootSpace T where
  toFun x := Finsupp.equivFunOnFinite.symm (fun s => x (key i s))
  map_add' x y := by ext; rfl
  map_smul' t x := by ext; rfl

def diff (b : Space T) : RootSpace (Space T) →ₗ[ℝ] ℝ where
  toFun x := x b - lift i D (readBack i x) b
  map_add' x y := by rw [map_add,map_add,Finsupp.add_apply,Finsupp.add_apply];ring
  map_smul' t x := by rw [map_smul,map_smul,Finsupp.smul_apply,Finsupp.smul_apply];simp [mul_sub]

lemma ker (lo : ∀ t, i ≤ t) (w : RootSpace (Space T)) :
    (∀ b, diff i D b w = 0) ↔ ∃ x, lift i D x = w := by
  constructor
  · intro p
    exact ⟨Finsupp.equivFunOnFinite.symm (fun s => w (key i s)),
      Finsupp.ext fun b => (sub_eq_zero.mp (p b)).symm⟩
  rintro ⟨a,rfl⟩ b
  have E : Finsupp.equivFunOnFinite.symm (fun s => lift i D a (key i s)) = a :=
    Finsupp.ext fun s => lift_read i D lo a s
  change lift i D a b - lift i D (Finsupp.equivFunOnFinite.symm
    (fun s => lift i D a (key i s))) b = 0
  rw [E,sub_self]

theorem section_exact (lo : ∀ t, i ≤ t) (nz : ∀ a b, D a b ≠ 0) (sm : ∀ a b, D a b ≤ 3) :
    Function.Injective (lift i D) ∧ lift i D (simpleRoot i) = simpleRoot none ∧
      (∀ a, lift i D a ∈ positiveRoots (board i) ↔ a ∈ positiveRoots D) ∧
      ∃ (p : Space T → RootSpace (Space T) →ₗ[ℝ] ℝ),
        ∀ w, (∀ l, p l w = 0) ↔ ∃ a : RootSpace T, lift i D a = w := by
  refine ⟨?_,?_,?_,diff i D,ker i D lo⟩
  · intro a b e
    ext t
    rw [← lift_read i D lo a,← lift_read i D lo b,e]
  · rw [lift_basis,image_mark i D lo]
  · apply exact_section D (board i) (lift i D) _ _ (lift_nonneg i D lo)
    · apply extend_gram
      intro t u
      rw [lift_basis,lift_basis,image_gram i D nz sm]
    intro t
    rw [lift_basis]
    exact real_image i D t

end Leaf235
end

open OMA.S_arxiv_2502_05875

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2_H1_R1_H4_R1_H4_R1_H2_R1.H1 := by
  intro T _ _ i lo D nz sm
  obtain ⟨inj,mark,sec,ker⟩ := Leaf235.section_exact i D lo nz sm
  exact ⟨Leaf235.board i,fun _ _ => rfl,Leaf235.lift i D,inj,mark,sec,ker⟩
