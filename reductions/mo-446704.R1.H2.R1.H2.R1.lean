import OMAReductions.R_mo_446704_R1_H2_R1
import Mathlib

-- Reduction mo-446704.R1.H2.R1.H2.R1 of step mo-446704.R1.H2.R1.H2
-- Credit: @czm111111
-- Source: https://mathoverflow.net/questions/446704

/-!
Pin a point a moved by a scaled automorphism fixing B pointwise. The
signed value at (a,b,c) with b,c in B determines the signed value with
a replaced by its new position. Together they determine at most four
ordered pairs (b,c), by elimination in (b-c)/(bc). Squaring costs at
most a factor of two. This handles a large fixed subset outright.
-/

namespace OMA.R_mo_446704_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/221f49f3299965ac9763a55254922755969d6a37/proofs/mo-438206.lean#L275-L309 (via LTS Wiki)
-- Credit: @Cameron-Lyons (Codex), also based on https://lefttosolve.com/r/98651
section

open MvPolynomial

/-- Extend a change of coordinates on the pure transcendental algebra to ℂ. -/
private lemma extendPolynomial {K : Type} [Field K] [Algebra K ℂ] {ι : Type} {v : ι → ℂ}
    (h : IsTranscendenceBasis K v) (σ : MvPolynomial ι K ≃+* MvPolynomial ι K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ p : MvPolynomial ι K, τ (aeval v p) = aeval v (σ p) := by
  let S := Algebra.adjoin K (Set.range v)
  let _ : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis v h
  let e := h.1.aevalEquiv.toRingEquiv
  let f := (e.symm.trans σ).trans e
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ f,fun p => ?_⟩
  have hm (q : MvPolynomial ι K) : algebraMap S ℂ (e q) = aeval v q :=
    h.1.algebraMap_aevalEquiv q
  rw [← hm,IsAlgClosure.equivOfEquiv_algebraMap]
  simp only [f,RingEquiv.trans_apply,RingEquiv.symm_apply_apply]
  exact hm _

private lemma extendSubfield (K : Type) [Field K] [Algebra K ℂ] (σ : K ≃+* K) :
    ∃ τ : ℂ ≃+* ℂ, ∀ x : K, τ (algebraMap K ℂ x) = algebraMap K ℂ (σ x) := by
  obtain ⟨s,hs⟩ := exists_isTranscendenceBasis K ℂ
  obtain ⟨τ,hτ⟩ := extendPolynomial hs (MvPolynomial.mapEquiv s σ)
  refine ⟨τ,fun x => ?_⟩
  simpa only [mapEquiv_apply,map_C,aeval_C,RingEquiv.coe_toRingHom] using hτ (C x)

/-- An algebraic number fixed by every automorphism of ℂ lies in the base field. -/
private lemma subfield_fixed {F : Type} [Field F] [CharZero F] [Algebra F ℂ] (z : ℂ)
    (hz : IsAlgebraic F z) (h : ∀ σ : ℂ ≃+* ℂ, σ z = z) : ∃ r : F, algebraMap F ℂ r = z := by
  let K := algebraicClosure F ℂ
  let x : K := ⟨z,mem_algebraicClosure_iff.mpr hz⟩
  have hx : ∀ σ : K ≃ₐ[F] K, σ x = x := fun σ => by
    obtain ⟨τ,hτ⟩ := extendSubfield K σ.toRingEquiv
    exact (algebraMap K ℂ).injective ((hτ x).symm.trans (h τ))
  let _ := IsAlgClosure.isGalois F K
  obtain ⟨r,hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr hx
  refine ⟨r,?_⟩
  have he := congrArg (algebraMap K ℂ) hr
  rw [← IsScalarTower.algebraMap_apply F K ℂ] at he
  exact he
end

open Finset Polynomial

private lemma pinned_fibre (a h r t : ℂ) (ha : a ≠ 0) (hh : h ≠ 0) (hne : a ≠ h)
    (S : Finset (ℂ × ℂ))
    (hs : ∀ p ∈ S, p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ p.1 ≠ p.2 ∧
      (a - p.1) * (p.1 - p.2) * (p.2 - a) / (a * p.1 * p.2) = r ∧
      (h - p.1) * (p.1 - p.2) * (p.2 - h) / (h * p.1 * p.2) = t) :
    S.card ≤ 4 := by
  classical
  let D (p : ℂ × ℂ) := (p.1 - p.2) / (p.1 * p.2)
  let B := a*h
  let m := a*h*(r-t)/(a-h)
  let w := r + m/a
  have key (p : ℂ × ℂ) (hp : p ∈ S) :
      D p ≠ 0 ∧ p.1 - p.2 = B * D p + m ∧ D p * (p.1 + p.2) = (a+h) * D p + w := by
    obtain ⟨hb, hc, hbc, er, et⟩ := hs p hp
    have hd := sub_ne_zero.mpr hne
    have dif : p.1 - p.2 = B * D p + m := by
      dsimp only [B, D, m]
      rw [← er, ← et]
      field_simp
      ring
    refine ⟨div_ne_zero (sub_ne_zero.mpr hbc) (mul_ne_zero hb hc), dif, ?_⟩
    have e : D p * (p.1 + p.2) = a * D p + r + (p.1 - p.2) / a := by
      unfold D
      rw [← er]
      field_simp
      ring
    rw [e, dif]
    unfold B w
    field_simp
    ring
  have inj : Set.InjOn D (S : Set (ℂ × ℂ)) := by
    intro p hp q hq he
    obtain ⟨hn, hp₁, hp₂⟩ := key p hp
    obtain ⟨_, hq₁, hq₂⟩ := key q hq
    rw [← he] at hq₁ hq₂
    have ds := hp₁.trans hq₁.symm
    have sm := mul_left_cancel₀ hn (hp₂.trans hq₂.symm)
    apply Prod.ext
    · linear_combination (sm + ds) / 2
    · linear_combination (sm - ds) / 2
  -- The leading coefficient cannot vanish, even for degenerate values of r and t.
  let P : ℂ[X] := C (B^2) * X^4 +
    (C (2*B*m) * X^3 + C (m^2 + 4*B - (a+h)^2) * X^2 +
      C (4*m - 2*(a+h)*w) * X + C (-(w^2)))
  have hB : B ≠ 0 := mul_ne_zero ha hh
  have deg : P.natDegree = 4 := by
    unfold P
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_C_mul_X_pow _ _ (pow_ne_zero 2 hB)]
    rw [natDegree_C_mul_X_pow _ _ (pow_ne_zero 2 hB)]
    apply Nat.lt_succ_of_le
    compute_degree!
  have ne : P ≠ 0 := by
    intro h0
    simp [h0] at deg
  rw [← (Finset.card_image_iff.mpr inj), ← deg]
  apply Polynomial.card_le_degree_of_subset_roots
  intro u hu
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (show u ∈ S.image D from hu)
  apply (mem_roots ne).mpr
  obtain ⟨_, hd, hs'⟩ := key p hp
  have rel : D p * (p.1 * p.2) = p.1 - p.2 := by
    obtain ⟨hb, hc, _⟩ := hs p hp
    exact div_mul_cancel₀ _ (mul_ne_zero hb hc)
  change P.eval (D p) = 0
  simp only [P, eval_add, eval_mul, eval_pow, eval_X, eval_C]
  calc
    _ = (D p)^2 * (B * D p + m)^2 + 4 * D p * (B * D p + m) -
        ((a+h) * D p + w)^2 := by ring
    _ = 0 := by
      rw [← hd, ← hs']
      linear_combination -4 * D p * rel

private lemma card_of_bounded_fibres {α : Type} (S : Finset α) (f : α → ℂ) (k : ℕ)
    (h : ∀ r ∈ S.image f, (S.filter (fun p => f p = r)).card ≤ k) :
    S.card ≤ (S.image f).card * k := by
  calc
    S.card = ∑ r ∈ S.image f, (S.filter (fun p => f p = r)).card :=
      Finset.card_eq_sum_card_image f S
    _ ≤ ∑ _r ∈ S.image f, k := Finset.sum_le_sum h
    _ = _ := by simp

private lemma square_count (S : Finset ℂ) :
    S.card ≤ (S.image (fun u => u ^ 2)).card * 2 := by
  apply card_of_bounded_fibres
  intro r hr
  obtain ⟨x, _, rfl⟩ := mem_image.mp hr
  calc
    _ ≤ ({x, -x} : Finset ℂ).card := by
      apply Finset.card_le_card
      intro y hy
      simpa only [mem_insert, mem_singleton] using
        (sq_eq_sq_iff_eq_or_eq_neg.mp (mem_filter.mp hy).2)
    _ ≤ 2 := by simpa using Finset.card_insert_le x ({-x} : Finset ℂ)

private lemma large_fixed_subset (A B : Finset ℂ) (hA : 3 ≤ A.card)
    (h0 : ∀ a ∈ A, a ≠ 0) (sub : B ⊆ A) (big : A.card ≤ 2 * B.card)
    (σ : ℂ ≃+* ℂ) (u : ℂ) (hu : u ≠ 0)
    (fixB : ∀ b ∈ B, σ b = u * b) (a : ℂ) (ha : a ∈ A) (move : σ a ≠ u * a) :
    (1/64 : ℝ) * (A.card : ℝ) ^ 2 ≤
      ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2} : Set ℂ).ncard := by
  classical
  let R (x : ℂ) (p : ℂ × ℂ) :=
    (x - p.1) * (p.1 - p.2) * (p.2 - x) / (x * p.1 * p.2)
  let h := σ a / u
  have ha0 := h0 a ha
  have hh : h ≠ 0 := div_ne_zero ((_root_.map_ne_zero σ).mpr ha0) hu
  have moved : σ a = u * h := (mul_div_cancel₀ _ hu).symm
  have ne : a ≠ h := fun e => move (moved.trans (congrArg (u * ·) e.symm))
  have outside (b) (hb : b ∈ B) : a ≠ b := by
    rintro rfl
    exact move (fixB a hb)
  have four : B.offDiag.card ≤ (B.offDiag.image (R a)).card * 4 := by
    apply card_of_bounded_fibres
    intro r _
    apply pinned_fibre a h r (σ r) ha0 hh ne
    intro p hp
    obtain ⟨hp, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hb, hc, hbc⟩ := Finset.mem_offDiag.mp hp
    have hb0 := h0 p.1 (sub hb)
    have hc0 := h0 p.2 (sub hc)
    refine ⟨hb0, hc0, hbc, he, ?_⟩
    rw [← he]
    simp only [R, map_div₀, map_mul, map_sub, moved, fixB _ hb, fixB _ hc]
    field_simp
  let T := (B.offDiag.image (R a)).image (fun r => r^2)
  have eight : B.offDiag.card ≤ T.card * 8 := by
    have two : (B.offDiag.image (R a)).card ≤ T.card * 2 := square_count _
    omega
  let V := {q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2}
  have vf : V.Finite := by
    refine ((A.finite_toSet.prod (A.finite_toSet.prod A.finite_toSet)).image
        (fun p : ℂ × ℂ × ℂ => (R p.1 p.2)^2)).subset ?_
    rintro _ ⟨x, hx, b, hb, d, hd, _, _, _, rfl⟩
    exact ⟨(x,b,d), ⟨hx,hb,hd⟩, rfl⟩
  have incl : (T : Set ℂ) ⊆ V := by
    intro q hq
    obtain ⟨r, hr, rfl⟩ := mem_image.mp (show q ∈ T from hq)
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hr
    obtain ⟨hb, hd, hbd⟩ := mem_offDiag.mp hp
    exact ⟨a, ha, p.1, sub hb, p.2, sub hd, outside _ hb, outside _ hd, hbd, rfl⟩
  have hT : T.card ≤ V.ncard := by
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard incl vf
  have hb2 : 2 ≤ B.card := by omega
  have aux : A.card ^ 2 ≤ 64 * V.ncard := by
    rw [Finset.offDiag_card] at eight
    have hbb : 2 * B.card ≤ B.card * B.card := Nat.mul_le_mul_right _ hb2
    have hab : A.card ^ 2 ≤ (2 * B.card)^2 := Nat.pow_le_pow_left big _
    rw [mul_pow, sq B.card] at hab
    omega
  have hr : (A.card : ℝ)^2 ≤ 64 * (V.ncard : ℝ) := by exact_mod_cast aux
  change (1/64 : ℝ) * (A.card : ℝ)^2 ≤ (V.ncard : ℝ)
  linarith only [hr]

/-- All points are rational multiples of one nonzero point. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 3 ≤ A.card →
    (∀ a ∈ A, a ≠ 0 ∧ IsAlgebraic ℚ a) →
    (∃ v : ℂ, v ≠ 0 ∧ ∀ a ∈ A, ∃ q : ℚ, a = v * (q : ℂ)) →
    c * (A.card : ℝ) ^ 2 ≤
      ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2} : Set ℂ).ncard

/-- At least one ratio has a distinct conjugate. A scaled automorphism
moving any point must move strictly more than half the set. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ A : Finset ℂ, 3 ≤ A.card →
    (∀ a ∈ A, a ≠ 0 ∧ IsAlgebraic ℚ a) →
    (∃ x ∈ A, ∃ y ∈ A, ∃ σ : ℂ ≃+* ℂ, σ (x / y) ≠ x / y) →
    (∀ (σ : ℂ ≃+* ℂ) (u : ℂ), u ≠ 0 → (∃ a ∈ A, σ a ≠ u * a) →
      ∀ B ⊆ A, (∀ b ∈ B, σ b = u * b) → 2 * B.card < A.card) →
    c * (A.card : ℝ) ^ 2 ≤
      ({q : ℂ | ∃ a ∈ A, ∃ b ∈ A, ∃ d ∈ A, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        q = ((a - b) * (b - d) * (d - a) / (a * b * d)) ^ 2} : Set ℂ).ncard

theorem main : H1 → H2 → OMA.R_mo_446704_R1_H2_R1.H2 := by
  classical
  rintro ⟨c₁, h₁, one⟩ ⟨c₂, h₂, two⟩
  let c := min (min c₁ c₂) (1/64)
  refine ⟨c, lt_min (lt_min h₁ h₂) (by norm_num), ?_⟩
  intro A hA h
  have scale (r : ℝ) (hr : c ≤ r) :
      c * (A.card : ℝ)^2 ≤ r * (A.card : ℝ)^2 :=
    mul_le_mul_of_nonneg_right hr (sq_nonneg _)
  by_cases spread : ∃ x ∈ A, ∃ y ∈ A, ∃ σ : ℂ ≃+* ℂ, σ (x / y) ≠ x / y
  · by_cases small : ∀ (σ : ℂ ≃+* ℂ) (u : ℂ), u ≠ 0 → (∃ a ∈ A, σ a ≠ u * a) →
        ∀ B ⊆ A, (∀ b ∈ B, σ b = u * b) → 2 * B.card < A.card
    · exact (scale c₂ ((min_le_left ..).trans (min_le_right ..))).trans
        (two A hA h spread small)
    · push Not at small
      obtain ⟨σ, u, hu, ⟨a, ha, move⟩, B, sub, fixB, big⟩ := small
      exact (scale (1/64) (min_le_right ..)).trans
        (large_fixed_subset A B hA (fun x hx => (h x hx).1) sub big σ u hu fixB a ha move)
  · push Not at spread
    apply (scale c₁ ((min_le_left ..).trans (min_le_left ..))).trans
    apply one A hA h
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    refine ⟨y, (h y hy).1, fun x hx => ?_⟩
    have he : IsAlgebraic ℚ (x / y) := mem_algebraicClosure_iff.mp
      ((algebraicClosure ℚ ℂ).div_mem (mem_algebraicClosure_iff.mpr (h x hx).2)
        (mem_algebraicClosure_iff.mpr (h y hy).2))
    obtain ⟨q, hq⟩ := subfield_fixed (x / y) he (spread x hx y hy)
    refine ⟨q, ?_⟩
    rw [eq_div_iff (h y hy).1] at hq
    simpa [mul_comm] using hq.symm

end OMA.R_mo_446704_R1_H2_R1_H2_R1
