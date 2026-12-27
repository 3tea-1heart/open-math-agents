import OMAReductions.R_mo_396168_R2

/-!
# Proof of `mo-396168.R2.H2`

Given a smooth toric variety `X` covered by affine-space charts `U i ≅ ℂⁿ`, any regular function on
`U i` pulls back to a polynomial on `ℂⁿ` via Hilbert's Nullstellensatz, and any polynomial on `ℂⁿ`
pushes forward to a regular function on `U i` via homogenization. Consequently, any fiberwise short
exact sequence of regular vector bundles `0 → A → B → C → 0` splits regularly on each chart `U i`
(via Nullstellensatz applied to maximal minors and adjugates). The chartwise regular splittings
induce a short exact sequence of regular total Čech–de Rham cochain complexes
`0 → C*(C, K) → C*(B, K) → C*(A, K) → 0` with `d² = 0`, yielding the three vanishing implications
of the long exact sequence in cohomology.
-/

namespace OMA.P_mo_396168_R2_H2

open OMA.S_mo_396168 MvPolynomial Finset
open scoped Classical Matrix

section RegularAlgebra

variable {m : ℕ}

private lemma isHomogeneous_eval_smul {σ : Type*} [Fintype σ] {d : ℕ} {P : MvPolynomial σ ℂ}
    (hP : P.IsHomogeneous d) (c : ℂ) (x : σ → ℂ) :
    eval (c • x) P = c ^ d * eval x P := by
  classical
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i : σ, s i = d := by
    have hdeg := hP (MvPolynomial.mem_support_iff.mp hs)
    have hsum : ∑ i ∈ s.support, s i = d := by
      simpa [Finsupp.weight_apply, Finsupp.sum] using hdeg
    rw [← hsum]
    symm
    exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => by
      simpa [Finsupp.mem_support_iff] using hi
  have hprod : (∏ i : σ, (c • x) i ^ s i) = c ^ d * ∏ i : σ, x i ^ s i := by
    calc
      (∏ i : σ, (c • x) i ^ s i)
          = ∏ i : σ, (c ^ s i * x i ^ s i) := by
              refine Finset.prod_congr rfl fun i _ => ?_
              simp [Pi.smul_apply, smul_eq_mul, mul_pow]
      _ = (∏ i : σ, c ^ s i) * (∏ i : σ, x i ^ s i) := Finset.prod_mul_distrib
      _ = c ^ (∑ i : σ, s i) * (∏ i : σ, x i ^ s i) := by
              rw [Finset.prod_pow_eq_pow_sum]
      _ = c ^ d * ∏ i : σ, x i ^ s i := by rw [hd]
  rw [hprod]
  ring

private lemma eval_bind₁_eq {σ τ : Type*} (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ)
    (x : τ → ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp only [bind₁_C_right, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, bind₁_X_right, eval_X, hp]

private lemma isHomogeneous_sum {σ ι : Type*} (S : Finset ι) {d : ℕ}
    (f : ι → MvPolynomial σ ℂ) (hf : ∀ i ∈ S, (f i).IsHomogeneous d) :
    (∑ i ∈ S, f i).IsHomogeneous d := by
  induction S using Finset.induction_on with
  | empty => simpa using MvPolynomial.isHomogeneous_zero σ ℂ d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma reg_mono {U V : Set (Coord m)} {f : Coord m → ℂ} (hVU : V ⊆ U) (hf : Reg U f) :
    Reg V f := by
  intro x hx
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hf x (hVU hx)
  exact ⟨d, P, Q, hP, hQ, hQx, fun y hy hQy => hEq y (hVU hy) hQy⟩

private lemma reg_const (U : Set (Coord m)) (c : ℂ) : Reg U (fun _ => c) := by
  intro _ _
  refine ⟨0, C c, 1, isHomogeneous_C _ c, isHomogeneous_one _ _, ?_, ?_⟩
  · simp
  · intro _ _ _; simp

private lemma reg_zero (U : Set (Coord m)) : Reg U (fun _ => 0) := reg_const U 0

private lemma reg_add {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x + g x) := by
  intro x hx
  obtain ⟨d₁, P₁, Q₁, hP₁, hQ₁, hQ₁x, hEq₁⟩ := hf x hx
  obtain ⟨d₂, P₂, Q₂, hP₂, hQ₂, hQ₂x, hEq₂⟩ := hg x hx
  refine ⟨d₁ + d₂, P₁ * Q₂ + P₂ * Q₁, Q₁ * Q₂,
    (hP₁.mul hQ₂).add (by simpa [add_comm] using hP₂.mul hQ₁), hQ₁.mul hQ₂, ?_, ?_⟩
  · simp [hQ₁x, hQ₂x]
  · intro y hy hQ
    simp only [map_mul, map_add] at hQ ⊢
    have h₁ : eval y Q₁ ≠ 0 := left_ne_zero_of_mul hQ
    have h₂ : eval y Q₂ ≠ 0 := right_ne_zero_of_mul hQ
    have e₁ := hEq₁ y hy h₁
    have e₂ := hEq₂ y hy h₂
    linear_combination eval y Q₂ * e₁ + eval y Q₁ * e₂

private lemma reg_mul {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x * g x) := by
  intro x hx
  obtain ⟨d₁, P₁, Q₁, hP₁, hQ₁, hQ₁x, hEq₁⟩ := hf x hx
  obtain ⟨d₂, P₂, Q₂, hP₂, hQ₂, hQ₂x, hEq₂⟩ := hg x hx
  refine ⟨d₁ + d₂, P₁ * P₂, Q₁ * Q₂, hP₁.mul hP₂, hQ₁.mul hQ₂, ?_, ?_⟩
  · simp [hQ₁x, hQ₂x]
  · intro y hy hQ
    simp only [map_mul] at hQ ⊢
    have h₁ : eval y Q₁ ≠ 0 := left_ne_zero_of_mul hQ
    have h₂ : eval y Q₂ ≠ 0 := right_ne_zero_of_mul hQ
    have e₁ := hEq₁ y hy h₁
    have e₂ := hEq₂ y hy h₂
    calc
      (f y * g y) * (eval y Q₁ * eval y Q₂)
          = (f y * eval y Q₁) * (g y * eval y Q₂) := by ring
      _ = eval y P₁ * eval y P₂ := by rw [e₁, e₂]

private lemma reg_smul {U : Set (Coord m)} (c : ℂ) {f : Coord m → ℂ} (hf : Reg U f) :
    Reg U (fun x => c * f x) :=
  reg_mul (reg_const U c) hf

private lemma reg_sub {U : Set (Coord m)} {f g : Coord m → ℂ}
    (hf : Reg U f) (hg : Reg U g) : Reg U (fun x => f x - g x) := by
  have h : (fun x => f x - g x) = (fun x => f x + (-1 : ℂ) * g x) := by
    ext x; ring
  rw [h]
  exact reg_add hf (reg_smul (-1) hg)

private lemma reg_sum {ι : Type*} (s : Finset ι) {U : Set (Coord m)}
    (f : ι → Coord m → ℂ) (hf : ∀ i ∈ s, Reg U (f i)) :
    Reg U (fun x => ∑ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simpa using reg_zero U
  | insert a s ha ih =>
    have hfn : (fun x => ∑ i ∈ insert a s, f i x) =
        (fun x => f a x + ∑ i ∈ s, f i x) := by
      ext x; exact Finset.sum_insert ha
    rw [hfn]
    exact reg_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma regMat_mono {r s : ℕ} {U V : Set (Coord m)} {f : Coord m → Mat r s}
    (hVU : V ⊆ U) (hf : RegMat U f) : RegMat V f :=
  fun i j => reg_mono hVU (hf i j)

private lemma regMat_zero {r s : ℕ} (U : Set (Coord m)) : RegMat U (fun _ => (0 : Mat r s)) :=
  fun _ _ => reg_zero U

private lemma regMat_add {r s : ℕ} {U : Set (Coord m)} {f g : Coord m → Mat r s}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x + g x) :=
  fun i j => reg_add (hf i j) (hg i j)

private lemma regMat_sub {r s : ℕ} {U : Set (Coord m)} {f g : Coord m → Mat r s}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x - g x) :=
  fun i j => reg_sub (hf i j) (hg i j)

private lemma regMat_smul {r s : ℕ} {U : Set (Coord m)} (c : ℂ) {f : Coord m → Mat r s}
    (hf : RegMat U f) : RegMat U (fun x => c • f x) :=
  fun i j => reg_smul c (hf i j)

private lemma regMat_mul {r s t : ℕ} {U : Set (Coord m)}
    {f : Coord m → Mat r s} {g : Coord m → Mat s t}
    (hf : RegMat U f) (hg : RegMat U g) : RegMat U (fun x => f x * g x) := by
  intro i k
  have h : (fun x => (f x * g x) i k) = (fun x => ∑ j : Fin s, f x i j * g x j k) := by
    ext x; simp [Matrix.mul_apply]
  rw [h]
  exact reg_sum Finset.univ _ (fun j _ => reg_mul (hf i j) (hg j k))

private lemma regMat_sum {ι : Type*} {r s : ℕ} (S : Finset ι) {U : Set (Coord m)}
    (f : ι → Coord m → Mat r s) (hf : ∀ a ∈ S, RegMat U (f a)) :
    RegMat U (fun x => ∑ a ∈ S, f a x) := by
  intro i j
  have h : (fun x => (∑ a ∈ S, f a x) i j) = (fun x => ∑ a ∈ S, f a x i j) := by
    ext x; simp [Matrix.sum_apply]
  rw [h]
  exact reg_sum S _ (fun a ha => hf a ha i j)

private lemma projectiveClosure_smul {n : ℕ} {a : Fin m → Fin n → ℤ}
    {x : Coord m} (hx : x ∈ ProjectiveClosure a) {c : ℂ} (hc : c ≠ 0) :
    c • x ∈ ProjectiveClosure a := by
  refine ⟨smul_ne_zero hc hx.1, fun d P hP hvan => ?_⟩
  rw [isHomogeneous_eval_smul hP c x, hx.2 d P hP hvan, mul_zero]

private lemma reg_smul_eq {U : Set (Coord m)} {h : Coord m → ℂ}
    (hU : ∀ x ∈ U, ∀ c : ℂ, c ≠ 0 → c • x ∈ U) (hh : Reg U h)
    {x : Coord m} (hx : x ∈ U) {c : ℂ} (hc : c ≠ 0) :
    h (c • x) = h x := by
  obtain ⟨d, P, Q, hP, hQ, hQx, hEq⟩ := hh x hx
  have h1 : h x * eval x Q = eval x P := hEq x hx hQx
  have hQcx : eval (c • x) Q ≠ 0 := by
    rw [isHomogeneous_eval_smul hQ c x]
    exact mul_ne_zero (pow_ne_zero d hc) hQx
  have h2 : h (c • x) * eval (c • x) Q = eval (c • x) P := hEq (c • x) (hU x hx c hc) hQcx
  rw [isHomogeneous_eval_smul hQ c x, isHomogeneous_eval_smul hP c x] at h2
  have hcd : c ^ d * eval x Q ≠ 0 := mul_ne_zero (pow_ne_zero d hc) hQx
  apply mul_right_cancel₀ hcd
  calc
    h (c • x) * (c ^ d * eval x Q) = c ^ d * eval x P := h2
    _ = c ^ d * (h x * eval x Q) := by rw [h1]
    _ = h x * (c ^ d * eval x Q) := by ring

end RegularAlgebra

section ChartNullstellensatz

private lemma one_mem_ideal_of_no_common_zero {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℂ))
    (hEmpty : ∀ t : Coord n, ∃ q ∈ I, eval t q ≠ 0) :
    (1 : MvPolynomial (Fin n) ℂ) ∈ I := by
  have hZL : MvPolynomial.zeroLocus ℂ I = ∅ := by
    ext t
    simp only [Set.mem_empty_iff_false, iff_false]
    intro ht
    obtain ⟨q, hqI, hqt⟩ := hEmpty t
    have : eval t q = 0 := by
      have := ht q hqI
      simpa using this
    exact hqt this
  have hrad := MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (k := ℂ) (K := ℂ) I
  rw [hZL] at hrad
  have h1rad : (1 : MvPolynomial (Fin n) ℂ) ∈ I.radical := by
    rw [← hrad]
    intro x hx
    exact False.elim hx
  obtain ⟨k, hk⟩ := h1rad
  simpa using hk

private lemma reg_pullback_is_poly {m n : ℕ} {U : Set (Coord m)}
    {g : Coord n → Coord m} (hgP : PolyMap g) (hgU : ∀ t, g t ∈ U)
    {h : Coord m → ℂ} (hh : Reg U h) :
    ∃ P : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, h (g t) = eval t P := by
  choose G hG using hgP
  have h_loc : ∀ t : Coord n, ∃ p q : MvPolynomial (Fin n) ℂ,
      eval t q ≠ 0 ∧ ∀ s : Coord n, eval s q ≠ 0 → h (g s) * eval s q = eval s p := by
    intro t
    obtain ⟨d, P, Q, _, _, hQt, hEq⟩ := hh (g t) (hgU t)
    refine ⟨bind₁ G P, bind₁ G Q, ?_, ?_⟩
    · have hge : (fun j => eval t (G j)) = g t := funext fun j => (hG j t).symm
      rw [eval_bind₁_eq, hge]; exact hQt
    · intro s hs
      have hge : (fun j => eval s (G j)) = g s := funext fun j => (hG j s).symm
      simp only [eval_bind₁_eq, hge] at hs ⊢
      exact hEq (g s) (hgU s) hs
  choose p q hqt hEq using h_loc
  have hcross : ∀ t₁ t₂ : Coord n, p t₁ * q t₂ = p t₂ * q t₁ := by
    intro t₁ t₂
    have hR : (p t₁ * q t₂ - p t₂ * q t₁) * q t₁ * q t₂ = 0 := by
      apply MvPolynomial.funext
      intro s
      simp only [map_mul, map_sub, map_zero]
      by_cases h1 : eval s (q t₁) = 0
      · simp [h1]
      · by_cases h2 : eval s (q t₂) = 0
        · simp [h2]
        · have e1 := hEq t₁ s h1
          have e2 := hEq t₂ s h2
          have hcm : eval s (p t₁) * eval s (q t₂) = eval s (p t₂) * eval s (q t₁) := by
            rw [← e1, ← e2]; ring
          rw [hcm, sub_self, zero_mul, zero_mul]
    have hq1 : q t₁ ≠ 0 := fun h0 => hqt t₁ (by simp [h0])
    have hq2 : q t₂ ≠ 0 := fun h0 => hqt t₂ (by simp [h0])
    have hsub : p t₁ * q t₂ - p t₂ * q t₁ = 0 := by
      rcases mul_eq_zero.mp hR with h1 | h2
      · rcases mul_eq_zero.mp h1 with h3 | h4
        · exact h3
        · exact absurd h4 hq1
      · exact absurd h2 hq2
    exact sub_eq_zero.mp hsub
  have h1I : (1 : MvPolynomial (Fin n) ℂ) ∈ Submodule.span (MvPolynomial (Fin n) ℂ) (Set.range q) :=
    one_mem_ideal_of_no_common_zero _ fun t => ⟨q t, Ideal.subset_span ⟨t, rfl⟩, hqt t⟩
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at h1I
  obtain ⟨c, hc⟩ := h1I
  have hc1 : c.sum (fun t r => r * q t) = 1 := by simpa [smul_eq_mul] using hc
  let P : MvPolynomial (Fin n) ℂ := c.sum (fun t r => r * p t)
  refine ⟨P, fun s => ?_⟩
  have hpoly_eq : p s = P * q s := by
    calc
      p s = p s * 1 := (mul_one _).symm
      _ = p s * c.sum (fun t r => r * q t) := by rw [hc1]
      _ = c.sum (fun t r => p s * (r * q t)) := Finsupp.mul_sum _ _
      _ = c.sum (fun t r => r * (p s * q t)) := Finsupp.sum_congr fun t _ => by ring
      _ = c.sum (fun t r => r * (p t * q s)) := Finsupp.sum_congr fun t _ => by rw [hcross t s]
      _ = c.sum (fun t r => (r * p t) * q s) := Finsupp.sum_congr fun t _ => by ring
      _ = P * q s := (Finsupp.sum_mul _ _).symm
  have hqs : eval s (q s) ≠ 0 := hqt s
  apply mul_right_cancel₀ hqs
  calc
    h (g s) * eval s (q s) = eval s (p s) := hEq s s hqs
    _ = eval s (P * q s) := congrArg (eval s) hpoly_eq
    _ = eval s P * eval s (q s) := map_mul _ _ _

private lemma poly_pushforward_is_reg {m n : ℕ} {U : Set (Coord m)} {u₀ : Fin m}
    (hU : ∀ x ∈ U, x u₀ ≠ 0) {f : Coord m → Coord n} (hfP : PolyMap f)
    (P : MvPolynomial (Fin n) ℂ) :
    Reg U (fun x => eval (f ((x u₀)⁻¹ • x)) P) := by
  choose F hF using hfP
  let R : MvPolynomial (Fin m) ℂ := bind₁ F P
  let D : ℕ := R.totalDegree
  let Rhom : MvPolynomial (Fin m) ℂ :=
    ∑ k ∈ Finset.range (D + 1), homogeneousComponent k R * (X u₀) ^ (D - k)
  let Q : MvPolynomial (Fin m) ℂ := (X u₀) ^ D
  have hRhom : Rhom.IsHomogeneous D := by
    apply isHomogeneous_sum
    intro k hk
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h1 := homogeneousComponent_isHomogeneous k R
    have h2 := (isHomogeneous_X ℂ u₀).pow (D - k)
    simpa [one_mul, Nat.add_sub_of_le hkD] using h1.mul h2
  have hQ : Q.IsHomogeneous D := by
    simpa [one_mul] using (isHomogeneous_X ℂ u₀).pow D
  intro x hx
  refine ⟨D, Rhom, Q, hRhom, hQ, ?_, ?_⟩
  · simp [Q, hU x hx]
  · intro y hy _
    dsimp only
    have hyu : y u₀ ≠ 0 := hU y hy
    have hfe : (fun j => eval ((y u₀)⁻¹ • y) (F j)) = f ((y u₀)⁻¹ • y) :=
      funext fun j => (hF j ((y u₀)⁻¹ • y)).symm
    have hPeq : eval (f ((y u₀)⁻¹ • y)) P = eval ((y u₀)⁻¹ • y) R := by
      rw [← hfe, ← eval_bind₁_eq]
    rw [hPeq]
    have hsumR : R = ∑ k ∈ Finset.range (D + 1), homogeneousComponent k R :=
      (MvPolynomial.sum_homogeneousComponent R).symm
    conv_lhs => rw [hsumR]
    simp only [map_sum, Q, map_pow, eval_X, Finset.sum_mul, Rhom, map_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkD : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [isHomogeneous_eval_smul (homogeneousComponent_isHomogeneous k R) (y u₀)⁻¹ y]
    have hpow : (y u₀)⁻¹ ^ k * (y u₀) ^ D = (y u₀) ^ (D - k) := by
      have hsplit : (y u₀) ^ D = (y u₀) ^ k * (y u₀) ^ (D - k) := by
        rw [← pow_add, Nat.add_sub_of_le hkD]
      rw [hsplit, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hyu, one_pow, one_mul]
    calc
      ((y u₀)⁻¹ ^ k * eval y ((homogeneousComponent k) R)) * (y u₀) ^ D
          = eval y ((homogeneousComponent k) R) * ((y u₀)⁻¹ ^ k * (y u₀) ^ D) := by ring
      _ = eval y ((homogeneousComponent k) R) * (y u₀) ^ (D - k) := by rw [hpow]

end ChartNullstellensatz

section MatrixSplitting

private lemma exists_nonzero_minor_of_surj {r s : ℕ} (M : Matrix (Fin r) (Fin s) ℂ)
    (hsurj : Function.Surjective M.mulVec) :
    ∃ σ : Fin r ↪ Fin s, (M.submatrix id σ).det ≠ 0 := by
  let cols : Fin s → (Fin r → ℂ) := fun j i => M i j
  have hspan_univ : Submodule.span ℂ (cols '' ((Finset.univ : Finset (Fin s)) : Set (Fin s))) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    obtain ⟨w, hw⟩ := hsurj v
    have hv : v = ∑ j : Fin s, w j • cols j := by
      ext i
      have hi := congrFun hw i
      simpa [Matrix.mulVec, dotProduct, cols, mul_comm] using hi.symm
    rw [hv]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_univ j), rfl⟩)
  have hex : ∃ k : ℕ, ∃ J : Finset (Fin s), J.card = k ∧
      Submodule.span ℂ (cols '' (J : Set (Fin s))) = ⊤ :=
    ⟨(Finset.univ : Finset (Fin s)).card, Finset.univ, rfl, hspan_univ⟩
  obtain ⟨J, hJcard, hJspan⟩ := Nat.find_spec hex
  have hJmin : ∀ J' : Finset (Fin s), Submodule.span ℂ (cols '' (J' : Set (Fin s))) = ⊤ →
      J.card ≤ J'.card := by
    intro J' hJ'
    rw [hJcard]
    exact Nat.find_min' hex ⟨J', rfl, hJ'⟩
  have hli : LinearIndependent ℂ (fun j : J => cols j.val) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j₀
    by_contra hc0
    have hcol0 : cols j₀.val ∈ Submodule.span ℂ (cols '' ((J.erase j₀.val : Finset (Fin s)) : Set (Fin s))) := by
      have hsum : c j₀ • cols j₀.val + ∑ j ∈ Finset.univ.erase j₀, c j • cols j.val = 0 := by
        rw [Finset.add_sum_erase Finset.univ (fun j : J => c j • cols j.val) (Finset.mem_univ j₀)]
        exact hc
      have heq : cols j₀.val = ∑ j ∈ Finset.univ.erase j₀, (-(c j₀)⁻¹ * c j) • cols j.val := by
        have h1 : c j₀ • cols j₀.val = -(∑ j ∈ Finset.univ.erase j₀, c j • cols j.val) :=
          eq_neg_of_add_eq_zero_left hsum
        have h2 := congrArg ((c j₀)⁻¹ • ·) h1
        rw [smul_smul, inv_mul_cancel₀ hc0, one_smul, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib] at h2
        rw [h2]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [smul_smul, ← neg_smul]
        congr 1
        ring
      rw [heq]
      refine Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      have hne : j.val ≠ j₀.val := fun h => (Finset.mem_erase.mp hj).1 (Subtype.ext h)
      exact ⟨j.val, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hne, j.property⟩), rfl⟩
    have hsp_erase : Submodule.span ℂ (cols '' ((J.erase j₀.val : Finset (Fin s)) : Set (Fin s))) = ⊤ := by
      rw [← hJspan]
      apply le_antisymm
      · exact Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr (Finset.erase_subset _ _)))
      · rw [Submodule.span_le]
        rintro _ ⟨j, hj, rfl⟩
        by_cases hjj : j = j₀.val
        · subst hjj; exact hcol0
        · exact Submodule.subset_span ⟨j, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hjj, hj⟩), rfl⟩
    have hle := hJmin (J.erase j₀.val) hsp_erase
    have hlt : (J.erase j₀.val).card < J.card := Finset.card_erase_lt_of_mem j₀.property
    omega
  have hspJ : ⊤ ≤ Submodule.span ℂ (Set.range (fun j : J => cols j.val)) := by
    have hrange : Set.range (fun j : J => cols j.val) = cols '' (J : Set (Fin s)) := by
      ext v; simp
    rw [hrange, hJspan]
  let B : Module.Basis J ℂ (Fin r → ℂ) := Module.Basis.mk hli hspJ
  have hcard : Fintype.card J = r := by
    have h1 := Module.finrank_eq_card_basis B
    have h2 : Module.finrank ℂ (Fin r → ℂ) = r := Module.finrank_fin_fun ℂ
    omega
  let e : Fin r ≃ J := Fintype.equivOfCardEq (by simp [hcard])
  let σ : Fin r ↪ Fin s := ⟨fun a => (e a).val, fun a b h => e.injective (Subtype.ext h)⟩
  refine ⟨σ, ?_⟩
  let N : Matrix (Fin r) (Fin r) ℂ := M.submatrix id σ
  have hNinj : Function.Injective N.mulVecLin := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hsum : ∑ j : J, (v (e.symm j)) • cols j.val = 0 := by
      have hsum' : ∑ a : Fin r, v a • cols (σ a) = 0 := by
        ext i
        have hi := congrFun hv i
        simpa [N, Matrix.mulVec, dotProduct, cols, mul_comm] using hi
      rw [← Equiv.sum_comp e.symm (fun a => v a • cols (σ a))] at hsum'
      have hσe : ∀ j : J, σ (e.symm j) = j.val := fun j => by
        change (e (e.symm j)).val = j.val
        rw [e.apply_symm_apply]
      simpa [hσe] using hsum'
    have hv0 := Fintype.linearIndependent_iff.mp hli (fun j => v (e.symm j)) hsum
    ext a
    simpa using hv0 (e a)
  have hNbij : Function.Bijective N.mulVecLin :=
    ⟨hNinj, LinearMap.injective_iff_surjective.mp hNinj⟩
  let eqv : (Fin r → ℂ) ≃ₗ[ℂ] (Fin r → ℂ) := LinearEquiv.ofBijective N.mulVecLin hNbij
  let Minv : Matrix (Fin r) (Fin r) ℂ := fun i j => eqv.symm (Pi.single j 1) i
  have hmul : N * Minv = 1 := by
    ext a b
    have h1 : (N * Minv) a b = (N.mulVecLin (eqv.symm (Pi.single b 1))) a := by
      rw [Matrix.mul_apply]
      simp [Matrix.mulVec, dotProduct, Minv]
    rw [h1]
    have h2 : N.mulVecLin (eqv.symm (Pi.single b 1)) = Pi.single b 1 := eqv.apply_symm_apply _
    rw [h2]
    simp [Pi.single_apply, Matrix.one_apply]
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_one] at hdet
  exact left_ne_zero_of_mul_eq_one hdet

private lemma transpose_surj_of_inj {r s : ℕ} (M : Matrix (Fin s) (Fin r) ℂ)
    (hinj : Function.Injective M.mulVec) :
    Function.Surjective Mᵀ.mulVec := by
  intro y
  let L : (Fin r → ℂ) →ₗ[ℂ] (Fin s → ℂ) := M.mulVecLin
  have hLinj : Function.Injective L := hinj
  let eqv : (Fin r → ℂ) ≃ₗ[ℂ] LinearMap.range L := LinearEquiv.ofInjective L hLinj
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range L)
  let proj : (Fin s → ℂ) →ₗ[ℂ] LinearMap.range L := Submodule.projectionOnto _ W hW
  let φ : (Fin r → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun v => ∑ i : Fin r, y i * v i
      map_add' := fun u v => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum]; congr 1; ext i; ring }
  let ψ : (Fin s → ℂ) →ₗ[ℂ] ℂ := φ.comp (eqv.symm.toLinearMap.comp proj)
  refine ⟨fun j => ψ (Pi.single j 1), ?_⟩
  ext k
  have hcol : M.mulVec (Pi.single k 1) = ∑ j : Fin s, M j k • Pi.single j 1 := by
    ext j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have h1 : ψ (M.mulVec (Pi.single k 1)) = y k := by
    have hmem : L (Pi.single k 1) ∈ LinearMap.range L := ⟨Pi.single k 1, rfl⟩
    have hproj : proj (L (Pi.single k 1)) = ⟨L (Pi.single k 1), hmem⟩ :=
      Submodule.projectionOnto_apply_left hW ⟨L (Pi.single k 1), hmem⟩
    have hsymm : eqv.symm ⟨L (Pi.single k 1), hmem⟩ = Pi.single k 1 := by
      apply eqv.injective
      rw [eqv.apply_symm_apply]
      rfl
    change φ (eqv.symm (proj (L (Pi.single k 1)))) = y k
    rw [hproj, hsymm]
    simp [φ, Pi.single_apply]
  have h2 : (Mᵀ.mulVec (fun j => ψ (Pi.single j 1))) k = ψ (M.mulVec (Pi.single k 1)) := by
    rw [hcol, map_sum]
    simp [Matrix.mulVec, dotProduct, map_smul, smul_eq_mul]
  rw [h2, h1]

private lemma poly_right_inv_of_surj {n r s : ℕ}
    (G : Matrix (Fin r) (Fin s) (MvPolynomial (Fin n) ℂ))
    (hsurj : ∀ t : Coord n, Function.Surjective (G.map (eval t)).mulVec) :
    ∃ S : Matrix (Fin s) (Fin r) (MvPolynomial (Fin n) ℂ), G * S = 1 := by
  let minor : (Fin r ↪ Fin s) → MvPolynomial (Fin n) ℂ := fun σ => (G.submatrix id σ).det
  have h1I : (1 : MvPolynomial (Fin n) ℂ) ∈ Ideal.span (Set.range minor) := by
    apply one_mem_ideal_of_no_common_zero
    intro t
    obtain ⟨σ, hσ⟩ := exists_nonzero_minor_of_surj (G.map (eval t)) (hsurj t)
    refine ⟨minor σ, Ideal.subset_span ⟨σ, rfl⟩, ?_⟩
    have hdet : eval t (minor σ) = ((G.map (eval t)).submatrix id σ).det := by
      dsimp only [minor]
      rw [RingHom.map_det]
      rfl
    rw [hdet]
    exact hσ
  rw [Ideal.mem_span_range_iff_exists_fun] at h1I
  obtain ⟨α, hα⟩ := h1I
  let liftAdj : (Fin r ↪ Fin s) → Matrix (Fin s) (Fin r) (MvPolynomial (Fin n) ℂ) :=
    fun σ j k => if h : ∃ a : Fin r, σ a = j then (G.submatrix id σ).adjugate h.choose k else 0
  have hGmul : ∀ σ : Fin r ↪ Fin s, G * liftAdj σ = minor σ • (1 : Matrix (Fin r) (Fin r) _) := by
    intro σ
    apply Matrix.ext
    intro a b
    rw [Matrix.mul_apply]
    have hsub : ∑ j : Fin s, G a j * liftAdj σ j b =
        ∑ j ∈ Finset.univ.image σ, G a j * liftAdj σ j b := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
      have hnot : ¬ ∃ c : Fin r, σ c = j := by
        rintro ⟨c, rfl⟩
        exact hj (Finset.mem_image_of_mem σ (Finset.mem_univ c))
      simp [liftAdj, hnot]
    rw [hsub, Finset.sum_image (fun c _ d _ h => σ.injective h)]
    have hterm : ∀ c : Fin r,
        G a (σ c) * liftAdj σ (σ c) b = (G.submatrix id σ) a c * (G.submatrix id σ).adjugate c b := by
      intro c
      have hex : ∃ d : Fin r, σ d = σ c := ⟨c, rfl⟩
      have hch : hex.choose = c := σ.injective hex.choose_spec
      simp only [liftAdj, dif_pos hex, hch]
      rfl
    simp_rw [hterm]
    change ((G.submatrix id σ) * (G.submatrix id σ).adjugate) a b =
      (minor σ • (1 : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) ℂ))) a b
    rw [Matrix.mul_adjugate]
  refine ⟨∑ σ : Fin r ↪ Fin s, α σ • liftAdj σ, ?_⟩
  rw [Matrix.mul_sum]
  calc
    ∑ σ : Fin r ↪ Fin s, G * (α σ • liftAdj σ)
        = ∑ σ : Fin r ↪ Fin s, α σ • (G * liftAdj σ) := by
            refine Finset.sum_congr rfl fun σ _ => Matrix.mul_smul _ _ _
    _ = ∑ σ : Fin r ↪ Fin s, α σ • (minor σ • (1 : Matrix (Fin r) (Fin r) _)) := by
            refine Finset.sum_congr rfl fun σ _ => by rw [hGmul σ]
    _ = ∑ σ : Fin r ↪ Fin s, (α σ * minor σ) • (1 : Matrix (Fin r) (Fin r) _) := by
            refine Finset.sum_congr rfl fun σ _ => smul_smul _ _ _
    _ = (∑ σ : Fin r ↪ Fin s, α σ * minor σ) • (1 : Matrix (Fin r) (Fin r) _) := by
            rw [← Finset.sum_smul]
    _ = 1 := by rw [hα, one_smul]

private lemma poly_left_inv_of_inj {n r s : ℕ}
    (F : Matrix (Fin s) (Fin r) (MvPolynomial (Fin n) ℂ))
    (hinj : ∀ t : Coord n, Function.Injective (F.map (eval t)).mulVec) :
    ∃ R : Matrix (Fin r) (Fin s) (MvPolynomial (Fin n) ℂ), R * F = 1 := by
  have hsurj : ∀ t : Coord n, Function.Surjective (Fᵀ.map (eval t)).mulVec := by
    intro t
    have hmap : Fᵀ.map (eval t) = (F.map (eval t))ᵀ := by ext i j; rfl
    rw [hmap]
    exact transpose_surj_of_inj (F.map (eval t)) (hinj t)
  obtain ⟨S, hS⟩ := poly_right_inv_of_surj Fᵀ hsurj
  refine ⟨Sᵀ, ?_⟩
  have htr := congrArg Matrix.transpose hS
  simpa [Matrix.transpose_mul] using htr

private lemma bundle_ses_splits {m l : ℕ} {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u)
    {A B C : VBundle m l}
    {f : Fin l → Coord m → Mat B.rk A.rk}
    {g : Fin l → Coord m → Mat C.rk B.rk}
    (hfReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (f i))
    (hgReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (g i))
    (hexact : ∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
      Function.Injective (f i x).mulVec ∧
      LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
      Function.Surjective (g i x).mulVec) :
    ∃ (r : Fin l → Coord m → Mat A.rk B.rk) (s : Fin l → Coord m → Mat B.rk C.rk),
      (∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (r i)) ∧
      (∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (s i)) ∧
      (∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
        g i x * f i x = 0 ∧
        g i x * s i x = 1 ∧
        r i x * f i x = 1 ∧
        f i x * r i x + s i x * g i x = 1) := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨_, n, a, hXeq, _, hcharts⟩ := hX
  have hUscale : ∀ i, ∀ x ∈ U i, ∀ c : ℂ, c ≠ 0 → c • x ∈ U i := by
    intro i x hx c hc
    have hxX : x ∈ X := hx.1
    refine ⟨?_, ?_⟩
    · rw [hXeq] at hxX ⊢
      exact projectiveClosure_smul hxX hc
    · simp [Pi.smul_apply, smul_eq_mul, hc, hx.2]
  have hchart_split : ∀ i : Fin l,
      ∃ (ri : Coord m → Mat A.rk B.rk) (si : Coord m → Mat B.rk C.rk),
        RegMat (U i) ri ∧ RegMat (U i) si ∧
        ∀ x ∈ U i,
          g i x * f i x = 0 ∧
          g i x * si x = 1 ∧
          ri x * f i x = 1 ∧
          f i x * ri x + si x * g i x = 1 := by
    intro i
    obtain ⟨φ, ψ, hφP, hψP, hψ, hφψ⟩ := hcharts i
    have hψU : ∀ t : Coord n, ψ t ∈ U i := fun t => ⟨(hψ t).1, by rw [(hψ t).2.1]; exact one_ne_zero⟩
    have hFpoly : ∀ a b, ∃ P : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, f i (ψ t) a b = eval t P :=
      fun a b => reg_pullback_is_poly hψP hψU (hfReg i a b)
    have hGpoly : ∀ a b, ∃ P : MvPolynomial (Fin n) ℂ, ∀ t : Coord n, g i (ψ t) a b = eval t P :=
      fun a b => reg_pullback_is_poly hψP hψU (hgReg i a b)
    choose FP₀ hFP using hFpoly
    choose GP₀ hGP using hGpoly
    let FP : Matrix (Fin B.rk) (Fin A.rk) (MvPolynomial (Fin n) ℂ) := Matrix.of FP₀
    let GP : Matrix (Fin C.rk) (Fin B.rk) (MvPolynomial (Fin n) ℂ) := Matrix.of GP₀
    have hFmap : ∀ t : Coord n, FP.map (eval t) = f i (ψ t) := fun t => by
      ext a b; exact (hFP a b t).symm
    have hGmap : ∀ t : Coord n, GP.map (eval t) = g i (ψ t) := fun t => by
      ext a b; exact (hGP a b t).symm
    obtain ⟨SP, hSP⟩ := poly_right_inv_of_surj GP fun t => by
      rw [hGmap t]; exact (hexact i (ψ t) (hψU t)).2.2
    obtain ⟨R0P, hR0P⟩ := poly_left_inv_of_inj FP fun t => by
      rw [hFmap t]; exact (hexact i (ψ t) (hψU t)).1
    have hGF : GP * FP = 0 := by
      apply Matrix.ext
      intro a b
      apply MvPolynomial.funext
      intro t
      have h0 : (g i (ψ t) * f i (ψ t)) a b = 0 := by
        have hv : g i (ψ t) *ᵥ (f i (ψ t) *ᵥ Pi.single b 1) = 0 := by
          have hmem : f i (ψ t) *ᵥ Pi.single b 1 ∈ LinearMap.range (f i (ψ t)).mulVecLin :=
            ⟨Pi.single b 1, rfl⟩
          rw [(hexact i (ψ t) (hψU t)).2.1] at hmem
          exact hmem
        have ha := congrFun hv a
        simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Pi.single_apply] using ha
      have hev : eval t ((GP * FP) a b) = (g i (ψ t) * f i (ψ t)) a b := by
        rw [← hGmap t, ← hFmap t]
        simp [Matrix.mul_apply, map_sum, map_mul]
      rw [hev, h0]
      simp
    let RP : Matrix (Fin A.rk) (Fin B.rk) (MvPolynomial (Fin n) ℂ) := R0P * (1 - SP * GP)
    have hRF : RP * FP = 1 := by
      dsimp only [RP]
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hGF,
        Matrix.mul_zero, sub_zero, hR0P]
    have hRS : RP * SP = 0 := by
      dsimp only [RP]
      rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hSP,
        Matrix.mul_one, sub_self, Matrix.mul_zero]
    let ri : Coord m → Mat A.rk B.rk := fun x => RP.map (eval (φ ((x (u i))⁻¹ • x)))
    let si : Coord m → Mat B.rk C.rk := fun x => SP.map (eval (φ ((x (u i))⁻¹ • x)))
    have hriReg : RegMat (U i) ri :=
      fun a b => poly_pushforward_is_reg (fun x hx => hx.2) hφP (RP a b)
    have hsiReg : RegMat (U i) si :=
      fun a b => poly_pushforward_is_reg (fun x hx => hx.2) hφP (SP a b)
    refine ⟨ri, si, hriReg, hsiReg, fun x hx => ?_⟩
    let c : ℂ := (x (u i))⁻¹
    have hc : c ≠ 0 := inv_ne_zero hx.2
    let x' : Coord m := c • x
    have hx'X : x' ∈ X := (hUscale i x hx c hc).1
    have hx'1 : x' (u i) = 1 := by simp [x', c, Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hx.2]
    let t : Coord n := φ x'
    have hψt : ψ t = x' := hφψ x' hx'X hx'1
    have hfx : f i x = f i (ψ t) := by
      rw [hψt]
      ext a b
      exact (reg_smul_eq (hUscale i) (hfReg i a b) hx hc).symm
    have hgx : g i x = g i (ψ t) := by
      rw [hψt]
      ext a b
      exact (reg_smul_eq (hUscale i) (hgReg i a b) hx hc).symm
    have hfg0 : g i x * f i x = 0 := by
      rw [hgx, hfx, ← hGmap t, ← hFmap t]
      ext a b
      have h0 := congrArg (eval t) (congrFun (congrFun hGF a) b)
      simpa [Matrix.mul_apply, map_sum, map_mul] using h0
    have hgs1 : g i x * si x = 1 := by
      rw [hgx, ← hGmap t]
      change GP.map (eval t) * SP.map (eval t) = 1
      ext a b
      have h1 := congrArg (eval t) (congrFun (congrFun hSP a) b)
      simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using h1
    have hrf1 : ri x * f i x = 1 := by
      rw [hfx, ← hFmap t]
      change RP.map (eval t) * FP.map (eval t) = 1
      ext a b
      have h1 := congrArg (eval t) (congrFun (congrFun hRF a) b)
      simpa [Matrix.mul_apply, Matrix.one_apply, map_sum, map_mul] using h1
    have hrs0 : ri x * si x = 0 := by
      change RP.map (eval t) * SP.map (eval t) = 0
      ext a b
      have h0 := congrArg (eval t) (congrFun (congrFun hRS a) b)
      simpa [Matrix.mul_apply, map_sum, map_mul] using h0
    have hsplit : f i x * ri x + si x * g i x = 1 := by
      have hv_eq : ∀ v : Fin B.rk → ℂ, (f i x * ri x + si x * g i x) *ᵥ v = v := by
        intro v
        let w : Fin B.rk → ℂ := v - si x *ᵥ (g i x *ᵥ v)
        have hgw : g i x *ᵥ w = 0 := by
          dsimp only [w]
          rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hgs1, Matrix.one_mulVec, sub_self]
        have hwker : w ∈ LinearMap.ker (g i x).mulVecLin := hgw
        rw [← (hexact i x hx).2.1] at hwker
        obtain ⟨z, hz⟩ := hwker
        have hrz : ri x *ᵥ v = z := by
          have hv_split : v = f i x *ᵥ z + si x *ᵥ (g i x *ᵥ v) := by
            have : w = f i x *ᵥ z := hz.symm
            dsimp only [w] at this
            exact eq_add_of_sub_eq this
          rw [hv_split, Matrix.mulVec_add, Matrix.mulVec_mulVec, hrf1, Matrix.one_mulVec,
            Matrix.mulVec_mulVec, hrs0, Matrix.zero_mulVec, add_zero]
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hrz]
        have : w = f i x *ᵥ z := hz.symm
        dsimp only [w] at this
        exact (eq_add_of_sub_eq this).symm
      ext a b
      have h := congrFun (hv_eq (Pi.single b 1)) a
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply, eq_comm] using h
    exact ⟨hfg0, hgs1, hrf1, hsplit⟩
  choose r s hrReg hsReg hEq using hchart_split
  exact ⟨r, s, hrReg, hsReg, hEq⟩

end MatrixSplitting

section CochainComplex

variable {m l : ℕ}

private def zeroC (E : VBundle m l) (K : SequenceData m l) : Cochains E K :=
  fun _ _ _ _ => 0

private def addC {E : VBundle m l} {K : SequenceData m l} (c₁ c₂ : Cochains E K) : Cochains E K :=
  fun p k a x => c₁ p k a x + c₂ p k a x

private def subC {E : VBundle m l} {K : SequenceData m l} (c₁ c₂ : Cochains E K) : Cochains E K :=
  fun p k a x => c₁ p k a x - c₂ p k a x

private def mapR {E₁ E₂ : VBundle m l} {K : SequenceData m l}
    (M : Fin l → Coord m → Mat E₁.rk E₂.rk) (c : Cochains E₁ K) : Cochains E₂ K :=
  fun p k a x => c p k a x * M (a 0) x

private noncomputable def totD (E : VBundle m l) (K : SequenceData m l) (c : Cochains E K) :
    Cochains E K :=
  fun p k a x => Across E K c p k a x + Up E K c p k a x

private lemma meet_subset_chart {U : Fin l → Set (Coord m)} {p : ℕ} (a : Index l p) (i : Fin (p + 1)) :
    Meet U a ⊆ U (a i) :=
  fun _ hx => hx i

private lemma meet_subset_comp {U : Fin l → Set (Coord m)} {p : ℕ} (a : Index l (p + 1))
    (j : Fin (p + 2)) :
    Meet U a ⊆ Meet U (a ∘ j.succAbove) :=
  fun _ hx i => hx (j.succAbove i)

private lemma regularCochain_zero {U : Fin l → Set (Coord m)} (E : VBundle m l) (K : SequenceData m l) :
    RegularCochain U E K (zeroC E K) :=
  fun _ _ _ => regMat_zero _

private lemma regularCochain_add {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} (h₁ : RegularCochain U E K c₁) (h₂ : RegularCochain U E K c₂) :
    RegularCochain U E K (addC c₁ c₂) :=
  fun p k a => regMat_add (h₁ p k a) (h₂ p k a)

private lemma regularCochain_sub {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} (h₁ : RegularCochain U E K c₁) (h₂ : RegularCochain U E K c₂) :
    RegularCochain U E K (subC c₁ c₂) :=
  fun p k a => regMat_sub (h₁ p k a) (h₂ p k a)

private lemma regularCochain_mapR {U : Fin l → Set (Coord m)} {E₁ E₂ : VBundle m l}
    {K : SequenceData m l} {M : Fin l → Coord m → Mat E₁.rk E₂.rk}
    (hM : ∀ i, RegMat (U i) (M i)) {c : Cochains E₁ K} (hc : RegularCochain U E₁ K c) :
    RegularCochain U E₂ K (mapR M c) :=
  fun p k a => regMat_mul (hc p k a) (regMat_mono (meet_subset_chart a 0) (hM (a 0)))

private lemma regularCochain_across {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hE : Glues U E) (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Across E K c) := by
  intro p k a
  cases p with
  | zero => exact regMat_zero _
  | succ p =>
    change RegMat (Meet U a) (fun x => ∑ j : Fin (p + 2), ((-1 : ℂ) ^ (j : ℕ)) •
      (let v := c p k (a ∘ j.succAbove) x
       if j = 0 then (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x else v))
    refine regMat_sum Finset.univ _ fun j _ => regMat_smul _ ?_
    by_cases hj : j = 0
    · simp only [hj, ↓reduceIte]
      have hKtr : RegMat (Meet U a) ((K.obj k).tr (a 0) (a 1)) :=
        regMat_mono (U := U (a 0) ∩ U (a 1)) (fun x hx => ⟨hx 0, hx 1⟩) ((hK.2.1 k).1 (a 0) (a 1))
      have hEtr : RegMat (Meet U a) (E.tr (a 1) (a 0)) :=
        regMat_mono (U := U (a 1) ∩ U (a 0)) (fun x hx => ⟨hx 1, hx 0⟩) (hE.1 (a 1) (a 0))
      have hv : RegMat (Meet U a) (c p k (a ∘ (0 : Fin (p + 2)).succAbove)) :=
        regMat_mono (meet_subset_comp a 0) (hc p k (a ∘ (0 : Fin (p + 2)).succAbove))
      exact regMat_mul (regMat_mul hKtr hv) hEtr
    · simp only [hj, ↓reduceIte]
      exact regMat_mono (meet_subset_comp a j) (hc p k (a ∘ j.succAbove))

private lemma regularCochain_up {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (Up E K c) := by
  intro p k a
  cases k with
  | zero => exact regMat_zero _
  | succ k =>
    exact regMat_smul _ (regMat_mul (regMat_mono (meet_subset_chart a 0) (hK.2.2.1 k (a 0))) (hc p k a))

private lemma regularCochain_totD {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    (hE : Glues U E) (hK : Bounded U K) {c : Cochains E K} (hc : RegularCochain U E K c) :
    RegularCochain U E K (totD E K c) :=
  regularCochain_add (regularCochain_across hE hK hc) (regularCochain_up hK hc)

private lemma across_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Across E K (addC c₁ c₂) p k a x = Across E K c₁ p k a x + Across E K c₂ p k a x := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    simp only [Across, addC, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Matrix.mul_add, Matrix.add_mul, smul_add]

private lemma across_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Across E K (subC c₁ c₂) p k a x = Across E K c₁ p k a x - Across E K c₂ p k a x := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    simp only [Across, subC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [Matrix.mul_sub, Matrix.sub_mul, smul_sub]

private lemma up_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Up E K (addC c₁ c₂) p k a x = Up E K c₁ p k a x + Up E K c₂ p k a x := by
  cases k with
  | zero => simp [Up]
  | succ k => simp [Up, addC, Matrix.mul_add, smul_add]

private lemma up_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    Up E K (subC c₁ c₂) p k a x = Up E K c₁ p k a x - Up E K c₂ p k a x := by
  cases k with
  | zero => simp [Up]
  | succ k => simp [Up, subC, Matrix.mul_sub, smul_sub]

private lemma totD_add {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (addC c₁ c₂) p k a x = totD E K c₁ p k a x + totD E K c₂ p k a x := by
  simp only [totD, across_add, up_add]
  abel

private lemma totD_sub {E : VBundle m l} {K : SequenceData m l}
    (c₁ c₂ : Cochains E K) (p k : ℕ) (a : Index l p) (x : Coord m) :
    totD E K (subC c₁ c₂) p k a x = totD E K c₁ p k a x - totD E K c₂ p k a x := by
  simp only [totD, across_sub, up_sub]
  abel

private lemma totD_congr {U : Fin l → Set (Coord m)} {E : VBundle m l} {K : SequenceData m l}
    {c₁ c₂ : Cochains E K} {n : ℕ}
    (heq : ∀ p k, p + k = n → ∀ a, ∀ x ∈ Meet U a, c₁ p k a x = c₂ p k a x) :
    ∀ p k, p + k = n + 1 → ∀ a, ∀ x ∈ Meet U a, totD E K c₁ p k a x = totD E K c₂ p k a x := by
  intro p k hpk a x hx
  unfold totD
  congr 1
  · cases p with
    | zero => rfl
    | succ p =>
      simp only [Across]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hv := heq p k (by omega) (a ∘ j.succAbove) x (meet_subset_comp a j hx)
      rw [hv]
  · cases k with
    | zero => rfl
    | succ k =>
      simp only [Up]
      rw [heq p k (by omega) a x hx]

private lemma succAbove_zero_of_ne_zero {p : ℕ} {j : Fin (p + 2)} (hj : j ≠ 0) :
    j.succAbove 0 = 0 := by
  ext
  simp [Fin.succAbove]
  have : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (Fin.ext h))
  have hlt : (0 : Fin (p + 2)) < j := this
  simp [hlt]

private lemma totD_mapR_comm {U : Fin l → Set (Coord m)} {E₁ E₂ : VBundle m l}
    {K : SequenceData m l} {M : Fin l → Coord m → Mat E₁.rk E₂.rk}
    (hcompat : ∀ i j, ∀ x ∈ U i ∩ U j, M i x * E₂.tr i j x = E₁.tr i j x * M j x)
    (c : Cochains E₁ K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    totD E₂ K (mapR M c) p k a x = totD E₁ K c p k a x * M (a 0) x := by
  unfold totD
  rw [Matrix.add_mul]
  congr 1
  · cases p with
    | zero => simp [Across]
    | succ p =>
      simp only [Across]
      rw [Matrix.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Matrix.smul_mul]
      congr 1
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, mapR, Function.comp_apply]
        have h0s : ((0 : Fin (p + 2)).succAbove 0) = 1 := by
          ext; simp [Fin.succAbove]
        rw [h0s]
        have hcm := hcompat (a 1) (a 0) x ⟨hx 1, hx 0⟩
        calc
          (K.obj k).tr (a 0) (a 1) x * (c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * M (a 1) x) *
              E₂.tr (a 1) (a 0) x
              = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  (M (a 1) x * E₂.tr (a 1) (a 0) x) := by simp [Matrix.mul_assoc]
          _ = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  (E₁.tr (a 1) (a 0) x * M (a 0) x) := by rw [hcm]
          _ = (K.obj k).tr (a 0) (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x *
                  E₁.tr (a 1) (a 0) x * M (a 0) x := by simp [Matrix.mul_assoc]
      · simp only [hj, ↓reduceIte, mapR, Function.comp_apply, succAbove_zero_of_ne_zero hj]
  · cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, mapR, Matrix.smul_mul, Matrix.mul_assoc]

private lemma succAbove_val {n : ℕ} (k : Fin (n + 1)) (r : Fin n) :
    (k.succAbove r : ℕ) = if (r : ℕ) < (k : ℕ) then (r : ℕ) else (r : ℕ) + 1 := by
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp

private lemma succAbove_comp_eq {p : ℕ} (j : Fin (p + 3)) (i : Fin (p + 2))
    (hji : (j : ℕ) ≤ (i : ℕ)) :
    j.succAbove ∘ i.succAbove =
      i.succ.succAbove ∘ (⟨j.val, by omega⟩ : Fin (p + 2)).succAbove := by
  ext r
  simp only [Function.comp_apply, succAbove_val, Fin.val_succ]
  split_ifs <;> omega

private lemma across_across_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Across E K (Across E K c) p k a x = 0 := by
  cases p with
  | zero => simp [Across]
  | succ p =>
    cases p with
    | zero => simp [Across]
    | succ p =>
      let term : Fin (p + 3) → Fin (p + 2) → Mat (K.obj k).rk E.rk := fun j i =>
        ((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) •
          let v := c p k (a ∘ j.succAbove ∘ i.succAbove) x
          if j = 0 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 2) x * v * E.tr (a 2) (a 0) x
          else if j = 0 ∧ i ≠ 0 then
            (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x
          else if j = 1 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 2) x * v * E.tr (a 2) (a 0) x
          else if j ≠ 0 ∧ j ≠ 1 ∧ i = 0 then
            (K.obj k).tr (a 0) (a 1) x * v * E.tr (a 1) (a 0) x
          else v
      have hLHS : Across E K (Across E K c) (p + 2) k a x =
          ∑ j : Fin (p + 3), ∑ i : Fin (p + 2), term j i := by
        simp only [Across]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj0 : j = 0
        · subst hj0
          simp only [↓reduceIte, Matrix.mul_sum, Matrix.sum_mul, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ← pow_add]
          by_cases hi0 : i = 0
          · subst hi0
            simp only [↓reduceIte, term, and_self, Function.comp_apply]
            have h00 : ((0 : Fin (p + 3)).succAbove 0) = 1 := by ext; simp
            have h01 : ((0 : Fin (p + 3)).succAbove 1) = 2 := by ext; simp
            rw [h00, h01]
            have hKgl := (hK.2.1 k).2.2 (a 0) (a 1) (a 2) x ⟨⟨hx 0, hx 1⟩, hx 2⟩
            have hEgl := hE.2.2 (a 2) (a 1) (a 0) x ⟨⟨hx 2, hx 1⟩, hx 0⟩
            congr 1
            calc
              (K.obj k).tr (a 0) (a 1) x *
                  ((K.obj k).tr (a 1) (a 2) x * c p k ((a ∘ (0 : Fin (p + 3)).succAbove) ∘ (0 : Fin (p + 2)).succAbove) x *
                    E.tr (a 2) (a 1) x) * E.tr (a 1) (a 0) x
                  = ((K.obj k).tr (a 0) (a 1) x * (K.obj k).tr (a 1) (a 2) x) *
                      c p k (a ∘ (0 : Fin (p + 3)).succAbove ∘ (0 : Fin (p + 2)).succAbove) x *
                      (E.tr (a 2) (a 1) x * E.tr (a 1) (a 0) x) := by
                        simp [Matrix.mul_assoc, Function.comp_assoc]
              _ = (K.obj k).tr (a 0) (a 2) x *
                    c p k (a ∘ (0 : Fin (p + 3)).succAbove ∘ (0 : Fin (p + 2)).succAbove) x *
                    E.tr (a 2) (a 0) x := by rw [hKgl, hEgl]
          · simp only [hi0, ↓reduceIte, term, true_and, ne_eq, not_false_eq_true, Function.comp_assoc]
        · simp only [hj0, ↓reduceIte, Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, ← pow_add]
          by_cases hi0 : i = 0
          · subst hi0
            by_cases hj1 : j = 1
            · subst hj1
              simp only [↓reduceIte, term, one_ne_zero, false_and, and_self, Function.comp_apply]
              have h10 : ((1 : Fin (p + 3)).succAbove 0) = 0 := by ext; simp
              have h11 : ((1 : Fin (p + 3)).succAbove 1) = 2 := by ext; simp
              rw [h10, h11]
              rfl
            · simp only [↓reduceIte, term, hj0, hj1, false_and, ne_eq, not_false_eq_true,
                and_self, Function.comp_apply]
              have hj2 : 2 ≤ j.val := by
                have h0 : j.val ≠ 0 := fun h => hj0 (Fin.ext h)
                have h1 : j.val ≠ 1 := fun h => hj1 (Fin.ext h)
                omega
              have hj0s : j.succAbove 0 = 0 := succAbove_zero_of_ne_zero hj0
              have hj1s : j.succAbove 1 = 1 := by
                ext
                have hlt : 1 < (j : ℕ) := by omega
                simp [succAbove_val, hlt]
              rw [hj0s, hj1s]
              rfl
          · simp only [hi0, ↓reduceIte, term, hj0, false_and, and_false, Function.comp_assoc]
      rw [hLHS, ← Finset.sum_product', Finset.univ_product_univ]
      let P := (Finset.univ : Finset (Fin (p + 3) × Fin (p + 2)))
      let A := P.filter (fun q => (q.1 : ℕ) ≤ (q.2 : ℕ))
      let B := P.filter (fun q => ¬ ((q.1 : ℕ) ≤ (q.2 : ℕ)))
      have hpart : ∑ q ∈ P, term q.1 q.2 = (∑ q ∈ A, term q.1 q.2) + ∑ q ∈ B, term q.1 q.2 := by
        symm
        exact Finset.sum_filter_add_sum_filter_not P _ _
      change ∑ q ∈ P, term q.1 q.2 = 0
      rw [hpart]
      have hbij : ∑ q ∈ B, term q.1 q.2 = ∑ q ∈ A, -term q.1 q.2 := by
        symm
        refine Finset.sum_bij
          (fun q hq => (q.2.succ, ⟨q.1.val, by
            have := (Finset.mem_filter.mp hq).2; omega⟩))
          ?_ ?_ ?_ ?_
        · intro q hq
          have hle := (Finset.mem_filter.mp hq).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩
        · intro q₁ hq₁ q₂ hq₂ heq
          have h1 := congrArg Prod.fst heq
          have h2 : (⟨q₁.1.val, by have := (Finset.mem_filter.mp hq₁).2; omega⟩ : Fin (p + 2)) =
              ⟨q₂.1.val, by have := (Finset.mem_filter.mp hq₂).2; omega⟩ := congrArg Prod.snd heq
          have hq2eq : q₁.2 = q₂.2 := Fin.succ_injective _ h1
          have hq1eq : q₁.1 = q₂.1 := Fin.ext (by simpa using congrArg Fin.val h2)
          exact Prod.ext hq1eq hq2eq
        · intro r hr
          have hgt : (r.2 : ℕ) < (r.1 : ℕ) := by
            have := (Finset.mem_filter.mp hr).2; omega
          let q : Fin (p + 3) × Fin (p + 2) := (r.2.castSucc, ⟨r.1.val - 1, by omega⟩)
          refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [q]; omega⟩, ?_⟩
          apply Prod.ext
          · ext; simp [q]; omega
          · ext; simp [q]
        · intro q hq
          rcases q with ⟨j, i⟩
          have hle : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hq).2
          let j' : Fin (p + 3) := i.succ
          let i' : Fin (p + 2) := ⟨j.val, by omega⟩
          change -term j i = term j' i'
          have hcomp : j.succAbove ∘ i.succAbove = j'.succAbove ∘ i'.succAbove :=
            succAbove_comp_eq j i hle
          have hsign : ((-1 : ℂ) ^ ((j' : ℕ) + (i' : ℕ))) = -((-1 : ℂ) ^ ((j : ℕ) + (i : ℕ))) := by
            have hexp : (j' : ℕ) + (i' : ℕ) = (j : ℕ) + (i : ℕ) + 1 := by
              simp [j', i']; omega
            rw [hexp, pow_succ]
            ring
          dsimp only [term]
          rw [hcomp, hsign, neg_smul]
          congr 1
          by_cases hj0 : j = 0
          · have hi'0 : i' = 0 := Fin.ext (by simp [i', hj0])
            by_cases hi0 : i = 0
            · have hj'1 : j' = 1 := Fin.ext (by simp [j', hi0])
              simp [hj0, hi0, hj'1, hi'0]
            · have hj'0 : j' ≠ 0 := Fin.succ_ne_zero i
              have hj'1 : j' ≠ 1 := by
                intro h
                apply hi0
                ext
                have := congrArg Fin.val h
                simp [j'] at this
                omega
              simp [hj0, hi0, hj'0, hj'1, hi'0]
          · have hi'0 : i' ≠ 0 := fun h => hj0 (Fin.ext (by simpa [i'] using congrArg Fin.val h))
            have hj'0 : j' ≠ 0 := Fin.succ_ne_zero i
            have hi0 : i ≠ 0 := fun h => hj0 (Fin.ext (by
              have hv : (i : ℕ) = 0 := by simpa using congrArg Fin.val h
              have hjv : (j : ℕ) = 0 := by omega
              simpa using hjv))
            simp [hj0, hi0, hj'0, hi'0]
      rw [hbij, Finset.sum_neg_distrib, add_neg_cancel]

private lemma up_up_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Up E K (Up E K c) p k a x = 0 := by
  cases k with
  | zero => simp [Up]
  | succ k =>
    cases k with
    | zero => simp [Up]
    | succ k =>
      simp only [Up, Matrix.mul_smul, smul_smul, ← Matrix.mul_assoc]
      rw [hK.2.2.2.2 k (a 0) x (hx 0), Matrix.zero_mul, smul_zero]

private lemma across_up_add_up_across_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    Across E K (Up E K c) p k a x + Up E K (Across E K c) p k a x = 0 := by
  cases p with
  | zero =>
    cases k <;> simp [Across, Up]
  | succ p =>
    cases k with
    | zero => simp [Across, Up]
    | succ k =>
      simp only [Across, Up, Matrix.mul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j = 0
      · subst hj
        simp only [↓reduceIte, Function.comp_apply]
        have h00 : ((0 : Fin (p + 2)).succAbove 0) = 1 := by ext; simp
        rw [h00, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
        have hcomm := hK.2.2.2.1 k (a 0) (a 1) x ⟨hx 0, hx 1⟩
        have hmat : (K.obj (k + 1)).tr (a 0) (a 1) x *
              (K.d k (a 1) x * c p k (a ∘ (0 : Fin (p + 2)).succAbove) x) * E.tr (a 1) (a 0) x =
            K.d k (a 0) x * ((K.obj k).tr (a 0) (a 1) x *
              c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x) := by
          calc
            _ = ((K.obj (k + 1)).tr (a 0) (a 1) x * K.d k (a 1) x) *
                  c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x := by
                    simp [Matrix.mul_assoc]
            _ = (K.d k (a 0) x * (K.obj k).tr (a 0) (a 1) x) *
                  c p k (a ∘ (0 : Fin (p + 2)).succAbove) x * E.tr (a 1) (a 0) x := by rw [← hcomm]
            _ = _ := by simp [Matrix.mul_assoc]
        rw [hmat, ← add_smul]
        simp only [Fin.val_zero]
        have hsc : ((-1 : ℂ) ^ (0 : ℕ) * (-1 : ℂ) ^ p) + ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (0 : ℕ)) = 0 := by
          rw [pow_zero, pow_succ]; ring
        rw [hsc, zero_smul]
      · simp only [hj, ↓reduceIte, Function.comp_apply, succAbove_zero_of_ne_zero hj,
          Matrix.mul_smul, smul_smul]
        rw [← add_smul]
        have hsc : ((-1 : ℂ) ^ (j : ℕ) * (-1 : ℂ) ^ p) + ((-1 : ℂ) ^ (p + 1) * (-1 : ℂ) ^ (j : ℕ)) = 0 := by
          rw [pow_succ]; ring
        rw [hsc, zero_smul]

private lemma totD_totD_eq_zero {U : Fin l → Set (Coord m)} {E : VBundle m l}
    {K : SequenceData m l} (hE : Glues U E) (hK : Bounded U K)
    (c : Cochains E K) (p k : ℕ) (a : Index l p) {x : Coord m} (hx : x ∈ Meet U a) :
    totD E K (totD E K c) p k a x = 0 := by
  have h1 : Across E K (totD E K c) p k a x =
      Across E K (Across E K c) p k a x + Across E K (Up E K c) p k a x :=
    across_add (Across E K c) (Up E K c) p k a x
  have h2 : Up E K (totD E K c) p k a x =
      Up E K (Across E K c) p k a x + Up E K (Up E K c) p k a x :=
    up_add (Across E K c) (Up E K c) p k a x
  change Across E K (totD E K c) p k a x + Up E K (totD E K c) p k a x = 0
  rw [h1, h2, across_across_eq_zero hE hK c p k a hx, up_up_eq_zero hK c p k a hx, zero_add, add_zero,
    across_up_add_up_across_eq_zero hK c p k a hx]

end CochainComplex

section LongExactSequence

variable {m l : ℕ}

private lemma ses_vanish_right {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    {A B C : VBundle m l}
    (_hA : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) A)
    (hB : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) B)
    (_hC : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) C)
    {f : Fin l → Coord m → Mat B.rk A.rk} {g : Fin l → Coord m → Mat C.rk B.rk}
    (hfReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (f i))
    (hgReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (g i))
    (hfCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      f i x * A.tr i j x = B.tr i j x * f j x)
    (hgCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      g i x * B.tr i j x = C.tr i j x * g j x)
    (hexact : ∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
      Function.Injective (f i x).mulVec ∧
      LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
      Function.Surjective (g i x).mulVec)
    (hZA : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) A K t)
    (hZB : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) B K t) :
    ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) C K t := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨r, s, hrReg, hsReg, hsp⟩ := bundle_ses_splits hX hfReg hgReg hexact
  intro t c hcReg hcZ
  have hcZ' : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD C K c p k a x = 0 := hcZ
  let cB : Cochains B K := mapR g c
  have hcBReg : RegularCochain U B K cB := regularCochain_mapR hgReg hcReg
  have hcBZ : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD B K cB p k a x = 0 := by
    intro p k hpk a x hx
    rw [totD_mapR_comm hgCompat c p k a hx, hcZ' p k hpk a x hx, Matrix.zero_mul]
  obtain ⟨bB, hbBReg, hbBEq⟩ := hZB t cB hcBReg hcBZ
  cases t with
  | zero =>
    refine ⟨zeroC C K, regularCochain_zero C K, fun p k hpk a x hx => ?_⟩
    have hp0 : p = 0 := by omega
    have hk0 : k = 0 := by omega
    subst hp0; subst hk0
    have h1 := hbBEq 0 0 rfl a x hx
    simp only [cB, mapR, Across, Up, zero_add] at h1
    have hmul := congrArg (· * s (a 0) x) h1
    rw [Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.1, Matrix.mul_one, Matrix.zero_mul] at hmul
    simpa [Across, Up] using hmul
  | succ t' =>
    let aA : Cochains A K := mapR f bB
    have haAReg : RegularCochain U A K aA := regularCochain_mapR hfReg hbBReg
    have haAZ : ∀ p k, p + k = t' + 1 → ∀ a, ∀ x ∈ Meet U a, totD A K aA p k a x = 0 := by
      intro p k hpk a x hx
      rw [totD_mapR_comm hfCompat bB p k a hx]
      have h1 : totD B K bB p k a x = cB p k a x := (hbBEq p k hpk a x hx).symm
      rw [h1]
      dsimp only [cB, mapR]
      rw [Matrix.mul_assoc, (hsp (a 0) x (hx 0)).1, Matrix.mul_zero]
    obtain ⟨uA, huAReg, huAEq⟩ := hZA t' aA haAReg haAZ
    let uB : Cochains B K := mapR r uA
    have huBReg : RegularCochain U B K uB := regularCochain_mapR hrReg huAReg
    let b'B : Cochains B K := subC bB (totD B K uB)
    have hb'BReg : RegularCochain U B K b'B :=
      regularCochain_sub hbBReg (regularCochain_totD hB hK huBReg)
    have hb'Bf : ∀ p k, p + k = t' → ∀ a, ∀ x ∈ Meet U a, b'B p k a x * f (a 0) x = 0 := by
      intro p k hpk a x hx
      dsimp only [b'B, subC]
      rw [Matrix.sub_mul, ← totD_mapR_comm hfCompat uB p k a hx]
      have hfuB : ∀ p' k', p' + k' = t' - 1 → ∀ a', ∀ x' ∈ Meet U a',
          mapR f uB p' k' a' x' = uA p' k' a' x' := by
        intro p' k' _ a' x' hx'
        dsimp only [mapR, uB]
        rw [Matrix.mul_assoc, (hsp (a' 0) x' (hx' 0)).2.2.1, Matrix.mul_one]
      have htot : totD A K (mapR f uB) p k a x = totD A K uA p k a x := by
        cases t' with
        | zero =>
          have hp0 : p = 0 := by omega
          have hk0 : k = 0 := by omega
          subst hp0; subst hk0
          simp [totD, Across, Up]
        | succ t'' =>
          exact totD_congr hfuB p k hpk a x hx
      rw [htot]
      have h1 := huAEq p k hpk a x hx
      change bB p k a x * f (a 0) x = totD A K uA p k a x at h1
      rw [h1, sub_self]
    let bC : Cochains C K := mapR s b'B
    have hbCReg : RegularCochain U C K bC := regularCochain_mapR hsReg hb'BReg
    refine ⟨bC, hbCReg, fun p k hpk a x hx => ?_⟩
    have hgbC : ∀ p' k', p' + k' = t' → ∀ a', ∀ x' ∈ Meet U a',
        mapR g bC p' k' a' x' = b'B p' k' a' x' := by
      intro p' k' hpk' a' x' hx'
      dsimp only [mapR, bC]
      rw [Matrix.mul_assoc]
      have h1 := (hsp (a' 0) x' (hx' 0)).2.2.2
      have hsg : s (a' 0) x' * g (a' 0) x' = 1 - f (a' 0) x' * r (a' 0) x' :=
        eq_sub_of_add_eq' h1
      rw [hsg, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hb'Bf p' k' hpk' a' x' hx',
        Matrix.zero_mul, sub_zero]
    have htot_g : totD B K (mapR g bC) p k a x = totD B K b'B p k a x :=
      totD_congr hgbC p k hpk a x hx
    rw [totD_mapR_comm hgCompat bC p k a hx] at htot_g
    have htot_b' : totD B K b'B p k a x = c p k a x * g (a 0) x := by
      rw [totD_sub, totD_totD_eq_zero hB hK uB p k a hx, sub_zero]
      exact (hbBEq p k hpk a x hx).symm
    have heq_g : totD C K bC p k a x * g (a 0) x = c p k a x * g (a 0) x :=
      htot_g.trans htot_b'
    have hmul := congrArg (· * s (a 0) x) heq_g
    rw [Matrix.mul_assoc, Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.1, Matrix.mul_one,
      Matrix.mul_one] at hmul
    exact hmul.symm

private lemma ses_vanish_middle {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    {A C B : VBundle m l}
    (_hA : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) A)
    (hC : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) C)
    (_hB : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) B)
    {f : Fin l → Coord m → Mat C.rk A.rk} {g : Fin l → Coord m → Mat B.rk C.rk}
    (hfReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (f i))
    (hgReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (g i))
    (hfCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      f i x * A.tr i j x = C.tr i j x * f j x)
    (hgCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      g i x * C.tr i j x = B.tr i j x * g j x)
    (hexact : ∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
      Function.Injective (f i x).mulVec ∧
      LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
      Function.Surjective (g i x).mulVec)
    (hZA : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) A K t)
    (hZB : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) B K t) :
    ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) C K t := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨r, s, hrReg, hsReg, hsp⟩ := bundle_ses_splits hX hfReg hgReg hexact
  intro t c hcReg hcZ
  have hcZ' : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD C K c p k a x = 0 := hcZ
  let cA : Cochains A K := mapR f c
  have hcAReg : RegularCochain U A K cA := regularCochain_mapR hfReg hcReg
  have hcAZ : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD A K cA p k a x = 0 := by
    intro p k hpk a x hx
    rw [totD_mapR_comm hfCompat c p k a hx, hcZ' p k hpk a x hx, Matrix.zero_mul]
  obtain ⟨bA, hbAReg, hbAEq⟩ := hZA t cA hcAReg hcAZ
  let bC : Cochains C K := mapR r bA
  have hbCReg : RegularCochain U C K bC := regularCochain_mapR hrReg hbAReg
  let c' : Cochains C K := subC c (totD C K bC)
  have hc'Reg : RegularCochain U C K c' :=
    regularCochain_sub hcReg (regularCochain_totD hC hK hbCReg)
  have hc'f : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a, c' p k a x * f (a 0) x = 0 := by
    intro p k hpk a x hx
    dsimp only [c', subC]
    rw [Matrix.sub_mul, ← totD_mapR_comm hfCompat bC p k a hx]
    have hfbC : ∀ p' k', p' + k' = t - 1 → ∀ a', ∀ x' ∈ Meet U a',
        mapR f bC p' k' a' x' = bA p' k' a' x' := by
      intro p' k' _ a' x' hx'
      dsimp only [mapR, bC]
      rw [Matrix.mul_assoc, (hsp (a' 0) x' (hx' 0)).2.2.1, Matrix.mul_one]
    have htot : totD A K (mapR f bC) p k a x = totD A K bA p k a x := by
      cases t with
      | zero =>
        have hp0 : p = 0 := by omega
        have hk0 : k = 0 := by omega
        subst hp0; subst hk0
        simp [totD, Across, Up]
      | succ t' =>
        exact totD_congr hfbC p k hpk a x hx
    rw [htot]
    have h1 := hbAEq p k hpk a x hx
    change c p k a x * f (a 0) x = totD A K bA p k a x at h1
    rw [h1, sub_self]
  let cB : Cochains B K := mapR s c'
  have hcBReg : RegularCochain U B K cB := regularCochain_mapR hsReg hc'Reg
  have hgcB : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a, mapR g cB p k a x = c' p k a x := by
    intro p k hpk a x hx
    dsimp only [mapR, cB]
    rw [Matrix.mul_assoc]
    have hsg : s (a 0) x * g (a 0) x = 1 - f (a 0) x * r (a 0) x :=
      eq_sub_of_add_eq' (hsp (a 0) x (hx 0)).2.2.2
    rw [hsg, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hc'f p k hpk a x hx,
      Matrix.zero_mul, sub_zero]
  have hcBZ : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD B K cB p k a x = 0 := by
    intro p k hpk a x hx
    have h1 : totD C K (mapR g cB) p k a x = totD C K c' p k a x :=
      totD_congr hgcB p k hpk a x hx
    rw [totD_mapR_comm hgCompat cB p k a hx] at h1
    have h2 : totD C K c' p k a x = 0 := by
      rw [totD_sub, hcZ' p k hpk a x hx, totD_totD_eq_zero hC hK bC p k a hx, sub_self]
    have h3 : totD B K cB p k a x * g (a 0) x = 0 := h1.trans h2
    have hmul := congrArg (· * s (a 0) x) h3
    rw [Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.1, Matrix.mul_one, Matrix.zero_mul] at hmul
    exact hmul
  obtain ⟨bB, hbBReg, hbBEq⟩ := hZB t cB hcBReg hcBZ
  refine ⟨addC bC (mapR g bB), regularCochain_add hbCReg (regularCochain_mapR hgReg hbBReg),
    fun p k hpk a x hx => ?_⟩
  change c p k a x = totD C K (addC bC (mapR g bB)) p k a x
  rw [totD_add, totD_mapR_comm hgCompat bB p k a hx]
  have h1 : totD B K bB p k a x = cB p k a x := (hbBEq p k hpk a x hx).symm
  rw [h1]
  have h2 := hgcB p k hpk a x hx
  change cB p k a x * g (a 0) x = c p k a x - totD C K bC p k a x at h2
  rw [h2, add_sub_cancel]

private lemma ses_vanish_left {X : Set (Coord m)} {u : Fin l → Fin m}
    (hX : SmoothToric X u)
    {K : SequenceData m l} (hK : Bounded (fun i => {x ∈ X | x (u i) ≠ 0}) K)
    {C A B : VBundle m l}
    (_hC : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) C)
    (hA : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) A)
    (_hB : Glues (fun i => {x ∈ X | x (u i) ≠ 0}) B)
    {f : Fin l → Coord m → Mat A.rk C.rk} {g : Fin l → Coord m → Mat B.rk A.rk}
    (hfReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (f i))
    (hgReg : ∀ i, RegMat {x ∈ X | x (u i) ≠ 0} (g i))
    (hfCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      f i x * C.tr i j x = A.tr i j x * f j x)
    (hgCompat : ∀ i j, ∀ x ∈ {x ∈ X | x (u i) ≠ 0} ∩ {x ∈ X | x (u j) ≠ 0},
      g i x * A.tr i j x = B.tr i j x * g j x)
    (hexact : ∀ i, ∀ x ∈ {x ∈ X | x (u i) ≠ 0},
      Function.Injective (f i x).mulVec ∧
      LinearMap.range (f i x).mulVecLin = LinearMap.ker (g i x).mulVecLin ∧
      Function.Surjective (g i x).mulVec)
    (hZA : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) A K t)
    (hZB : ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) B K t) :
    ∀ t, ZeroHom (fun i => {x ∈ X | x (u i) ≠ 0}) C K t := by
  let U := fun i => {x ∈ X | x (u i) ≠ 0}
  obtain ⟨r, s, hrReg, hsReg, hsp⟩ := bundle_ses_splits hX hfReg hgReg hexact
  intro t c hcReg hcZ
  let aC : Cochains A K := mapR r c
  have haCReg : RegularCochain U A K aC := regularCochain_mapR hrReg hcReg
  have hfaC : ∀ p k, p + k = t → ∀ a, ∀ x ∈ Meet U a, mapR f aC p k a x = c p k a x := by
    intro p k _ a x hx
    dsimp only [mapR, aC]
    rw [Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.2.1, Matrix.mul_one]
  have hdaCf : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a,
      totD A K aC p k a x * f (a 0) x = 0 := by
    intro p k hpk a x hx
    rw [← totD_mapR_comm hfCompat aC p k a hx, totD_congr hfaC p k hpk a x hx]
    exact hcZ p k hpk a x hx
  let zB : Cochains B K := mapR s (totD A K aC)
  have hzBReg : RegularCochain U B K zB :=
    regularCochain_mapR hsReg (regularCochain_totD hA hK haCReg)
  have hgzB : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a,
      mapR g zB p k a x = totD A K aC p k a x := by
    intro p k hpk a x hx
    dsimp only [mapR, zB]
    rw [Matrix.mul_assoc]
    have hsg : s (a 0) x * g (a 0) x = 1 - f (a 0) x * r (a 0) x :=
      eq_sub_of_add_eq' (hsp (a 0) x (hx 0)).2.2.2
    rw [hsg, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hdaCf p k hpk a x hx,
      Matrix.zero_mul, sub_zero]
  have hzBZ : ∀ p k, p + k = t + 1 + 1 → ∀ a, ∀ x ∈ Meet U a, totD B K zB p k a x = 0 := by
    intro p k hpk a x hx
    have h1 : totD A K (mapR g zB) p k a x = totD A K (totD A K aC) p k a x :=
      totD_congr hgzB p k hpk a x hx
    rw [totD_mapR_comm hgCompat zB p k a hx, totD_totD_eq_zero hA hK aC p k a hx] at h1
    have hmul := congrArg (· * s (a 0) x) h1
    rw [Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.1, Matrix.mul_one, Matrix.zero_mul] at hmul
    exact hmul
  obtain ⟨wB, hwBReg, hwBEq⟩ := hZB (t + 1) zB hzBReg hzBZ
  let a' : Cochains A K := subC aC (mapR g wB)
  have ha'Reg : RegularCochain U A K a' :=
    regularCochain_sub haCReg (regularCochain_mapR hgReg hwBReg)
  have ha'Z : ∀ p k, p + k = t + 1 → ∀ a, ∀ x ∈ Meet U a, totD A K a' p k a x = 0 := by
    intro p k hpk a x hx
    rw [totD_sub, totD_mapR_comm hgCompat wB p k a hx]
    have h1 : totD B K wB p k a x = zB p k a x := (hwBEq p k hpk a x hx).symm
    rw [h1]
    have h2 := hgzB p k hpk a x hx
    change zB p k a x * g (a 0) x = totD A K aC p k a x at h2
    rw [h2, sub_self]
  obtain ⟨uA, huAReg, huAEq⟩ := hZA t a' ha'Reg ha'Z
  refine ⟨mapR f uA, regularCochain_mapR hfReg huAReg, fun p k hpk a x hx => ?_⟩
  change c p k a x = totD C K (mapR f uA) p k a x
  rw [totD_mapR_comm hfCompat uA p k a hx]
  have h1 : totD A K uA p k a x = a' p k a x := (huAEq p k hpk a x hx).symm
  rw [h1]
  dsimp only [a', subC, mapR, aC]
  rw [Matrix.sub_mul, Matrix.mul_assoc, (hsp (a 0) x (hx 0)).2.2.1, Matrix.mul_one,
    Matrix.mul_assoc, (hsp (a 0) x (hx 0)).1, Matrix.mul_zero, sub_zero]

end LongExactSequence

end OMA.P_mo_396168_R2_H2

theorem OMA.solution : OMA.R_mo_396168_R2.H2 := by
  intro m l X u hX
  dsimp only
  intro K hK A B C hS hZA hZB
  rcases hS with hCAB | hACB | hABC
  · obtain ⟨hC, hA, hB, f, g, hfgReg, hfgCompat, hexact⟩ := hCAB
    exact OMA.P_mo_396168_R2_H2.ses_vanish_left hX hK hC hA hB
      (fun i => (hfgReg i).1) (fun i => (hfgReg i).2)
      (fun i j x hx => (hfgCompat i j x hx).1) (fun i j x hx => (hfgCompat i j x hx).2)
      hexact hZA hZB
  · obtain ⟨hA, hC, hB, f, g, hfgReg, hfgCompat, hexact⟩ := hACB
    exact OMA.P_mo_396168_R2_H2.ses_vanish_middle hX hK hA hC hB
      (fun i => (hfgReg i).1) (fun i => (hfgReg i).2)
      (fun i j x hx => (hfgCompat i j x hx).1) (fun i j x hx => (hfgCompat i j x hx).2)
      hexact hZA hZB
  · obtain ⟨hA, hB, hC, f, g, hfgReg, hfgCompat, hexact⟩ := hABC
    exact OMA.P_mo_396168_R2_H2.ses_vanish_right hX hK hA hB hC
      (fun i => (hfgReg i).1) (fun i => (hfgReg i).2)
      (fun i j x hx => (hfgCompat i j x hx).1) (fun i j x hx => (hfgCompat i j x hx).2)
      hexact hZA hZB
