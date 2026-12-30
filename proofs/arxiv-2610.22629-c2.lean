import OMAStatements.S_arxiv_2610_22629_c2

namespace OMA.P_arxiv_2610_22629_c2

open OMA.S_arxiv_2610_22629_c2

section Graded

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

theorem two_cancel [CharZero K] {x y : A} (h : 2 * x = 2 * y) : x = y := by
  have h2 : (2 : K) • x = (2 : K) • y := by
    rw [two_smul, two_smul, ← two_mul, ← two_mul, h]
  exact smul_right_injective A (two_ne_zero (α := K)) h2

/-- The odd formula needs only a unit in degree zero and closure under products. -/
theorem odd_formula [CharZero K] {𝒜 : ℤ → Submodule K A} (h1 : (1 : A) ∈ 𝒜 0)
    (hmul : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b))
    {k : ℤ} (hk : Odd k) {B : A →ₗ[K] A →ₗ[K] A} (hB : IsTransposedBracket 𝒜 k B)
    (a b : ℤ) (x y : A) (hx : x ∈ 𝒜 a) (hy : y ∈ 𝒜 b) :
    B x y = b.negOnePow • (x * y * B 1 1) := by
  have key : ∀ (b : ℤ) (y : A), y ∈ 𝒜 b → B 1 y = b.negOnePow • (y * B 1 1) := by
    intro b y hy
    have e1 := hB.transposed 0 0 b 1 1 y h1 h1 hy
    have e2 := hB.skew b 0 y 1 hy h1
    rw [mul_one] at e1
    apply two_cancel (K := K)
    rcases Int.even_or_odd b with hb | hb
    · rw [Int.negOnePow_even _ (hb.mul_right _)] at e1
      rw [Int.negOnePow_odd _ ((hb.add_odd hk).mul (by simpa using hk))] at e2
      rw [Int.negOnePow_even _ hb]
      simp only [Units.neg_smul, one_smul, neg_neg] at *
      rw [e1, e2, two_mul]
    · rw [Int.negOnePow_odd _ (hb.mul (by simpa using hk))] at e1
      rw [Int.negOnePow_even _ ((hb.add_odd hk).mul_right _)] at e2
      rw [Int.negOnePow_odd _ hb]
      simp only [Units.neg_smul, one_smul, mul_neg] at *
      rw [e1, e2, two_mul]; abel
  have e1 := hB.transposed 0 b a 1 y x h1 hy hx
  rw [mul_one, key b y hy, key (a + b) (x * y) (hmul _ _ _ _ hx hy)] at e1
  rcases Int.even_or_odd b with hb | hb <;> rcases Int.even_or_odd a with ha | ha
  · rw [Int.negOnePow_even _ (ha.mul_right _), Int.negOnePow_even _ hb,
      Int.negOnePow_even _ (ha.add hb)] at e1
    rw [Int.negOnePow_even _ hb]
    simp only [one_smul, ← mul_assoc] at *
    rw [mul_assoc, mul_assoc, ← mul_assoc x, two_mul] at e1
    exact (add_right_cancel e1).symm
  · rw [Int.negOnePow_odd _ (ha.mul (by simpa using hk)), Int.negOnePow_even _ hb,
      Int.negOnePow_odd _ (ha.add_even hb)] at e1
    rw [Int.negOnePow_even _ hb]
    simp only [one_smul, Units.neg_smul, neg_neg] at *
    rw [← mul_assoc x, two_mul] at e1
    exact (add_right_cancel e1).symm
  · rw [Int.negOnePow_even _ (ha.mul_right _), Int.negOnePow_odd _ hb,
      Int.negOnePow_odd _ (ha.add_odd hb)] at e1
    rw [Int.negOnePow_odd _ hb]
    simp only [one_smul, Units.neg_smul, mul_neg] at *
    rw [← mul_assoc x, two_mul, neg_add] at e1
    exact (add_right_cancel e1).symm
  · rw [Int.negOnePow_odd _ (ha.mul (by simpa using hk)), Int.negOnePow_odd _ hb,
      Int.negOnePow_even _ (ha.add_odd hb)] at e1
    rw [Int.negOnePow_odd _ hb]
    simp only [one_smul, Units.neg_smul, mul_neg] at *
    rw [← mul_assoc x, two_mul, neg_add] at e1
    exact (add_right_cancel e1).symm

theorem zero_transposed (𝒜 : ℤ → Submodule K A) (k : ℤ) :
    IsTransposedBracket 𝒜 k (0 : A →ₗ[K] A →ₗ[K] A) where
  degree := by intros; simp
  skew := by intros; simp
  jacobi := by intros; simp
  transposed := by intros; simp

variable {𝒜 : ℤ → Submodule K A} [GradedAlgebra 𝒜]

theorem hom_ext₁ {M : Type*} [AddCommGroup M] [Module K M] {f g : A →ₗ[K] M}
    (h : ∀ a x, x ∈ 𝒜 a → f x = g x) : f = g := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m => exact h _ _ m.2
  | add x y hx hy => rw [map_add, map_add, hx, hy]

theorem hom_ext₂ {B C : A →ₗ[K] A →ₗ[K] A}
    (h : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → B x y = C x y) : B = C :=
  hom_ext₁ (𝒜 := 𝒜) fun a x hx => hom_ext₁ (𝒜 := 𝒜) fun b y hy => h a b x y hx hy

/-- The parity involution. -/
noncomputable def par (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜] : A →ₗ[K] A :=
  (DirectSum.toModule K ℤ A fun i => ((i.negOnePow : ℤˣ) : ℤ) • (𝒜 i).subtype) ∘ₗ
    (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap

theorem par_apply {b : ℤ} {y : A} (hy : y ∈ 𝒜 b) : par 𝒜 y = b.negOnePow • y := by
  simp only [par, LinearMap.comp_apply, LinearEquiv.coe_coe,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem 𝒜 hy]
  erw [DirectSum.toModule_lof]
  rfl

/-- The bracket `(-1)^|y| (x y) θ`. -/
noncomputable def oddBr (𝒜 : ℤ → Submodule K A) [GradedAlgebra 𝒜] (θ : A) : A →ₗ[K] A →ₗ[K] A :=
  LinearMap.mk₂ K (fun x y => x * par 𝒜 y * θ) (by intros; simp [add_mul])
    (by intros; simp) (by intros; simp [mul_add, add_mul]) (by intros; simp)

theorem oddBr_apply (θ x : A) {b : ℤ} {y : A} (hy : y ∈ 𝒜 b) :
    oddBr 𝒜 θ x y = b.negOnePow • (x * y * θ) := by
  simp only [oddBr, LinearMap.mk₂_apply, par_apply hy, mul_smul_comm, smul_mul_assoc]

theorem units_smul_mem {p : Submodule K A} (u : ℤˣ) {x : A} (hx : x ∈ p) : u • x ∈ p := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simpa using hx
  · simpa using hx

theorem oddBr_transposed [CharZero K] (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Odd k) {θ : A}
    (hθ : θ ∈ 𝒜 k) : IsTransposedBracket 𝒜 k (oddBr 𝒜 θ) := by
  have hm : ∀ {a b : ℤ} {x y : A}, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
    fun hx hy => SetLike.mul_mem_graded hx hy
  have hθ2 : θ * θ = 0 := by
    have h := hc k k θ θ hθ hθ
    rw [Int.negOnePow_odd _ (hk.mul hk), Units.neg_smul, one_smul] at h
    apply two_cancel (K := K)
    rw [mul_zero, two_mul]
    nth_rewrite 1 [h]
    exact neg_add_cancel _
  have hdeg : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → oddBr 𝒜 θ x y ∈ 𝒜 (a + b + k) := by
    intro a b x y hx hy
    rw [oddBr_apply θ x hy]
    exact units_smul_mem _ (hm (hm hx hy) hθ)
  have hz : ∀ (c : ℤ) (w z : A), z ∈ 𝒜 c → w * θ * z * θ = 0 := by
    intro c w z hz
    rw [mul_assoc w, hc k c θ z hθ hz]
    simp only [mul_smul_comm, smul_mul_assoc, mul_assoc, hθ2, mul_zero, smul_zero]
  have hz' : ∀ (w z : A), w * (z * θ) * θ = 0 := by
    intro w z
    simp only [mul_assoc, hθ2, mul_zero]
  refine ⟨⟨hdeg, ?_, ?_⟩, ?_⟩
  · intro a b x y hx hy
    rw [oddBr_apply θ x hy, oddBr_apply θ y hx, hc a b x y hx hy]
    rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd b with hb | hb
    · rw [Int.negOnePow_even _ ha, Int.negOnePow_even _ hb, Int.negOnePow_even _ (ha.mul_right _),
        Int.negOnePow_odd _ ((ha.add_odd hk).mul (hb.add_odd hk))]
      simp
    · rw [Int.negOnePow_even _ ha, Int.negOnePow_odd _ hb, Int.negOnePow_even _ (ha.mul_right _),
        Int.negOnePow_even _ ((hb.add_odd hk).mul_left _)]
      simp
    · rw [Int.negOnePow_odd _ ha, Int.negOnePow_even _ hb, Int.negOnePow_even _ (hb.mul_left _),
        Int.negOnePow_even _ ((ha.add_odd hk).mul_right _)]
      simp
    · rw [Int.negOnePow_odd _ ha, Int.negOnePow_odd _ hb, Int.negOnePow_odd _ (ha.mul hb),
        Int.negOnePow_even _ ((ha.add_odd hk).mul_right _)]
      simp
  · intro a b c x y z hx hy hz1
    rw [oddBr_apply θ x (hdeg _ _ _ _ hy hz1), oddBr_apply θ (oddBr 𝒜 θ x y) hz1,
      oddBr_apply θ y (hdeg _ _ _ _ hx hz1), oddBr_apply θ y hz1, oddBr_apply θ x hz1,
      oddBr_apply θ x hy]
    simp only [mul_smul_comm, smul_mul_assoc, hz', hz _ _ _ hz1, smul_zero, add_zero]
  · intro a b c x y z hx hy hz1
    have sg : (c * (a + k)).negOnePow = (a * c).negOnePow * c.negOnePow := by
      rw [mul_add, Int.negOnePow_add, mul_comm c a]
      congr 1
      rw [Int.negOnePow_eq_iff, show c * k - c = c * (k - 1) by ring]
      exact (hk.sub_odd odd_one).mul_left _
    rw [oddBr_apply θ x hy, oddBr_apply θ _ hy, oddBr_apply θ x (hm hz1 hy), ← mul_assoc x z y,
      hc a c x z hx hz1, sg, Int.negOnePow_add]
    rcases Int.units_eq_one_or (a * c).negOnePow with h | h <;>
    rcases Int.units_eq_one_or c.negOnePow with h' | h' <;>
    rcases Int.units_eq_one_or b.negOnePow with h'' | h'' <;> rw [h, h', h''] <;>
      simp only [mul_one, one_mul, mul_neg, neg_mul, neg_neg, Units.neg_smul, one_smul,
        smul_neg, smul_mul_assoc, two_mul, mul_assoc, neg_add]

theorem deriv_all {k : ℤ} (hk : Even k) {D : A →ₗ[K] A} (hD : IsGradedDerivation 𝒜 k D)
    (x y : A) : D (x * y) = D x * y + x * D y := by
  have h : (LinearMap.mul K A).compr₂ D
      = (LinearMap.mul K A).comp D + (LinearMap.mul K A).compl₂ D := by
    refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
    have := hD.leibniz a b x y hx hy
    rw [Int.negOnePow_even _ (hk.mul_right _), one_smul] at this
    simpa using this
  simpa using LinearMap.congr_fun₂ h x y

/-- The graded Wronskian. -/
noncomputable def evenBr (D : A →ₗ[K] A) : A →ₗ[K] A →ₗ[K] A :=
  (LinearMap.mul K A).compl₂ D - (LinearMap.mul K A).comp D

theorem evenBr_apply (D : A →ₗ[K] A) (x y : A) : evenBr D x y = x * D y - D x * y := by
  simp [evenBr]

theorem evenBr_transposed (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Even k) {D : A →ₗ[K] A}
    (hD : IsGradedDerivation 𝒜 k D) : IsTransposedBracket 𝒜 k (evenBr D) := by
  have hl := deriv_all hk hD
  have hm : ∀ {a b : ℤ} {x y : A}, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
    fun hx hy => SetLike.mul_mem_graded hx hy
  -- swapping two factors whose degrees have the parities of `a` and `b`
  have sw : ∀ (a b : ℤ) (i j : ℤ) (u v : A), Even i → Even j → u ∈ 𝒜 (a + i) → v ∈ 𝒜 (b + j) →
      v * u = (a * b).negOnePow • (u * v) := by
    intro a b i j u v hi hj hu hv
    rw [hc _ _ v u hv hu]
    congr 1
    rw [Int.negOnePow_eq_iff]
    have : (b + j) * (a + i) - a * b = b * i + j * (a + i) := by ring
    rw [this]
    exact (hi.mul_left _).add (hj.mul_right _)
  have sg : ∀ a b : ℤ, ((a + k) * (b + k)).negOnePow = (a * b).negOnePow := by
    intro a b
    rw [Int.negOnePow_eq_iff]
    have : (a + k) * (b + k) - a * b = a * k + k * (b + k) := by ring
    rw [this]
    exact (hk.mul_left _).add (hk.mul_right _)
  have h0 : Even (0 : ℤ) := Even.zero
  have dg := hD.degree
  have dg0 : ∀ {a : ℤ} {x : A}, x ∈ 𝒜 a → x ∈ 𝒜 (a + 0) := by
    intro a x hx; simpa using hx
  have dg2 : ∀ {a : ℤ} {x : A}, x ∈ 𝒜 a → D (D x) ∈ 𝒜 (a + (k + k)) := by
    intro a x hx; rw [← add_assoc]; exact dg _ _ (dg _ _ hx)
  have hkk : Even (k + k) := hk.add hk
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b x y hx hy
    rw [evenBr_apply]
    refine sub_mem ?_ ?_
    · have := hm hx (dg _ _ hy); rwa [← add_assoc] at this
    · have := hm (dg _ _ hx) hy
      rwa [show a + k + b = a + b + k by ring] at this
  · intro a b x y hx hy
    have e1 := sw a b k 0 (D x) y hk h0 (dg _ _ hx) (dg0 hy)
    have e2 := sw a b 0 k x (D y) h0 hk (dg0 hx) (dg _ _ hy)
    rw [sg, evenBr_apply, evenBr_apply, e1, e2]
    rcases Int.units_eq_one_or (a * b).negOnePow with h | h <;> rw [h] <;>
      simp only [Units.neg_smul, one_smul] <;> abel
  · intro a b c x y z hx hy hz
    have e1 := sw a b 0 0 x y h0 h0 (dg0 hx) (dg0 hy)
    have e2 := sw a b (k + k) 0 (D (D x)) y hkk h0 (dg2 hx) (dg0 hy)
    have e3 := sw a b 0 k x (D y) h0 hk (dg0 hx) (dg _ _ hy)
    have e4 := sw a b k k (D x) (D y) hk hk (dg _ _ hx) (dg _ _ hy)
    rw [sg]
    simp only [evenBr_apply, map_sub, LinearMap.sub_apply, hl, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc]
    rw [e1, e2, e3, e4]
    rcases Int.units_eq_one_or (a * b).negOnePow with h | h <;> rw [h] <;>
      simp only [Units.neg_smul, one_smul, neg_mul] <;> abel
  · intro a b c x y z hx hy hz
    have e1 := sw c a 0 0 z x h0 h0 (dg0 hz) (dg0 hx)
    have e2 := sw c a k 0 (D z) x hk h0 (dg _ _ hz) (dg0 hx)
    have e3 := sw c a 0 k z (D x) h0 hk (dg0 hz) (dg _ _ hx)
    have sg' : (c * (a + k)).negOnePow = (c * a).negOnePow := by
      rw [Int.negOnePow_eq_iff, show c * (a + k) - c * a = c * k by ring]
      exact hk.mul_left _
    rw [sg']
    simp only [evenBr_apply, hl, mul_sub, sub_mul, mul_add, add_mul, ← mul_assoc]
    rw [e1, e2, e3]
    rcases Int.units_eq_one_or (c * a).negOnePow with h | h <;> rw [h] <;>
      simp only [Units.neg_smul, one_smul, neg_mul] <;> noncomm_ring

theorem even_core [CharZero K] (hc : IsGradedCommutative 𝒜) {k : ℤ} (hk : Even k)
    {B : A →ₗ[K] A →ₗ[K] A} (hB : IsTransposedBracket 𝒜 k B) :
    IsGradedDerivation 𝒜 k (B 1) ∧ ∀ x y : A, B x y = x * B 1 y - B 1 x * y := by
  have h1 : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
  have hdeg : ∀ (a : ℤ) (x : A), x ∈ 𝒜 a → B 1 x ∈ 𝒜 (a + k) := by
    intro a x hx
    simpa using hB.degree 0 a 1 x h1 hx
  have f : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → B x y = 2 * (x * B 1 y) - B 1 (x * y) := by
    intro a b x y hx hy
    have e := hB.transposed 0 b a 1 y x h1 hy hx
    rw [mul_one, Int.negOnePow_even _ ((show Even (0 + k) by simpa using hk).mul_left _), one_smul] at e
    rw [e]; abel
  have L : ∀ (a b : ℤ) (x y : A), x ∈ 𝒜 a → y ∈ 𝒜 b → B 1 (x * y) = B 1 x * y + x * B 1 y := by
    intro a b x y hx hy
    have sg : ((a + k) * (b + k)).negOnePow = (a * b).negOnePow := by
      rw [Int.negOnePow_eq_iff, show (a + k) * (b + k) - a * b = a * k + k * (b + k) by ring]
      exact (hk.mul_left _).add (hk.mul_right _)
    have sg' : ((a + k) * b).negOnePow = (a * b).negOnePow := by
      rw [Int.negOnePow_eq_iff, show (a + k) * b - a * b = k * b by ring]
      exact hk.mul_right _
    have e := hB.skew a b x y hx hy
    have c1 := hc a b x y hx hy
    have c2 := hc (a + k) b (B 1 x) y (hdeg _ _ hx) hy
    rw [f a b x y hx hy, f b a y x hy hx, sg] at e
    rw [sg'] at c2
    apply two_cancel (K := K)
    rcases Int.units_eq_one_or (a * b).negOnePow with h | h <;> rw [h] at e c1 c2 <;>
      simp only [Units.neg_smul, one_smul, neg_neg] at e c1 c2
    · rw [← c1] at e
      rw [c2, mul_add, two_mul (B 1 (x * y)), sub_eq_iff_eq_add.mp e]
      abel
    · have c1' : y * x = -(x * y) := by rw [c1, neg_neg]
      rw [c1', map_neg] at e
      rw [c2, mul_add, two_mul (B 1 (x * y)), sub_eq_iff_eq_add.mp e]
      noncomm_ring
  have hD : IsGradedDerivation 𝒜 k (B 1) := by
    refine ⟨hdeg, fun a b x y hx hy => ?_⟩
    rw [Int.negOnePow_even _ (hk.mul_right _), one_smul]
    exact L a b x y hx hy
  refine ⟨hD, fun x y => ?_⟩
  have : B = evenBr (B 1) := by
    refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
    rw [f a b x y hx hy, L a b x y hx hy, evenBr_apply]
    noncomm_ring
  conv_lhs => rw [this]
  exact evenBr_apply _ _ _

end Graded

section LR

variable {K A L : Type*} [Field K] [CommRing A] [Algebra K A] [LieRing L] [LieAlgebra K L]
  [Module A L] [LieRingModule L A] [LieRinehartRing A L] [LieRinehartAlgebra K A L]

theorem ext_one : (1 : ExteriorAlgebra A L) ∈ exteriorGrading K A L 0 :=
  SetLike.one_mem_graded (fun i : ℕ ↦ ⋀[A]^i L)

theorem ext_alg (a : A) : algebraMap A (ExteriorAlgebra A L) a ∈ exteriorGrading K A L 0 :=
  SetLike.algebraMap_mem_graded (fun i : ℕ ↦ ⋀[A]^i L) a

theorem ext_iota (X : L) : ExteriorAlgebra.ι A X ∈ exteriorGrading K A L 1 := by
  change ExteriorAlgebra.ι A X ∈ ⋀[A]^1 L
  simp only [ExteriorAlgebra.exteriorPower, pow_one]
  exact LinearMap.mem_range_self _ _

theorem ext_nat {n : ℕ} {x : ExteriorAlgebra A L} :
    x ∈ exteriorGrading K A L (n : ℤ) ↔ x ∈ ⋀[A]^n L := Iff.rfl

theorem ext_neg {n : ℤ} (hn : n < 0) {x : ExteriorAlgebra A L}
    (hx : x ∈ exteriorGrading K A L n) : x = 0 := by
  obtain ⟨m, rfl⟩ := Int.eq_negSucc_of_lt_zero hn
  exact hx

theorem ext_mul (a b : ℤ) (x y : ExteriorAlgebra A L) (hx : x ∈ exteriorGrading K A L a)
    (hy : y ∈ exteriorGrading K A L b) : x * y ∈ exteriorGrading K A L (a + b) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [ext_neg ha hx, zero_mul]; exact zero_mem _
  rcases lt_or_ge b 0 with hb | hb
  · rw [ext_neg hb hy, mul_zero]; exact zero_mem _
  lift a to ℕ using ha
  lift b to ℕ using hb
  rw [← Nat.cast_add]
  exact SetLike.mul_mem_graded (A := fun i : ℕ ↦ ⋀[A]^i L) hx hy

theorem ext_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (h : ∀ (m n : ℕ) x y, x ∈ ⋀[A]^m L → y ∈ ⋀[A]^n L → B x y = 0) : B = 0 := by
  ext x y
  induction x using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[A]^i L) with
  | zero => simp
  | add x x' hx hx' => rw [map_add, LinearMap.add_apply, hx, hx']; simp
  | homogeneous x =>
    induction y using DirectSum.Decomposition.inductionOn (fun i : ℕ ↦ ⋀[A]^i L) with
    | zero => simp
    | add y y' hy hy' => rw [map_add, hy, hy']; simp
    | homogeneous y => exact h _ _ _ _ x.2 y.2

theorem ext_transposed [CharZero K]
    (B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L) :
    IsTransposedBracket (exteriorGrading K A L) (-1) B ↔ B = 0 := by
  constructor
  · intro hB
    have h0 : B 1 1 = 0 :=
      ext_neg (K := K) (by norm_num) (hB.degree 0 0 1 1 ext_one ext_one)
    refine ext_zero fun m n x y hx hy => ?_
    rw [odd_formula ext_one ext_mul (by decide) hB m n x y hx hy, h0]
    simp
  · rintro rfl
    exact zero_transposed _ _

theorem gen_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (hB : IsGerstenhaberBracket (exteriorGrading K A L) B) {a : ℤ} {x : ExteriorAlgebra A L}
    (hx : x ∈ exteriorGrading K A L a) (h0 : ∀ r : A, B x (algebraMap A _ r) = 0)
    (h1 : ∀ Y : L, B x (ExteriorAlgebra.ι A Y) = 0) (n : ℕ) (y : ExteriorAlgebra A L)
    (hy : y ∈ ⋀[A]^n L) : B x y = 0 := by
  induction hy using Submodule.pow_induction_on_left' with
  | algebraMap r => exact h0 r
  | add y z i hy hz ihy ihz => rw [map_add, ihy, ihz, add_zero]
  | mem_mul m hm i y hy ih =>
    obtain ⟨Y, rfl⟩ := hm
    rw [hB.leibniz a 1 i x _ y hx (ext_iota Y) hy, h1, ih]
    simp

theorem sr_zero {B : ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L →ₗ[K] ExteriorAlgebra A L}
    (hB : IsSchoutenRinehartBracket K A L B) (h0 : ∀ (X : L) (a : A), ⁅X, a⁆ = 0)
    (h1 : ∀ X Y : L, ⁅X, Y⁆ = 0) : B = 0 := by
  have hG := hB.toIsGerstenhaberBracket
  have ia : ∀ (X : L) (a : A), B (ExteriorAlgebra.ι A X) (algebraMap A _ a) = 0 := by
    intro X a; rw [hB.anchor, h0, map_zero]
  have ii : ∀ X Y : L, B (ExteriorAlgebra.ι A X) (ExteriorAlgebra.ι A Y) = 0 := by
    intro X Y; rw [hB.bracket, h1, map_zero]
  have ai : ∀ (a : A) (X : L), B (algebraMap A _ a) (ExteriorAlgebra.ι A X) = 0 := by
    intro a X
    rw [hB.skew 0 1 _ _ (ext_alg a) (ext_iota X), ia, smul_zero, neg_zero]
  have aa : ∀ a b : A, B (algebraMap A _ a) (algebraMap A _ b) = 0 := by
    intro a b
    exact ext_neg (K := K) (by norm_num) (hB.degree 0 0 _ _ (ext_alg a) (ext_alg b))
  refine ext_zero fun m n x y hx hy => ?_
  refine gen_zero hG (a := m) hx (fun r => ?_) (fun Y => ?_) n y hy
  · rw [hB.skew m 0 _ _ hx (ext_alg r), gen_zero hG (ext_alg r) (aa r) (ai r) m x hx, smul_zero,
      neg_zero]
  · rw [hB.skew m 1 _ _ hx (ext_iota Y), gen_zero hG (ext_iota Y) (ia Y) (ii Y) m x hx, smul_zero,
      neg_zero]

end LR

end OMA.P_arxiv_2610_22629_c2

open OMA.S_arxiv_2610_22629_c2 OMA.P_arxiv_2610_22629_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22629_c2.main := by
  refine ⟨?_, ?_⟩
  · intro K A _ _ _ _ 𝒜 _ hc k
    have h1 : (1 : A) ∈ 𝒜 0 := SetLike.one_mem_graded 𝒜
    have hm : ∀ a b x y, x ∈ 𝒜 a → y ∈ 𝒜 b → x * y ∈ 𝒜 (a + b) :=
      fun a b x y hx hy => SetLike.mul_mem_graded hx hy
    refine ⟨fun hk => ⟨⟨?_, ?_, ?_⟩, fun B hB => (even_core hc hk hB).2⟩,
      fun hk => ⟨⟨?_, ?_, ?_⟩, fun B hB => odd_formula h1 hm hk hB⟩, fun hk hk0 hA B => ⟨?_, ?_⟩⟩
    · exact fun B hB => (even_core hc hk hB).1
    · intro B hB C hC h
      ext x y
      have h' : B 1 = C 1 := h
      rw [(even_core hc hk hB).2, (even_core hc hk hC).2, h']
    · intro D hD
      refine ⟨evenBr D, evenBr_transposed hc hk hD, ?_⟩
      have d1 : D 1 = 0 := by simpa using deriv_all hk hD 1 1
      ext x
      change evenBr D 1 x = D x
      rw [evenBr_apply, d1, one_mul, zero_mul, sub_zero]
    · intro B hB
      have := hB.degree 0 0 1 1 h1 h1
      simpa using this
    · intro B hB C hC h
      have h' : B 1 1 = C 1 1 := h
      refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
      rw [odd_formula h1 hm hk hB a b x y hx hy, odd_formula h1 hm hk hC a b x y hx hy, h']
    · intro θ hθ
      refine ⟨oddBr 𝒜 θ, oddBr_transposed hc hk hθ, ?_⟩
      change oddBr 𝒜 θ 1 1 = θ
      rw [oddBr_apply θ 1 h1]
      simp
    · intro hB
      have h0 : B 1 1 = 0 := by
        have := hB.degree 0 0 1 1 h1 h1
        rw [hA _ (by simpa using hk0)] at this
        exact this
      refine hom_ext₂ (𝒜 := 𝒜) fun a b x y hx hy => ?_
      rw [odd_formula h1 hm hk hB a b x y hx hy, h0]
      simp
    · rintro rfl
      exact zero_transposed _ _
  · intro K A L _ _ _ _ _ _ _ _ _ _ B
    refine ⟨ext_transposed B, fun hB => (ext_transposed B).trans ⟨?_, fun h => sr_zero hB h.1 h.2⟩⟩
    rintro rfl
    refine ⟨fun X a => ?_, fun X Y => ?_⟩
    · have := hB.anchor X a
      simpa using this.symm
    · have := hB.bracket X Y
      simpa using this.symm
