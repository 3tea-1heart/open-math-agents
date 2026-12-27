import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H3.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R4.H3.R2.H3
-- Credit: @MonMothma1ABY

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H3_R1

/-
Sparse tests for the descent counts.

Write Q(n) for the product of the two counts. On the circle of
radius 2^(-n) about 1, test Q(n) times the norm of L. It suffices
to beat arbitrary constant multiples of 2^(-n) from above and
of 4^n from below, at unrelated points and along unrelated
subsequences. Both one-sided tests are open arithmetic inputs.

The first test already gives a positive count at one nonzero
level. This forces finiteness at level one. For each factor,
the successive multipliers form a decreasing sequence of powers
of two, so the product eventually has a fixed ratio 2^d.

After removing the meromorphic order m, the analytic unit is
bounded above and away from zero uniformly on all small circles.
The product under test is then comparable to (2^(d-m))^n.
The integer d-m cannot be negative by the first test or at least
two by the second. This gives the required adjacent-layer bounds,
including the possible case m = -1.
-/

open Filter Topology

/-- On arbitrarily small circles the scaled product is arbitrarily large. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ C : ℝ, 0 < C → ∃ᶠ n : ℕ in atTop,
      ∃ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n ∧ C < 2 ^ n * (((D n * s n : ℕ) : ℝ) * ‖L z‖)

/-- With a different scaling the product gets arbitrarily close to zero. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∀ c : ℝ, 0 < c → ∃ᶠ n : ℕ in atTop,
      ∃ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n ∧ ((D n * s n : ℕ) : ℝ) * ‖L z‖ < c * 4 ^ n

lemma card_eq_two_pow_of_two_nsmul {G : Type*} [AddCommGroup G] [Finite G]
    (h : ∀ x : G, (2 : ℕ) • x = 0) : ∃ d : ℕ, Nat.card G = 2 ^ d := by
  have hgroup : IsPGroup 2 (Multiplicative G) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    simpa using h x.toAdd
  exact hgroup.exists_card_eq

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2ba958218c85945e8a19307aa663f5479b57b7b2/reductions/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R4.lean#L106-L200 (via LTS Wiki)
lemma quotient_two_pow_growth {A : Type*} [AddCommGroup A]
    (hA : Finite (A ⧸ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range)) :
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) ≠ 0 ∧
      Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ (n + 1)) : A →+ A).range) =
        2 ^ d * Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range) := by
  let R : ℕ → AddSubgroup A := fun n ↦ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range
  have hR1 : R 1 = (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by simp [R]
  have hfin1 : Finite (A ⧸ R 1) := hR1.symm ▸ hA
  have hstep : ∀ n : ℕ, R (n + 1) ≤ R n :=
    fun n ↦ OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2.range_nsmul_pow_succ_le 2 n
  let φ : ∀ n : ℕ, A →+ (↥(R n) ⧸ (R (n + 1)).addSubgroupOf (R n)) :=
    fun n ↦ (QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n))).comp
      (nsmulAddMonoidHom (2 ^ n) : A →+ A).rangeRestrict
  have hsurj : ∀ n : ℕ, Function.Surjective (φ n) := by
    intro n z
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
    obtain ⟨a, ha⟩ := y.2
    exact ⟨a, congrArg (QuotientAddGroup.mk' _) (Subtype.ext ha)⟩
  have hrel : ∀ n : ℕ, (R (n + 1)).relIndex (R n) = Nat.card (A ⧸ (φ n).ker) := fun n ↦
    (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective (φ n) (hsurj n)).toEquiv).symm
  have hker_iff : ∀ (n : ℕ) (a : A), a ∈ (φ n).ker ↔ (2 ^ n : ℕ) • a ∈ R (n + 1) := by
    intro n a
    rw [AddMonoidHom.mem_ker]
    change QuotientAddGroup.mk' ((R (n + 1)).addSubgroupOf (R n)) ⟨(2 ^ n : ℕ) • a, ⟨a, rfl⟩⟩ = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    rfl
  have hR1_le : ∀ n : ℕ, R 1 ≤ (φ n).ker := by
    rintro n _ ⟨b, rfl⟩
    rw [hker_iff]
    refine ⟨b, ?_⟩
    change (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • ((2 ^ 1 : ℕ) • b)
    rw [← mul_smul, ← pow_add]
  have hker_mono : ∀ n : ℕ, (φ n).ker ≤ (φ (n + 1)).ker := by
    intro n a ha
    rw [hker_iff] at ha ⊢
    obtain ⟨b, hb⟩ := ha
    refine ⟨b, ?_⟩
    have hb' : (2 ^ (n + 1) : ℕ) • b = (2 ^ n : ℕ) • a := hb
    calc (2 ^ (n + 2) : ℕ) • b
      _ = (2 : ℕ) • ((2 ^ (n + 1) : ℕ) • b) := by rw [pow_succ', mul_smul]
      _ = (2 : ℕ) • ((2 ^ n : ℕ) • a) := by rw [hb']
      _ = (2 ^ (n + 1) : ℕ) • a := by rw [← mul_smul, ← pow_succ']
  have hqsurj : ∀ {H K : AddSubgroup A} (hHK : H ≤ K),
      ∃ q : (A ⧸ H) →+ (A ⧸ K), Function.Surjective q := by
    intro H K hHK
    refine ⟨QuotientAddGroup.lift H (QuotientAddGroup.mk' K)
      (fun x hx ↦ (QuotientAddGroup.eq_zero_iff x).mpr (hHK hx)), ?_⟩
    intro y
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K y
    exact ⟨QuotientAddGroup.mk' H a, rfl⟩
  have hfinQ : ∀ n : ℕ, Finite (A ⧸ (φ n).ker) := by
    intro n
    obtain ⟨q, hq⟩ := hqsurj (hR1_le n)
    exact @Finite.of_surjective _ _ hfin1 q hq
  let sz : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (φ n).ker)
  have hanti : Antitone sz := antitone_nat_of_succ_le fun n ↦ by
    obtain ⟨q, hq⟩ := hqsurj (hker_mono n)
    exact @Nat.card_le_card_of_surjective _ _ (hfinQ n) q hq
  have hrec : ∀ n : ℕ, Nat.card (A ⧸ R (n + 1)) = sz n * Nat.card (A ⧸ R n) := by
    intro n
    have hm := AddSubgroup.relIndex_mul_index (hstep n)
    rw [hrel n] at hm
    exact hm.symm
  have hpos : ∀ n : ℕ, Nat.card (A ⧸ R n) ≠ 0 := by
    intro n
    induction n with
    | zero =>
      let : Subsingleton (A ⧸ R 0) := ⟨fun x y ↦ by
        obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) x
        obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (R 0) y
        have ha : QuotientAddGroup.mk' (R 0) a = 0 :=
          (QuotientAddGroup.eq_zero_iff a).mpr ⟨a, by simp⟩
        have hb : QuotientAddGroup.mk' (R 0) b = 0 :=
          (QuotientAddGroup.eq_zero_iff b).mpr ⟨b, by simp⟩
        exact ha.trans hb.symm⟩
      simp
    | succ n ih =>
      let : Finite (A ⧸ (φ n).ker) := hfinQ n
      rw [hrec n]
      exact mul_ne_zero Nat.card_pos.ne' ih
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty sz)
  let : Finite (A ⧸ (φ N).ker) := hfinQ N
  have hexp : ∀ q : A ⧸ (φ N).ker, (2 : ℕ) • q = 0 := by
    intro q
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective ((φ N).ker) q
    rw [← map_nsmul]
    refine (QuotientAddGroup.eq_zero_iff _).mpr (hR1_le N ?_)
    exact ⟨a, by simp⟩
  obtain ⟨d, hd⟩ := card_eq_two_pow_of_two_nsmul hexp
  change sz N = 2 ^ d at hd
  refine ⟨d, N, fun n hn ↦ ⟨hpos n, ?_⟩⟩
  have heq : sz n = sz N := le_antisymm (hanti hn) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  change Nat.card (A ⧸ R (n + 1)) = 2 ^ d * Nat.card (A ⧸ R n)
  rw [hrec n, heq, hd]

-- Adapted from @Eloitor, https://github.com/lefttosolve2/open-math-agents/pull/264619
-- Adapted from the layer computation of @ancientastronauttheorist.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/WeierstrassCurve.Affine.NumberField.weakBSD.R1.H2.R3.lean#L350-L443 (via LTS Wiki)
lemma layer_profile {A : Type*} [AddCommGroup A]
    (hfin : Finite {x : A // (2 : ℕ) • x = 0}) :
    let s (n : ℕ) := Nat.card {x : A // (2 ^ n : ℕ) • x = 0}
    ∃ q : ℕ → ℕ, Antitone q ∧ (∀ n, ∃ r : ℕ, q n = 2 ^ r) ∧
      (∀ n, 0 < s n) ∧ ∀ n, s (n + 1) = q n * s n := by
  dsimp only
  let K (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).ker
  let f (n : ℕ) := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp (K (n+1)).subtype
  have hstep (n : ℕ) : K n ≤ K (n+1) := by
    intro x hx
    change 2 ^ n • x = 0 at hx
    change 2 ^ (n+1) • x = 0
    rw [pow_succ', mul_smul, hx, smul_zero]
  have htwo (n : ℕ) (x : (f n).range) : (2 : ℕ) • x.val = 0 := by
    obtain ⟨y, hy⟩ := x.property
    rw [← hy]
    change 2 • (2 ^ n • (y : A)) = 0
    rw [← mul_smul, ← pow_succ']
    exact y.property
  have hfinite (n : ℕ) : Finite (f n).range :=
    Finite.of_injective (fun x : (f n).range => (⟨x.val, htwo n x⟩ : {a : A // (2 : ℕ) • a = 0}))
      (fun _ _ h => Subtype.ext (congrArg (fun y : {a : A // (2 : ℕ) • a = 0} => (y : A)) h))
  have hdown (n : ℕ) : (f (n+1)).range ≤ (f n).range := by
    rintro x ⟨y, rfl⟩
    refine ⟨⟨2 • (y : A), ?_⟩, ?_⟩
    · change (2 ^ (n+1) : ℕ) • (2 • (y : A)) = 0
      rw [← mul_smul, ← pow_succ]
      exact y.property
    · change (2 ^ n : ℕ) • (2 • (y : A)) = (2 ^ (n+1) : ℕ) • (y : A)
      rw [← mul_smul, ← pow_succ]
  let size (n : ℕ) := Nat.card (f n).range
  have hanti : Antitone size := antitone_nat_of_succ_le fun n =>
    Nat.card_le_card_of_injective (Set.inclusion (hdown n)) (Set.inclusion_injective _)
  have hrec (n : ℕ) : Nat.card (K (n+1)) = size n * Nat.card (K n) := by
    have hk : (f n).ker = (K n).addSubgroupOf (K (n+1)) := rfl
    have he := AddSubgroup.addSubgroupOfEquivOfLe (hstep n)
    have hcard : Nat.card (f n).ker = Nat.card (K n) := hk ▸ Nat.card_congr he.toEquiv
    have hh := (f n).ker.card_mul_index
    rw [AddSubgroup.index_ker, hcard, mul_comm] at hh
    exact hh.symm
  have hpos (n : ℕ) : Nat.card (K n) ≠ 0 := by
    induction n with
    | zero =>
      have : Subsingleton (K 0) := ⟨fun x y => by
        have hx := x.property
        have hy := y.property
        change (2 ^ 0 : ℕ) • (x : A) = 0 at hx
        change (2 ^ 0 : ℕ) • (y : A) = 0 at hy
        apply Subtype.ext
        simpa using (hx.trans hy.symm)⟩
      simp
    | succ n ih =>
      rw [hrec]
      exact Nat.mul_ne_zero (Nat.card_pos (α := (f n).range)).ne' ih
  refine ⟨size, hanti, ?_, fun n ↦ Nat.pos_of_ne_zero (hpos n), hrec⟩
  intro n
  have hgroup : IsPGroup 2 (Multiplicative (f n).range) := by
    intro x
    refine ⟨1, ?_⟩
    change (2 ^ 1 : ℕ) • x.toAdd = 0
    apply Subtype.ext
    simpa using htwo n x.toAdd
  obtain ⟨r, hr⟩ := hgroup.exists_card_eq
  change size n = 2 ^ r at hr
  exact ⟨r, hr⟩

lemma finite_two_of_layer {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (h : 0 < Nat.card {x : A // (2 ^ n : ℕ) • x = 0}) :
    Finite {x : A // (2 : ℕ) • x = 0} := by
  have := Nat.finite_of_card_ne_zero h.ne'
  let j : {x : A // (2 : ℕ) • x = 0} → {x : A // (2 ^ n : ℕ) • x = 0} :=
    fun x ↦ ⟨x.val, by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      rw [pow_succ, mul_smul, x.property, smul_zero]⟩
  exact Finite.of_injective j fun _ _ hxy ↦
    Subtype.ext (congrArg (fun y : {x : A // (2 ^ n : ℕ) • x = 0} ↦ y.val) hxy)

lemma finite_quotient_of_layer {A : Type*} [AddCommGroup A] {n : ℕ} (hn : 0 < n)
    (h : 0 < Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range)) :
    Finite (A ⧸ (nsmulAddMonoidHom 2 : A →+ A).range) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hle : (nsmulAddMonoidHom (2 ^ (k+1)) : A →+ A).range ≤
      (nsmulAddMonoidHom 2 : A →+ A).range := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(2 ^ k : ℕ) • x, ?_⟩
    change (2 : ℕ) • ((2 ^ k : ℕ) • x) = (2 ^ (k+1) : ℕ) • x
    rw [pow_succ', mul_smul]
  apply Nat.finite_of_card_ne_zero
  exact ne_zero_of_dvd_ne_zero h.ne' (AddSubgroup.index_dvd_of_le hle)

/-- One nonzero product at positive depth suffices for both eventual recurrences. -/
lemma product_growth (A B : Type*) [AddCommGroup A] [AddCommGroup B] :
    let D : ℕ → ℕ := fun n ↦ Nat.card (A ⧸ (nsmulAddMonoidHom (2 ^ n) : A →+ A).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : B // (2 ^ n : ℕ) • x = 0}
    ∀ k : ℕ, 0 < k → 0 < D k * s k →
    ∃ d N : ℕ, ∀ n : ℕ, N ≤ n →
      0 < D n * s n ∧ D (n+1) * s (n+1) = 2 ^ d * (D n * s n) := by
  intro D s k hk hprod
  have hD : 0 < D k := Nat.pos_of_ne_zero (left_ne_zero_of_mul hprod.ne')
  have hs : 0 < s k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hprod.ne')
  obtain ⟨e, M, hM⟩ := quotient_two_pow_growth (finite_quotient_of_layer hk hD)
  obtain ⟨q, ha, hq, hp, hr⟩ := layer_profile (finite_two_of_layer hk hs)
  obtain ⟨N, hN⟩ := Nat.sInf_mem (Set.range_nonempty q)
  obtain ⟨r, he⟩ := hq N
  refine ⟨e+r, max M N, fun n hn ↦ ?_⟩
  obtain ⟨hd, hh⟩ := hM n (le_of_max_le_left hn)
  have heq : q n = q N :=
    le_antisymm (ha (le_of_max_le_right hn)) (hN ▸ Nat.sInf_le (Set.mem_range_self n))
  refine ⟨Nat.mul_pos (Nat.pos_of_ne_zero hd) (hp n), ?_⟩
  change D (n+1) = 2 ^ e * D n at hh
  have hrec : s (n+1) = q n * s n := hr n
  rw [hh, hrec, heq, he, pow_add, mul_mul_mul_comm (2 ^ e) (D n)]

/-- A punctured neighborhood contains all sufficiently small circles. -/
lemma on_circles {p : ℂ → Prop} (h : ∀ᶠ z in 𝓝[≠] (1 : ℂ), p z) :
    ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n → p z := by
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1)
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
  intro z hz
  apply hh
  refine ⟨Metric.mem_ball.mpr (by rwa [dist_eq_norm, hz]), ?_⟩
  show z ≠ 1
  exact sub_ne_zero.mp (norm_pos_iff.mp (hz.symm ▸ (by positivity : (0 : ℝ) < (1 / 2) ^ n)))

/-- Solve the recurrence starting at its first certified index. -/
lemma normalize_count (Q : ℕ → ℕ) (d N : ℕ) (hq : ∀ n, N ≤ n →
    0 < Q n ∧ Q (n+1) = 2 ^ d * Q n) :
    ∃ c : ℝ, 0 < c ∧ ∀ n, N ≤ n → (Q n : ℝ) = c * ((2 : ℝ) ^ d) ^ n := by
  have hx := (hq N le_rfl).1
  refine ⟨(Q N : ℝ) / ((2 : ℝ) ^ d) ^ N, by positivity, ?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rw [div_mul_cancel₀ _ (by positivity)]
  | succ n hn ih =>
    rw [(hq n hn).2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ih, pow_succ _ n]
    ring

/-- Uniform two-sided control independent of the choice of sample points. -/
lemma normalize_product {L : ℂ → ℂ} {Q : ℕ → ℕ} {d : ℕ} {m : ℤ} {N : ℕ}
    (hq : ∀ n, N ≤ n → 0 < Q n ∧ Q (n+1) = 2 ^ d * Q n)
    (hl : MeromorphicAt L 1) (hm : meromorphicOrderAt L 1 = (m : WithTop ℤ)) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n →
      a * ((2 : ℝ) ^ ((d : ℤ) - m)) ^ n ≤ (Q n : ℝ) * ‖L z‖ ∧
      (Q n : ℝ) * ‖L z‖ ≤ b * ((2 : ℝ) ^ ((d : ℤ) - m)) ^ n := by
  obtain ⟨c, hc, he⟩ := normalize_count Q d N hq
  obtain ⟨g, hg, hg0, hfac⟩ := (meromorphicOrderAt_eq_int_iff hl).mp hm
  have hg' := norm_pos_iff.mpr hg0
  let a := ‖g 1‖ / 2
  let b := ‖g 1‖ + 1
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  have hbds : ∀ᶠ z in 𝓝[≠] (1 : ℂ), ‖g z‖ ∈ Set.Ioo a b := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact hg.continuousAt.norm.tendsto.eventually
      (Ioo_mem_nhds (by unfold a; linarith) (by unfold b; linarith))
  refine ⟨c*a, c*b, by positivity, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop N, on_circles (hfac.and hbds)] with n hn hz
  intro z hzn
  obtain ⟨h1, h2, h3⟩ := hz z hzn
  have hpow : ((1 / 2 : ℝ) ^ n) ^ m = (((2 : ℝ) ^ m)⁻¹) ^ n := by
    rw [one_div, inv_pow, inv_zpow, inv_pow, ← zpow_natCast (2 : ℝ), zpow_comm, zpow_natCast]
  have heq : (Q n : ℝ) * ‖L z‖ =
      c * ‖g z‖ * ((2 : ℝ) ^ ((d : ℤ) - m)) ^ n := by
    rw [he n hn, h1, smul_eq_mul, norm_mul, norm_zpow, hzn, hpow,
      zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, div_eq_mul_inv, mul_pow]
    ring
  rw [heq]
  constructor
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2.le hc.le) (by positivity)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3.le hc.le) (by positivity)

/-- Discreteness of the exponent upgrades sparse tests to eventual bounds. -/
lemma squeeze_order {L : ℂ → ℂ} {Q : ℕ → ℕ} (hl : MeromorphicAt L 1)
    (hrec : ∀ k : ℕ, 0 < k → 0 < Q k → ∃ d N : ℕ, ∀ n, N ≤ n →
      0 < Q n ∧ Q (n+1) = 2 ^ d * Q n)
    (hlo : ∀ C : ℝ, 0 < C → ∃ᶠ n : ℕ in atTop,
      ∃ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n ∧ C < 2 ^ n * ((Q n : ℝ) * ‖L z‖))
    (hup : ∀ c : ℝ, 0 < c → ∃ᶠ n : ℕ in atTop,
      ∃ z : ℂ, ‖z - 1‖ = (1 / 2 : ℝ) ^ n ∧ (Q n : ℝ) * ‖L z‖ < c * 4 ^ n) :
    ∃ m : ℤ, meromorphicOrderAt L 1 = (m : WithTop ℤ) ∧ -1 ≤ m ∧
      ∃ N, ∀ n, N ≤ n → 0 < Q n ∧ 2 ^ m.toNat * Q n ≤ Q (n+1) ∧
        Q (n+1) ≤ 2 ^ (m+1).toNat * Q n := by
  have hfirst := hlo 1 one_pos
  obtain ⟨k, ⟨z, _, ht⟩, hk⟩ := (hfirst.and_eventually (eventually_ge_atTop 1)).exists
  have hpos : 0 < Q k := by
    by_contra! h
    norm_num [Nat.eq_zero_of_le_zero h] at ht
  obtain ⟨d, N, hq⟩ := hrec k hk hpos
  cases hmo : meromorphicOrderAt L 1 with
  | top =>
    obtain ⟨n, ⟨w, hw, H⟩, hh⟩ :=
      (hfirst.and_eventually (on_circles (meromorphicOrderAt_eq_top_iff.mp hmo))).exists
    norm_num [hh w hw] at H
  | coe m =>
    obtain ⟨a, b, ha, hb, hnear⟩ := normalize_product hq hl hmo
    have hmd : m ≤ d := by
      by_contra! h
      obtain ⟨n, ⟨w, hw, H⟩, hh⟩ := ((hlo b hb).and_eventually hnear).exists
      have hbase : (2 : ℝ) ^ ((d : ℤ) - m) ≤ 1 / 2 := by
        calc
          _ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
          _ = _ := by norm_num
      apply H.not_ge
      calc
        _ ≤ 2 ^ n * (b * ((2 : ℝ) ^ ((d : ℤ) - m)) ^ n) :=
          mul_le_mul_of_nonneg_left (hh w hw).2 (by positivity)
        _ ≤ 2 ^ n * (b * (1 / 2 : ℝ) ^ n) := by gcongr
        _ = b := by rw [mul_left_comm, ← mul_pow]; norm_num
    have hdm : (d : ℤ) ≤ m + 1 := by
      by_contra! h
      obtain ⟨n, ⟨w, hw, H⟩, hh⟩ := ((hup a ha).and_eventually hnear).exists
      have hbase : 4 ≤ (2 : ℝ) ^ ((d : ℤ) - m) := by
        calc
          _ = (2 : ℝ) ^ (2 : ℤ) := by norm_num
          _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)
      apply H.not_ge
      calc
        _ ≤ a * ((2 : ℝ) ^ ((d : ℤ) - m)) ^ n := by gcongr
        _ ≤ _ := (hh w hw).1
    refine ⟨m, rfl, by omega, N, fun n hn ↦ ⟨(hq n hn).1, ?_⟩⟩
    rw [(hq n hn).2]
    exact ⟨Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)),
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2.H3 := by
  intro hlo hup K _ _ _ E _ L hL
  exact squeeze_order (Q := fun n ↦
    Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range) *
      Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0})
    (hL.1 1) (product_growth E.Point E.tateShafarevich) (hlo K E L hL) (hup K E L hL)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R4_H3_R2_H3_R1
