import OMAReductions.R_Erdos1062_erdos_1062_parts_ii_R3

-- Proof of Erdos1062.erdos_1062.parts.ii.R3.H1
-- Credit: @ywb10150011

/-
# Existence of the Limiting Density in Erdős Problem 1062

We prove `OMA.R_Erdos1062_erdos_1062_parts_ii_R3.H1`: the extremal density
`f(n) / n` of fork-free subsets of `{1, …, n}` converges as `n → ∞`.

Method (Lebensold's `K`-smooth / `K`-rough decomposition):
1. For any cutoff `K ≥ 1`, truncating `[1, n]` to `(⌊n/K⌋, n]` changes the maximum fork-free
   size by at most `n / K`.
2. On `(⌊n/K⌋, n]`, any divisibility `a ∣ b` has quotient `b / a < K`, which is `K`-smooth.
   Factoring every `x ≥ 1` uniquely as `x = s * u` where `s` is `K`-smooth and `u` is `K`-rough
   (coprime to `Q_K = ∏_{p < K} p`), distinct `K`-rough parts `u` have no divisibility edges
   between them, giving the exact component sum
   `f_K(n) = ∑_{1 ≤ u ≤ n, Coprime u Q_K} g_K(n / u)`.
3. For a second cutoff `M = K * M₀`, the tail `u ≤ n / M` is bounded by `n` times the tail of
   the convergent reciprocal sum of `K`-smooth integers `∑_{s smooth, s > M₀} 1/s → 0`.
   On the body `n / M < u ≤ n`, `g_K(n / u)` is constant on each open unit interval `(a, a + 1)`,
   and the density of `K`-rough integers in each interval `(n / (a + 1), n / a)` converges to
   `(φ(Q_K) / Q_K) * (1/a - 1/(a+1))`.
4. Combining the truncation, tail, and body convergence shows `n ↦ (f n : ℝ) / n` is a
   `CauchySeq` in `ℝ`, hence converges.
-/

/-
# Existence of the Limiting Density in Erdős Problem 1062

We prove `OMA.R_Erdos1062_erdos_1062_parts_ii_R3.H1`: the extremal density
`f(n) / n` of fork-free subsets of `{1, …, n}` converges as `n → ∞`.
-/

open Filter Topology Erdos1062 Finset
open scoped BigOperators

namespace OMA.P_Erdos1062_erdos_1062_parts_ii_R3_H1

-- ============================================================================
-- Section 1: K-smooth and K-rough factorization
-- ============================================================================

private def primesBelow (K : ℕ) : Finset ℕ :=
  (Finset.range K).filter Nat.Prime

private def primorial (K : ℕ) : ℕ :=
  ∏ p ∈ primesBelow K, p

private lemma primorial_pos (K : ℕ) : 0 < primorial K := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private def IsSmooth (K s : ℕ) : Prop :=
  0 < s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p < K

private noncomputable instance (K s : ℕ) : Decidable (IsSmooth K s) := Classical.propDecidable _

private lemma isSmooth_one (K : ℕ) : IsSmooth K 1 :=
  ⟨Nat.one_pos, fun _ hp hd => absurd (Nat.eq_one_of_dvd_one hd) hp.ne_one⟩

private lemma isSmooth_mul {K a b : ℕ} (ha : IsSmooth K a) (hb : IsSmooth K b) :
    IsSmooth K (a * b) := by
  refine ⟨Nat.mul_pos ha.1 hb.1, fun p hp hd => ?_⟩
  rcases hp.dvd_mul.mp hd with h | h
  · exact ha.2 p hp h
  · exact hb.2 p hp h

private lemma isSmooth_of_lt {K d : ℕ} (hd0 : 0 < d) (hdK : d < K) : IsSmooth K d :=
  ⟨hd0, fun _ _ hpd => lt_of_le_of_lt (Nat.le_of_dvd hd0 hpd) hdK⟩

private def IsRough (K u : ℕ) : Prop :=
  0 < u ∧ Nat.Coprime u (primorial K)

private instance (K u : ℕ) : Decidable (IsRough K u) := by
  unfold IsRough; infer_instance

private lemma isRough_iff_prime_ge {K u : ℕ} (hu : 0 < u) :
    IsRough K u ↔ ∀ p : ℕ, p.Prime → p ∣ u → K ≤ p := by
  constructor
  · intro ⟨_, hcop⟩ p hp hpu
    by_contra hlt
    push Not at hlt
    have hpmem : p ∈ primesBelow K :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩
    have hpQ : p ∣ primorial K := Finset.dvd_prod_of_mem _ hpmem
    have h1 : p ∣ Nat.gcd u (primorial K) := Nat.dvd_gcd hpu hpQ
    rw [hcop.gcd_eq_one] at h1
    exact hp.ne_one (Nat.eq_one_of_dvd_one h1)
  · intro h
    refine ⟨hu, ?_⟩
    unfold primorial
    refine Nat.Coprime.prod_right fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    have hp_lt : p < K := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
    exact (hp_prime.coprime_iff_not_dvd.mpr fun hdu => not_le_of_gt hp_lt (h p hp_prime hdu)).symm

private lemma coprime_of_isSmooth_isRough {K s u : ℕ}
    (hs : IsSmooth K s) (hu : IsRough K u) : Nat.Coprime s u := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
  have hps : p ∣ s := dvd_trans hpg (Nat.gcd_dvd_left s u)
  have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_right s u)
  have hlt : p < K := hs.2 p hp hps
  have hge : K ≤ p := (isRough_iff_prime_ge hu.1).mp hu p hp hpu
  omega

private lemma exists_smooth_rough_decomp (K : ℕ) :
    ∀ x : ℕ, 0 < x → ∃ s u : ℕ, IsSmooth K s ∧ IsRough K u ∧ x = s * u := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hx
    by_cases hrough : IsRough K x
    · exact ⟨1, x, isSmooth_one K, hrough, (one_mul x).symm⟩
    · have hnot : ¬ ∀ p : ℕ, p.Prime → p ∣ x → K ≤ p := fun h =>
        hrough ((isRough_iff_prime_ge hx).mpr h)
      push Not at hnot
      obtain ⟨p, hp, hpx, hpK⟩ := hnot
      obtain ⟨y, rfl⟩ := hpx
      have hy_pos : 0 < y := Nat.pos_of_mul_pos_left hx
      have hy_lt : y < p * y := by nlinarith [hp.two_le]
      obtain ⟨s, u, hs, hu, hxy⟩ := ih y hy_lt hy_pos
      refine ⟨p * s, u, isSmooth_mul (isSmooth_of_lt hp.pos hpK) hs, hu, ?_⟩
      rw [hxy, mul_assoc]

private lemma smooth_rough_unique {K s₁ u₁ s₂ u₂ : ℕ}
    (hs₁ : IsSmooth K s₁) (hu₁ : IsRough K u₁)
    (hs₂ : IsSmooth K s₂) (hu₂ : IsRough K u₂)
    (heq : s₁ * u₁ = s₂ * u₂) : s₁ = s₂ ∧ u₁ = u₂ := by
  have hc1 : Nat.Coprime s₁ u₂ := coprime_of_isSmooth_isRough hs₁ hu₂
  have hc2 : Nat.Coprime s₂ u₁ := coprime_of_isSmooth_isRough hs₂ hu₁
  have hs12 : s₁ ∣ s₂ := hc1.dvd_of_dvd_mul_right ⟨u₁, by linarith⟩
  have hs21 : s₂ ∣ s₁ := hc2.dvd_of_dvd_mul_right ⟨u₂, by linarith⟩
  have hs : s₁ = s₂ := Nat.dvd_antisymm hs12 hs21
  subst hs
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hs₁.1 heq⟩

private noncomputable def smoothPart (K x : ℕ) : ℕ :=
  if h : 0 < x then (exists_smooth_rough_decomp K x h).choose else 0

private noncomputable def roughPart (K x : ℕ) : ℕ :=
  if h : 0 < x then (exists_smooth_rough_decomp K x h).choose_spec.choose else 0

private lemma smoothPart_spec {K x : ℕ} (hx : 0 < x) :
    IsSmooth K (smoothPart K x) ∧ IsRough K (roughPart K x) ∧
      x = smoothPart K x * roughPart K x := by
  simp only [smoothPart, roughPart, dif_pos hx]
  exact (exists_smooth_rough_decomp K x hx).choose_spec.choose_spec

private lemma smoothPart_mul_rough {K s u : ℕ} (hs : IsSmooth K s) (hu : IsRough K u) :
    smoothPart K (s * u) = s ∧ roughPart K (s * u) = u := by
  have hpos : 0 < s * u := Nat.mul_pos hs.1 hu.1
  obtain ⟨hs', hu', heq⟩ := smoothPart_spec (K := K) hpos
  exact smooth_rough_unique hs' hu' hs hu heq.symm

-- ============================================================================
-- Section 2: Truncation fK and exact component decomposition
-- ============================================================================

private noncomputable def fK (K n : ℕ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / K) n, ForkFree A ∧ A.ncard = k) n

private lemma fK_le_f (K n : ℕ) : fK K n ≤ f n := by
  classical
  unfold fK f
  have hspec := Nat.findGreatest_spec (P := fun k =>
    ∃ A ⊆ Set.Ioc (n / K) n, ForkFree A ∧ A.ncard = k) (m := 0) (n := n) (Nat.zero_le n)
    ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
  obtain ⟨A, hAsub, hAff, hAcard⟩ := hspec
  have hle : Nat.findGreatest (fun k => ∃ A ⊆ Set.Ioc (n / K) n, ForkFree A ∧ A.ncard = k) n ≤ n :=
    Nat.findGreatest_le n
  refine Nat.le_findGreatest hle ⟨A, ?_, hAff, hAcard⟩
  intro x hx
  have ⟨h1, h2⟩ := hAsub hx
  exact ⟨Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) h1), h2⟩

private lemma f_le_fK_add (K n : ℕ) : f n ≤ fK K n + n / K := by
  classical
  have hspec := Nat.findGreatest_spec (P := fun k =>
    ∃ A ⊆ Set.Icc 1 n, ForkFree A ∧ A.ncard = k) (m := 0) (n := n) (Nat.zero_le n)
    ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
  obtain ⟨A, hAsub, hAff, hAcard⟩ := hspec
  let A1 : Set ℕ := A ∩ Set.Ioc (n / K) n
  let A2 : Set ℕ := A ∩ Set.Icc 1 (n / K)
  have hA_eq : A = A1 ∪ A2 := by
    ext x; simp only [A1, A2, Set.mem_union, Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Icc]
    constructor
    · intro hx
      have ⟨h1, h2⟩ := hAsub hx
      by_cases h : n / K < x
      · exact Or.inl ⟨hx, h, h2⟩
      · exact Or.inr ⟨hx, h1, by omega⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hA1_ff : ForkFree A1 := by
    intro a ha b hb c hc
    exact hAff a ha.1
      ⟨⟨hb.1.1.1, hb.1.2⟩, hb.2⟩ ⟨⟨hc.1.1.1, hc.1.2⟩, hc.2⟩
  have hA1_le : A1.ncard ≤ fK K n := by
    have hcard_le : A1.ncard ≤ n := by
      calc A1.ncard ≤ (Set.Icc 1 n).ncard :=
            Set.ncard_le_ncard (fun x hx => hAsub hx.1) (Set.finite_Icc 1 n)
        _ = n := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; omega
    exact Nat.le_findGreatest hcard_le ⟨A1, Set.inter_subset_right, hA1_ff, rfl⟩
  have hA2_le : A2.ncard ≤ n / K := by
    calc A2.ncard ≤ (Set.Icc 1 (n / K)).ncard :=
          Set.ncard_le_ncard Set.inter_subset_right (Set.finite_Icc 1 (n / K))
      _ = n / K := by rw [← Finset.coe_Icc, Set.ncard_coe_finset, Nat.card_Icc]; exact Nat.add_sub_cancel _ 1
  have hunion : A.ncard ≤ A1.ncard + A2.ncard := by
    rw [hA_eq]
    exact Set.ncard_union_le A1 A2
  have hf_eq : f n = A.ncard := hAcard.symm
  omega

private lemma roughPart_eq_of_dvd_Ioc {K n a b : ℕ} (hK : 1 ≤ K)
    (ha : a ∈ Set.Ioc (n / K) n) (hb : b ∈ Set.Ioc (n / K) n) (hab : a ∣ b) :
    roughPart K a = roughPart K b := by
  have ha0 : 0 < a := lt_of_le_of_lt (Nat.zero_le _) ha.1
  have hb0 : 0 < b := lt_of_le_of_lt (Nat.zero_le _) hb.1
  obtain ⟨d, rfl⟩ := hab
  have hd0 : 0 < d := Nat.pos_of_mul_pos_left hb0
  have hdK : d < K := by
    by_contra hge
    push Not at hge
    have h1 : n / K + 1 ≤ a := ha.1
    have h2 : K * (n / K + 1) ≤ d * a := Nat.mul_le_mul hge h1
    have h3 : n < K * (n / K + 1) := by
      have := Nat.div_add_mod n K
      have := Nat.mod_lt n (by omega : 0 < K)
      nlinarith
    linarith [hb.2, show d * a = a * d from mul_comm d a]
  obtain ⟨hsa, hua, ha_eq⟩ := smoothPart_spec (K := K) ha0
  have hd_sm : IsSmooth K d := isSmooth_of_lt hd0 hdK
  have hprod : a * d = (smoothPart K a * d) * roughPart K a := by
    calc a * d = (smoothPart K a * roughPart K a) * d := by rw [← ha_eq]
      _ = (smoothPart K a * d) * roughPart K a := by ring
  have huniq := smoothPart_mul_rough (isSmooth_mul hsa hd_sm) hua
  rw [← hprod] at huniq
  exact huniq.2.symm

private noncomputable def smoothIoc (K : ℕ) (t : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊t⌋₊).filter (fun s => IsSmooth K s ∧ t < (K : ℝ) * (s : ℝ))

private noncomputable def gK (K : ℕ) (t : ℝ) : ℕ :=
  open scoped Classical in
  Nat.findGreatest
    (fun k => ∃ B : Finset ℕ, B ⊆ smoothIoc K t ∧ ForkFree (B : Set ℕ) ∧ B.card = k)
    (smoothIoc K t).card

private lemma gK_le_card (K : ℕ) (t : ℝ) : gK K t ≤ (smoothIoc K t).card := by
  classical
  exact Nat.findGreatest_le _

private lemma mem_smoothIoc_div_iff {K n u s : ℕ} (hK : 1 ≤ K) (hu : 0 < u) :
    s ∈ smoothIoc K ((n : ℝ) / (u : ℝ)) ↔
      IsSmooth K s ∧ s * u ∈ Set.Ioc (n / K) n := by
  simp only [smoothIoc, Finset.mem_filter, Finset.mem_Icc, Set.mem_Ioc]
  have huR : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu
  constructor
  · rintro ⟨⟨_, hsfl⟩, hsm, hlt⟩
    refine ⟨hsm, ?_, ?_⟩
    · have h1 : (n : ℝ) < (K : ℝ) * (s : ℝ) * (u : ℝ) := by
        have := (div_lt_iff₀ huR).mp hlt
        linarith
      have h1N : n < K * (s * u) := by
        have h1' : (n : ℝ) < ((K * (s * u) : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1'
      have hK0 : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK
      exact Nat.div_lt_of_lt_mul h1N
    · have h1 : (s : ℝ) ≤ (n : ℝ) / (u : ℝ) :=
        le_trans (Nat.cast_le.mpr hsfl) (Nat.floor_le (by positivity))
      have h2 : (s : ℝ) * (u : ℝ) ≤ (n : ℝ) := (le_div_iff₀ huR).mp h1
      exact_mod_cast h2
  · rintro ⟨hsm, hlo, hhi⟩
    refine ⟨⟨hsm.1, ?_⟩, hsm, ?_⟩
    · refine Nat.le_floor ?_
      rw [le_div_iff₀ huR]
      exact_mod_cast hhi
    · rw [div_lt_iff₀ huR]
      have hdiv := Nat.div_add_mod n K
      have hmod := Nat.mod_lt n (by omega : 0 < K)
      have h1N : n < K * (s * u) := by nlinarith
      have h1R : (n : ℝ) < ((K * (s * u) : ℕ) : ℝ) := Nat.cast_lt.mpr h1N
      push_cast at h1R
      linarith

private lemma forkFree_image_mul {u : ℕ} (hu : 0 < u) {B : Set ℕ} :
    ForkFree ((· * u) '' B) ↔ ForkFree B := by
  constructor
  · intro h a ha b ⟨⟨hb, hba⟩, hab⟩ c ⟨⟨hc, hca⟩, hac⟩
    have hbu : b * u ∈ (· * u) '' B \ {a * u} ∧ a * u ∣ b * u :=
      ⟨⟨⟨b, hb, rfl⟩, fun heq => hba (Nat.eq_of_mul_eq_mul_right hu heq)⟩,
        mul_dvd_mul_right hab u⟩
    have hcu : c * u ∈ (· * u) '' B \ {a * u} ∧ a * u ∣ c * u :=
      ⟨⟨⟨c, hc, rfl⟩, fun heq => hca (Nat.eq_of_mul_eq_mul_right hu heq)⟩,
        mul_dvd_mul_right hac u⟩
    exact Nat.eq_of_mul_eq_mul_right hu (h (a * u) ⟨a, ha, rfl⟩ hbu hcu)
  · intro h au ⟨a, ha, hau⟩ bu ⟨⟨⟨b, hb, hbu⟩, hba⟩, hab⟩ cu ⟨⟨⟨c, hc, hcu⟩, hca⟩, hac⟩
    subst hau; subst hbu; subst hcu
    have hba' : b ≠ a := fun heq => hba (by simp [heq])
    have hca' : c ≠ a := fun heq => hca (by simp [heq])
    have hab' : a ∣ b := (mul_dvd_mul_iff_right hu.ne').mp hab
    have hac' : a ∣ c := (mul_dvd_mul_iff_right hu.ne').mp hac
    exact congrArg (· * u) (h a ha ⟨⟨hb, hba'⟩, hab'⟩ ⟨⟨hc, hca'⟩, hac'⟩)

private lemma fK_eq_sum_gK {K n : ℕ} (hK : 1 ≤ K) :
    fK K n = ∑ u ∈ (Finset.Icc 1 n).filter (IsRough K), gK K ((n : ℝ) / (u : ℝ)) := by
  classical
  let U : Finset ℕ := (Finset.Icc 1 n).filter (IsRough K)
  apply le_antisymm
  · have hspec := Nat.findGreatest_spec
      (P := fun k => ∃ A ⊆ Set.Ioc (n / K) n, ForkFree A ∧ A.ncard = k) (m := 0) (n := n)
      (Nat.zero_le n) ⟨∅, Set.empty_subset _, by simp [ForkFree], by simp⟩
    obtain ⟨A, hAsub, hAff, hAcard⟩ := hspec
    have hAfin : A.Finite := (Set.finite_Ioc (n / K) n).subset hAsub
    let Af : Finset ℕ := hAfin.toFinset
    have hAf_coe : (Af : Set ℕ) = A := Set.Finite.coe_toFinset hAfin
    have hAf_card : Af.card = fK K n := by
      rw [← Set.ncard_coe_finset, hAf_coe, hAcard]
      unfold fK; congr 1
    have hmaps : ∀ x ∈ Af, roughPart K x ∈ U := by
      intro x hx
      have hxA : x ∈ Set.Ioc (n / K) n := hAsub (hAf_coe ▸ hx)
      have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hxA.1
      obtain ⟨hs, hu, heq⟩ := smoothPart_spec (K := K) hx0
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu.1, ?_⟩, hu⟩
      have hle : roughPart K x ≤ smoothPart K x * roughPart K x :=
        Nat.le_mul_of_pos_left _ hs.1
      rw [← heq] at hle
      exact le_trans hle hxA.2
    rw [← hAf_card, Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_le_sum fun u huU => ?_
    have huR : IsRough K u := (Finset.mem_filter.mp huU).2
    let Bu : Finset ℕ := (Af.filter (fun x => roughPart K x = u)).image (smoothPart K)
    have hBu_card : Bu.card = (Af.filter (fun x => roughPart K x = u)).card := by
      refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (hAsub (hAf_coe ▸ hx'.1)).1
      have hy0 : 0 < y := lt_of_le_of_lt (Nat.zero_le _) (hAsub (hAf_coe ▸ hy'.1)).1
      rw [(smoothPart_spec (K := K) hx0).2.2, (smoothPart_spec (K := K) hy0).2.2,
        hxy, hx'.2, hy'.2]
    have hBu_sub : Bu ⊆ smoothIoc K ((n : ℝ) / (u : ℝ)) := by
      intro s hs
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hs
      have hx' := Finset.mem_filter.mp hx
      have hxIoc : x ∈ Set.Ioc (n / K) n := hAsub (hAf_coe ▸ hx'.1)
      have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) hxIoc.1
      obtain ⟨hsm, _, heq⟩ := smoothPart_spec (K := K) hx0
      rw [mem_smoothIoc_div_iff hK huR.1]
      refine ⟨hsm, ?_⟩
      rwa [← hx'.2, ← heq]
    have hBu_ff : ForkFree (Bu : Set ℕ) := by
      rw [← forkFree_image_mul huR.1]
      have hsubA : (· * u) '' (Bu : Set ℕ) ⊆ A := by
        rintro _ ⟨s, hs, rfl⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hs)
        have hx' := Finset.mem_filter.mp hx
        have hxA : x ∈ A := hAf_coe ▸ hx'.1
        have hx0 : 0 < x := lt_of_le_of_lt (Nat.zero_le _) (hAsub hxA).1
        have heq : smoothPart K x * u = x := by
          rw [← hx'.2]; exact (smoothPart_spec (K := K) hx0).2.2.symm
        change smoothPart K x * u ∈ A
        rwa [heq]
      intro a ha b hb c hc
      exact hAff a (hsubA ha) ⟨⟨hsubA hb.1.1, hb.1.2⟩, hb.2⟩ ⟨⟨hsubA hc.1.1, hc.1.2⟩, hc.2⟩
    rw [← hBu_card]
    exact Nat.le_findGreatest (Finset.card_le_card hBu_sub) ⟨Bu, hBu_sub, hBu_ff, rfl⟩
  · have hex : ∀ u ∈ U, ∃ B : Finset ℕ, B ⊆ smoothIoc K ((n : ℝ) / (u : ℝ)) ∧
        ForkFree (B : Set ℕ) ∧ B.card = gK K ((n : ℝ) / (u : ℝ)) := by
      intro u _
      exact Nat.findGreatest_spec
        (P := fun k => ∃ B : Finset ℕ, B ⊆ smoothIoc K ((n : ℝ) / (u : ℝ)) ∧
          ForkFree (B : Set ℕ) ∧ B.card = k)
        (m := 0) (n := (smoothIoc K ((n : ℝ) / (u : ℝ))).card)
        (Nat.zero_le _) ⟨∅, Finset.empty_subset _, by simp [ForkFree], by simp⟩
    choose B hBsub hBff hBcard using hex
    let pieces : (u : ℕ) → u ∈ U → Finset ℕ := fun u hu => (B u hu).image (· * u)
    let A : Finset ℕ := U.attach.biUnion fun u => pieces u.1 u.2
    have hdisj : (U.attach : Set {u // u ∈ U}).PairwiseDisjoint (fun u => pieces u.1 u.2) := by
      intro u₁ _ u₂ _ hne
      change Disjoint (pieces u₁.1 u₁.2) (pieces u₂.1 u₂.2)
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      obtain ⟨s₁, hs₁, rfl⟩ := Finset.mem_image.mp hx1
      obtain ⟨s₂, hs₂, heq⟩ := Finset.mem_image.mp hx2
      have hu1 : IsRough K u₁.1 := (Finset.mem_filter.mp u₁.2).2
      have hu2 : IsRough K u₂.1 := (Finset.mem_filter.mp u₂.2).2
      have hsm1 : IsSmooth K s₁ := ((mem_smoothIoc_div_iff hK hu1.1).mp (hBsub u₁.1 u₁.2 hs₁)).1
      have hsm2 : IsSmooth K s₂ := ((mem_smoothIoc_div_iff hK hu2.1).mp (hBsub u₂.1 u₂.2 hs₂)).1
      have huniq := smooth_rough_unique hsm1 hu1 hsm2 hu2 heq.symm
      exact hne (Subtype.ext huniq.2)
    have hA_card : A.card = ∑ u ∈ U, gK K ((n : ℝ) / (u : ℝ)) := by
      rw [Finset.card_biUnion hdisj]
      have hterm : ∀ u : {u // u ∈ U}, (pieces u.1 u.2).card = gK K ((n : ℝ) / (u.1 : ℝ)) := by
        intro u
        have hu1 : IsRough K u.1 := (Finset.mem_filter.mp u.2).2
        rw [Finset.card_image_of_injective _ (mul_left_injective₀ hu1.1.ne'), hBcard u.1 u.2]
      simp_rw [hterm]
      exact Finset.sum_attach U (fun u => gK K ((n : ℝ) / (u : ℝ)))
    have hA_sub : (A : Set ℕ) ⊆ Set.Ioc (n / K) n := by
      intro x hx
      obtain ⟨u, _, hxu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hx)
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hxu
      have hu1 : IsRough K u.1 := (Finset.mem_filter.mp u.2).2
      exact ((mem_smoothIoc_div_iff hK hu1.1).mp (hBsub u.1 u.2 hs)).2
    have hA_ff : ForkFree (A : Set ℕ) := by
      intro a ha b ⟨⟨hb, hba⟩, hab⟩ c ⟨⟨hc, hca⟩, hac⟩
      have haIoc := hA_sub ha
      have hbIoc := hA_sub hb
      have hcIoc := hA_sub hc
      obtain ⟨ua, _, hau⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp ha)
      obtain ⟨ub, _, hbu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hb)
      obtain ⟨uc, _, hcu⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp hc)
      have hrough_of : ∀ (u : {u // u ∈ U}) {x : ℕ}, x ∈ pieces u.1 u.2 → roughPart K x = u.1 := by
        intro u x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hx
        have hu1 : IsRough K u.1 := (Finset.mem_filter.mp u.2).2
        have hsm : IsSmooth K s := ((mem_smoothIoc_div_iff hK hu1.1).mp (hBsub u.1 u.2 hs)).1
        exact (smoothPart_mul_rough hsm hu1).2
      have hub_eq : ub = ua := Subtype.ext <| by
        rw [← hrough_of ub hbu, ← hrough_of ua hau]
        exact (roughPart_eq_of_dvd_Ioc hK haIoc hbIoc hab).symm
      have huc_eq : uc = ua := Subtype.ext <| by
        rw [← hrough_of uc hcu, ← hrough_of ua hau]
        exact (roughPart_eq_of_dvd_Ioc hK haIoc hcIoc hac).symm
      rw [hub_eq] at hbu
      rw [huc_eq] at hcu
      have hua : IsRough K ua.1 := (Finset.mem_filter.mp ua.2).2
      have hpiece_ff : ForkFree ((pieces ua.1 ua.2 : Finset ℕ) : Set ℕ) := by
        have hcoe : ((pieces ua.1 ua.2 : Finset ℕ) : Set ℕ) = (· * ua.1) '' (B ua.1 ua.2 : Set ℕ) := by
          ext x; simp [pieces]
        rw [hcoe, forkFree_image_mul hua.1]
        exact hBff ua.1 ua.2
      exact hpiece_ff a (Finset.mem_coe.mpr hau)
        ⟨⟨Finset.mem_coe.mpr hbu, hba⟩, hab⟩ ⟨⟨Finset.mem_coe.mpr hcu, hca⟩, hac⟩
    have hA_le_n : A.card ≤ n := by
      have h1 : (A : Set ℕ).ncard ≤ (Set.Ioc (n / K) n).ncard :=
        Set.ncard_le_ncard hA_sub (Set.finite_Ioc (n / K) n)
      rw [Set.ncard_coe_finset, ← Finset.coe_Ioc, Set.ncard_coe_finset, Nat.card_Ioc] at h1
      exact le_trans h1 (Nat.sub_le n (n / K))
    rw [← hA_card]
    exact Nat.le_findGreatest hA_le_n ⟨(A : Set ℕ), hA_sub, hA_ff, Set.ncard_coe_finset A⟩

-- ============================================================================
-- Section 3: Reciprocal sum of K-smooth integers is bounded and Cauchy
-- ============================================================================

private def IsSmoothP (P : Finset ℕ) (s : ℕ) : Prop :=
  0 < s ∧ ∀ p : ℕ, p.Prime → p ∣ s → p ∈ P

private noncomputable instance (P : Finset ℕ) (s : ℕ) : Decidable (IsSmoothP P s) :=
  Classical.propDecidable _

private lemma smoothP_sum_le :
    ∀ (P : Finset ℕ), (∀ p ∈ P, p.Prime) → ∀ N : ℕ,
      (∑ s ∈ (Finset.Icc 1 N).filter (IsSmoothP P), (1 : ℝ) / (s : ℝ)) ≤
        ∏ p ∈ P, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  classical
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ N
    have hsub : (Finset.Icc 1 N).filter (IsSmoothP ∅) ⊆ {1} := by
      intro s hs
      have hsp := (Finset.mem_filter.mp hs).2
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd hne
      exact Finset.notMem_empty p (hsp.2 p hp hps)
    calc (∑ s ∈ (Finset.Icc 1 N).filter (IsSmoothP ∅), (1 : ℝ) / (s : ℝ))
        ≤ ∑ s ∈ ({1} : Finset ℕ), (1 : ℝ) / (s : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = 1 := by simp
      _ = ∏ p ∈ (∅ : Finset ℕ), (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by simp
  | @insert p P hpnot ih =>
    intro hPprime N
    have hp_pr : p.Prime := hPprime p (Finset.mem_insert_self p P)
    have hP_pr : ∀ q ∈ P, q.Prime := fun q hq => hPprime q (Finset.mem_insert_of_mem hq)
    have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pr.one_lt
    have hr_lt1 : (1 : ℝ) / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp_gt1
    let S_new := (Finset.Icc 1 N).filter (IsSmoothP (insert p P))
    let S_old := (Finset.Icc 1 N).filter (IsSmoothP P)
    let pairs := (Finset.range (N + 1)).product S_old
    have hle_prod : (∑ s ∈ S_new, (1 : ℝ) / (s : ℝ)) ≤
        (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
        (∑ s' ∈ S_old, (1 : ℝ) / (s' : ℝ)) := by
      let f_map : ℕ → ℕ × ℕ := fun s => (s.factorization p, s / p ^ s.factorization p)
      have hinj : ∀ s₁ ∈ S_new, ∀ s₂ ∈ S_new, f_map s₁ = f_map s₂ → s₁ = s₂ := by
        intro s₁ _ s₂ _ h
        have h1 : s₁.factorization p = s₂.factorization p := congrArg Prod.fst h
        have h2 : s₁ / p ^ s₁.factorization p = s₂ / p ^ s₂.factorization p := congrArg Prod.snd h
        have heq1 := Nat.mul_div_cancel' (Nat.ordProj_dvd s₁ p)
        have heq2 := Nat.mul_div_cancel' (Nat.ordProj_dvd s₂ p)
        rw [← heq1, ← heq2, h2, h1]
      have hf_mem : ∀ s ∈ S_new, f_map s ∈ pairs := by
        intro s hs
        have hsIcc := (Finset.mem_filter.mp hs).1
        have hsSm := (Finset.mem_filter.mp hs).2
        have hpe_dvd : p ^ s.factorization p ∣ s := Nat.ordProj_dvd s p
        have hs_eq : s = p ^ s.factorization p * (s / p ^ s.factorization p) :=
          (Nat.mul_div_cancel' hpe_dvd).symm
        have hs'_pos : 0 < s / p ^ s.factorization p := Nat.pos_of_mul_pos_left (hs_eq ▸ hsSm.1)
        have hs'_le : s / p ^ s.factorization p ≤ N :=
          le_trans (Nat.div_le_self s _) (Finset.mem_Icc.mp hsIcc).2
        have he_le : s.factorization p < N + 1 := by
          have h1 : s.factorization p < p ^ s.factorization p := Nat.lt_pow_self hp_pr.one_lt
          have h2 : p ^ s.factorization p ≤ s := Nat.le_of_dvd hsSm.1 hpe_dvd
          have h3 : s ≤ N := (Finset.mem_Icc.mp hsIcc).2
          omega
        have hs'_not_p : ¬ p ∣ s / p ^ s.factorization p := Nat.not_dvd_ordCompl hp_pr hsSm.1.ne'
        have hs'_sm : IsSmoothP P (s / p ^ s.factorization p) := by
          refine ⟨hs'_pos, fun q hq hqs' => ?_⟩
          have hqs : q ∣ s := dvd_trans hqs' (Nat.div_dvd_of_dvd hpe_dvd)
          rcases Finset.mem_insert.mp (hsSm.2 q hq hqs) with rfl | hqP
          · exact absurd hqs' hs'_not_p
          · exact hqP
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr he_le,
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs'_pos, hs'_le⟩, hs'_sm⟩⟩
      have hsum_eq : (∑ s ∈ S_new, (1 : ℝ) / (s : ℝ)) =
          ∑ x ∈ S_new.image f_map, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) := by
        rw [Finset.sum_image (fun s₁ h₁ s₂ h₂ h => hinj s₁ h₁ s₂ h₂ h)]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hpe_dvd : p ^ s.factorization p ∣ s := Nat.ordProj_dvd s p
        have hs_eq : s = p ^ s.factorization p * (s / p ^ s.factorization p) :=
          (Nat.mul_div_cancel' hpe_dvd).symm
        have hsR : (s : ℝ) = (p : ℝ) ^ s.factorization p * ((s / p ^ s.factorization p : ℕ) : ℝ) := by
          exact_mod_cast hs_eq
        dsimp only [f_map]
        rw [hsR, one_div_pow]
        ring
      rw [hsum_eq]
      calc (∑ x ∈ S_new.image f_map, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)))
          ≤ ∑ x ∈ pairs, ((1 : ℝ) / (p : ℝ)) ^ x.1 * ((1 : ℝ) / (x.2 : ℝ)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
              fun _ _ _ => by positivity
        _ = (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) *
              (∑ s' ∈ S_old, (1 : ℝ) / (s' : ℝ)) := by
            change (∑ x ∈ (Finset.range (N + 1)) ×ˢ S_old, _) = _
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.mul_sum]
    have hgeom : (∑ e ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ e) ≤
        (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      rw [geom_sum_eq hr_lt1.ne, div_eq_mul_inv]
      have hpos_den : 0 < 1 - (1 : ℝ) / (p : ℝ) := sub_pos.mpr hr_lt1
      have hneg_den : (1 : ℝ) / (p : ℝ) - 1 = -(1 - (1 : ℝ) / (p : ℝ)) := by ring
      rw [hneg_den, inv_neg, mul_neg]
      have hpow_nn : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
      have h1 : (1 - ((1 : ℝ) / (p : ℝ)) ^ (N + 1)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
          1 * (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr hpos_den.le)
      linarith
    have hih := ih hP_pr N
    rw [Finset.prod_insert hpnot]
    exact le_trans hle_prod (mul_le_mul hgeom hih
      (Finset.sum_nonneg fun _ _ => by positivity) (inv_nonneg.mpr (sub_nonneg.mpr hr_lt1.le)))

private lemma smooth_tail_small (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℕ, 1 ≤ M₀ ∧ ∀ N : ℕ, M₀ ≤ N →
      (∑ s ∈ (Finset.Ioc M₀ N).filter (IsSmooth K), (1 : ℝ) / (s : ℝ)) < ε := by
  let S : ℕ → ℝ := fun N => ∑ s ∈ (Finset.Icc 1 N).filter (IsSmooth K), (1 : ℝ) / (s : ℝ)
  have hmono : Monotone S := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hab))
      fun _ _ _ => by positivity
  have hbdd : BddAbove (Set.range S) := by
    refine ⟨∏ p ∈ primesBelow K, (1 - (1 : ℝ) / (p : ℝ))⁻¹, ?_⟩
    rintro _ ⟨N, rfl⟩
    have hsum_eq : S N =
        ∑ s ∈ (Finset.Icc 1 N).filter (IsSmoothP (primesBelow K)), (1 : ℝ) / (s : ℝ) := by
      dsimp only [S]
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext s
      constructor
      · intro hs
        have ⟨hI, hs0, h⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hI, hs0, fun p hp hd =>
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (h p hp hd), hp⟩⟩
      · intro hs
        have ⟨hI, hs0, h⟩ := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨hI, hs0, fun p hp hd =>
          Finset.mem_range.mp (Finset.mem_filter.mp (h p hp hd)).1⟩
    rw [hsum_eq]
    exact smoothP_sum_le (primesBelow K) (fun p hp => (Finset.mem_filter.mp hp).2) N
  have hconv : Tendsto S atTop (𝓝 (⨆ N, S N)) := tendsto_atTop_ciSup hmono hbdd
  have hcauchy : CauchySeq S := hconv.cauchySeq
  rw [Metric.cauchySeq_iff] at hcauchy
  obtain ⟨M, hM⟩ := hcauchy ε hε
  refine ⟨max M 1, le_max_right M 1, fun N hN => ?_⟩
  have hM1 : M ≤ max M 1 := le_max_left M 1
  have hMN : M ≤ N := le_trans hM1 hN
  have hdist := hM N hMN (max M 1) hM1
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hmono hN))] at hdist
  have hsplit : (Finset.Icc 1 N).filter (IsSmooth K) =
      (Finset.Icc 1 (max M 1)).filter (IsSmooth K) ∪
      (Finset.Ioc (max M 1) N).filter (IsSmooth K) := by
    ext s; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsm⟩
      by_cases h : s ≤ max M 1
      · exact Or.inl ⟨⟨h1, h⟩, hsm⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hsm⟩
    · rintro (⟨⟨h1, h2⟩, hsm⟩ | ⟨⟨h1, h2⟩, hsm⟩) <;> exact ⟨⟨by omega, by omega⟩, hsm⟩
  have hdisj : Disjoint ((Finset.Icc 1 (max M 1)).filter (IsSmooth K))
      ((Finset.Ioc (max M 1) N).filter (IsSmooth K)) := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
    have b := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
    omega
  have hsub : S N - S (max M 1) =
      ∑ s ∈ (Finset.Ioc (max M 1) N).filter (IsSmooth K), (1 : ℝ) / (s : ℝ) := by
    dsimp only [S]
    rw [hsplit, Finset.sum_union hdisj]
    ring
  linarith

-- ============================================================================
-- Section 4: Periodicity of K-rough integers in intervals (n / b, n / a)
-- ============================================================================

private lemma card_coprime_Icc_sub (Q : ℕ) (hQ : 0 < Q) (m : ℕ) :
    ((Finset.Icc 1 m).filter (fun u => Nat.Coprime u Q)).card ≤
      (m / Q + 1) * Nat.totient Q ∧
    (m / Q) * Nat.totient Q ≤
      ((Finset.Icc 1 m).filter (fun u => Nat.Coprime u Q)).card := by
  have hblock : ∀ k : ℕ,
      ((Finset.Icc (k * Q + 1) ((k + 1) * Q)).filter (fun u => Nat.Coprime u Q)).card =
        Nat.totient Q := by
    intro k
    rw [Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun u _ => u % Q) ?_ ?_ ?_
    · intro u hu
      have hcop : Nat.Coprime u Q := (Finset.mem_filter.mp hu).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt u hQ), ?_⟩
      rwa [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec,
        Nat.gcd_comm, ← Nat.coprime_iff_gcd_eq_one]
    · intro u₁ hu₁ u₂ hu₂ hmod
      have h1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₁).1
      have h2 := Finset.mem_Icc.mp (Finset.mem_filter.mp hu₂).1
      have hd1 := Nat.div_add_mod u₁ Q
      have hd2 := Nat.div_add_mod u₂ Q
      have hq1 : u₁ / Q = k ∨ u₁ = (k + 1) * Q := by
        by_cases he : u₁ = (k + 1) * Q
        · exact Or.inr he
        · left
          have hlt : u₁ < (k + 1) * Q := lt_of_le_of_ne h1.2 he
          have hdiv_lt : u₁ / Q < k + 1 := (Nat.div_lt_iff_lt_mul hQ).mpr hlt
          have hdiv_ge : k ≤ u₁ / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
          omega
      have hq2 : u₂ / Q = k ∨ u₂ = (k + 1) * Q := by
        by_cases he : u₂ = (k + 1) * Q
        · exact Or.inr he
        · left
          have hlt : u₂ < (k + 1) * Q := lt_of_le_of_ne h2.2 he
          have hdiv_lt : u₂ / Q < k + 1 := (Nat.div_lt_iff_lt_mul hQ).mpr hlt
          have hdiv_ge : k ≤ u₂ / Q := (Nat.le_div_iff_mul_le hQ).mpr (by omega)
          omega
      rcases hq1 with hq1 | rfl <;> rcases hq2 with hq2 | rfl
      · rw [hq1, hmod] at hd1; rw [hq2] at hd2; exact hd1.symm.trans hd2
      · have hmod0 : ((k + 1) * Q) % Q = 0 := Nat.mul_mod_left (k + 1) Q
        rw [hmod0] at hmod
        rw [hq1, hmod, add_zero] at hd1
        linarith [h1.1]
      · have hmod0 : ((k + 1) * Q) % Q = 0 := Nat.mul_mod_left (k + 1) Q
        rw [hmod0] at hmod
        rw [hq2, ← hmod, add_zero] at hd2
        linarith [h2.1]
      · rfl
    · intro r hr
      have hr_lt : r < Q := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      have hr_cop : Nat.Coprime Q r := (Finset.mem_filter.mp hr).2
      by_cases hr0 : r = 0
      · subst hr0
        refine ⟨(k + 1) * Q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by nlinarith, le_rfl⟩, ?_⟩,
          Nat.mul_mod_left (k + 1) Q⟩
        have hQ1 : Q = 1 := by simpa using hr_cop
        simp [hQ1]
      · refine ⟨r + k * Q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by nlinarith⟩, ?_⟩, ?_⟩
        · rwa [Nat.coprime_add_mul_right_left, Nat.coprime_comm]
        · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr_lt]
  have hsum_blocks : ∀ q : ℕ,
      ((Finset.Icc 1 (q * Q)).filter (fun u => Nat.Coprime u Q)).card = q * Nat.totient Q := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hunion : (Finset.Icc 1 ((q + 1) * Q)).filter (fun u => Nat.Coprime u Q) =
          (Finset.Icc 1 (q * Q)).filter (fun u => Nat.Coprime u Q) ∪
          (Finset.Icc (q * Q + 1) ((q + 1) * Q)).filter (fun u => Nat.Coprime u Q) := by
        ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hc⟩
          by_cases h : u ≤ q * Q
          · exact Or.inl ⟨⟨h1, h⟩, hc⟩
          · exact Or.inr ⟨⟨by omega, h2⟩, hc⟩
        · rintro (⟨⟨h1, h2⟩, hc⟩ | ⟨⟨h1, h2⟩, hc⟩) <;> exact ⟨⟨by omega, by nlinarith⟩, hc⟩
      have hdisj : Disjoint ((Finset.Icc 1 (q * Q)).filter (fun u => Nat.Coprime u Q))
          ((Finset.Icc (q * Q + 1) ((q + 1) * Q)).filter (fun u => Nat.Coprime u Q)) := by
        rw [Finset.disjoint_left]
        intro u h1 h2
        have a := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1).1).2
        have b := (Finset.mem_Icc.mp (Finset.mem_filter.mp h2).1).1
        omega
      rw [hunion, Finset.card_union_of_disjoint hdisj, ih, hblock q]
      ring
  have hle1 : (m / Q) * Q ≤ m := Nat.div_mul_le_self m Q
  have hle2 : m ≤ (m / Q + 1) * Q := by
    have := Nat.div_add_mod m Q
    have := Nat.mod_lt m hQ
    nlinarith
  constructor
  · calc ((Finset.Icc 1 m).filter (fun u => Nat.Coprime u Q)).card
        ≤ ((Finset.Icc 1 ((m / Q + 1) * Q)).filter (fun u => Nat.Coprime u Q)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hle2))
      _ = (m / Q + 1) * Nat.totient Q := hsum_blocks (m / Q + 1)
  · calc (m / Q) * Nat.totient Q
        = ((Finset.Icc 1 ((m / Q) * Q)).filter (fun u => Nat.Coprime u Q)).card :=
          (hsum_blocks (m / Q)).symm
      _ ≤ ((Finset.Icc 1 m).filter (fun u => Nat.Coprime u Q)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hle1))

private lemma tendsto_rough_count_div (K : ℕ) {α : ℝ} (hα : 0 < α) :
    Tendsto (fun n : ℕ =>
      (((Finset.Icc 1 ⌊α * (n : ℝ)⌋₊).filter (IsRough K)).card : ℝ) / (n : ℝ))
      atTop (𝓝 (α * ((Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)))) := by
  let Q := primorial K
  have hQ : 0 < Q := primorial_pos K
  have hQR : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hfilter_eq : ∀ m : ℕ,
      (Finset.Icc 1 m).filter (IsRough K) =
      (Finset.Icc 1 m).filter (fun u => Nat.Coprime u Q) := by
    intro m; ext u; simp only [Finset.mem_filter, Finset.mem_Icc, IsRough, Q]
    constructor
    · rintro ⟨hI, _, hc⟩; exact ⟨hI, hc⟩
    · rintro ⟨hI, hc⟩; exact ⟨hI, by omega, hc⟩
  let φQ : ℝ := (Nat.totient Q : ℝ)
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  have hlow_lim : Tendsto (fun n : ℕ =>
      α * (φQ / (Q : ℝ)) - (2 * φQ) * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 (α * (φQ / (Q : ℝ)))) := by
    simpa using tendsto_const_nhds.sub (hinv_zero.const_mul (2 * φQ))
  have hup_lim : Tendsto (fun n : ℕ =>
      α * (φQ / (Q : ℝ)) + φQ * ((1 : ℝ) / (n : ℝ))) atTop (𝓝 (α * (φQ / (Q : ℝ)))) := by
    simpa using tendsto_const_nhds.add (hinv_zero.const_mul φQ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hup_lim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hfilter_eq]
    have hcard := (card_coprime_Icc_sub Q hQ ⌊α * (n : ℝ)⌋₊).2
    have hcardR : ((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) * φQ ≤
        (((Finset.Icc 1 ⌊α * (n : ℝ)⌋₊).filter (fun u => Nat.Coprime u Q)).card : ℝ) := by
      dsimp only [φQ]; exact_mod_cast hcard
    have hdiv_ge : (⌊α * (n : ℝ)⌋₊ : ℝ) / (Q : ℝ) - 1 ≤ ((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) := by
      have h1 : ⌊α * (n : ℝ)⌋₊ < (⌊α * (n : ℝ)⌋₊ / Q + 1) * Q := by
        have := Nat.div_add_mod ⌊α * (n : ℝ)⌋₊ Q
        have := Nat.mod_lt ⌊α * (n : ℝ)⌋₊ hQ
        nlinarith
      have h1R : (⌊α * (n : ℝ)⌋₊ : ℝ) < (((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) + 1) * (Q : ℝ) := by
        have := Nat.cast_lt (α := ℝ).mpr h1
        push_cast at this
        exact this
      have h2 := (div_lt_iff₀ hQR).mpr h1R
      linarith
    have hfl_ge : α * (n : ℝ) - 1 < (⌊α * (n : ℝ)⌋₊ : ℝ) := Nat.sub_one_lt_floor (α * (n : ℝ))
    have hQ1 : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ
    have hdiv_ge2 : α * (n : ℝ) / (Q : ℝ) - 2 ≤ ((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) := by
      have h1 : (α * (n : ℝ) - 1) / (Q : ℝ) ≤ (⌊α * (n : ℝ)⌋₊ : ℝ) / (Q : ℝ) :=
        div_le_div_of_nonneg_right hfl_ge.le hQR.le
      have h2 : (1 : ℝ) / (Q : ℝ) ≤ 1 := (div_le_one hQR).mpr hQ1
      linarith [show (α * (n : ℝ) - 1) / (Q : ℝ) = α * (n : ℝ) / (Q : ℝ) - 1 / (Q : ℝ) by ring]
    have hnum : (α * (n : ℝ) / (Q : ℝ) - 2) * φQ ≤
        (((Finset.Icc 1 ⌊α * (n : ℝ)⌋₊).filter (fun u => Nat.Coprime u Q)).card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hdiv_ge2 (Nat.cast_nonneg _)) hcardR
    have hdiv := div_le_div_of_nonneg_right hnum hnR.le
    have hident : (α * (n : ℝ) / (Q : ℝ) - 2) * φQ / (n : ℝ) =
        α * (φQ / (Q : ℝ)) - 2 * φQ * (1 / (n : ℝ)) := by
      field_simp [hnR.ne', hQR.ne']
    linarith
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [hfilter_eq]
    have hcard := (card_coprime_Icc_sub Q hQ ⌊α * (n : ℝ)⌋₊).1
    have hcardR : (((Finset.Icc 1 ⌊α * (n : ℝ)⌋₊).filter (fun u => Nat.Coprime u Q)).card : ℝ) ≤
        (((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) + 1) * φQ := by
      have := Nat.cast_le (α := ℝ).mpr hcard
      push_cast at this
      exact this
    have hdiv_le : ((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) ≤ α * (n : ℝ) / (Q : ℝ) := by
      have h1 : ((⌊α * (n : ℝ)⌋₊ / Q : ℕ) : ℝ) * (Q : ℝ) ≤ (⌊α * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self ⌊α * (n : ℝ)⌋₊ Q
      have h2 : (⌊α * (n : ℝ)⌋₊ : ℝ) ≤ α * (n : ℝ) := Nat.floor_le (by positivity)
      exact (le_div_iff₀ hQR).mpr (le_trans h1 h2)
    have hnum : (((Finset.Icc 1 ⌊α * (n : ℝ)⌋₊).filter (fun u => Nat.Coprime u Q)).card : ℝ) ≤
        (α * (n : ℝ) / (Q : ℝ) + 1) * φQ :=
      le_trans hcardR (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
    have hdiv := div_le_div_of_nonneg_right hnum hnR.le
    have hident : (α * (n : ℝ) / (Q : ℝ) + 1) * φQ / (n : ℝ) =
        α * (φQ / (Q : ℝ)) + φQ * (1 / (n : ℝ)) := by
      field_simp [hnR.ne', hQR.ne']
    linarith

private lemma tendsto_rough_Ioc_div (K : ℕ) {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) :
    Tendsto (fun n : ℕ =>
      ((((Finset.Icc 1 n).filter (fun u => IsRough K u ∧
          (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ (b : ℝ))).card : ℝ) / (n : ℝ)))
      atTop (𝓝 (((1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ)) *
        ((Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)))) := by
  have haR : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1a : (0 : ℝ) < (1 : ℝ) / (a : ℝ) := div_pos zero_lt_one haR
  have h1b : (0 : ℝ) < (1 : ℝ) / (b : ℝ) := div_pos zero_lt_one hbR
  have hlim_a := tendsto_rough_count_div K h1a
  have hlim_b := tendsto_rough_count_div K h1b
  have hdiff := hlim_a.sub hlim_b
  have herr : Tendsto (fun n : ℕ => (2 : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_const_div_atTop_nhds_zero_nat 1).const_mul (2 : ℝ)
  have hgoal_lim :
      ((1 : ℝ) / (a : ℝ)) * ((Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)) -
      ((1 : ℝ) / (b : ℝ)) * ((Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)) =
      ((1 : ℝ) / (a : ℝ) - (1 : ℝ) / (b : ℝ)) *
        ((Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)) := by ring
  rw [hgoal_lim] at hdiff
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hdiff.sub herr)
    (by simpa using hdiff.add herr) ?_ ?_
  · filter_upwards [eventually_ge_atTop b] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Sa := (Finset.Icc 1 ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊).filter (IsRough K)
    let Sb := (Finset.Icc 1 ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊).filter (IsRough K)
    let S := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
      (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ (b : ℝ))
    have hSb_sub_Sa : Sb ⊆ Sa := by
      refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono ?_))
      have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab.le
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le haR habR) (Nat.cast_nonneg _)
    have hsub : (Sa \ Sb).erase ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ ⊆ S := by
      intro u hu
      have hu_ne : u ≠ ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ := (Finset.mem_erase.mp hu).1
      have hu_diff := Finset.mem_sdiff.mp (Finset.mem_erase.mp hu).2
      have hu_a := Finset.mem_filter.mp hu_diff.1
      have hu_Icc := Finset.mem_Icc.mp hu_a.1
      have hu_rough : IsRough K u := hu_a.2
      have hu_not_b : ¬ u ≤ ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ := fun hle =>
        hu_diff.2 (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_Icc.1, hle⟩, hu_rough⟩)
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr hu_Icc.1
      have hu_lt_na : (u : ℝ) < (n : ℝ) / (a : ℝ) := by
        have hlt : u < ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ := lt_of_le_of_ne hu_Icc.2 hu_ne
        have h1 : (u : ℝ) < (⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ : ℝ) := Nat.cast_lt.mpr hlt
        have h2 : (⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 : ℝ) / (a : ℝ) * (n : ℝ) :=
          Nat.floor_le (by positivity)
        linarith [show (1 : ℝ) / (a : ℝ) * (n : ℝ) = (n : ℝ) / (a : ℝ) by ring]
      have hu_ge_nb : (n : ℝ) / (b : ℝ) ≤ (u : ℝ) := by
        have hgt : ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ < u := not_le.mp hu_not_b
        have h1 : (1 : ℝ) / (b : ℝ) * (n : ℝ) < (⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : (⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ : ℝ) + 1 ≤ (u : ℝ) := by exact_mod_cast hgt
        linarith [show (1 : ℝ) / (b : ℝ) * (n : ℝ) = (n : ℝ) / (b : ℝ) by ring]
      have hu_le_n : u ≤ n := by
        have h1 : (u : ℝ) < (n : ℝ) := lt_of_lt_of_le hu_lt_na
          (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast ha))
        exact_mod_cast h1.le
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hu_Icc.1, hu_le_n⟩, hu_rough, ?_, ?_⟩
      · rw [lt_div_iff₀ hu_pos]
        have := (lt_div_iff₀ haR).mp hu_lt_na
        linarith
      · rw [div_le_iff₀ hu_pos]
        have := (div_le_iff₀ hbR).mp hu_ge_nb
        linarith
    have hcard_le := Finset.card_le_card hsub
    have herase : (Sa \ Sb).card - 1 ≤ ((Sa \ Sb).erase ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊).card :=
      Finset.pred_card_le_card_erase
    have hsdiff : (Sa \ Sb).card = Sa.card - Sb.card := Finset.card_sdiff_of_subset hSb_sub_Sa
    have hcard_S : (Sa.card : ℝ) - (Sb.card : ℝ) - 2 ≤ (S.card : ℝ) := by
      have h1 : Sa.card ≤ S.card + Sb.card + 1 := by omega
      have h1R : (Sa.card : ℝ) ≤ (S.card : ℝ) + (Sb.card : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hdiv := div_le_div_of_nonneg_right hcard_S hnR.le
    have hident : ((Sa.card : ℝ) - (Sb.card : ℝ) - 2) / (n : ℝ) =
        (Sa.card : ℝ) / (n : ℝ) - (Sb.card : ℝ) / (n : ℝ) - 2 / (n : ℝ) := by ring
    dsimp only [Sa, Sb, S] at hdiv hident ⊢
    rw [hident] at hdiv
    simpa only [one_div] using hdiv
  · filter_upwards [eventually_ge_atTop b] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Sa := (Finset.Icc 1 ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊).filter (IsRough K)
    let Sb := (Finset.Icc 1 ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊).filter (IsRough K)
    let S := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
      (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ (b : ℝ))
    have hSb_sub_Sa : Sb ⊆ Sa := by
      refine Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right (Nat.floor_mono ?_))
      have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab.le
      exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le haR habR) (Nat.cast_nonneg _)
    have hsub : S.erase ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ ⊆ Sa \ Sb := by
      intro u hu
      have hu_ne : u ≠ ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ := (Finset.mem_erase.mp hu).1
      have huS := Finset.mem_filter.mp (Finset.mem_erase.mp hu).2
      have huIcc := Finset.mem_Icc.mp huS.1
      have ⟨hu_rough, hlo, hhi⟩ := huS.2
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr huIcc.1
      have hu_le_a : u ≤ ⌊(1 : ℝ) / (a : ℝ) * (n : ℝ)⌋₊ := by
        refine Nat.le_floor ?_
        have h1 : (a : ℝ) * (u : ℝ) < (n : ℝ) := (lt_div_iff₀ hu_pos).mp hlo
        have h2 : (u : ℝ) < (n : ℝ) / (a : ℝ) := (lt_div_iff₀ haR).mpr (by linarith)
        linarith [show (1 : ℝ) / (a : ℝ) * (n : ℝ) = (n : ℝ) / (a : ℝ) by ring]
      have hu_not_b : u ∉ Sb := by
        intro hmem
        have hle : u ≤ ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
        have hlt : u < ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ := lt_of_le_of_ne hle hu_ne
        have h1 : (u : ℝ) < (⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ : ℝ) := Nat.cast_lt.mpr hlt
        have h2 : (⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊ : ℝ) ≤ (1 : ℝ) / (b : ℝ) * (n : ℝ) :=
          Nat.floor_le (by positivity)
        have h3 : (n : ℝ) ≤ (b : ℝ) * (u : ℝ) := (div_le_iff₀ hu_pos).mp hhi
        have h4 : (u : ℝ) * (b : ℝ) < (n : ℝ) := (lt_div_iff₀ hbR).mp
          (by linarith [show (1 : ℝ) / (b : ℝ) * (n : ℝ) = (n : ℝ) / (b : ℝ) by ring])
        linarith
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨huIcc.1, hu_le_a⟩, hu_rough⟩,
        hu_not_b⟩
    have hcard_le := Finset.card_le_card hsub
    have herase : S.card - 1 ≤ (S.erase ⌊(1 : ℝ) / (b : ℝ) * (n : ℝ)⌋₊).card :=
      Finset.pred_card_le_card_erase
    have hsdiff : (Sa \ Sb).card = Sa.card - Sb.card := Finset.card_sdiff_of_subset hSb_sub_Sa
    have hcard_S : (S.card : ℝ) ≤ (Sa.card : ℝ) - (Sb.card : ℝ) + 2 := by
      have hSb_le_Sa : Sb.card ≤ Sa.card := Finset.card_le_card hSb_sub_Sa
      have h1 : S.card + Sb.card ≤ Sa.card + 1 := by omega
      have h1R : (S.card : ℝ) + (Sb.card : ℝ) ≤ (Sa.card : ℝ) + 1 := by exact_mod_cast h1
      linarith
    have hdiv := div_le_div_of_nonneg_right hcard_S hnR.le
    have hident : ((Sa.card : ℝ) - (Sb.card : ℝ) + 2) / (n : ℝ) =
        (Sa.card : ℝ) / (n : ℝ) - (Sb.card : ℝ) / (n : ℝ) + 2 / (n : ℝ) := by ring
    dsimp only [Sa, Sb, S] at hdiv hident ⊢
    rw [hident] at hdiv
    simpa only [one_div] using hdiv

-- ============================================================================
-- Section 5: Body convergence (fixed K, M) and tail bound
-- ============================================================================

private lemma gK_const_on_open_unit {K a : ℕ} {t₁ t₂ : ℝ}
    (ht1 : (a : ℝ) < t₁) (ht1lt : t₁ < (a : ℝ) + 1)
    (ht2 : (a : ℝ) < t₂) (ht2lt : t₂ < (a : ℝ) + 1) :
    gK K t₁ = gK K t₂ := by
  have hfl1 : ⌊t₁⌋₊ = a := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) a])).mpr ⟨ht1.le, ht1lt⟩
  have hfl2 : ⌊t₂⌋₊ = a := (Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) a])).mpr ⟨ht2.le, ht2lt⟩
  have hset : smoothIoc K t₁ = smoothIoc K t₂ := by
    ext s
    simp only [smoothIoc, Finset.mem_filter, Finset.mem_Icc, hfl1, hfl2]
    constructor <;> rintro ⟨hI, hsm, hlt⟩ <;> refine ⟨hI, hsm, ?_⟩
    · have hltN : a < K * s := by
        have h1 : (a : ℝ) < ((K * s : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      have hgeR : (a : ℝ) + 1 ≤ (K : ℝ) * (s : ℝ) := by
        have : a + 1 ≤ K * s := hltN
        exact_mod_cast this
      linarith
    · have hltN : a < K * s := by
        have h1 : (a : ℝ) < ((K * s : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast h1
      have hgeR : (a : ℝ) + 1 ≤ (K : ℝ) * (s : ℝ) := by
        have : a + 1 ≤ K * s := hltN
        exact_mod_cast this
      linarith
  unfold gK
  rw [hset]

private lemma body_converges (K M : ℕ) :
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      (∑ u ∈ (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (n : ℝ) / (u : ℝ) ≤ (M : ℝ)),
        (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ)) atTop (𝓝 L) := by
  let c : ℕ → ℝ := fun a => (gK K ((a : ℝ) + 1 / 2) : ℝ)
  let dens : ℝ := (Nat.totient (primorial K) : ℝ) / (primorial K : ℝ)
  let L : ℝ := ∑ a ∈ Finset.Ico 1 M, c a * (((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) * dens)
  refine ⟨L, ?_⟩
  have hpiece : ∀ a ∈ Finset.Ico 1 M,
      Tendsto (fun n : ℕ =>
        (∑ u ∈ (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
            (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ ((a + 1 : ℕ) : ℝ)),
          (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ))
        atTop (𝓝 (c a * (((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) * dens))) := by
    intro a ha
    have ha1 : 1 ≤ a := (Finset.mem_Ico.mp ha).1
    let Sa : ℕ → Finset ℕ := fun n =>
      (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
        (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ ((a + 1 : ℕ) : ℝ))
    have hbase := (tendsto_rough_Ioc_div K ha1 (Nat.lt_succ_self a)).const_mul (c a)
    have hbound : ∀ n : ℕ, 1 ≤ n →
        |(∑ u ∈ Sa n, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) -
          c a * ((Sa n).card : ℝ) / (n : ℝ)| ≤ (2 * ((a : ℝ) + 1)) / (n : ℝ) := by
      intro n hn
      have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hdiff_sum :
          (∑ u ∈ Sa n, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) - c a * ((Sa n).card : ℝ) =
          ∑ u ∈ Sa n, ((gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsub_div :
          (∑ u ∈ Sa n, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) -
            c a * ((Sa n).card : ℝ) / (n : ℝ) =
          (∑ u ∈ Sa n, ((gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a)) / (n : ℝ) := by
        rw [← sub_div, hdiff_sum]
      rw [hsub_div, abs_div, abs_of_pos hnR]
      refine div_le_div_of_nonneg_right ?_ hnR.le
      let bad : Finset ℕ := (Sa n).filter (fun u : ℕ => (n : ℝ) / (u : ℝ) = ((a + 1 : ℕ) : ℝ))
      have hbad_card : bad.card ≤ 1 := by
        refine Finset.card_le_one.mpr fun u₁ hu₁ u₂ hu₂ => ?_
        have h1 : (n : ℝ) / (u₁ : ℝ) = ((a + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp hu₁).2
        have h2 : (n : ℝ) / (u₂ : ℝ) = ((a + 1 : ℕ) : ℝ) := (Finset.mem_filter.mp hu₂).2
        have hu1p : (0 : ℝ) < (u₁ : ℝ) := by
          have : u₁ ∈ Sa n := (Finset.mem_filter.mp hu₁).1
          exact Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).1
        have hu2p : (0 : ℝ) < (u₂ : ℝ) := by
          have : u₂ ∈ Sa n := (Finset.mem_filter.mp hu₂).1
          exact Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp this).1).1
        have ha1p : (0 : ℝ) < ((a + 1 : ℕ) : ℝ) := by positivity
        have heq1 : (n : ℝ) = ((a + 1 : ℕ) : ℝ) * (u₁ : ℝ) := (div_eq_iff hu1p.ne').mp h1
        have heq2 : (n : ℝ) = ((a + 1 : ℕ) : ℝ) * (u₂ : ℝ) := (div_eq_iff hu2p.ne').mp h2
        have huR : (u₁ : ℝ) = (u₂ : ℝ) := mul_left_cancel₀ ha1p.ne' (heq1.symm.trans heq2)
        exact_mod_cast huR
      have hterm0 : ∀ u ∈ Sa n, u ∉ bad → (gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a = 0 := by
        intro u hu hnb
        have hne : (n : ℝ) / (u : ℝ) ≠ ((a + 1 : ℕ) : ℝ) := fun heq =>
          hnb (Finset.mem_filter.mpr ⟨hu, heq⟩)
        have hmem := (Finset.mem_filter.mp hu).2.2
        have hlt : (n : ℝ) / (u : ℝ) < (a : ℝ) + 1 := by
          have : ((a + 1 : ℕ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
          exact lt_of_le_of_ne (this ▸ hmem.2) (this ▸ hne)
        have heq := gK_const_on_open_unit (K := K) (a := a)
          (t₁ := (n : ℝ) / (u : ℝ)) (t₂ := (a : ℝ) + 1 / 2)
          hmem.1 hlt (by linarith) (by linarith)
        dsimp only [c]; rw [heq, sub_self]
      have hsum_bad : (∑ u ∈ Sa n, ((gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a)) =
          ∑ u ∈ bad, ((gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a) :=
        (Finset.sum_subset (Finset.filter_subset _ _) hterm0).symm
      rw [hsum_bad]
      have hterm_le : ∀ u ∈ bad, |(gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a| ≤ 2 * ((a : ℝ) + 1) := by
        intro u hu
        have h1 : (gK K ((n : ℝ) / (u : ℝ)) : ℝ) ≤ (a : ℝ) + 1 := by
          have hcard := gK_le_card K ((n : ℝ) / (u : ℝ))
          have hsub : smoothIoc K ((n : ℝ) / (u : ℝ)) ⊆ Finset.Icc 1 (a + 1) := by
            intro s hs
            have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
            have heq := (Finset.mem_filter.mp hu).2
            rw [heq, Nat.floor_natCast] at hsI
            exact Finset.mem_Icc.mpr hsI
          have hle : gK K ((n : ℝ) / (u : ℝ)) ≤ a + 1 := by
            have := le_trans hcard (Finset.card_le_card hsub)
            rw [Nat.card_Icc] at this; omega
          exact_mod_cast hle
        have h2 : c a ≤ (a : ℝ) + 1 := by
          have hcard := gK_le_card K ((a : ℝ) + 1 / 2)
          have hfl : ⌊(a : ℝ) + 1 / 2⌋₊ = a :=
            (Nat.floor_eq_iff (by positivity)).mpr ⟨by linarith, by linarith⟩
          have hsub : smoothIoc K ((a : ℝ) + 1 / 2) ⊆ Finset.Icc 1 a := by
            intro s hs
            have hsI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
            rw [hfl] at hsI
            exact Finset.mem_Icc.mpr hsI
          have hle : gK K ((a : ℝ) + 1 / 2) ≤ a := by
            have := le_trans hcard (Finset.card_le_card hsub)
            rw [Nat.card_Icc] at this; omega
          have hleR : c a ≤ (a : ℝ) := by dsimp only [c]; exact_mod_cast hle
          linarith
        have h1nn : 0 ≤ (gK K ((n : ℝ) / (u : ℝ)) : ℝ) := Nat.cast_nonneg _
        have h2nn : 0 ≤ c a := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> linarith
      calc |∑ u ∈ bad, ((gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a)|
          ≤ ∑ u ∈ bad, |(gK K ((n : ℝ) / (u : ℝ)) : ℝ) - c a| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _u ∈ bad, (2 * ((a : ℝ) + 1)) := Finset.sum_le_sum hterm_le
        _ = (bad.card : ℝ) * (2 * ((a : ℝ) + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 * (2 * ((a : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
        _ = 2 * ((a : ℝ) + 1) := one_mul _
    have herr_lim : Tendsto (fun n : ℕ => (2 * ((a : ℝ) + 1)) / (n : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_div_atTop_nhds_zero_nat 1).const_mul (2 * ((a : ℝ) + 1))
    have hbase' : Tendsto (fun n : ℕ => c a * ((Sa n).card : ℝ) / (n : ℝ)) atTop
        (𝓝 (c a * (((1 : ℝ) / (a : ℝ) - (1 : ℝ) / ((a + 1 : ℕ) : ℝ)) * dens))) := by
      convert hbase using 1
      ext n; dsimp only [Sa]; ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hbase'.sub herr_lim)
      (by simpa using hbase'.add herr_lim) ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [(abs_le.mp (hbound n hn)).1]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      linarith [(abs_le.mp (hbound n hn)).2]
  have hsum_lim : Tendsto (fun n : ℕ =>
      ∑ a ∈ Finset.Ico 1 M,
        (∑ u ∈ (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
            (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ ((a + 1 : ℕ) : ℝ)),
          (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ)) atTop (𝓝 L) :=
    tendsto_finsetSum (Finset.Ico 1 M) hpiece
  have h1_lim : Tendsto (fun n : ℕ => (1 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [sub_zero] using hsum_lim.sub h1_lim)
    (by simpa only [add_zero] using hsum_lim.add h1_lim) ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    let Body := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (n : ℝ) / (u : ℝ) ≤ (M : ℝ))
    let Sa : ℕ → Finset ℕ := fun a =>
      (Finset.Icc 1 n).filter (fun u => IsRough K u ∧
        (a : ℝ) < (n : ℝ) / (u : ℝ) ∧ (n : ℝ) / (u : ℝ) ≤ ((a + 1 : ℕ) : ℝ))
    have hdisj : ((Finset.Ico 1 M : Finset ℕ) : Set ℕ).PairwiseDisjoint Sa := by
      intro a₁ _ a₂ _ hne
      change Disjoint (Sa a₁) (Sa a₂)
      rw [Finset.disjoint_left]
      intro u h1 h2
      have m1 := (Finset.mem_filter.mp h1).2.2
      have m2 := (Finset.mem_filter.mp h2).2.2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ((a₁ + 1 : ℕ) : ℝ) ≤ (a₂ : ℝ) := by exact_mod_cast hlt
        linarith
      · have : ((a₂ + 1 : ℕ) : ℝ) ≤ (a₁ : ℝ) := by exact_mod_cast hgt
        linarith
    have hbiU_sub : (Finset.Ico 1 M).biUnion Sa ⊆ Body := by
      intro u hu
      obtain ⟨a, ha, hua⟩ := Finset.mem_biUnion.mp hu
      have haM : a + 1 ≤ M := (Finset.mem_Ico.mp ha).2
      have hf := Finset.mem_filter.mp hua
      have hle : ((a + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast haM
      exact Finset.mem_filter.mpr ⟨hf.1, hf.2.1, le_trans hf.2.2.2 hle⟩
    have hdiff_sub : Body \ (Finset.Ico 1 M).biUnion Sa ⊆ {n} := by
      intro u hu
      have ⟨huB, huN⟩ := Finset.mem_sdiff.mp hu
      have hf := Finset.mem_filter.mp huB
      have huI := Finset.mem_Icc.mp hf.1
      rw [Finset.mem_singleton]
      by_contra hne
      have hu_lt : u < n := lt_of_le_of_ne huI.2 hne
      have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr huI.1
      have hgt1 : (1 : ℝ) < (n : ℝ) / (u : ℝ) := (one_lt_div hu_pos).mpr (by exact_mod_cast hu_lt)
      let a := ⌈(n : ℝ) / (u : ℝ)⌉₊ - 1
      have hceil_ge2 : 2 ≤ ⌈(n : ℝ) / (u : ℝ)⌉₊ := by
        by_contra hlt2
        push Not at hlt2
        have h1 : ⌈(n : ℝ) / (u : ℝ)⌉₊ ≤ 1 := by omega
        have h2 : (n : ℝ) / (u : ℝ) ≤ 1 := le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
        linarith
      have ha1 : 1 ≤ a := by omega
      have hceil_le : ⌈(n : ℝ) / (u : ℝ)⌉₊ ≤ M := Nat.ceil_le.mpr hf.2.2
      have haM : a < M := by omega
      have ha_lt : (a : ℝ) < (n : ℝ) / (u : ℝ) := by
        have hlt_c := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (n : ℝ) / (u : ℝ) by positivity)
        have haR : (a : ℝ) + 1 = (⌈(n : ℝ) / (u : ℝ)⌉₊ : ℝ) := by
          have : a + 1 = ⌈(n : ℝ) / (u : ℝ)⌉₊ := by omega
          exact_mod_cast this
        linarith
      have ha_le : (n : ℝ) / (u : ℝ) ≤ ((a + 1 : ℕ) : ℝ) := by
        have : a + 1 = ⌈(n : ℝ) / (u : ℝ)⌉₊ := by omega
        rw [this]; exact Nat.le_ceil _
      exact huN (Finset.mem_biUnion.mpr ⟨a, Finset.mem_Ico.mpr ⟨ha1, haM⟩,
        Finset.mem_filter.mpr ⟨hf.1, hf.2.1, ha_lt, ha_le⟩⟩)
    have hsum_biU : (∑ a ∈ Finset.Ico 1 M, ∑ u ∈ Sa a, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) =
        ∑ u ∈ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ) :=
      (Finset.sum_biUnion hdisj).symm
    have hsum_eq : (∑ a ∈ Finset.Ico 1 M,
        (∑ u ∈ Sa a, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ)) =
        (∑ u ∈ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) := by
      rw [← Finset.sum_div, hsum_biU]
    rw [hsum_eq]
    have hlow : (∑ u ∈ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) ≤
        ∑ u ∈ Body, (gK K ((n : ℝ) / (u : ℝ)) : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hbiU_sub fun _ _ _ => Nat.cast_nonneg _
    have hup : (∑ u ∈ Body, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) ≤
        (∑ u ∈ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) + 1 := by
      have hsplit : (∑ u ∈ Body, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) =
          (∑ u ∈ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) +
          ∑ u ∈ Body \ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ) := by
        rw [← Finset.sum_sdiff hbiU_sub, add_comm]
      rw [hsplit]
      have hdiff_le : (∑ u ∈ Body \ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) ≤ 1 := by
        calc (∑ u ∈ Body \ (Finset.Ico 1 M).biUnion Sa, (gK K ((n : ℝ) / (u : ℝ)) : ℝ))
            ≤ ∑ u ∈ ({n} : Finset ℕ), (gK K ((n : ℝ) / (u : ℝ)) : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hdiff_sub fun _ _ _ => Nat.cast_nonneg _
          _ = (gK K 1 : ℝ) := by simp [div_self hnR.ne']
          _ ≤ 1 := by
              have h1 := gK_le_card K 1
              have hsub : smoothIoc K 1 ⊆ {1} := by
                intro s hs
                have hI := Finset.mem_Icc.mp (Finset.mem_filter.mp hs).1
                rw [Nat.floor_one] at hI
                exact Finset.mem_singleton.mpr (by omega)
              have hle : gK K 1 ≤ 1 := le_trans h1 (by simpa using Finset.card_le_card hsub)
              exact_mod_cast hle
      linarith
    have h1 := div_le_div_of_nonneg_right hlow hnR.le
    have h2 := div_le_div_of_nonneg_right hup hnR.le
    rw [add_div] at h2
    linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]

private lemma tail_bound {K M n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n) :
    (∑ u ∈ (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (M : ℝ) < (n : ℝ) / (u : ℝ)),
      (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) ≤
      ∑ s ∈ (Finset.Ioc (M / K) (max (M / K) n)).filter (IsSmooth K), (1 : ℝ) / (s : ℝ) := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let Tail := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (M : ℝ) < (n : ℝ) / (u : ℝ))
  let Sbig := (Finset.Ioc (M / K) (max (M / K) n)).filter (IsSmooth K)
  have h1 : (∑ u ∈ Tail, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) ≤
      ∑ u ∈ Tail, ((smoothIoc K ((n : ℝ) / (u : ℝ))).card : ℝ) :=
    Finset.sum_le_sum fun u _ => Nat.cast_le.mpr (gK_le_card K _)
  have h2 : (∑ u ∈ Tail, (smoothIoc K ((n : ℝ) / (u : ℝ))).card) ≤
      ∑ s ∈ Sbig, n / s := by
    have hsub : ∀ u ∈ Tail, smoothIoc K ((n : ℝ) / (u : ℝ)) ⊆ Sbig.filter (fun s => s * u ≤ n) := by
      intro u hu s hs
      have hf := Finset.mem_filter.mp hu
      have hu_rough : IsRough K u := hf.2.1
      have hgtM : (M : ℝ) < (n : ℝ) / (u : ℝ) := hf.2.2
      have ⟨hsm, _, hhi⟩ := (mem_smoothIoc_div_iff hK hu_rough.1).mp hs
      have hlt_Ks : (n : ℝ) / (u : ℝ) < (K : ℝ) * (s : ℝ) := (Finset.mem_filter.mp hs).2.2
      have hM_lt_Ks : M < K * s := by
        have : (M : ℝ) < ((K * s : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hs_gt : M / K < s := by
        have hK0 : 0 < K := lt_of_lt_of_le Nat.zero_lt_one hK
        exact Nat.div_lt_of_lt_mul hM_lt_Ks
      have hs_le : s ≤ max (M / K) n := le_trans (le_trans (Nat.le_mul_of_pos_right s hu_rough.1) hhi)
        (le_max_right _ _)
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hs_gt, hs_le⟩, hsm⟩, hhi⟩
    calc (∑ u ∈ Tail, (smoothIoc K ((n : ℝ) / (u : ℝ))).card)
        ≤ ∑ u ∈ Tail, (Sbig.filter (fun s => s * u ≤ n)).card :=
          Finset.sum_le_sum fun u hu => Finset.card_le_card (hsub u hu)
      _ = ∑ u ∈ Tail, ∑ s ∈ Sbig, if s * u ≤ n then 1 else 0 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.card_filter]
      _ = ∑ s ∈ Sbig, ∑ u ∈ Tail, if s * u ≤ n then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ s ∈ Sbig, n / s := by
          refine Finset.sum_le_sum fun s hs => ?_
          have hs0 : 0 < s := (Finset.mem_filter.mp hs).2.1
          rw [← Finset.card_filter]
          have hsub_u : Tail.filter (fun u => s * u ≤ n) ⊆ Finset.Icc 1 (n / s) := by
            intro u hu
            have hu1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1).1
            have hsu := (Finset.mem_filter.mp hu).2
            exact Finset.mem_Icc.mpr ⟨hu1, (Nat.le_div_iff_mul_le hs0).mpr (by rwa [mul_comm])⟩
          have hle := Finset.card_le_card hsub_u
          rw [Nat.card_Icc] at hle
          exact le_trans hle (Nat.sub_le (n / s) 0 |> fun _ => by simp)
  have h2R : (∑ u ∈ Tail, ((smoothIoc K ((n : ℝ) / (u : ℝ))).card : ℝ)) ≤
      ∑ s ∈ Sbig, ((n / s : ℕ) : ℝ) := by exact_mod_cast h2
  have h3 : (∑ s ∈ Sbig, ((n / s : ℕ) : ℝ)) ≤ (n : ℝ) * ∑ s ∈ Sbig, (1 : ℝ) / (s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s hs => ?_
    have hs0 : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Finset.mem_filter.mp hs).2.1
    have hdiv : ((n / s : ℕ) : ℝ) * (s : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_mul_le_self n s
    have hle := (le_div_iff₀ hs0).mpr hdiv
    linarith [show (n : ℝ) * (1 / (s : ℝ)) = (n : ℝ) / (s : ℝ) by ring]
  have htot := le_trans (le_trans h1 h2R) h3
  exact (div_le_iff₀ hnR).mpr (by linarith)

-- ============================================================================
-- Section 6: Cauchy sequence and main theorem
-- ============================================================================

theorem main : OMA.R_Erdos1062_erdos_1062_parts_ii_R3.H1 := by
  refine cauchySeq_tendsto_of_complete ?_
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨K, hK_gt⟩ := exists_nat_gt (6 / ε)
  have hK1 : 1 ≤ K := by
    have : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK_gt
    exact_mod_cast (show 0 < K by exact_mod_cast this)
  have hK_eps : (1 : ℝ) / (K : ℝ) < ε / 6 := by
    have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [div_lt_div_iff₀ hKR (by norm_num)]
    have := (div_lt_iff₀ hε).mp hK_gt
    linarith
  obtain ⟨M₀, hM₀1, hM₀_tail⟩ := smooth_tail_small K (show 0 < ε / 6 by positivity)
  let M : ℕ := K * M₀
  have hMdiv : M / K = M₀ := Nat.mul_div_cancel_left M₀ (by omega)
  obtain ⟨L, hbody_lim⟩ := body_converges K M
  have hbody_cauchy := Metric.cauchySeq_iff.mp hbody_lim.cauchySeq (ε / 3) (by positivity)
  obtain ⟨N₀, hN₀⟩ := hbody_cauchy
  refine ⟨max N₀ 1, fun n₁ hn₁ n₂ hn₂ => ?_⟩
  let Body : ℕ → ℝ := fun n =>
    (∑ u ∈ (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (n : ℝ) / (u : ℝ) ≤ (M : ℝ)),
      (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ)
  have happrox : ∀ n : ℕ, 1 ≤ n → |(f n : ℝ) / (n : ℝ) - Body n| < ε / 3 := by
    intro n hn
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hf_low : (fK K n : ℝ) ≤ (f n : ℝ) := Nat.cast_le.mpr (fK_le_f K n)
    have hf_up : (f n : ℝ) ≤ (fK K n : ℝ) + ((n / K : ℕ) : ℝ) := by
      exact_mod_cast f_le_fK_add K n
    have hdivK : ((n / K : ℕ) : ℝ) / (n : ℝ) ≤ (1 : ℝ) / (K : ℝ) := by
      have hKR : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [div_le_div_iff₀ hnR hKR, one_mul]
      exact_mod_cast Nat.div_mul_le_self n K
    let U := (Finset.Icc 1 n).filter (IsRough K)
    let Ubody := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (n : ℝ) / (u : ℝ) ≤ (M : ℝ))
    let Utail := (Finset.Icc 1 n).filter (fun u => IsRough K u ∧ (M : ℝ) < (n : ℝ) / (u : ℝ))
    have hU_split : U = Ubody ∪ Utail := by
      ext u; simp only [U, Ubody, Utail, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hI, hR⟩
        by_cases h : (n : ℝ) / (u : ℝ) ≤ (M : ℝ)
        · exact Or.inl ⟨hI, hR, h⟩
        · exact Or.inr ⟨hI, hR, not_le.mp h⟩
      · rintro (⟨hI, hR, _⟩ | ⟨hI, hR, _⟩) <;> exact ⟨hI, hR⟩
    have hU_disj : Disjoint Ubody Utail := by
      rw [Finset.disjoint_left]
      intro u h1 h2
      linarith [(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2]
    have hfK_split : (fK K n : ℝ) / (n : ℝ) = Body n +
        (∑ u ∈ Utail, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) := by
      rw [fK_eq_sum_gK hK1]
      change ((∑ u ∈ U, gK K ((n : ℝ) / (u : ℝ)) : ℕ) : ℝ) / (n : ℝ) = _
      rw [hU_split, Finset.sum_union hU_disj, Nat.cast_add, Nat.cast_sum, Nat.cast_sum, add_div]
    have htail_nn : 0 ≤ (∑ u ∈ Utail, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) :=
      div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hnR.le
    have htail_lt : (∑ u ∈ Utail, (gK K ((n : ℝ) / (u : ℝ)) : ℝ)) / (n : ℝ) < ε / 6 := by
      have htb := tail_bound (K := K) (M := M) (n := n) hK1 hn
      rw [hMdiv] at htb
      exact lt_of_le_of_lt htb (hM₀_tail (max M₀ n) (le_max_left M₀ n))
    have hge : Body n ≤ (f n : ℝ) / (n : ℝ) := by
      have h1 := div_le_div_of_nonneg_right hf_low hnR.le
      linarith
    have hle : (f n : ℝ) / (n : ℝ) < Body n + ε / 3 := by
      have h1 := div_le_div_of_nonneg_right hf_up hnR.le
      rw [add_div] at h1
      linarith
    rw [abs_lt]
    constructor <;> linarith
  have ha1 := happrox n₁ (le_trans (le_max_right N₀ 1) hn₁)
  have ha2 := happrox n₂ (le_trans (le_max_right N₀ 1) hn₂)
  have hbd := hN₀ n₁ (le_trans (le_max_left N₀ 1) hn₁) n₂ (le_trans (le_max_left N₀ 1) hn₂)
  rw [Real.dist_eq] at hbd ⊢
  have htri : |(f n₁ : ℝ) / (n₁ : ℝ) - (f n₂ : ℝ) / (n₂ : ℝ)| ≤
      |(f n₁ : ℝ) / (n₁ : ℝ) - Body n₁| + |Body n₁ - Body n₂| +
      |(f n₂ : ℝ) / (n₂ : ℝ) - Body n₂| := by
    have h1 := abs_sub_le ((f n₁ : ℝ) / (n₁ : ℝ)) (Body n₁) ((f n₂ : ℝ) / (n₂ : ℝ))
    have h2 := abs_sub_le (Body n₁) (Body n₂) ((f n₂ : ℝ) / (n₂ : ℝ))
    rw [abs_sub_comm (Body n₂) ((f n₂ : ℝ) / (n₂ : ℝ))] at h2
    linarith
  linarith

end OMA.P_Erdos1062_erdos_1062_parts_ii_R3_H1

theorem OMA.solution : OMA.R_Erdos1062_erdos_1062_parts_ii_R3.H1 :=
  OMA.P_Erdos1062_erdos_1062_parts_ii_R3_H1.main
