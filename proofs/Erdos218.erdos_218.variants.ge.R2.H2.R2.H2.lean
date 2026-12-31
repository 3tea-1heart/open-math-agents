import OMAReductions.R_Erdos218_erdos_218_variants_ge_R2_H2_R2

/-!
# Proof of `Erdos218.erdos_218.variants.ge.R2.H2.R2.H2`

Elementary Selberg upper-sieve moment bound for prime counts in logarithmic intervals
`[x - ⌊log X⌋, x + ⌊log X⌋]`, following Gallagher's singular-series averaging method.
-/

-- Proof of Erdos218.erdos_218.variants.ge.R2.H2.R2.H2
-- Credit: @longvvy

namespace OMA.Proof_Erdos218_H2

noncomputable section

open Filter Finset Nat Real ArithmeticFunction BoundingSieve
open scoped Topology Classical ArithmeticFunction.Moebius

/- ### Section 1: Multichoose, Multiplicative Functions, and Harmonic Bounds -/

lemma factorization_le_self (n p : ℕ) : n.factorization p ≤ n := by
  by_cases hn : n = 0
  · subst hn; simp
  by_cases hp : p.Prime
  · have h1 : p ^ n.factorization p ≤ n :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.ordProj_dvd n p)
    have h2 : n.factorization p < 2 ^ n.factorization p := Nat.lt_two_pow_self
    have h3 : 2 ^ n.factorization p ≤ p ^ n.factorization p :=
      Nat.pow_le_pow_left hp.two_le _
    omega
  · rw [Nat.factorization_eq_zero_of_not_prime n hp]; exact Nat.zero_le n

lemma sum_Ico_sub_rev (f : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    (∑ k ∈ Ico a b, (f k - f (k + 1))) = f a - f b := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Ico_succ_top hk, ih]; ring

lemma sum_divisors_moebius_real (n : ℕ) :
    (∑ d ∈ n.divisors, (μ d : ℝ)) = if n = 1 then 1 else 0 := by
  have hZ : (∑ d ∈ n.divisors, (μ d : ℤ)) = if n = 1 then 1 else 0 := by
    have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h
    rw [← Nat.sum_divisorsAntidiagonal (fun d _ => (μ d : ℤ))]
    refine (sum_congr rfl fun x hx => ?_).trans h
    have hx2 : x.2 ≠ 0 := by
      have hm := Nat.mem_divisorsAntidiagonal.mp hx
      intro h0; rw [h0, mul_zero] at hm; exact hm.2 hm.1.symm
    simp [ArithmeticFunction.zeta_apply, hx2]
  rw [← Int.cast_sum, hZ]
  split_ifs <;> simp

/-- Multichoose `mc e a = ((e + a - 1) choose a)` defined recursively by hockey-stick. -/
def mc : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | e + 1, a => ∑ i ∈ range (a + 1), mc e i

@[simp] lemma mc_zero_left_zero : mc 0 0 = 1 := rfl
@[simp] lemma mc_zero_left_succ (a : ℕ) : mc 0 (a + 1) = 0 := rfl

lemma mc_zero_right (e : ℕ) : mc e 0 = 1 := by
  induction e with
  | zero => rfl
  | succ e ih => simp [mc, ih]

lemma mc_succ_left_succ_right (e a : ℕ) : mc (e + 1) (a + 1) = mc (e + 1) a + mc e (a + 1) := by
  simp [mc, sum_range_succ]

lemma mc_one_right (e : ℕ) : mc e 1 = e := by
  induction e with
  | zero => rfl
  | succ e ih => rw [mc_succ_left_succ_right, mc_zero_right, ih]; omega

lemma mc_le_pow (w a : ℕ) : mc w a ≤ w ^ a := by
  induction w generalizing a with
  | zero =>
    cases a with
    | zero => simp [mc]
    | succ a => simp [mc]
  | succ w ihw =>
    induction a with
    | zero => simp [mc_zero_right]
    | succ a iha =>
      rw [mc_succ_left_succ_right]
      have h1 : mc w (a + 1) ≤ w ^ (a + 1) := ihw (a + 1)
      have h2 : w ^ (a + 1) ≤ w * (w + 1) ^ a := by
        rw [_root_.pow_succ']
        exact Nat.mul_le_mul_left w (Nat.pow_le_pow_left (Nat.le_succ w) a)
      have h3 : (w + 1) ^ a + w * (w + 1) ^ a = (w + 1) ^ (a + 1) := by
        rw [_root_.pow_succ']; ring
      omega

lemma mc_add (e₁ e₂ a : ℕ) :
    mc (e₁ + e₂) a = ∑ i ∈ range (a + 1), mc e₁ i * mc e₂ (a - i) := by
  induction e₂ generalizing a with
  | zero =>
    rw [Nat.add_zero, sum_eq_single a]
    · simp
    · intro i hi hia
      have hlt : i < a := by rw [mem_range] at hi; omega
      have hsub : a - i = (a - i - 1) + 1 := by omega
      rw [hsub, mc_zero_left_succ, mul_zero]
    · intro ha; exact absurd (mem_range.mpr (Nat.lt_succ_self a)) ha
  | succ e₂ ih =>
    rw [← Nat.add_assoc, mc]
    simp_rw [ih]
    trans ∑ i ∈ range (a + 1), ∑ j ∈ Ico i (a + 1), mc e₁ i * mc e₂ (j - i)
    · rw [sum_comm']
      intro j i
      simp only [mem_range, mem_Ico]
      omega
    · refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum]
      congr 1
      rw [mc]
      have hia : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
      refine sum_nbij (· - i) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Ico] at hj; rw [mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_coe, mem_Ico] at hj₁ hj₂; dsimp at h; omega
      · intro k hk; simp only [mem_coe, mem_range] at hk
        exact ⟨k + i, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
      · intro j _; rfl

lemma sum_geom_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    (∑ j ∈ range (K + 1), t ^ j) ≤ 1 / (1 - t) := by
  have hne : t ≠ 1 := ht1.ne
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hsum : (∑ j ∈ range (K + 1), t ^ j) = (1 - t ^ (K + 1)) / (1 - t) := by
    rw [geom_sum_eq hne]
    have hne1 : t - 1 ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hne1, h1t.ne']
    ring
  rw [hsum]
  exact div_le_div_of_nonneg_right (by linarith [pow_nonneg ht0 (K + 1)]) h1t.le

lemma sum_geom_Icc_le (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) (K : ℕ) :
    (∑ j ∈ Icc 1 K, t ^ j) ≤ t / (1 - t) := by
  rcases eq_or_ne K 0 with rfl | hK
  · simp; exact div_nonneg ht0 (sub_pos.mpr ht1).le
  · have hrew : (∑ j ∈ Icc 1 K, t ^ j) = t * ∑ j ∈ range K, t ^ j := by
      rw [mul_sum]
      refine sum_nbij (· - 1) ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Icc] at hj; rw [mem_range]; omega
      · intro j₁ hj₁ j₂ hj₂ h; simp only [mem_coe, mem_Icc] at hj₁ hj₂; dsimp at h; omega
      · intro i hi; simp only [mem_coe, mem_range] at hi
        exact ⟨i + 1, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
      · intro j hj; rw [mem_Icc] at hj
        have : j = (j - 1) + 1 := by omega
        conv_lhs => rw [this, _root_.pow_succ']
    rw [hrew]
    have hK' : K = (K - 1) + 1 := by omega
    rw [hK']
    calc t * ∑ j ∈ range ((K - 1) + 1), t ^ j
        ≤ t * (1 / (1 - t)) := mul_le_mul_of_nonneg_left (sum_geom_le t ht0 ht1 (K - 1)) ht0
      _ = t / (1 - t) := by ring

lemma sum_mc_div_pow_le (p : ℕ) (hp : 1 < p) (e K : ℕ) :
    (∑ a ∈ range (K + 1), (mc e a : ℝ) / (p : ℝ) ^ a) ≤ ((p : ℝ) / (p - 1)) ^ e := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  have hgeom : (∑ j ∈ range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    have h1 : (∑ j ∈ range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) =
        ∑ j ∈ range (K + 1), ((1 : ℝ) / p) ^ j :=
      sum_congr rfl fun j _ => (one_div_pow (p : ℝ) j).symm
    rw [h1]
    have hlt : (1 : ℝ) / p < 1 := (div_lt_one hp0).mpr (by exact_mod_cast hp)
    calc (∑ j ∈ range (K + 1), ((1 : ℝ) / p) ^ j)
        ≤ 1 / (1 - (1 : ℝ) / p) := sum_geom_le _ (by positivity) hlt K
      _ = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp0.ne', hp1.ne']
  induction e with
  | zero =>
    rw [pow_zero, sum_eq_single 0]
    · simp
    · intro a _ ha
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
      simp
    · intro h; exact absurd (mem_range.mpr (Nat.succ_pos K)) h
  | succ e ih =>
    rw [pow_succ]
    have hstep : (∑ a ∈ range (K + 1), (mc (e + 1) a : ℝ) / (p : ℝ) ^ a) ≤
        (∑ i ∈ range (K + 1), (mc e i : ℝ) / (p : ℝ) ^ i) *
        (∑ j ∈ range (K + 1), (1 : ℝ) / (p : ℝ) ^ j) := by
      simp_rw [mc, Nat.cast_sum, sum_div]
      trans ∑ i ∈ range (K + 1), ∑ a ∈ Ico i (K + 1), (mc e i : ℝ) / (p : ℝ) ^ a
      · apply le_of_eq
        rw [sum_comm']
        intro a i; simp only [mem_range, mem_Ico]; omega
      · rw [sum_mul]
        refine sum_le_sum fun i hi => ?_
        rw [mul_sum]
        have hiK : i ≤ K := Nat.lt_succ_iff.mp (mem_range.mp hi)
        have hrew : (∑ a ∈ Ico i (K + 1), (mc e i : ℝ) / (p : ℝ) ^ a) =
            ∑ j ∈ range (K - i + 1), (mc e i : ℝ) / (p : ℝ) ^ i * ((1 : ℝ) / (p : ℝ) ^ j) := by
          refine sum_nbij (· - i) ?_ ?_ ?_ ?_
          · intro a ha; rw [mem_Ico] at ha; rw [mem_range]; omega
          · intro a₁ ha₁ a₂ ha₂ h; simp only [mem_coe, mem_Ico] at ha₁ ha₂; dsimp at h; omega
          · intro j hj; simp only [mem_coe, mem_range] at hj
            exact ⟨j + i, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp; omega⟩
          · intro a ha
            rw [mem_Ico] at ha
            have hadd : i + (a - i) = a := by omega
            rw [mul_one_div, div_div, ← pow_add, hadd]
        rw [hrew]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => by positivity)
        intro j hj; rw [mem_range] at hj ⊢; omega
    exact hstep.trans (mul_le_mul ih hgeom (sum_nonneg fun _ _ => by positivity) (by positivity))

/-- General multiplicative function defined from prime-power values `f p k`. -/
def mulFn (f : ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 0 else ∏ p ∈ n.primeFactors, f p (n.factorization p)

lemma mulFn_zero (f : ℕ → ℕ → ℝ) : mulFn f 0 = 0 := by simp [mulFn]
lemma mulFn_one (f : ℕ → ℕ → ℝ) : mulFn f 1 = 1 := by simp [mulFn]

lemma mulFn_nonneg {f : ℕ → ℕ → ℝ} (hf : ∀ p k, 0 ≤ f p k) (n : ℕ) : 0 ≤ mulFn f n := by
  unfold mulFn
  split_ifs
  · exact le_rfl
  · exact prod_nonneg fun p _ => hf p _

lemma mulFn_mul_coprime (f : ℕ → ℕ → ℝ) {a b : ℕ} (hcop : a.Coprime b) :
    mulFn f (a * b) = mulFn f a * mulFn f b := by
  by_cases ha : a = 0
  · subst ha; simp [mulFn]
  by_cases hb : b = 0
  · subst hb; simp [mulFn]
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  simp only [mulFn, ha, hb, hab, ↓reduceIte]
  rw [Nat.primeFactors_mul ha hb, prod_union hcop.disjoint_primeFactors]
  congr 1
  · refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hpb : p ∉ b.primeFactors := Finset.disjoint_left.mp hcop.disjoint_primeFactors hp
    have hb0 : b.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpb
    rw [hb0, add_zero]
  · refine prod_congr rfl fun p hp => ?_
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have hpa : p ∉ a.primeFactors := Finset.disjoint_right.mp hcop.disjoint_primeFactors hp
    have ha0 : a.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hpa
    rw [ha0, zero_add]

lemma mulFn_prime_pow (f : ℕ → ℕ → ℝ) {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    mulFn f (p ^ k) = f p k := by
  have hne : p ^ k ≠ 0 := pow_ne_zero k hp.ne_zero
  simp only [mulFn, hne, ↓reduceIte, Nat.primeFactors_pow p hk.ne', hp.primeFactors,
    prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]

lemma sum_divisors_mul_coprime {a b : ℕ} (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hcop : a.Coprime b) (g : ℕ → ℝ) :
    (∑ d ∈ (a * b).divisors, g d) = ∑ d₁ ∈ a.divisors, ∑ d₂ ∈ b.divisors, g (d₁ * d₂) := by
  rw [← sum_product']
  symm
  refine sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨a₁, b₁⟩ h₁
    simp only [mem_product, Nat.mem_divisors] at h₁ ⊢
    exact ⟨mul_dvd_mul h₁.1.1 h₁.2.1, mul_ne_zero ha0 hb0⟩
  · intro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
    simp only [mem_coe, mem_product, Nat.mem_divisors] at h₁ h₂
    dsimp at heq
    have ha : a₁ = a₂ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a₁ b₁))
      ((hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a₂ b₂))
    have hb : b₁ = b₂ := Nat.dvd_antisymm
      ((hcop.coprime_dvd_left h₂.1.1 |>.coprime_dvd_right h₁.2.1).symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left b₁ a₁))
      ((hcop.coprime_dvd_left h₁.1.1 |>.coprime_dvd_right h₂.2.1).symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left b₂ a₂))
    exact Prod.ext ha hb
  · intro d hd
    simp only [mem_coe, Nat.mem_divisors] at hd
    have hda : d.gcd a ∣ a := Nat.gcd_dvd_right d a
    have hdb : d.gcd b ∣ b := Nat.gcd_dvd_right d b
    have hcop_ab : (d.gcd a).Coprime (d.gcd b) :=
      (hcop.coprime_dvd_left hda).coprime_dvd_right hdb
    have hd_eq : d.gcd a * d.gcd b = d := by
      apply Nat.dvd_antisymm
      · exact hcop_ab.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left d a) (Nat.gcd_dvd_left d b)
      · have hd_pos : 0 < d.gcd a := Nat.gcd_pos_of_pos_right d (Nat.pos_of_ne_zero ha0)
        have hq_dvd_d : d / d.gcd a ∣ d := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d a)
        have hcop_qa : (d / d.gcd a).Coprime (a / d.gcd a) :=
          Nat.coprime_div_gcd_div_gcd hd_pos
        have hmul_dvd : d / d.gcd a ∣ (a / d.gcd a) * b := by
          obtain ⟨c, hc⟩ := hd.1
          have h1 : d.gcd a * (d / d.gcd a * c) = d.gcd a * (a / d.gcd a * b) := by
            rw [← mul_assoc, Nat.mul_div_cancel' (Nat.gcd_dvd_left d a), ← hc, ← mul_assoc,
              Nat.mul_div_cancel' (Nat.gcd_dvd_right d a)]
          exact ⟨c, (Nat.mul_left_cancel hd_pos h1).symm⟩
        have hq_dvd_b : d / d.gcd a ∣ b := hcop_qa.dvd_of_dvd_mul_left hmul_dvd
        have hq_dvd_gb : d / d.gcd a ∣ d.gcd b := Nat.dvd_gcd hq_dvd_d hq_dvd_b
        have := mul_dvd_mul_left (d.gcd a) hq_dvd_gb
        rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d a)] at this
    exact ⟨(d.gcd a, d.gcd b), mem_coe.mpr (mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hda, ha0⟩, Nat.mem_divisors.mpr ⟨hdb, hb0⟩⟩), hd_eq⟩
  · intro ⟨_, _⟩ _; rfl

/-- Multiplicative convolution identity for `mulFn`. -/
lemma mulFn_conv (f₁ f₂ : ℕ → ℕ → ℝ) (hf₁ : ∀ p, f₁ p 0 = 1) (hf₂ : ∀ p, f₂ p 0 = 1)
    {n : ℕ} (hn : n ≠ 0) :
    (∑ d ∈ n.divisors, mulFn f₁ d * mulFn f₂ (n / d)) =
      mulFn (fun p k => ∑ i ∈ range (k + 1), f₁ p i * f₂ p (k - i)) n := by
  induction hcard : n.primeFactors.card generalizing n with
  | zero =>
    have hn1 : n = 1 := by
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn⟩
      rw [Finset.card_eq_zero] at hcard
      rw [hcard] at hmem
      exact Finset.notMem_empty p hmem
    subst hn1
    simp [mulFn]
  | succ c ih =>
    have hne_pf : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne_pf
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    set k := n.factorization p
    have hk : 0 < k := (hp.dvd_iff_one_le_factorization hn).mp (Nat.dvd_of_mem_primeFactors hp_mem)
    set m := n / p ^ k
    have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
    have hnm : p ^ k * m = n := Nat.mul_div_cancel' hpk_dvd
    have hm0 : m ≠ 0 := by intro h; rw [h, mul_zero] at hnm; exact hn hnm.symm
    have hcop : (p ^ k).Coprime m := by
      apply Nat.Coprime.pow_left
      rw [hp.coprime_iff_not_dvd]
      intro hpm
      have hdvd : p ^ (k + 1) ∣ n := by
        rw [← hnm, pow_succ]
        exact mul_dvd_mul_left (p ^ k) hpm
      have hle : k + 1 ≤ k := (hp.pow_dvd_iff_le_factorization hn).mp hdvd
      omega
    have hpf_m : m.primeFactors = n.primeFactors.erase p := by
      have h1 : n.primeFactors = (p ^ k).primeFactors ∪ m.primeFactors := by
        rw [← hnm, Nat.primeFactors_mul (pow_ne_zero k hp.ne_zero) hm0]
      rw [Nat.primeFactors_pow p hk.ne', hp.primeFactors] at h1
      have hpm : p ∉ m.primeFactors := by
        intro hm_p
        have hpm_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hm_p
        exact (hp.coprime_iff_not_dvd.mp
          (Nat.Coprime.coprime_dvd_left (dvd_pow_self p hk.ne') hcop)) hpm_dvd
      ext q
      rw [mem_erase, h1, mem_union, mem_singleton]
      constructor
      · intro hq; exact ⟨fun heq => hpm (heq ▸ hq), Or.inr hq⟩
      · rintro ⟨hqne, rfl | hq⟩
        · exact absurd rfl hqne
        · exact hq
    have hcard_m : m.primeFactors.card = c := by
      rw [hpf_m, card_erase_of_mem hp_mem, hcard]; omega
    rw [← hnm, sum_divisors_mul_coprime (pow_ne_zero k hp.ne_zero) hm0 hcop]
    simp only [Nat.divisors_prime_pow hp]
    have hmul_rhs : mulFn (fun p k => ∑ i ∈ range (k + 1), f₁ p i * f₂ p (k - i)) (p ^ k * m) =
        (∑ i ∈ range (k + 1), f₁ p i * f₂ p (k - i)) *
        mulFn (fun p k => ∑ i ∈ range (k + 1), f₁ p i * f₂ p (k - i)) m := by
      rw [mulFn_mul_coprime _ hcop, mulFn_prime_pow _ hp hk]
    rw [hmul_rhs, ← ih hm0 hcard_m, sum_mul_sum, sum_map]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    refine sum_congr rfl fun d₂ hd₂ => ?_
    have hd₂_dvd : d₂ ∣ m := Nat.dvd_of_mem_divisors hd₂
    have hd₁_dvd : p ^ i ∣ p ^ k := Nat.pow_dvd_pow p (Nat.lt_succ_iff.mp hi)
    have hcop12 : (p ^ i).Coprime d₂ :=
      (hcop.coprime_dvd_left hd₁_dvd).coprime_dvd_right hd₂_dvd
    have hdiv_eq : p ^ k * m / (p ^ i * d₂) = p ^ (k - i) * (m / d₂) := by
      have h1 : p ^ k = p ^ i * p ^ (k - i) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      have h2 : m = d₂ * (m / d₂) := (Nat.mul_div_cancel' hd₂_dvd).symm
      have hne1 : p ^ i * d₂ ≠ 0 :=
        mul_ne_zero (pow_ne_zero i hp.ne_zero) (ne_zero_of_dvd_ne_zero hm0 hd₂_dvd)
      apply Nat.div_eq_of_eq_mul_right (Nat.pos_of_ne_zero hne1)
      calc p ^ k * m = (p ^ i * p ^ (k - i)) * (d₂ * (m / d₂)) := by rw [← h1, ← h2]
        _ = (p ^ i * d₂) * (p ^ (k - i) * (m / d₂)) := by ring
    have hcop_q : (p ^ (k - i)).Coprime (m / d₂) :=
      (hcop.coprime_dvd_left (Nat.pow_dvd_pow p (Nat.sub_le k i))).coprime_dvd_right
        (Nat.div_dvd_of_dvd hd₂_dvd)
    simp only [Function.Embedding.coeFn_mk]
    rw [hdiv_eq, mulFn_mul_coprime _ hcop12, mulFn_mul_coprime _ hcop_q]
    have hf1i : mulFn f₁ (p ^ i) = f₁ p i := by
      rcases eq_or_lt_of_le (Nat.zero_le i) with rfl | hi0
      · simp [mulFn_one, hf₁]
      · exact mulFn_prime_pow f₁ hp hi0
    have hf2i : mulFn f₂ (p ^ (k - i)) = f₂ p (k - i) := by
      rcases eq_or_lt_of_le (Nat.zero_le (k - i)) with h0 | hpos
      · rw [← h0, pow_zero, mulFn_one, hf₂]
      · exact mulFn_prime_pow f₂ hp hpos
    rw [hf1i, hf2i]
    ring

/-- Finitary product upper bound for summing `mulFn` over a set of positive integers. -/
lemma sum_mulFn_le_prod_sum {f : ℕ → ℕ → ℝ} (hf0 : ∀ p, f p 0 = 1) (hf_nn : ∀ p k, 0 ≤ f p k)
    (P : Finset ℕ) (A : Finset ℕ) (S : Finset ℕ)
    (hS_pos : ∀ n ∈ S, n ≠ 0)
    (hS_pf : ∀ n ∈ S, n.primeFactors ⊆ P)
    (hS_exp : ∀ n ∈ S, ∀ p ∈ P, n.factorization p ∈ A) :
    (∑ n ∈ S, mulFn f n) ≤ ∏ p ∈ P, ∑ k ∈ A, f p k := by
  rw [Finset.prod_sum]
  let expMap : ℕ → ∀ p ∈ P, ℕ := fun n p _ => n.factorization p
  have hmem : ∀ n ∈ S, expMap n ∈ P.pi fun _ => A := fun n hn =>
    Finset.mem_pi.mpr fun p hp => hS_exp n hn p hp
  have hinj : Set.InjOn expMap S := by
    intro n₁ hn₁ n₂ hn₂ heq
    have h1 := Nat.prod_factorization_pow_eq_self (hS_pos n₁ hn₁)
    have h2 := Nat.prod_factorization_pow_eq_self (hS_pos n₂ hn₂)
    have hsub1 : n₁.factorization.support ⊆ P := by
      rw [Nat.support_factorization]; exact hS_pf n₁ hn₁
    have hsub2 : n₂.factorization.support ⊆ P := by
      rw [Nat.support_factorization]; exact hS_pf n₂ hn₂
    rw [← h1, ← h2, Finsupp.prod_of_support_subset _ hsub1 _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ hsub2 _ (fun _ _ => pow_zero _)]
    refine prod_congr rfl fun p hp => ?_
    have := congrFun (congrFun heq p) hp
    dsimp [expMap] at this
    rw [this]
  have hval : ∀ n ∈ S, mulFn f n = ∏ p ∈ P.attach, f p.1 (expMap n p.1 p.2) := by
    intro n hn
    simp only [mulFn, hS_pos n hn, ↓reduceIte, expMap]
    rw [prod_attach P (fun p => f p (n.factorization p))]
    refine Finset.prod_subset (hS_pf n hn) fun p _ hp => ?_
    have hz : n.factorization p = 0 := by
      rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact hp
    rw [hz, hf0]
  calc (∑ n ∈ S, mulFn f n)
      = ∑ n ∈ S, ∏ p ∈ P.attach, f p.1 (expMap n p.1 p.2) := sum_congr rfl hval
    _ = ∑ e ∈ S.image expMap, ∏ p ∈ P.attach, f p.1 (e p.1 p.2) :=
        (sum_image (f := fun e : ∀ p ∈ P, ℕ => ∏ p ∈ P.attach, f p.1 (e p.1 p.2)) hinj).symm
    _ ≤ ∑ e ∈ P.pi (fun _ => A), ∏ p ∈ P.attach, f p.1 (e p.1 p.2) := by
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => prod_nonneg fun p _ => hf_nn _ _)
        intro e he
        obtain ⟨n, hn, rfl⟩ := mem_image.mp he
        exact hmem n hn

/-- `divRecip r n = d_r(n) / n`. -/
def divRecip (r n : ℕ) : ℝ :=
  mulFn (fun p k => (mc r k : ℝ) / (p : ℝ) ^ k) n

lemma divRecip_nonneg (r n : ℕ) : 0 ≤ divRecip r n :=
  mulFn_nonneg (fun _ _ => by positivity) n

lemma divRecip_zero (n : ℕ) : divRecip 0 n = if n = 1 then 1 else 0 := by
  by_cases hn0 : n = 0
  · subst hn0; simp [divRecip, mulFn]
  by_cases hn1 : n = 1
  · subst hn1; simp [divRecip, mulFn]
  · simp only [hn1, ↓reduceIte, divRecip, mulFn, hn0]
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
    have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hn0⟩
    have hpos : 0 < n.factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hpd
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine prod_eq_zero hmem ?_
    simp [hk]

lemma divRecip_succ {r n : ℕ} (hn : n ≠ 0) :
    divRecip (r + 1) n = ∑ d ∈ n.divisors, divRecip r d * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) := by
  have hinv : ∀ m : ℕ, m ≠ 0 → mulFn (fun p k => (1 : ℝ) / (p : ℝ) ^ k) m = (1 : ℝ) / (m : ℝ) := by
    intro m hm
    simp only [mulFn, hm, ↓reduceIte]
    rw [prod_div_distrib, prod_const_one]
    congr 1
    have h := Nat.prod_factorization_pow_eq_self hm
    rw [Finsupp.prod, Nat.support_factorization] at h
    simp_rw [← Nat.cast_pow]
    rw [← Nat.cast_prod, h]
  have hconv := mulFn_conv (fun p k => (mc r k : ℝ) / (p : ℝ) ^ k)
    (fun p k => (1 : ℝ) / (p : ℝ) ^ k) (by intro p; simp [mc_zero_right])
    (by intro p; simp) hn
  have hrhs : mulFn (fun p k => ∑ i ∈ range (k + 1),
      ((mc r i : ℝ) / (p : ℝ) ^ i) * ((1 : ℝ) / (p : ℝ) ^ (k - i))) n = divRecip (r + 1) n := by
    simp only [divRecip, mulFn, hn, ↓reduceIte]
    refine prod_congr rfl fun p hp => ?_
    rw [mc, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ n.factorization p := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [mul_one_div, div_div, ← pow_add, Nat.add_sub_of_le hik]
  rw [← hrhs, ← hconv]
  refine sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hnd0 : n / d ≠ 0 := by
    intro h
    have h1 := Nat.mul_div_cancel' hd_dvd
    rw [h, mul_zero] at h1
    exact hn h1.symm
  rw [hinv (n / d) hnd0]
  rfl

/-- Elementary induction: `(log t)^r / r! ≤ ∑_{n ≤ ⌊t⌋} d_r(n) / n` for all `t ≥ 1`. -/
lemma pow_log_div_factorial_le_sum_divRecip (r : ℕ) :
    ∀ t : ℝ, 1 ≤ t → (Real.log t) ^ r / (r.factorial : ℝ) ≤ ∑ n ∈ Icc 1 ⌊t⌋₊, divRecip r n := by
  induction r with
  | zero =>
    intro t ht
    have h1 : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by exact_mod_cast ht)
    rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [sum_eq_single 1]
    · simp [divRecip_zero]
    · intro n _ hn1; simp [divRecip_zero, hn1]
    · intro h; exact absurd (mem_Icc.mpr ⟨le_rfl, h1⟩) h
  | succ r ih =>
    intro t ht
    set N := ⌊t⌋₊
    have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ht)
    have hsum_split : (∑ n ∈ Icc 1 N, divRecip (r + 1) n) =
        ∑ b ∈ Icc 1 N, ((1 : ℝ) / (b : ℝ)) * ∑ a ∈ Icc 1 ⌊t / b⌋₊, divRecip r a := by
      have h1 : (∑ n ∈ Icc 1 N, divRecip (r + 1) n) =
          ∑ n ∈ Icc 1 N, ∑ b ∈ n.divisors, divRecip r (n / b) * ((1 : ℝ) / (b : ℝ)) := by
        refine sum_congr rfl fun n hn => ?_
        have hn0 : n ≠ 0 := by rw [mem_Icc] at hn; omega
        rw [divRecip_succ hn0, ← Nat.sum_div_divisors]
        refine sum_congr rfl fun b hb => ?_
        rw [Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hn0]
      rw [h1]
      trans ∑ b ∈ Icc 1 N, ∑ a ∈ Icc 1 (N / b), divRecip r a * ((1 : ℝ) / (b : ℝ))
      · rw [← Finset.sum_sigma (Icc 1 N) (fun n => n.divisors)
          (fun p : Σ _ : ℕ, ℕ => divRecip r (p.1 / p.2) * ((1 : ℝ) / (p.2 : ℝ)))]
        rw [← Finset.sum_sigma (Icc 1 N) (fun b => Icc 1 (N / b))
          (fun q : Σ _ : ℕ, ℕ => divRecip r q.2 * ((1 : ℝ) / (q.1 : ℝ)))]
        refine sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, b⟩ hp
          simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
          have hb_pos : 0 < b := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
          have hnb_pos : 0 < n / b := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hb_pos
          exact ⟨⟨hb_pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hp.1.2⟩,
            ⟨hnb_pos, Nat.div_le_div_right hp.1.2⟩⟩
        · intro ⟨n₁, b₁⟩ h₁ ⟨n₂, b₂⟩ h₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨rfl, hdiv⟩ := heq
          simp only [mem_coe, mem_sigma, Nat.mem_divisors] at h₁ h₂
          have : n₁ = n₂ := by
            rw [← Nat.mul_div_cancel' h₁.2.1, ← Nat.mul_div_cancel' h₂.2.1, hdiv]
          subst this; rfl
        · intro ⟨b, a⟩ hq
          simp only [mem_coe, mem_sigma, mem_Icc] at hq
          have hab_le : b * a ≤ N := (Nat.mul_le_mul_left b hq.2.2).trans (Nat.mul_div_le N b)
          refine ⟨⟨b * a, b⟩, mem_coe.mpr ?_, ?_⟩
          · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hab_le⟩, dvd_mul_right b a,
              (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
          · simp [Nat.mul_div_cancel_left a hq.1.1]
        · intro ⟨n, b⟩ _; rfl
      · refine sum_congr rfl fun b hb => ?_
        rw [mem_Icc] at hb
        have hb0 : (0 : ℝ) < b := by exact_mod_cast hb.1
        have hfl : ⌊t / (b : ℝ)⌋₊ = N / b := by
          rw [Nat.floor_eq_iff (by positivity)]
          constructor
          · rw [le_div_iff₀ hb0]
            have h1 : ((N / b : ℕ) : ℝ) * (b : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_mul_le_self N b
            exact h1.trans (Nat.floor_le (by linarith))
          · rw [div_lt_iff₀ hb0]
            have h1 : N + 1 ≤ (N / b + 1) * b := by
              have := Nat.lt_div_mul_add (a := N) hb.1
              rw [Nat.add_mul, one_mul]; nlinarith
            have h2 : t < (N : ℝ) + 1 := Nat.lt_floor_add_one t
            have h3 : (N : ℝ) + 1 ≤ ((N / b : ℕ) + 1 : ℝ) * (b : ℝ) := by exact_mod_cast h1
            linarith
        rw [hfl, mul_sum]
        refine sum_congr rfl fun a _ => mul_comm _ _
    rw [hsum_split]
    have hstep_ih : (∑ b ∈ Icc 1 N, ((1 : ℝ) / (b : ℝ)) * ((Real.log (t / b)) ^ r / (r.factorial : ℝ))) ≤
        ∑ b ∈ Icc 1 N, ((1 : ℝ) / (b : ℝ)) * ∑ a ∈ Icc 1 ⌊t / b⌋₊, divRecip r a := by
      refine sum_le_sum fun b hb => ?_
      rw [mem_Icc] at hb
      have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb.1
      have hbt : (b : ℝ) ≤ t := (Nat.cast_le.mpr hb.2).trans (Nat.floor_le (by linarith))
      have htb : 1 ≤ t / (b : ℝ) := (one_le_div hb_pos).mpr hbt
      exact mul_le_mul_of_nonneg_left (ih (t / b) htb) (by positivity)
    refine le_trans ?_ hstep_ih
    -- Pure algebraic telescoping bound: (log t)^(r+1) / (r+1)! ≤ ∑_{b=1}^N (1/b) * (log(t/b))^r / r!
    let f : ℕ → ℝ := fun b =>
      if b ≤ N then (Real.log (t / (b : ℝ))) ^ (r + 1) / ((r + 1).factorial : ℝ) else 0
    have htel : (Real.log t) ^ (r + 1) / ((r + 1).factorial : ℝ) =
        ∑ b ∈ Icc 1 N, (f b - f (b + 1)) := by
      have hico : Icc 1 N = Ico 1 (N + 1) := rfl
      rw [hico, sum_Ico_sub_rev f (by omega : 1 ≤ N + 1)]
      have hf1 : f 1 = (Real.log t) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
        simp [f, hN1]
      have hfN : f (N + 1) = 0 := by simp [f]
      rw [hf1, hfN, sub_zero]
    rw [htel]
    refine sum_le_sum fun b hb => ?_
    rw [mem_Icc] at hb
    have hb_pos : (0 : ℝ) < b := by exact_mod_cast hb.1
    have hbt : (b : ℝ) ≤ t := (Nat.cast_le.mpr hb.2).trans (Nat.floor_le (by linarith))
    set u := Real.log (t / (b : ℝ))
    have hu0 : 0 ≤ u := Real.log_nonneg ((one_le_div hb_pos).mpr hbt)
    set v := if b + 1 ≤ N then Real.log (t / ((b + 1 : ℕ) : ℝ)) else 0
    have hv0 : 0 ≤ v := by
      dsimp [v]
      split_ifs with h
      · exact Real.log_nonneg ((one_le_div (by positivity)).mpr
          ((Nat.cast_le.mpr h).trans (Nat.floor_le (by linarith))))
      · exact le_rfl
    have hvu : v ≤ u := by
      dsimp [v]
      split_ifs with h
      · exact Real.log_le_log (by positivity)
          (div_le_div_of_nonneg_left (by linarith) hb_pos (by exact_mod_cast Nat.le_succ b))
      · exact hu0
    have huv_diff : u - v ≤ 1 / (b : ℝ) := by
      have hlog_step : Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) ≤ 1 / (b : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (by positivity : 0 < ((b + 1 : ℕ) : ℝ) / (b : ℝ))
        have h2 : ((b + 1 : ℕ) : ℝ) / (b : ℝ) - 1 = 1 / (b : ℝ) := by
          push_cast; field_simp [hb_pos.ne']; ring
        linarith
      dsimp [v]
      split_ifs with h
      · have hsub : u - Real.log (t / ((b + 1 : ℕ) : ℝ)) =
            Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          congr 1; field_simp [hb_pos.ne']
        rw [hsub]; exact hlog_step
      · have htb_lt : t < ((b + 1 : ℕ) : ℝ) := by
          have : N < b + 1 := by omega
          exact (Nat.lt_floor_add_one t).trans_le (by exact_mod_cast this)
        have hle : u ≤ Real.log (((b + 1 : ℕ) : ℝ) / (b : ℝ)) :=
          Real.log_le_log (by positivity) (div_le_div_of_nonneg_right htb_lt.le hb_pos.le)
        linarith
    have hpow_diff : u ^ (r + 1) - v ^ (r + 1) ≤ ((r + 1 : ℕ) : ℝ) * (u - v) * u ^ r := by
      have hgeom := geom_sum₂_mul u v (r + 1)
      have hle : (∑ i ∈ range (r + 1), u ^ i * v ^ (r + 1 - 1 - i)) ≤
          ∑ _i ∈ range (r + 1), u ^ r := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_range] at hi
        calc u ^ i * v ^ (r + 1 - 1 - i)
            ≤ u ^ i * u ^ (r - i) := by
              rw [Nat.add_sub_cancel]
              exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv0 hvu _) (pow_nonneg hu0 _)
          _ = u ^ r := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [sum_const, card_range, nsmul_eq_mul] at hle
      have hmul := mul_le_mul_of_nonneg_right hle (sub_nonneg.mpr hvu)
      rw [hgeom] at hmul
      linarith
    have hfb : f b = u ^ (r + 1) / ((r + 1).factorial : ℝ) := by simp [f, hb.2, u]
    have hfb1 : f (b + 1) = v ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      dsimp [f, v]
      split_ifs with h
      · rfl
      · simp
    rw [hfb, hfb1, ← sub_div]
    have hfact : ((r + 1).factorial : ℝ) = ((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact]
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hrf_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
    calc (u ^ (r + 1) - v ^ (r + 1)) / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ))
        ≤ (((r + 1 : ℕ) : ℝ) * (u - v) * u ^ r) / (((r + 1 : ℕ) : ℝ) * (r.factorial : ℝ)) :=
          div_le_div_of_nonneg_right hpow_diff (by positivity)
      _ = (u - v) * (u ^ r / (r.factorial : ℝ)) := by field_simp [hr1_pos.ne', hrf_pos.ne']
      _ ≤ (1 / (b : ℝ)) * (u ^ r / (r.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right huv_diff (by positivity)

/-- Upper bound `∑_{n=1}^N (1/n) ≤ 1 + log N`. -/
lemma sum_inv_le_one_add_log (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, (1 : ℝ) / (n : ℝ)) ≤ 1 + Real.log (N : ℝ) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [sum_insert (by simp)]
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
    have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = 1 / ((k + 1 : ℕ) : ℝ) := by
        push_cast; field_simp [hk_pos.ne', (show (k : ℝ) + 1 ≠ 0 by positivity)]; ring
      linarith
    linarith

/-- Upper bound `∑_{d=1}^N d_K(d) / d ≤ (1 + log N)^K`, hence same for squarefree `K^{ω(d)} / d`. -/
lemma sum_divRecip_le_pow_harmonic (K N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Icc 1 N, divRecip K n) ≤ (1 + Real.log (N : ℝ)) ^ K := by
  induction K with
  | zero =>
    rw [pow_zero, sum_eq_single 1]
    · simp [divRecip_zero]
    · intro n _ hn1; simp [divRecip_zero, hn1]
    · intro h; exact absurd (mem_Icc.mpr ⟨le_rfl, hN⟩) h
  | succ K ih =>
    rw [pow_succ]
    have h1 : (∑ n ∈ Icc 1 N, divRecip (K + 1) n) ≤
        (∑ a ∈ Icc 1 N, divRecip K a) * (∑ b ∈ Icc 1 N, (1 : ℝ) / (b : ℝ)) := by
      rw [sum_mul]
      have hrew : (∑ n ∈ Icc 1 N, divRecip (K + 1) n) =
          ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 (N / a), divRecip K a * ((1 : ℝ) / (b : ℝ)) := by
        trans ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, divRecip K d * ((1 : ℝ) / ((n / d : ℕ) : ℝ))
        · refine sum_congr rfl fun n hn => divRecip_succ (by rw [mem_Icc] at hn; omega)
        rw [← Finset.sum_sigma (Icc 1 N) (fun n => n.divisors)
          (fun p : Σ _ : ℕ, ℕ => divRecip K p.2 * ((1 : ℝ) / ((p.1 / p.2 : ℕ) : ℝ)))]
        rw [← Finset.sum_sigma (Icc 1 N) (fun a => Icc 1 (N / a))
          (fun q : Σ _ : ℕ, ℕ => divRecip K q.1 * ((1 : ℝ) / (q.2 : ℝ)))]
        refine sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
          have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hd_pos
          exact ⟨⟨hd_pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hp.1.2⟩,
            ⟨hnd_pos, Nat.div_le_div_right hp.1.2⟩⟩
        · intro ⟨n₁, d₁⟩ h₁ ⟨n₂, d₂⟩ h₂ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
          obtain ⟨rfl, hdiv⟩ := heq
          simp only [mem_coe, mem_sigma, Nat.mem_divisors] at h₁ h₂
          have : n₁ = n₂ := by
            rw [← Nat.mul_div_cancel' h₁.2.1, ← Nat.mul_div_cancel' h₂.2.1, hdiv]
          subst this; rfl
        · intro ⟨a, b⟩ hq
          simp only [mem_coe, mem_sigma, mem_Icc] at hq
          have hab_le : a * b ≤ N :=
            (Nat.mul_le_mul_left a hq.2.2).trans (Nat.mul_div_le N a)
          refine ⟨⟨a * b, a⟩, mem_coe.mpr ?_, ?_⟩
          · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hab_le⟩, dvd_mul_right a b,
              (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
          · simp [Nat.mul_div_cancel_left b hq.1.1]
        · intro ⟨n, d⟩ _; rfl
      rw [hrew]
      refine sum_le_sum fun a _ => ?_
      rw [mul_sum]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun b _ _ => mul_nonneg (divRecip_nonneg K a) (by positivity))
      intro b hb; rw [mem_Icc] at hb ⊢; exact ⟨hb.1, hb.2.trans (Nat.div_le_self N a)⟩
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have : (1 : ℝ) ≤ N := by exact_mod_cast hN
      linarith [Real.log_nonneg this]
    exact h1.trans (mul_le_mul ih (sum_inv_le_one_add_log N hN)
      (sum_nonneg fun _ _ => by positivity) (pow_nonneg hlog_nn K))

lemma divRecip_of_squarefree {K d : ℕ} (hd : Squarefree d) :
    divRecip K d = ((K : ℝ) ^ d.primeFactors.card) / (d : ℝ) := by
  have hd0 : d ≠ 0 := hd.ne_zero
  simp only [divRecip, mulFn, hd0, ↓reduceIte]
  rw [prod_div_distrib]
  congr 1
  · trans ∏ _p ∈ d.primeFactors, (K : ℝ)
    · refine prod_congr rfl fun p hp => ?_
      have hfac1 : d.factorization p = 1 := by
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hge : 1 ≤ d.factorization p :=
          (hp'.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hp)
        have hle : d.factorization p ≤ 1 := by
          by_contra hgt
          have h2 : 2 ≤ d.factorization p := by omega
          have hdvd : p ^ 2 ∣ d := (hp'.pow_dvd_iff_le_factorization hd0).mpr h2
          rw [sq] at hdvd
          exact hp'.ne_one (Nat.isUnit_iff.mp (hd p hdvd))
        omega
      rw [hfac1, mc_one_right]
    · simp
  · have h := Nat.prod_primeFactors_of_squarefree hd
    have heq : (∏ p ∈ d.primeFactors, (p : ℝ) ^ d.factorization p) =
        ∏ p ∈ d.primeFactors, (p : ℝ) := by
      refine prod_congr rfl fun p hp => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hge : 1 ≤ d.factorization p :=
        (hp'.dvd_iff_one_le_factorization hd0).mp (Nat.dvd_of_mem_primeFactors hp)
      have hle : d.factorization p ≤ 1 := by
        by_contra hgt
        have hdvd : p ^ 2 ∣ d := (hp'.pow_dvd_iff_le_factorization hd0).mpr (by omega)
        rw [sq] at hdvd
        exact hp'.ne_one (Nat.isUnit_iff.mp (hd p hdvd))
      rw [show d.factorization p = 1 by omega, pow_one]
    rw [heq, ← Nat.cast_prod]
    exact_mod_cast h

/- ### Section 2: CRT Counting and Periodic Interval Estimates -/

/-- Number of distinct residues modulo `p` occupied by `H`. -/
def omegaH (H : Finset ℕ) (p : ℕ) : ℕ :=
  (H.image (· % p)).card

/-- A finite shift set `H` is admissible if it omits at least one residue mod every prime. -/
def IsAdmissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → omegaH H p < p

/-- Product polynomial `F_H(n) = ∏_{a ∈ H} (n + a)`. -/
def shiftProd (H : Finset ℕ) (n : ℕ) : ℕ :=
  ∏ a ∈ H, (n + a)

lemma omegaH_pos {H : Finset ℕ} (h0 : 0 ∈ H) (p : ℕ) : 0 < omegaH H p := by
  exact card_pos.mpr ⟨0 % p, mem_image_of_mem _ h0⟩

lemma omegaH_le_card (H : Finset ℕ) (p : ℕ) : omegaH H p ≤ H.card :=
  card_image_le

lemma omegaH_eq_card_of_gt {H : Finset ℕ} {M p : ℕ} (hH : ∀ a ∈ H, a ≤ M) (hp : M < p) :
    omegaH H p = H.card := by
  unfold omegaH
  rw [Finset.card_image_of_injOn]
  intro a ha b hb h
  dsimp only at h
  have ha' : a < p := lt_of_le_of_lt (hH a ha) hp
  have hb' : b < p := lt_of_le_of_lt (hH b hb) hp
  rwa [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at h

/-- CRT bijection `range (a * b) ↔ range a × range b` for coprime `a, b`. -/
lemma card_filter_range_mul_coprime {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : a.Coprime b)
    (P Q : ℕ → Prop) (hP : ∀ x, P x ↔ P (x % a)) (hQ : ∀ x, Q x ↔ Q (x % b)) :
    ((range (a * b)).filter (fun n => P n ∧ Q n)).card =
      ((range a).filter P).card * ((range b).filter Q).card := by
  rw [← card_product]
  refine Finset.card_bij (fun n _ => (n % a, n % b)) ?_ ?_ ?_
  · intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_product, mem_filter, mem_range]
    exact ⟨⟨Nat.mod_lt n ha, (hP n).mp hn.2.1⟩, ⟨Nat.mod_lt n hb, (hQ n).mp hn.2.2⟩⟩
  · intro n₁ h₁ n₂ h₂ heq
    simp only [mem_filter, mem_range] at h₁ h₂
    simp only [Prod.mk.injEq] at heq
    have hmod : n₁ ≡ n₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp heq
    exact Nat.ModEq.eq_of_lt_of_lt hmod h₁.1 h₂.1
  · intro ⟨x, y⟩ hxy
    simp only [mem_product, mem_filter, mem_range] at hxy
    let cr := Nat.chineseRemainder hcop x y
    refine ⟨cr.1 % (a * b), ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      have h1 : cr.1 % (a * b) % a = x := by
        rw [Nat.mod_mul_right_mod, show cr.1 % a = x % a from cr.2.1, Nat.mod_eq_of_lt hxy.1.1]
      have h2 : cr.1 % (a * b) % b = y := by
        rw [Nat.mod_mul_left_mod, show cr.1 % b = y % b from cr.2.2, Nat.mod_eq_of_lt hxy.2.1]
      exact ⟨Nat.mod_lt _ (Nat.mul_pos ha hb), (hP _).mpr (by rw [h1]; exact hxy.1.2),
        (hQ _).mpr (by rw [h2]; exact hxy.2.2)⟩
    · simp only [Prod.mk.injEq]
      exact ⟨by rw [Nat.mod_mul_right_mod, show cr.1 % a = x % a from cr.2.1, Nat.mod_eq_of_lt hxy.1.1],
             by rw [Nat.mod_mul_left_mod, show cr.1 % b = y % b from cr.2.2, Nat.mod_eq_of_lt hxy.2.1]⟩

/-- For a prime `p`, the number of `r ∈ range p` with `p ∣ shiftProd H r` is `omegaH H p`. -/
lemma card_filter_dvd_shiftProd_prime (H : Finset ℕ) {p : ℕ} (hp : p.Prime) :
    ((range p).filter (fun r => p ∣ shiftProd H r)).card = omegaH H p := by
  unfold omegaH
  refine Finset.card_bij (fun r _ => (p - r) % p) ?_ ?_ ?_
  · intro r hr
    simp only [mem_filter, mem_range] at hr
    rw [shiftProd, hp.prime.dvd_finsetProd_iff] at hr
    obtain ⟨a, haH, hpa⟩ := hr.2
    refine mem_image.mpr ⟨a, haH, ?_⟩
    have hsum : (r + a % p) % p = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      exact Nat.dvd_iff_mod_eq_zero.mp hpa
    have ham : a % p < p := Nat.mod_lt a hp.pos
    have hrlt : r < p := hr.1
    by_cases hr0 : r = 0
    · subst hr0; simp at hsum ⊢; omega
    · have : (p - r) % p = p - r := Nat.mod_eq_of_lt (by omega)
      rw [this]
      have : r + a % p = p := by
        have hlt2 : r + a % p < 2 * p := by omega
        have hpos2 : 0 < r + a % p := by omega
        have hdvd2 : p ∣ r + a % p := Nat.dvd_iff_mod_eq_zero.mpr hsum
        obtain ⟨k, hk⟩ := hdvd2
        have hk1 : k = 1 := by nlinarith
        subst hk1; omega
      omega
  · intro r₁ h₁ r₂ h₂ heq
    simp only [mem_filter, mem_range] at h₁ h₂
    by_cases hr1 : r₁ = 0 <;> by_cases hr2 : r₂ = 0
    · omega
    · subst hr1; simp only [Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega : p - r₂ < p)] at heq; omega
    · subst hr2; simp only [Nat.sub_zero, Nat.mod_self] at heq
      rw [Nat.mod_eq_of_lt (by omega : p - r₁ < p)] at heq; omega
    · rw [Nat.mod_eq_of_lt (by omega : p - r₁ < p), Nat.mod_eq_of_lt (by omega : p - r₂ < p)] at heq
      omega
  · intro y hy
    obtain ⟨a, haH, rfl⟩ := mem_image.mp hy
    have ham : a % p < p := Nat.mod_lt a hp.pos
    let r := (p - a % p) % p
    refine ⟨r, ?_, ?_⟩
    · simp only [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hp.pos, ?_⟩
      rw [shiftProd, hp.prime.dvd_finsetProd_iff]
      refine ⟨a, haH, ?_⟩
      rw [Nat.dvd_iff_mod_eq_zero]
      by_cases ha0 : a % p = 0
      · simp [r, ha0]
      · have hr_eq : r = p - a % p := Nat.mod_eq_of_lt (by omega)
        rw [hr_eq, Nat.add_mod, Nat.mod_eq_of_lt (by omega : p - a % p < p)]
        have : p - a % p + a % p = p := by omega
        rw [this, Nat.mod_self]
    · by_cases ha0 : a % p = 0
      · simp [r, ha0]
      · have hr_eq : r = p - a % p := Nat.mod_eq_of_lt (by omega)
        have hpr : p - r = a % p := by omega
        rw [hpr, Nat.mod_eq_of_lt ham]

/-- For any squarefree `d`, the number of `r ∈ range d` with `d ∣ shiftProd H r` is `∏_{p ∣ d} omegaH H p`. -/
lemma card_filter_dvd_shiftProd_squarefree (H : Finset ℕ) {d : ℕ} (hd : Squarefree d) :
    ((range d).filter (fun r => d ∣ shiftProd H r)).card = ∏ p ∈ d.primeFactors, omegaH H p := by
  have hd0 : d ≠ 0 := hd.ne_zero
  induction hcard : d.primeFactors.card generalizing d with
  | zero =>
    have hd1 : d = 1 := by
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
      rw [Finset.card_eq_zero] at hcard
      rw [hcard] at hmem
      exact Finset.notMem_empty p hmem
    subst hd1; simp
  | succ c ih =>
    have hne : d.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp_mem
    set m := d / p
    have hpm : p * m = d := Nat.mul_div_cancel' hpd
    have hm_sq : Squarefree m := Squarefree.squarefree_of_dvd ⟨p, by linarith⟩ hd
    have hcop : p.Coprime m := by
      rw [hp.coprime_iff_not_dvd]
      intro hpm'
      have : p * p ∣ d := by rw [← hpm]; exact mul_dvd_mul_left p hpm'
      exact hp.ne_one (Nat.isUnit_iff.mp (hd p this))
    have hpf_m : m.primeFactors = d.primeFactors.erase p := by
      have h1 : d.primeFactors = p.primeFactors ∪ m.primeFactors := by
        rw [← hpm, Nat.primeFactors_mul hp.ne_zero hm_sq.ne_zero]
      rw [hp.primeFactors] at h1
      have hpm_not : p ∉ m.primeFactors := by
        intro h; exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
      ext q
      rw [mem_erase, h1, mem_union, mem_singleton]
      constructor
      · intro hq; exact ⟨fun heq => hpm_not (heq ▸ hq), Or.inr hq⟩
      · rintro ⟨hqne, rfl | hq⟩
        · exact absurd rfl hqne
        · exact hq
    have hcard_m : m.primeFactors.card = c := by
      rw [hpf_m, card_erase_of_mem hp_mem, hcard]; omega
    have hmod_shift : ∀ k x, k ∣ shiftProd H x ↔ k ∣ shiftProd H (x % k) := by
      intro k x
      have hcong : shiftProd H x ≡ shiftProd H (x % k) [MOD k] := by
        unfold shiftProd
        have : ∀ a ∈ H, x + a ≡ x % k + a [MOD k] := fun a _ =>
          Nat.ModEq.add_right a (Nat.mod_modEq x k).symm
        clear * - this
        induction H using Finset.induction with
        | empty => simp [Nat.ModEq]
        | insert a s ha ihs =>
          rw [prod_insert ha, prod_insert ha]
          exact Nat.ModEq.mul (this a (mem_insert_self a s))
            (ihs fun b hb => this b (mem_insert_of_mem hb))
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hcong]
    rw [← hpm]
    have hfilt : (range (p * m)).filter (fun r => p * m ∣ shiftProd H r) =
        (range (p * m)).filter (fun r => p ∣ shiftProd H r ∧ m ∣ shiftProd H r) := by
      ext r; simp only [mem_filter]
      exact and_congr_right fun _ =>
        ⟨fun hab => ⟨dvd_trans (dvd_mul_right p m) hab, dvd_trans (dvd_mul_left m p) hab⟩,
         fun ⟨ha, hb⟩ => hcop.mul_dvd_of_dvd_of_dvd ha hb⟩
    rw [hfilt]
    have hcrt := card_filter_range_mul_coprime hp.pos (Nat.pos_of_ne_zero hm_sq.ne_zero) hcop
      (fun r => p ∣ shiftProd H r) (fun r => m ∣ shiftProd H r) (hmod_shift p) (hmod_shift m)
    have hfilt_eq : ((range (p * m)).filter (fun r => p ∣ shiftProd H r ∧ m ∣ shiftProd H r)).card =
        ((range p).filter (fun r => p ∣ shiftProd H r)).card *
        ((range m).filter (fun r => m ∣ shiftProd H r)).card := by convert hcrt
    rw [hfilt_eq, card_filter_dvd_shiftProd_prime H hp, ih hm_sq hm_sq.ne_zero hcard_m]
    rw [hpm, ← prod_erase_mul _ _ hp_mem, ← hpf_m, mul_comm]

/-- Periodic counting error on an interval `Ico a (a + M)`. -/
lemma periodic_count_error {d : ℕ} (hd : 0 < d) (P : ℕ → Prop) [DecidablePred P]
    (hper : ∀ n, P (n + d) ↔ P n) (a M : ℕ) :
    |(((Ico a (a + M)).filter P).card : ℝ) -
      (M : ℝ) * ((((range d).filter P).card : ℝ) / (d : ℝ))| ≤ (((range d).filter P).card : ℝ) := by
  set c := ((range d).filter P).card
  have hshift : ∀ s : ℕ, ((Ico s (s + d)).filter P).card = c := by
    intro s
    have hmod : ∀ n, P n ↔ P (n % d) := by
      intro n
      have h1 : ∀ q r, P (r + q * d) ↔ P r := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.succ_mul, ← Nat.add_assoc, hper, ih]
      conv_lhs => rw [← Nat.mod_add_div n d, mul_comm d]
      exact h1 (n / d) (n % d)
    refine Finset.card_bij (fun n _ => n % d) ?_ ?_ ?_
    · intro n hn; simp only [mem_filter, mem_Ico, mem_range] at hn ⊢
      exact ⟨Nat.mod_lt n hd, (hmod n).mp hn.2⟩
    · intro n₁ h₁ n₂ h₂ heq
      simp only [mem_filter, mem_Ico] at h₁ h₂
      have hdvd : d ∣ (if n₁ ≤ n₂ then n₂ - n₁ else n₁ - n₂) := by
        split_ifs with hle
        · rw [Nat.dvd_iff_mod_eq_zero]; exact Nat.sub_mod_eq_zero_of_mod_eq heq.symm
        · rw [Nat.dvd_iff_mod_eq_zero]; exact Nat.sub_mod_eq_zero_of_mod_eq heq
      split_ifs at hdvd with hle
      · have hlt : n₂ - n₁ < d := by omega
        have : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
      · have hlt : n₁ - n₂ < d := by omega
        have : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        omega
    · intro r hr
      simp only [mem_filter, mem_range] at hr
      let k := (s / d) * d + r
      let n := if s ≤ k then k else k + d
      have hn_mem : n ∈ Ico s (s + d) := by
        have hsd : (s / d) * d ≤ s := Nat.div_mul_le_self s d
        have hsd' : s < (s / d) * d + d := by
          have := Nat.lt_div_mul_add (a := s) hd; nlinarith
        dsimp [n, k]; split_ifs <;> simp only [mem_Ico] <;> omega
      have hn_mod : n % d = r := by
        dsimp [n, k]
        split_ifs
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
        · rw [Nat.add_mod_right, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.1]
      exact ⟨n, mem_filter.mpr ⟨hn_mem, (hmod n).mpr (by rw [hn_mod]; exact hr.2)⟩, hn_mod⟩
  set q := M / d
  set rem := M % d
  have hM : M = q * d + rem := (Nat.div_add_mod' M d).symm
  have hrem_lt : rem < d := Nat.mod_lt M hd
  have hblocks : ∀ k : ℕ, ((Ico a (a + k * d)).filter P).card = k * c := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ico a (a + (k + 1) * d) = Ico a (a + k * d) ∪ Ico (a + k * d) (a + k * d + d) := by
        rw [Ico_union_Ico_eq_Ico (by omega) (by omega)]
        congr 1; ring
      rw [hsplit, filter_union, card_union_of_disjoint
        (disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)), ih, hshift, Nat.succ_mul]
  have hlo : q * c ≤ ((Ico a (a + M)).filter P).card := by
    rw [← hblocks q]
    exact card_le_card (filter_subset_filter _ (Ico_subset_Ico_right (by omega)))
  have hhi : ((Ico a (a + M)).filter P).card ≤ (q + 1) * c := by
    rw [← hblocks (q + 1)]
    refine card_le_card (filter_subset_filter _ (Ico_subset_Ico_right ?_))
    rw [Nat.succ_mul]; omega
  have hloR : (q : ℝ) * c ≤ (((Ico a (a + M)).filter P).card : ℝ) := by exact_mod_cast hlo
  have hhiR : (((Ico a (a + M)).filter P).card : ℝ) ≤ ((q : ℝ) + 1) * c := by exact_mod_cast hhi
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_lo : (q : ℝ) * d ≤ (M : ℝ) := by exact_mod_cast (by omega : q * d ≤ M)
  have hM_hi : (M : ℝ) ≤ ((q : ℝ) + 1) * d := by
    have : M ≤ (q + 1) * d := by rw [Nat.succ_mul]; omega
    exact_mod_cast this
  have hmain_lo : (q : ℝ) * c ≤ (M : ℝ) * ((c : ℝ) / (d : ℝ)) := by
    have := mul_le_mul_of_nonneg_right hM_lo (div_nonneg (Nat.cast_nonneg c) hd_pos.le)
    have heq : (q : ℝ) * (d : ℝ) * ((c : ℝ) / (d : ℝ)) = (q : ℝ) * (c : ℝ) := by
      rw [mul_assoc, mul_div_cancel₀ _ hd_pos.ne']
    linarith
  have hmain_hi : (M : ℝ) * ((c : ℝ) / (d : ℝ)) ≤ ((q : ℝ) + 1) * c := by
    have := mul_le_mul_of_nonneg_right hM_hi (div_nonneg (Nat.cast_nonneg c) hd_pos.le)
    have heq : ((q : ℝ) + 1) * (d : ℝ) * ((c : ℝ) / (d : ℝ)) = ((q : ℝ) + 1) * (c : ℝ) := by
      rw [mul_assoc, mul_div_cancel₀ _ hd_pos.ne']
    linarith
  rw [abs_le]
  constructor <;> linarith

/-- CRT upper bound on `{n ∈ Icc 1 M | n % Q = c % Q ∧ d ∣ n}` when `d.Coprime Q`. -/
lemma card_filter_mod_and_dvd_le {Q d M : ℕ} (hQ : 0 < Q) (hd : 0 < d) (hcop : d.Coprime Q)
    (c : ℕ) :
    (((Icc 1 M).filter (fun n => n % Q = c % Q ∧ d ∣ n)).card : ℝ) ≤
      (M : ℝ) / ((d : ℝ) * (Q : ℝ)) + 1 := by
  let P : ℕ → Prop := fun n => n % Q = c % Q ∧ d ∣ n
  have hper : ∀ n, P (n + d * Q) ↔ P n := by
    intro n
    simp only [P]
    constructor <;> rintro ⟨h1, h2⟩
    · refine ⟨?_, ?_⟩
      · rwa [Nat.add_mul_mod_self_right] at h1
      · exact (Nat.dvd_add_left (dvd_mul_right d Q)).mp h2
    · refine ⟨?_, ?_⟩
      · rwa [Nat.add_mul_mod_self_right]
      · exact dvd_add h2 (dvd_mul_right d Q)
  have hc_card : ((range (d * Q)).filter P).card = 1 := by
    have hP1 : ∀ x, d ∣ x ↔ d ∣ x % d := fun x => by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, Nat.mod_mod]
    have hP2 : ∀ x, x % Q = c % Q ↔ (x % Q) % Q = c % Q := fun x => by rw [Nat.mod_mod]
    have hswap : (range (d * Q)).filter P = (range (d * Q)).filter (fun n => d ∣ n ∧ n % Q = c % Q) := by
      ext n; simp [P, and_comm]
    rw [hswap]
    have hcrt := card_filter_range_mul_coprime hd hQ hcop (fun n => d ∣ n) (fun n => n % Q = c % Q) hP1 hP2
    have hcrt' : ((range (d * Q)).filter (fun n => d ∣ n ∧ n % Q = c % Q)).card =
        ((range d).filter (fun n => d ∣ n)).card * ((range Q).filter (fun n => n % Q = c % Q)).card := by
      convert hcrt
    rw [hcrt']
    have h1 : ((range d).filter (fun n => d ∣ n)).card = 1 := by
      rw [show (range d).filter (fun n => d ∣ n) = {0} by
        ext n; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hn, hdvd⟩; exact Nat.eq_zero_of_dvd_of_lt hdvd hn
        · rintro rfl; exact ⟨hd, dvd_zero d⟩]
      simp
    have h2 : ((range Q).filter (fun n => n % Q = c % Q)).card = 1 := by
      rw [show (range Q).filter (fun n => n % Q = c % Q) = {c % Q} by
        ext n; simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hn, hmod⟩; rw [Nat.mod_eq_of_lt hn] at hmod; exact hmod
        · rintro rfl; exact ⟨Nat.mod_lt c hQ, Nat.mod_mod c Q⟩]
      simp
    rw [h1, h2, mul_one]
  have herr := periodic_count_error (Nat.mul_pos hd hQ) P hper 1 M
  have hico : Ico 1 (1 + M) = Icc 1 M := by ext x; simp only [mem_Ico, mem_Icc]; omega
  rw [hico, hc_card, Nat.cast_one, Nat.cast_mul] at herr
  have hle := (abs_le.mp herr).2
  linarith [show (M : ℝ) * (1 / ((d : ℝ) * (Q : ℝ))) = (M : ℝ) / ((d : ℝ) * (Q : ℝ)) by ring]

lemma card_filter_mod_le {Q M : ℕ} (hQ : 0 < Q) (c : ℕ) :
    (((Icc 1 M).filter (fun n => n % Q = c % Q)).card : ℝ) ≤ (M : ℝ) / (Q : ℝ) + 1 := by
  have h := card_filter_mod_and_dvd_le (M := M) hQ Nat.one_pos (Nat.coprime_one_left Q) c
  simpa using h

/- ### Section 3: Selberg Upper Sieve and Lower Bound on `S(z; H)` -/

/-- Prime counting function for an `r`-tuple `H`. -/
def piTuple (Y : ℕ) (H : Finset ℕ) : ℕ :=
  ((range Y).filter (fun n => ∀ a ∈ H, Nat.Prime (n + a))).card

/-- Singular series upper factor `Ψ(H) = ∏_{p ≤ 2W} (p / (p - 1))^{r - ω_H(p)}`. -/
def psiFactor (W r : ℕ) (H : Finset ℕ) : ℝ :=
  ∏ p ∈ primesLE (2 * W), ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaH H p)

/-- Optimal Selberg sieve upper bound on `piTuple Y H` for admissible `H`. -/
lemma selberg_sieve_admissible {Y z : ℕ} (hz : 2 ≤ z) {H : Finset ℕ}
    (h0 : 0 ∈ H) (hadm : IsAdmissible H) :
    let P := primorial z
    let nu : ArithmeticFunction ℝ :=
      ArithmeticFunction.prodPrimeFactors (fun p => (omegaH H p : ℝ) / (p : ℝ))
    let g : ℕ → ℝ := fun d => nu d * ∏ p ∈ d.primeFactors, (1 - nu p)⁻¹
    let S := ∑ l ∈ (divisors P).filter (· ≤ z), g l
    0 < S ∧ (piTuple Y H : ℝ) ≤ (z + 1 : ℝ) + (Y : ℝ) / S + (z : ℝ) ^ 4 := by
  intro P nu g S
  have hP_sq : Squarefree P := squarefree_primorial z
  have hP_ne0 : P ≠ 0 := hP_sq.ne_zero
  have hnu_mult : nu.IsMultiplicative := ArithmeticFunction.IsMultiplicative.prodPrimeFactors _
  have hnu_prime : ∀ p : ℕ, p.Prime → nu p = (omegaH H p : ℝ) / (p : ℝ) := by
    intro p hp
    simp only [nu, ArithmeticFunction.prodPrimeFactors_apply hp.ne_zero, hp.primeFactors,
      prod_singleton]
  have hnu_pos : ∀ p : ℕ, p.Prime → p ∣ P → 0 < nu p := by
    intro p hp _
    rw [hnu_prime p hp]
    exact div_pos (by exact_mod_cast omegaH_pos h0 p) (by exact_mod_cast hp.pos)
  have hnu_lt1 : ∀ p : ℕ, p.Prime → p ∣ P → nu p < 1 := by
    intro p hp _
    rw [hnu_prime p hp, div_lt_one (by exact_mod_cast hp.pos)]
    exact_mod_cast hadm p hp
  -- Build the BoundingSieve on `support = (Ico 1 Y).image (shiftProd H)`
  have hinj_F : Set.InjOn (shiftProd H) (Ico 1 Y) := by
    intro n₁ hn₁ n₂ hn₂ heq
    rw [mem_coe, mem_Ico] at hn₁ hn₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : shiftProd H n₁ < shiftProd H n₂ := by
        unfold shiftProd
        exact Finset.prod_lt_prod_of_nonempty (fun a _ => by omega) (fun a _ => by omega) ⟨0, h0⟩
      omega
    · have : shiftProd H n₂ < shiftProd H n₁ := by
        unfold shiftProd
        exact Finset.prod_lt_prod_of_nonempty (fun a _ => by omega) (fun a _ => by omega) ⟨0, h0⟩
      omega
  let s : BoundingSieve :=
    { support := (Ico 1 Y).image (shiftProd H)
      prodPrimes := P
      prodPrimes_squarefree := hP_sq
      weights := fun _ => 1
      weights_nonneg := fun _ => zero_le_one
      totalMass := ((Y - 1 : ℕ) : ℝ)
      nu := nu
      nu_mult := hnu_mult
      nu_pos_of_prime := hnu_pos
      nu_lt_one_of_prime := hnu_lt1 }
  have hg_eq : ∀ d, s.selbergTerms d = g d := fun d => s.selbergTerms_apply d
  let Dz := (divisors P).filter (· ≤ z)
  have h1_Dz : 1 ∈ Dz := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hP_ne0, by omega⟩
  have hg_pos : ∀ l ∈ Dz, 0 < g l := fun l hl => by
    rw [← hg_eq]; exact s.selbergTerms_pos (Nat.dvd_of_mem_divisors (mem_filter.mp hl).1)
  have hS_pos : 0 < S := sum_pos hg_pos ⟨1, h1_Dz⟩
  refine ⟨hS_pos, ?_⟩
  -- Step A: piTuple Y H ≤ (z + 1) + s.siftedSum
  have hpi_le : (piTuple Y H : ℝ) ≤ (z + 1 : ℝ) + s.siftedSum := by
    have hcard_split : piTuple Y H ≤ (z + 1) + ((Ico 1 Y).filter (fun n => P.Coprime (shiftProd H n))).card := by
      let A := (range Y).filter (fun n => ∀ a ∈ H, Nat.Prime (n + a))
      let A₁ := A.filter (· ≤ z)
      let A₂ := A.filter (fun n => z < n)
      have hA_eq : A.card = A₁.card + A₂.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
        congr 1; ext n; simp only [mem_union, mem_filter]
        exact ⟨fun h => by by_cases hz' : n ≤ z; exact Or.inl ⟨h, hz'⟩; exact Or.inr ⟨h, by omega⟩,
               by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      have hA1_le : A₁.card ≤ z + 1 := by
        calc A₁.card ≤ (range (z + 1)).card := card_le_card fun n hn => by
              simp only [A₁, mem_filter, mem_range] at hn ⊢; omega
          _ = z + 1 := card_range (z + 1)
      have hA2_le : A₂.card ≤ ((Ico 1 Y).filter (fun n => P.Coprime (shiftProd H n))).card := by
        refine card_le_card fun n hn => ?_
        simp only [A₂, A, mem_filter, mem_range, mem_Ico] at hn ⊢
        refine ⟨⟨by omega, hn.1.1⟩, ?_⟩
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hgcd
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgcd
        have hpP : p ∣ P := hpd.trans (Nat.gcd_dvd_left _ _)
        have hpF : p ∣ shiftProd H n := hpd.trans (Nat.gcd_dvd_right _ _)
        have hp_le_z : p ≤ z := (hp.dvd_primorial_iff).mp hpP
        rw [shiftProd, hp.prime.dvd_finsetProd_iff] at hpF
        obtain ⟨a, haH, hpa⟩ := hpF
        have hprime_na : Nat.Prime (n + a) := hn.1.2 a haH
        have hp_eq : p = n + a := (Nat.prime_dvd_prime_iff_eq hp hprime_na).mp hpa
        omega
      change A.card ≤ _
      omega
    have hsifted_eq : s.siftedSum = (((Ico 1 Y).filter (fun n => P.Coprime (shiftProd H n))).card : ℝ) := by
      change (∑ m ∈ (Ico 1 Y).image (shiftProd H), if P.Coprime m then (1 : ℝ) else 0) = _
      rw [sum_image hinj_F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hsifted_eq]
    exact_mod_cast hcard_split
  -- Step B: Define optimal Selberg weights w
  let w : ℕ → ℝ := fun d =>
    if d ∣ P ∧ d ≤ z then
      ((μ d : ℝ) / (S * nu d)) * ∑ l ∈ Dz, if d ∣ l then g l else 0
    else 0
  have hw1 : w 1 = 1 := by
    have h1d : 1 ∣ P ∧ 1 ≤ z := ⟨one_dvd P, by omega⟩
    simp only [w, h1d, and_self, ↓reduceIte, ArithmeticFunction.moebius_apply_one,
      Int.cast_one, hnu_mult.map_one, mul_one, one_dvd]
    have hsumS : (∑ l ∈ Dz, g l) = S := rfl
    rw [hsumS, one_div_mul_cancel hS_pos.ne']
  -- Step C: mainSum (lambdaSquared w) = 1 / S
  have hmain : s.mainSum (lambdaSquared w) = 1 / S := by
    rw [s.mainSum_lambdaSquared_eq_sum_mul_sum_sq w]
    have hinner : ∀ l ∈ divisors P,
        (∑ d ∈ divisors P, if l ∣ d then nu d * w d else 0) =
        if l ≤ z then (μ l : ℝ) * g l / S else 0 := by
      intro l hl
      have hlP : l ∣ P := Nat.dvd_of_mem_divisors hl
      have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hlP hP_sq
      have hterm : ∀ d ∈ divisors P,
          (if l ∣ d then nu d * w d else 0) =
          if d ∈ Dz ∧ l ∣ d then ((μ d : ℝ) / S) * ∑ m ∈ Dz, if d ∣ m then g m else 0 else 0 := by
        intro d hd
        have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
        have hnu_ne : nu d ≠ 0 := s.nu_ne_zero hdP
        by_cases hdz : d ≤ z
        · have hdDz : d ∈ Dz := mem_filter.mpr ⟨hd, hdz⟩
          by_cases hld : l ∣ d
          · simp only [hld, hdDz, hdP, hdz, and_self, ↓reduceIte, w]
            field_simp [hS_pos.ne', hnu_ne]
          · simp [hld]
        · have hdDz : d ∉ Dz := by simp [Dz, hdz]
          simp [w, hdz, hdDz]
      rw [sum_congr rfl hterm, ← sum_filter]
      have hfilt : (divisors P).filter (fun d => d ∈ Dz ∧ l ∣ d) = Dz.filter (l ∣ ·) := by
        ext d; simp only [mem_filter, Dz]; tauto
      rw [hfilt]
      simp_rw [mul_sum, mul_ite, mul_zero]
      rw [sum_comm]
      have hswap : ∀ m ∈ Dz,
          (∑ d ∈ Dz.filter (l ∣ ·), if d ∣ m then (μ d : ℝ) / S * g m else 0) =
          if m = l then (μ l : ℝ) * g l / S else 0 := by
        intro m hm
        have hmP : m ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hm).1
        have hmz : m ≤ z := (mem_filter.mp hm).2
        have hm_sq : Squarefree m := Squarefree.squarefree_of_dvd hmP hP_sq
        by_cases hlm : l ∣ m
        · have hset : (Dz.filter (l ∣ ·)).filter (· ∣ m) = (m / l).divisors.image (l * ·) := by
            ext d
            simp only [mem_filter, mem_image, Nat.mem_divisors, Dz]
            constructor
            · rintro ⟨⟨⟨_, _⟩, hld⟩, hdm⟩
              obtain ⟨e, rfl⟩ := hld
              have hm0 : m ≠ 0 := hm_sq.ne_zero
              have hl0 : l ≠ 0 := hl_sq.ne_zero
              have he_dvd : e ∣ m / l := by
                obtain ⟨c, hc⟩ := hdm
                refine ⟨c, ?_⟩
                have : l * (e * c) = l * (m / l) := by
                  rw [← mul_assoc, ← hc, Nat.mul_div_cancel' hlm]
                exact (Nat.mul_right_inj hl0).mp this |>.symm
              have hml0 : m / l ≠ 0 := by
                intro h; have := Nat.mul_div_cancel' hlm; rw [h, mul_zero] at this; exact hm0 this.symm
              exact ⟨e, ⟨he_dvd, hml0⟩, rfl⟩
            · rintro ⟨e, ⟨he_dvd, _⟩, rfl⟩
              have hlem : l * e ∣ m := by
                have := mul_dvd_mul_left l he_dvd
                rwa [Nat.mul_div_cancel' hlm] at this
              have hle_le : l * e ≤ z :=
                (Nat.le_of_dvd (Nat.pos_of_ne_zero hm_sq.ne_zero) hlem).trans hmz
              exact ⟨⟨⟨⟨hlem.trans hmP, hP_ne0⟩, hle_le⟩, dvd_mul_right l e⟩, hlem⟩
          rw [← sum_filter, hset, sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hl_sq.ne_zero) h)]
          have hmu_split : ∀ e ∈ (m / l).divisors, (μ (l * e) : ℝ) = (μ l : ℝ) * (μ e : ℝ) := by
            intro e he
            have hlem : l * e ∣ m := by
              have := mul_dvd_mul_left l (Nat.dvd_of_mem_divisors he)
              rwa [Nat.mul_div_cancel' hlm] at this
            have hle_sq : Squarefree (l * e) := Squarefree.squarefree_of_dvd hlem hm_sq
            have hcop_le : l.Coprime e := Nat.coprime_of_squarefree_mul hle_sq
            exact_mod_cast ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_le
          calc (∑ e ∈ (m / l).divisors, (μ (l * e) : ℝ) / S * g m)
              = ((μ l : ℝ) * g m / S) * ∑ e ∈ (m / l).divisors, (μ e : ℝ) := by
                rw [mul_sum]
                refine sum_congr rfl fun e he => ?_
                rw [hmu_split e he]; ring
            _ = if m = l then (μ l : ℝ) * g l / S else 0 := by
                rw [sum_divisors_moebius_real]
                have hiff : m / l = 1 ↔ m = l := by
                  constructor
                  · intro h; have := Nat.mul_div_cancel' hlm; rw [h, mul_one] at this; exact this.symm
                  · intro h; subst h; exact Nat.div_self (Nat.pos_of_ne_zero hl_sq.ne_zero)
                by_cases hml : m = l
                · subst hml; simp [hiff.mpr rfl]
                · simp [hml, mt hiff.mp hml]
        · have hne : m ≠ l := fun h => hlm (h ▸ dvd_refl l)
          rw [if_neg hne]
          refine sum_eq_zero fun d hd => ?_
          rw [mem_filter] at hd
          rw [if_neg fun hdm => hlm (hd.2.trans hdm)]
      rw [sum_congr rfl hswap]
      by_cases hlz : l ≤ z
      · have hlDz : l ∈ Dz := mem_filter.mpr ⟨hl, hlz⟩
        rw [if_pos hlz, sum_ite_eq' Dz l, if_pos hlDz]
      · have hlDz : l ∉ Dz := by simp [Dz, hlz]
        rw [if_neg hlz, sum_ite_eq' Dz l, if_neg hlDz]
    calc (∑ l ∈ divisors P, (s.selbergTerms l)⁻¹ *
          (∑ d ∈ divisors P, if l ∣ d then nu d * w d else 0) ^ 2)
        = ∑ l ∈ divisors P, (g l)⁻¹ * (if l ≤ z then ((μ l : ℝ) * g l / S) ^ 2 else 0) := by
          refine sum_congr rfl fun l hl => ?_
          rw [hg_eq, hinner l hl]
          split_ifs <;> simp
      _ = ∑ l ∈ Dz, (g l)⁻¹ * ((μ l : ℝ) * g l / S) ^ 2 := by
          simp only [mul_ite, mul_zero, ← sum_filter]; rfl
      _ = ∑ l ∈ Dz, g l / S ^ 2 := by
          refine sum_congr rfl fun l hl => ?_
          have hlP : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hlP hP_sq
          have hmu_sq : (μ l : ℝ) ^ 2 = 1 := by
            have h1 : (μ l) ^ 2 = 1 := by
              rw [ArithmeticFunction.moebius_apply_of_squarefree hl_sq]
              have : ((-1 : ℤ) ^ ArithmeticFunction.cardFactors l) ^ 2 = 1 := by
                rw [← pow_mul, mul_comm, pow_mul]; norm_num
              exact this
            exact_mod_cast h1
          have hgl_ne : g l ≠ 0 := (hg_pos l hl).ne'
          rw [div_pow, mul_pow, hmu_sq, one_mul]
          field_simp [hgl_ne, hS_pos.ne']
      _ = S / S ^ 2 := by rw [← sum_div]
      _ = 1 / S := by field_simp [hS_pos.ne']
  -- Step D: |w d| ≤ 1 for all d
  have hw_le_one : ∀ d, |w d| ≤ 1 := by
    intro d
    by_cases hd : d ∣ P ∧ d ≤ z
    · obtain ⟨hdP, hdz⟩ := hd
      have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sq
      have hmu_abs : |(μ d : ℝ)| = 1 := by
        rw [ArithmeticFunction.moebius_apply_of_squarefree hd_sq]
        simp
      have hnu_pos_d : 0 < nu d := s.nu_pos_of_dvd_prodPrimes hdP
      have hsum_nn : 0 ≤ ∑ l ∈ Dz, if d ∣ l then g l else 0 :=
        sum_nonneg fun l hl => by split_ifs; exact (hg_pos l hl).le; exact le_rfl
      simp only [w, hdP, hdz, and_self, ↓reduceIte, abs_mul, abs_div, hmu_abs,
        abs_of_pos (mul_pos hS_pos hnu_pos_d), abs_of_nonneg hsum_nn]
      rw [div_mul_eq_mul_div, one_mul, div_le_one (mul_pos hS_pos hnu_pos_d)]
      -- Show (1 / nu d) * ∑_{l ∈ Dz, d ∣ l} g l ≤ S using g d / nu d = ∑_{e ∣ d} g e
      have hmul_div : (∑ l ∈ Dz, if d ∣ l then g l else 0) =
          g d * ∑ k ∈ (divisors P).filter (fun k => k.Coprime d ∧ k ≤ z / d), g k := by
        rw [← sum_filter, mul_sum]
        refine sum_nbij (· / d) ?_ ?_ ?_ ?_
        · intro l hl
          simp only [mem_filter, Dz, Nat.mem_divisors] at hl ⊢
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1.1 hP_sq
          have hdl : d * (l / d) = l := Nat.mul_div_cancel' hl.2
          have hcop : (l / d).Coprime d :=
            (Nat.coprime_of_squarefree_mul (hdl.symm ▸ hl_sq)).symm
          exact ⟨⟨(Nat.div_dvd_of_dvd hl.2).trans hl.1.1.1, hP_ne0⟩, hcop,
            Nat.div_le_div_right hl.1.2⟩
        · intro l₁ h₁ l₂ h₂ heq
          simp only [mem_coe, mem_filter] at h₁ h₂
          dsimp only at heq
          rw [← Nat.mul_div_cancel' h₁.2, ← Nat.mul_div_cancel' h₂.2, heq]
        · intro k hk
          simp only [mem_coe, mem_filter, Nat.mem_divisors] at hk
          refine ⟨d * k, mem_coe.mpr ?_, Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd_sq.ne_zero)⟩
          simp only [mem_filter, Dz, Nat.mem_divisors]
          have hdkP : d * k ∣ P := hk.2.1.symm.mul_dvd_of_dvd_of_dvd hdP hk.1.1
          have hdkz : d * k ≤ z :=
            (Nat.mul_le_mul_left d hk.2.2).trans (Nat.mul_div_le z d)
          exact ⟨⟨⟨hdkP, hP_ne0⟩, hdkz⟩, dvd_mul_right d k⟩
        · intro l hl
          simp only [mem_filter, Dz, Nat.mem_divisors] at hl
          have hl_sq : Squarefree l := Squarefree.squarefree_of_dvd hl.1.1.1 hP_sq
          have hdl : d * (l / d) = l := Nat.mul_div_cancel' hl.2
          have hcop : d.Coprime (l / d) := Nat.coprime_of_squarefree_mul (hdl.symm ▸ hl_sq)
          rw [← hg_eq, ← hg_eq, ← hg_eq, ← s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop, hdl]
      have hgd_nu : g d * (nu d)⁻¹ = ∑ e ∈ d.divisors, g e := by
        have h := s.sum_divisors_selbergTerms_eq_selbergTerms_mul_nu_inv hdP
        rw [← sum_filter, Nat.divisors_filter_dvd_of_dvd hP_ne0 hdP] at h
        simpa only [hg_eq] using h.symm
      rw [← div_le_iff₀ hnu_pos_d]
      let Kset := (divisors P).filter (fun k => k.Coprime d ∧ k ≤ z / d)
      have hstep : (∑ l ∈ Dz, if d ∣ l then g l else 0) / nu d =
          ∑ e ∈ d.divisors, ∑ k ∈ Kset, g (e * k) := by
        rw [hmul_div, div_eq_mul_inv, mul_right_comm, hgd_nu, sum_mul]
        refine sum_congr rfl fun e he => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k hk => ?_
        have hed : e ∣ d := Nat.dvd_of_mem_divisors he
        have hcop_ek : e.Coprime k := ((mem_filter.mp hk).2.1.coprime_dvd_right hed).symm
        rw [← hg_eq, ← hg_eq, ← hg_eq, s.selbergTerms_isMultiplicative.map_mul_of_coprime hcop_ek]
      rw [hstep, ← sum_product']
      have hinj_ek : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (d.divisors ×ˢ Kset : Finset (ℕ × ℕ)) := by
        intro ⟨e₁, k₁⟩ h₁ ⟨e₂, k₂⟩ h₂ heq
        rw [mem_coe, mem_product] at h₁ h₂
        dsimp at heq
        have he1 : e₁ ∣ d := Nat.dvd_of_mem_divisors h₁.1
        have he2 : e₂ ∣ d := Nat.dvd_of_mem_divisors h₂.1
        have hk1_cop : k₁.Coprime d := (mem_filter.mp h₁.2).2.1
        have hk2_cop : k₂.Coprime d := (mem_filter.mp h₂.2).2.1
        have hcop12 : e₁.Coprime k₂ := (hk2_cop.coprime_dvd_right he1).symm
        have hcop21 : e₂.Coprime k₁ := (hk1_cop.coprime_dvd_right he2).symm
        have he : e₁ = e₂ := Nat.dvd_antisymm
          (hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right e₁ k₁))
          (hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right e₂ k₂))
        have hk : k₁ = k₂ := Nat.dvd_antisymm
          (hcop21.symm.dvd_of_dvd_mul_left (heq ▸ dvd_mul_left k₁ e₁))
          (hcop12.symm.dvd_of_dvd_mul_left (heq.symm ▸ dvd_mul_left k₂ e₂))
        exact Prod.ext he hk
      rw [← sum_image (f := g) hinj_ek]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun l hl _ => (hg_pos l hl).le)
      intro m hm
      obtain ⟨⟨e, k⟩, hek, rfl⟩ := mem_image.mp hm
      simp only [mem_product, Kset, mem_filter, Nat.mem_divisors] at hek
      have heP : e ∣ P := hek.1.1.trans hdP
      have hcop_ek : e.Coprime k := (hek.2.2.1.coprime_dvd_right hek.1.1).symm
      have hekP : e * k ∣ P := hcop_ek.mul_dvd_of_dvd_of_dvd heP hek.2.1.1
      have he_le_d : e ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd_sq.ne_zero) hek.1.1
      have hekz : e * k ≤ z :=
        (Nat.mul_le_mul he_le_d hek.2.2.2).trans (Nat.mul_div_le z d)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hekP, hP_ne0⟩, hekz⟩
    · simp [w, hd]
  -- Step E: |s.rem d| ≤ d for all d ∣ P
  have hrem_le : ∀ d ∈ divisors P, |s.rem d| ≤ (d : ℝ) := by
    intro d hd
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
    have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sq
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hd_sq.ne_zero
    have hmult : s.multSum d = (((Ico 1 Y).filter (fun n => d ∣ shiftProd H n)).card : ℝ) := by
      simp only [BoundingSieve.multSum, s]
      rw [sum_image hinj_F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hnu_d : nu d = ((∏ p ∈ d.primeFactors, omegaH H p : ℕ) : ℝ) / (d : ℝ) := by
      rw [ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero, prod_div_distrib]
      congr 1
      · rw [Nat.cast_prod]
      · rw [← Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree hd_sq
    have hper : ∀ n, (d ∣ shiftProd H (n + d)) ↔ (d ∣ shiftProd H n) := by
      intro n
      have hcong : shiftProd H (n + d) ≡ shiftProd H n [MOD d] := by
        unfold shiftProd
        have : ∀ a ∈ H, n + d + a ≡ n + a [MOD d] := fun a _ => by
          rw [show n + d + a = (n + a) + d by omega]
          exact Nat.ModEq.add_left (n + a) (Nat.modEq_zero_iff_dvd.mpr (dvd_refl d))
        clear * - this
        induction H using Finset.induction with
        | empty => simp [Nat.ModEq]
        | insert a s ha ihs =>
          rw [prod_insert ha, prod_insert ha]
          exact Nat.ModEq.mul (this a (mem_insert_self a s))
            (ihs fun b hb => this b (mem_insert_of_mem hb))
      rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero, hcong]
    have herr := periodic_count_error hd_pos (fun n => d ∣ shiftProd H n) hper 1 (Y - 1)
    have hcard_d : ((range d).filter (fun n => d ∣ shiftProd H n)).card = ∏ p ∈ d.primeFactors, omegaH H p := by
      convert card_filter_dvd_shiftProd_squarefree H hd_sq
    rw [hcard_d] at herr
    have hico : Ico 1 (1 + (Y - 1)) = Ico 1 Y := by
      ext n; simp only [mem_Ico]; omega
    rw [hico] at herr
    have hrem_eq : s.rem d =
        (((Ico 1 Y).filter (fun n => d ∣ shiftProd H n)).card : ℝ) -
        ((Y - 1 : ℕ) : ℝ) * (((∏ p ∈ d.primeFactors, omegaH H p : ℕ) : ℝ) / (d : ℝ)) := by
      simp only [BoundingSieve.rem, hmult, s, hnu_d]
      ring
    rw [hrem_eq]
    have hprod_le_d : ∏ p ∈ d.primeFactors, omegaH H p ≤ d := by
      calc ∏ p ∈ d.primeFactors, omegaH H p
          ≤ ∏ p ∈ d.primeFactors, p :=
            prod_le_prod' fun p hp => (hadm p (Nat.prime_of_mem_primeFactors hp)).le
        _ = d := Nat.prod_primeFactors_of_squarefree hd_sq
    exact herr.trans (by exact_mod_cast hprod_le_d)
  -- Step F: errSum (lambdaSquared w) ≤ z^4
  have herr_sum : s.errSum (lambdaSquared w) ≤ (z : ℝ) ^ 4 := by
    unfold BoundingSieve.errSum
    have hlam_abs : ∀ d ∈ divisors P, |lambdaSquared w d| ≤
        ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = Nat.lcm d1 d2 then (1 : ℝ) else 0 := by
      intro d hd
      unfold lambdaSquared
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h1 : (∑ d1 ∈ d.divisors, |∑ d2 ∈ d.divisors, if d = d1.lcm d2 then w d1 * w d2 else 0|) ≤
          ∑ d1 ∈ d.divisors, ∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| else 0 := by
        refine sum_le_sum fun d1 _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d2 _ => ?_)
        split_ifs
        · rw [abs_mul]
        · simp
      refine h1.trans ?_
      have hsub : d.divisors ⊆ divisors P := fun x hx =>
        Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hx).trans (Nat.dvd_of_mem_divisors hd), hP_ne0⟩
      have hterm : ∀ d1 ∈ d.divisors,
          (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| else 0) ≤
          ∑ d2 ∈ Dz, if d = d1.lcm d2 then (if d1 ∈ Dz then (1 : ℝ) else 0) else 0 := by
        intro d1 hd1
        have hstep1 : (∑ d2 ∈ d.divisors, if d = d1.lcm d2 then |w d1| * |w d2| else 0) ≤
            ∑ d2 ∈ d.divisors, if d2 ∈ Dz then
              (if d = d1.lcm d2 then (if d1 ∈ Dz then (1 : ℝ) else 0) else 0) else 0 := by
          refine sum_le_sum fun d2 hd2 => ?_
          by_cases h1z : d1 ≤ z <;> by_cases h2z : d2 ≤ z
          · have h1m : d1 ∈ Dz := mem_filter.mpr ⟨hsub hd1, h1z⟩
            have h2m : d2 ∈ Dz := mem_filter.mpr ⟨hsub hd2, h2z⟩
            simp only [h1m, h2m, ↓reduceIte]
            split_ifs
            · exact (mul_le_mul (hw_le_one d1) (hw_le_one d2) (abs_nonneg _) zero_le_one).trans (by norm_num)
            · exact le_rfl
          · have hw2 : w d2 = 0 := by simp [w, h2z]
            have h2m : d2 ∉ Dz := by simp [Dz, h2z]
            simp [hw2, h2m]
          · have hw1 : w d1 = 0 := by simp [w, h1z]
            have h1m : d1 ∉ Dz := by simp [Dz, h1z]
            simp [hw1, h1m]
          · have hw1 : w d1 = 0 := by simp [w, h1z]
            have h1m : d1 ∉ Dz := by simp [Dz, h1z]
            simp [hw1, h1m]
        refine hstep1.trans ?_
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ => by split_ifs <;> positivity
      refine (sum_le_sum hterm).trans ?_
      have h2 : (∑ d1 ∈ d.divisors, ∑ d2 ∈ Dz, if d = d1.lcm d2 then (if d1 ∈ Dz then (1 : ℝ) else 0) else 0) =
          ∑ d1 ∈ d.divisors.filter (· ∈ Dz), ∑ d2 ∈ Dz, if d = d1.lcm d2 then (1 : ℝ) else 0 := by
        rw [sum_filter]
        refine sum_congr rfl fun d1 _ => ?_
        by_cases h1m : d1 ∈ Dz
        · simp [h1m]
        · simp [h1m]
      rw [h2]
      refine sum_le_sum_of_subset_of_nonneg (fun x hx => (mem_filter.mp hx).2) fun _ _ _ =>
        sum_nonneg fun _ _ => by split_ifs <;> positivity
    calc (∑ d ∈ divisors P, |lambdaSquared w d| * |s.rem d|)
        ≤ ∑ d ∈ divisors P, (∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = d1.lcm d2 then (1 : ℝ) else 0) * (d : ℝ) :=
          sum_le_sum fun d hd => mul_le_mul (hlam_abs d hd) (hrem_le d hd) (abs_nonneg _)
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ = ∑ d ∈ divisors P, ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, if d = d1.lcm d2 then (d : ℝ) else 0 := by
          refine sum_congr rfl fun d _ => ?_
          simp_rw [sum_mul, ite_mul, one_mul, zero_mul]
      _ = ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, ∑ d ∈ divisors P, if d = d1.lcm d2 then (d : ℝ) else 0 := by
          rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_comm
      _ = ∑ d1 ∈ Dz, ∑ d2 ∈ Dz, ((d1.lcm d2 : ℕ) : ℝ) := by
          refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
          have hlcm : d1.lcm d2 ∈ divisors P := Nat.mem_divisors.mpr
            ⟨Nat.lcm_dvd (Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1)
              (Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1), hP_ne0⟩
          rw [sum_ite_eq_of_mem' (divisors P) (d1.lcm d2) (fun d => (d : ℝ)) hlcm]
      _ ≤ ∑ _d1 ∈ Dz, ∑ _d2 ∈ Dz, (z : ℝ) ^ 2 := by
          refine sum_le_sum fun d1 hd1 => sum_le_sum fun d2 hd2 => ?_
          have h1 : d1 ≤ z := (mem_filter.mp hd1).2
          have h2 : d2 ≤ z := (mem_filter.mp hd2).2
          have hd1_pos : 0 < d1 :=
            Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_ne0 (Nat.dvd_of_mem_divisors (mem_filter.mp hd1).1))
          have hd2_pos : 0 < d2 :=
            Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_ne0 (Nat.dvd_of_mem_divisors (mem_filter.mp hd2).1))
          have hl : d1.lcm d2 ≤ d1 * d2 := Nat.lcm_le_mul hd1_pos hd2_pos
          have hle : d1.lcm d2 ≤ z * z := hl.trans (Nat.mul_le_mul h1 h2)
          rw [sq]; exact_mod_cast hle
      _ = (Dz.card : ℝ) * ((Dz.card : ℝ) * (z : ℝ) ^ 2) := by
          simp [sum_const, nsmul_eq_mul]
      _ ≤ (z : ℝ) * ((z : ℝ) * (z : ℝ) ^ 2) := by
          have hDz_card : Dz.card ≤ z := by
            calc Dz.card ≤ (Icc 1 z).card := card_le_card fun d hd => by
                  have h1 := mem_filter.mp hd
                  have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hP_ne0 (Nat.dvd_of_mem_divisors h1.1))
                  exact mem_Icc.mpr ⟨hd0, h1.2⟩
              _ = z := by simp
          have hDzR : (Dz.card : ℝ) ≤ z := by exact_mod_cast hDz_card
          gcongr
      _ = (z : ℝ) ^ 4 := by ring
  -- Step G: Combine via BoundingSieve.siftedSum_le_mainSum_errSum_of_upperMoebius
  have hsieve := s.siftedSum_le_mainSum_errSum_of_upperMoebius (lambdaSquared w)
    (upperMoebius_lambdaSquared w hw1)
  rw [hmain] at hsieve
  have hY_le : s.totalMass ≤ (Y : ℝ) := by
    simp only [s]; exact_mod_cast Nat.sub_le Y 1
  have hmain_le : s.totalMass * (1 / S) ≤ (Y : ℝ) / S := by
    rw [mul_one_div]
    exact div_le_div_of_nonneg_right hY_le hS_pos.le
  linarith

/-- Lower bound on the Selberg denominator `S(z; H)` in terms of `(log z)^r / r!` and `Ψ(H)`. -/
lemma selberg_S_lower_bound {z W r : ℕ} (hz : 2 ≤ z) {H : Finset ℕ}
    (_h0 : 0 ∈ H) (hcard : H.card = r) (hbound : ∀ a ∈ H, a ≤ 2 * W) (hadm : IsAdmissible H) :
    let P := primorial z
    let nu : ArithmeticFunction ℝ :=
      ArithmeticFunction.prodPrimeFactors (fun p => (omegaH H p : ℝ) / (p : ℝ))
    let g : ℕ → ℝ := fun d => nu d * ∏ p ∈ d.primeFactors, (1 - nu p)⁻¹
    let S := ∑ l ∈ (divisors P).filter (· ≤ z), g l
    (Real.log (z : ℝ)) ^ r / (r.factorial : ℝ) ≤ S * psiFactor W r H := by
  intro P nu g S
  have hP_sq : Squarefree P := squarefree_primorial z
  have hP_ne0 : P ≠ 0 := hP_sq.ne_zero
  -- Define c_H and b_H via mulFn
  let cH : ℕ → ℝ := mulFn (fun p k => (mc (omegaH H p) k : ℝ) / (p : ℝ) ^ k)
  let bH : ℕ → ℝ := mulFn (fun p k => (mc (r - omegaH H p) k : ℝ) / (p : ℝ) ^ k)
  have hcH_nn : ∀ n, 0 ≤ cH n := mulFn_nonneg fun _ _ => by positivity
  have hbH_nn : ∀ n, 0 ≤ bH n := mulFn_nonneg fun _ _ => by positivity
  -- Step 1: divRecip r = cH * bH
  have hconv : ∀ n : ℕ, n ≠ 0 → divRecip r n = ∑ d ∈ n.divisors, cH d * bH (n / d) := by
    intro n hn
    rw [mulFn_conv _ _ (fun _ => by simp [mc_zero_right]) (fun _ => by simp [mc_zero_right]) hn]
    simp only [divRecip, mulFn, hn, ↓reduceIte]
    refine prod_congr rfl fun p _ => ?_
    have hle : omegaH H p ≤ r := hcard ▸ omegaH_le_card H p
    have hadd : omegaH H p + (r - omegaH H p) = r := by omega
    have hmc : mc r (n.factorization p) =
        ∑ i ∈ range (n.factorization p + 1), mc (omegaH H p) i * mc (r - omegaH H p) (n.factorization p - i) := by
      conv_lhs => rw [← hadd]
      exact mc_add _ _ _
    rw [hmc, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun i hi => ?_
    have hik : i ≤ n.factorization p := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hpow : (p : ℝ) ^ i * (p : ℝ) ^ (n.factorization p - i) = (p : ℝ) ^ (n.factorization p) := by
      rw [← pow_add, Nat.add_sub_of_le hik]
    rw [Nat.cast_mul, ← hpow]
    ring
  -- Step 2: ∑_{n=1}^z divRecip r n ≤ (∑_{m=1}^z cH m) * (∑_{k=1}^z bH k)
  have hsum_prod : (∑ n ∈ Icc 1 z, divRecip r n) ≤
      (∑ m ∈ Icc 1 z, cH m) * (∑ k ∈ Icc 1 z, bH k) := by
    trans ∑ n ∈ Icc 1 z, ∑ d ∈ n.divisors, cH d * bH (n / d)
    · exact le_of_eq (sum_congr rfl fun n hn => hconv n (by rw [mem_Icc] at hn; omega))
    rw [sum_mul]
    trans ∑ m ∈ Icc 1 z, ∑ k ∈ Icc 1 (z / m), cH m * bH k
    · apply le_of_eq
      rw [← Finset.sum_sigma (Icc 1 z) (fun n => n.divisors)
        (fun p : Σ _ : ℕ, ℕ => cH p.2 * bH (p.1 / p.2))]
      rw [← Finset.sum_sigma (Icc 1 z) (fun m => Icc 1 (z / m))
        (fun q : Σ _ : ℕ, ℕ => cH q.1 * bH q.2)]
      refine sum_nbij (fun p => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
      · intro ⟨n, m⟩ hp
        simp only [mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
        have hm_pos : 0 < m := Nat.pos_of_dvd_of_pos hp.2.1 (by omega)
        have hnm_pos : 0 < n / m := Nat.div_pos (Nat.le_of_dvd (by omega) hp.2.1) hm_pos
        exact ⟨⟨hm_pos, (Nat.le_of_dvd (by omega) hp.2.1).trans hp.1.2⟩,
          ⟨hnm_pos, Nat.div_le_div_right hp.1.2⟩⟩
      · intro ⟨n₁, m₁⟩ h₁ ⟨n₂, m₂⟩ h₂ heq
        simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
        obtain ⟨rfl, hdiv⟩ := heq
        simp only [mem_coe, mem_sigma, Nat.mem_divisors] at h₁ h₂
        have : n₁ = n₂ := by
          rw [← Nat.mul_div_cancel' h₁.2.1, ← Nat.mul_div_cancel' h₂.2.1, hdiv]
        subst this; rfl
      · intro ⟨m, k⟩ hq
        simp only [mem_coe, mem_sigma, mem_Icc] at hq
        have hmk : m * k ≤ z := (Nat.mul_le_mul_left m hq.2.2).trans (Nat.mul_div_le z m)
        refine ⟨⟨m * k, m⟩, mem_coe.mpr ?_, ?_⟩
        · simp only [mem_sigma, mem_Icc, Nat.mem_divisors]
          exact ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hmk⟩, dvd_mul_right m k,
            (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
        · simp [Nat.mul_div_cancel_left k hq.1.1]
      · intro ⟨n, m⟩ _; rfl
    · refine sum_le_sum fun m _ => ?_
      rw [mul_sum]
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => mul_nonneg (hcH_nn m) (hbH_nn k))
      intro k hk; rw [mem_Icc] at hk ⊢; exact ⟨hk.1, hk.2.trans (Nat.div_le_self z m)⟩
  -- Step 3: ∑_{k=1}^z bH k ≤ psiFactor W r H
  have hbH_le : (∑ k ∈ Icc 1 z, bH k) ≤ psiFactor W r H := by
    let Bset := (Icc 1 z).filter (fun k => k.primeFactors ⊆ primesLE (2 * W))
    have hdrop : (∑ k ∈ Icc 1 z, bH k) = ∑ k ∈ Bset, bH k := by
      rw [sum_filter]
      refine sum_congr rfl fun k hk => ?_
      split_ifs with hsub
      · rfl
      · symm
        rw [not_subset] at hsub
        obtain ⟨p, hp_pf, hp_not⟩ := hsub
        have hk0 : k ≠ 0 := by rw [mem_Icc] at hk; omega
        have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
        have hp_gt : 2 * W < p := by
          by_contra hle
          exact hp_not (mem_filter.mpr ⟨mem_range.mpr (by omega), hp⟩)
        have hom : omegaH H p = r := hcard ▸ omegaH_eq_card_of_gt hbound hp_gt
        have hpos : 0 < k.factorization p :=
          (hp.dvd_iff_one_le_factorization hk0).mp (Nat.dvd_of_mem_primeFactors hp_pf)
        obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
        simp only [bH, mulFn, hk0, ↓reduceIte]
        exact (prod_eq_zero hp_pf (by simp [hom, he])).symm
    rw [hdrop]
    have h1 := sum_mulFn_le_prod_sum
      (f := fun p a => (mc (r - omegaH H p) a : ℝ) / (p : ℝ) ^ a)
      (fun _ => by simp [mc_zero_right]) (fun _ _ => by positivity)
      (primesLE (2 * W)) (range (z + 1)) Bset
      (fun k hk => by have := (mem_Icc.mp (mem_filter.mp hk).1).1; omega)
      (fun k hk => (mem_filter.mp hk).2)
      (fun k hk p _ => by
        have hk_le : k ≤ z := (mem_Icc.mp (mem_filter.mp hk).1).2
        have hfac_le : k.factorization p ≤ k := factorization_le_self k p
        exact mem_range.mpr (by omega))
    refine h1.trans ?_
    unfold psiFactor
    refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp_prime : p.Prime := prime_of_mem_primesLE hp
    exact sum_mc_div_pow_le p hp_prime.one_lt (r - omegaH H p) z
  -- Step 4: ∑_{m=1}^z cH m ≤ S
  have hcH_le : (∑ m ∈ Icc 1 z, cH m) ≤ S := by
    let tildeNu : ℕ → ℝ := mulFn (fun p k => ((omegaH H p : ℝ) / (p : ℝ)) ^ k)
    have hc_le_t : ∀ m, cH m ≤ tildeNu m := by
      intro m
      by_cases hm0 : m = 0
      · subst hm0; simp [cH, tildeNu, mulFn]
      simp only [cH, tildeNu, mulFn, hm0, ↓reduceIte]
      refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
      rw [div_pow]
      exact div_le_div_of_nonneg_right (by exact_mod_cast mc_le_pow (omegaH H p) (m.factorization p))
        (by positivity)
    refine (sum_le_sum fun m _ => hc_le_t m).trans ?_
    -- Group m ∈ Icc 1 z by radical rad(m) = ∏ p ∈ m.primeFactors, p
    let rad : ℕ → ℕ := fun m => ∏ p ∈ m.primeFactors, p
    let Dz := (divisors P).filter (· ≤ z)
    have hrad_mem : ∀ m ∈ Icc 1 z, rad m ∈ Dz := by
      intro m hm
      rw [mem_Icc] at hm
      have hm0 : m ≠ 0 := by omega
      have hrad_dvd_m : rad m ∣ m := Nat.prod_primeFactors_dvd m
      have hrad_le : rad m ≤ z := (Nat.le_of_dvd (by omega) hrad_dvd_m).trans hm.2
      have hrad_sq : Squarefree (rad m) := by
        refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
          (fun p hp => (Nat.prime_of_mem_primeFactors hp).squarefree)
        change IsRelPrime p q
        rw [← Nat.coprime_iff_isRelPrime]
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
          (Nat.prime_of_mem_primeFactors hq)).mpr hpq
      have hrad_dvd_P : rad m ∣ P :=
        hrad_sq.dvd_primorial.trans (primorial_dvd_primorial hrad_le)
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hrad_dvd_P, hP_ne0⟩, hrad_le⟩
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
    refine sum_le_sum fun d hd => ?_
    have hdP : d ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hd).1
    have hd_sq : Squarefree d := Squarefree.squarefree_of_dvd hdP hP_sq
    have hfib_le := sum_mulFn_le_prod_sum
      (f := fun p k => ((omegaH H p : ℝ) / (p : ℝ)) ^ k)
      (fun _ => pow_zero _) (fun _ _ => by positivity)
      d.primeFactors (Icc 1 z) ((Icc 1 z).filter (fun m => rad m = d))
      (fun m hm => by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega)
      (fun m hm => by
        have hrad_eq : rad m = d := (mem_filter.mp hm).2
        have hpf_rad : (rad m).primeFactors = m.primeFactors :=
          Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
        rw [← hrad_eq, hpf_rad])
      (fun m hm p hp => by
        have hrad_eq : rad m = d := (mem_filter.mp hm).2
        have hpf_rad : (rad m).primeFactors = m.primeFactors :=
          Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors hp
        have hpm : p ∈ m.primeFactors := by rw [← hpf_rad, hrad_eq]; exact hp
        have hm_le : m ≤ z := (mem_Icc.mp (mem_filter.mp hm).1).2
        have hm0 : m ≠ 0 := by have := (mem_Icc.mp (mem_filter.mp hm).1).1; omega
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hpm
        exact mem_Icc.mpr ⟨(hp'.dvd_iff_one_le_factorization hm0).mp (Nat.dvd_of_mem_primeFactors hpm),
          (factorization_le_self m p).trans hm_le⟩)
    refine hfib_le.trans ?_
    have hg_d : g d = ∏ p ∈ d.primeFactors,
        (((omegaH H p : ℝ) / (p : ℝ)) / (1 - (omegaH H p : ℝ) / (p : ℝ))) := by
      simp only [g, nu, ArithmeticFunction.prodPrimeFactors_apply hd_sq.ne_zero]
      rw [← prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      simp only [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero, hp'.primeFactors,
        prod_singleton, div_eq_mul_inv]
    rw [hg_d]
    refine prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) fun p hp => ?_
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hlt1 : (omegaH H p : ℝ) / (p : ℝ) < 1 := by
      rw [div_lt_one (by exact_mod_cast hp'.pos)]
      exact_mod_cast hadm p hp'
    exact sum_geom_Icc_le _ (by positivity) hlt1 z
  -- Step 5: Combine everything
  have hlog_le := pow_log_div_factorial_le_sum_divRecip r (z : ℝ) (by exact_mod_cast (show 1 ≤ z by omega))
  rw [Nat.floor_natCast] at hlog_le
  exact hlog_le.trans (hsum_prod.trans (mul_le_mul hcH_le hbH_le
    (sum_nonneg fun _ _ => hbH_nn _) (sum_nonneg fun l hl => by
      have hlP : l ∣ P := Nat.dvd_of_mem_divisors (mem_filter.mp hl).1
      simp only [g, nu, ArithmeticFunction.prodPrimeFactors_apply (Squarefree.squarefree_of_dvd hlP hP_sq).ne_zero]
      refine mul_nonneg (prod_nonneg fun _ _ => by positivity) (prod_nonneg fun p hp => ?_)
      have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
      rw [inv_nonneg, sub_nonneg]
      simp only [ArithmeticFunction.prodPrimeFactors_apply hp'.ne_zero, hp'.primeFactors, prod_singleton]
      exact (div_le_one (by exact_mod_cast hp'.pos)).mpr (by exact_mod_cast (hadm p hp').le))))

/- ### Section 4: Small-Prime Average via Exact Identity & Markov Induction -/

/-- Number of distinct residues mod `p` in `{0} ∪ {a 0 % p, ..., a (t-1) % p}`. -/
def omegaTuple (p : ℕ) {t : ℕ} (a : Fin t → ℕ) : ℕ :=
  (insert 0 (univ.image (fun i => a i % p))).card

/-- Local prime average `E_p(p, t)` for prime `p` and `t = r - 1` extra coordinates. -/
def E_p (p t : ℕ) : ℝ :=
  ((1 : ℝ) / (p : ℝ) ^ t) *
    ∑ v ∈ Fintype.piFinset (fun _ : Fin t => range p),
      if omegaTuple p v < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) else 0

lemma E_p_nonneg {p : ℕ} (hp : p.Prime) (t : ℕ) : 0 ≤ E_p p t := by
  unfold E_p
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  refine mul_nonneg (by positivity) (sum_nonneg fun v _ => ?_)
  split_ifs <;> positivity

lemma omegaTuple_eq_of_mem_piRange {p t : ℕ} {v : Fin t → ℕ}
    (hv : v ∈ Fintype.piFinset (fun _ : Fin t => range p)) :
    omegaTuple p v = (insert 0 (univ.image v)).card := by
  unfold omegaTuple
  congr 2
  ext x
  simp only [mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, (Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hv i))).symm⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i, Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hv i))⟩

/-- Exact combinatorial identity: `∑_{v ∈ range p ^ t} (p - ω(v)) = (p - 1) * (p - 1)^t`. -/
lemma sum_sub_omegaTuple {p : ℕ} (hp : p.Prime) (t : ℕ) :
    (∑ v ∈ Fintype.piFinset (fun _ : Fin t => range p), ((p - omegaTuple p v : ℕ) : ℝ)) =
      ((p : ℝ) - 1) * ((p : ℝ) - 1) ^ t := by
  let V := Fintype.piFinset (fun _ : Fin t => range p)
  have hnat : (∑ v ∈ V, (p - omegaTuple p v)) = (p - 1) * (p - 1) ^ t := by
    have h1 : ∀ v ∈ V,
        p - omegaTuple p v = ((range p).filter (fun c => c ∉ insert 0 (univ.image v))).card := by
      intro v hv
      rw [omegaTuple_eq_of_mem_piRange hv]
      have hsub : insert 0 (univ.image v) ⊆ range p := by
        intro x hx
        rcases mem_insert.mp hx with rfl | hx'
        · exact mem_range.mpr hp.pos
        · obtain ⟨i, _, rfl⟩ := mem_image.mp hx'
          exact Fintype.mem_piFinset.mp hv i
      have hcompl := Finset.card_sdiff_of_subset hsub
      rw [sdiff_eq_filter, card_range] at hcompl
      exact hcompl.symm
    rw [sum_congr rfl h1]
    simp_rw [card_filter]
    rw [sum_comm]
    have h0_mem : 0 ∈ range p := mem_range.mpr hp.pos
    have h0 : (∑ v ∈ V, if 0 ∉ insert 0 (univ.image v) then 1 else 0) = 0 := by simp
    rw [← Finset.add_sum_erase _ _ h0_mem, h0, zero_add]
    have hc : ∀ c ∈ (range p).erase 0,
        (∑ v ∈ V, if c ∉ insert 0 (univ.image v) then 1 else 0) = (p - 1) ^ t := by
      intro c hc
      have hc0 : c ≠ 0 := (mem_erase.mp hc).1
      have hcp : c ∈ range p := (mem_erase.mp hc).2
      rw [← card_filter]
      have hset : V.filter (fun v => c ∉ insert 0 (univ.image v)) =
          Fintype.piFinset (fun _ : Fin t => (range p).erase c) := by
        ext v
        simp only [V, mem_filter, Fintype.mem_piFinset, mem_erase, mem_insert, mem_image,
          mem_univ, true_and, not_or, not_exists]
        constructor
        · rintro ⟨hv, _, hne⟩ i
          exact ⟨fun heq => hne i heq, hv i⟩
        · intro h
          exact ⟨fun i => (h i).2, hc0, fun i heq => (h i).1 heq⟩
      rw [hset, Fintype.card_piFinset]
      simp [Finset.card_erase_of_mem hcp]
    rw [sum_congr rfl hc, sum_const, card_erase_of_mem h0_mem, card_range, smul_eq_mul]
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hcast : (((p - 1) * (p - 1) ^ t : ℕ) : ℝ) = ((p : ℝ) - 1) * ((p : ℝ) - 1) ^ t := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp1, Nat.cast_one]
  rw [← hcast, ← hnat, Nat.cast_sum]

/-- Crucial 5-line bound for small primes: `E_p p t ≤ p` for EVERY prime `p` and EVERY `t`. -/
lemma E_p_le_self {p : ℕ} (hp : p.Prime) (t : ℕ) : E_p p t ≤ (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  have hterm : ∀ v ∈ Fintype.piFinset (fun _ : Fin t => range p),
      (if omegaTuple p v < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) else 0) ≤
      ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) * ((p - omegaTuple p v : ℕ) : ℝ) := by
    intro v _
    split_ifs with hlt
    · have hpow_le : ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) ≤
          ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) := by
        refine pow_le_pow_right₀ ?_ (Nat.sub_le (t + 1) _)
        rw [one_le_div hp1]; linarith
      have hge1 : (1 : ℝ) ≤ ((p - omegaTuple p v : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ p - omegaTuple p v by omega)
      calc ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v)
          ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) * 1 := by linarith
        _ ≤ ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) * ((p - omegaTuple p v : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hge1 (by positivity)
    · positivity
  unfold E_p
  calc ((1 : ℝ) / (p : ℝ) ^ t) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin t => range p),
          (if omegaTuple p v < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) else 0)
      ≤ ((1 : ℝ) / (p : ℝ) ^ t) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin t => range p),
          ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) * ((p - omegaTuple p v : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
    _ = ((1 : ℝ) / (p : ℝ) ^ t) * (((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) *
        ∑ v ∈ Fintype.piFinset (fun _ : Fin t => range p), ((p - omegaTuple p v : ℕ) : ℝ)) := by
        rw [← mul_sum]
    _ = ((1 : ℝ) / (p : ℝ) ^ t) * (((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1) *
        (((p : ℝ) - 1) * ((p : ℝ) - 1) ^ t)) := by rw [sum_sub_omegaTuple hp t]
    _ = (p : ℝ) := by
        rw [div_pow, pow_succ (p : ℝ) t, pow_succ ((p : ℝ) - 1) t]
        field_simp [hp0.ne', hp1.ne']

/-- Markov-chain induction bound for primes `p > t + 1`: `E_p p t ≤ exp((t+1)*t / (2*p*(p-1)))`. -/
lemma E_p_le_exp {p : ℕ} (hp : p.Prime) :
    ∀ t : ℕ, t + 1 < p →
      E_p p t ≤ Real.exp (((t + 1 : ℕ) : ℝ) * (t : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1))) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    linarith
  intro t
  induction t with
  | zero =>
    intro hlt
    have huniq : Fintype.piFinset (fun _ : Fin 0 => range p) = {Fin.elim0} := by
      ext v; simp [funext_iff]
    have hom : ∀ v : Fin 0 → ℕ, omegaTuple p v = 1 := fun v => by simp [omegaTuple]
    unfold E_p
    rw [huniq, sum_singleton, hom, if_pos hlt]
    simp
  | succ t ih =>
    intro hlt
    have hstep : E_p p (t + 1) ≤
        (1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * E_p p t := by
      unfold E_p
      let V1 := Fintype.piFinset (fun _ : Fin (t + 1) => range p)
      let V0 := Fintype.piFinset (fun _ : Fin t => range p)
      have hbij : (∑ v ∈ V1, if omegaTuple p v < p then
            ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - omegaTuple p v) else 0) =
          ∑ v' ∈ V0, ∑ x ∈ range p, if omegaTuple p (Fin.snoc v' x) < p then
            ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - omegaTuple p (Fin.snoc v' x)) else 0 := by
        rw [← sum_product']
        refine sum_nbij (fun v => (Fin.init v, v (Fin.last t))) ?_ ?_ ?_ ?_
        · intro v hv
          have hv' := Fintype.mem_piFinset.mp hv
          exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => hv' i.castSucc, hv' (Fin.last t)⟩
        · intro v₁ _ v₂ _ heq
          simp only [Prod.mk.injEq] at heq
          rw [← Fin.snoc_init_self v₁, ← Fin.snoc_init_self v₂, heq.1, heq.2]
        · intro ⟨v', x⟩ hvx
          rw [mem_coe, mem_product] at hvx
          have hv' := Fintype.mem_piFinset.mp hvx.1
          refine ⟨Fin.snoc (α := fun _ => ℕ) v' x, mem_coe.mpr (Fintype.mem_piFinset.mpr fun i => ?_), ?_⟩
          · refine Fin.lastCases ?_ (fun j => ?_) i
            · rw [Fin.snoc_last]; exact hvx.2
            · rw [Fin.snoc_castSucc]; exact hv' j
          · simp [Fin.init_snoc, Fin.snoc_last]
        · intro v _; simp only [Fin.snoc_init_self]
      rw [hbij]
      have hinner : ∀ v' ∈ V0,
          (∑ x ∈ range p, if omegaTuple p (Fin.snoc v' x) < p then
              ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - omegaTuple p (Fin.snoc v' x)) else 0) ≤
          (p : ℝ) * (1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
            (if omegaTuple p v' < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v') else 0) := by
        intro v' hv'
        let S := insert 0 (univ.image v')
        have hS_sub : S ⊆ range p := by
          intro y hy
          rcases mem_insert.mp hy with rfl | hy'
          · exact mem_range.mpr hp.pos
          · obtain ⟨i, _, rfl⟩ := mem_image.mp hy'
            exact Fintype.mem_piFinset.mp hv' i
        have hS_le : S.card ≤ t + 1 := by
          calc S.card ≤ (univ.image v').card + 1 := card_insert_le _ _
            _ ≤ (univ : Finset (Fin t)).card + 1 := Nat.add_le_add_right card_image_le 1
            _ = t + 1 := by simp
        have hS_lt : S.card < p := lt_of_le_of_lt hS_le (by omega)
        have hS_lt1 : S.card + 1 < p := by omega
        have hom_v' : omegaTuple p v' = S.card := omegaTuple_eq_of_mem_piRange hv'
        have hsnoc_img : ∀ x ∈ range p,
            insert 0 (univ.image (fun i => Fin.snoc (α := fun _ => ℕ) v' x i % p)) = insert x S := by
          intro x hx
          ext y
          simp only [S, mem_insert, mem_image, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, rfl⟩)
            · exact Or.inr (Or.inl rfl)
            · refine Fin.lastCases ?_ (fun j => ?_) i
              · rw [Fin.snoc_last, Nat.mod_eq_of_lt (mem_range.mp hx)]; exact Or.inl rfl
              · rw [Fin.snoc_castSucc,
                  Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hv' j))]
                exact Or.inr (Or.inr ⟨j, rfl⟩)
          · rintro (rfl | rfl | ⟨j, rfl⟩)
            · exact Or.inr ⟨Fin.last t, by rw [Fin.snoc_last, Nat.mod_eq_of_lt (mem_range.mp hx)]⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨j.castSucc, by
                rw [Fin.snoc_castSucc,
                  Nat.mod_eq_of_lt (mem_range.mp (Fintype.mem_piFinset.mp hv' j))]⟩
        have hsplit_x : (∑ x ∈ range p, if omegaTuple p (Fin.snoc v' x) < p then
              ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - omegaTuple p (Fin.snoc v' x)) else 0) =
            (∑ _x ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - S.card)) +
            (∑ _x ∈ range p \ S, ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - S.card)) := by
          rw [← Finset.sum_sdiff hS_sub, add_comm]
          congr 1
          · refine sum_congr rfl fun x hx => ?_
            have hom : omegaTuple p (Fin.snoc v' x) = S.card := by
              unfold omegaTuple; rw [hsnoc_img x (hS_sub hx), insert_eq_of_mem hx]
            rw [hom, if_pos hS_lt]
          · refine sum_congr rfl fun x hx => ?_
            have hx_r : x ∈ range p := (mem_sdiff.mp hx).1
            have hx_not : x ∉ S := (mem_sdiff.mp hx).2
            have hom : omegaTuple p (Fin.snoc v' x) = S.card + 1 := by
              unfold omegaTuple; rw [hsnoc_img x hx_r, card_insert_of_notMem hx_not]
            rw [hom, if_pos hS_lt1, show t + 2 - (S.card + 1) = t + 1 - S.card by omega]
        rw [hsplit_x, hom_v', if_pos hS_lt]
        simp only [sum_const, nsmul_eq_mul, card_sdiff_of_subset hS_sub, card_range]
        have hpow_succ : ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - S.card) =
            ((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - S.card) := by
          rw [show t + 2 - S.card = (t + 1 - S.card) + 1 by omega, _root_.pow_succ']
        rw [hpow_succ, Nat.cast_sub hS_lt.le]
        have hcoeff_eq : (S.card : ℝ) * ((p : ℝ) / ((p : ℝ) - 1)) + ((p : ℝ) - (S.card : ℝ)) =
            (p : ℝ) * (1 + (S.card : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          field_simp [hp0.ne', hp1.ne']; ring
        have hfactor : (S.card : ℝ) * (((p : ℝ) / ((p : ℝ) - 1)) * ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - S.card)) +
            ((p : ℝ) - (S.card : ℝ)) * ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - S.card) =
            (p : ℝ) * (1 + (S.card : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
              ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - S.card) := by
          rw [← hcoeff_eq]; ring
        rw [hfactor]
        have hSc_le : (S.card : ℝ) ≤ ((t + 1 : ℕ) : ℝ) := by exact_mod_cast hS_le
        gcongr
      calc ((1 : ℝ) / (p : ℝ) ^ (t + 1)) *
            ∑ v' ∈ V0, ∑ x ∈ range p,
              (if omegaTuple p (Fin.snoc v' x) < p then
                ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 2 - omegaTuple p (Fin.snoc v' x)) else 0)
          ≤ ((1 : ℝ) / (p : ℝ) ^ (t + 1)) *
            ∑ v' ∈ V0,
              (p : ℝ) * (1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
              (if omegaTuple p v' < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v') else 0) :=
            mul_le_mul_of_nonneg_left (sum_le_sum hinner) (by positivity)
        _ = (1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
            (((1 : ℝ) / (p : ℝ) ^ t) *
              ∑ v' ∈ V0,
                if omegaTuple p v' < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v') else 0) := by
            rw [← mul_sum, pow_succ]
            field_simp [hp0.ne']
    have hexp1 : 1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.exp (((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
      linarith [Real.add_one_le_exp (((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))]
    calc E_p p (t + 1)
        ≤ (1 + ((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * E_p p t := hstep
      _ ≤ Real.exp (((t + 1 : ℕ) : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) *
          Real.exp (((t + 1 : ℕ) : ℝ) * (t : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1))) :=
          mul_le_mul hexp1 (ih (by omega)) (E_p_nonneg hp t) (by positivity)
      _ = Real.exp (((t + 1 + 1 : ℕ) : ℝ) * ((t + 1 : ℕ) : ℝ) / (2 * (p : ℝ) * ((p : ℝ) - 1))) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          field_simp [hp0.ne', hp1.ne']
          ring

/-- Telescoping tail bound: `∑_{k = a+1}^b 1 / (k*(k-1)) ≤ 1/a`. -/
lemma sum_inv_mul_pred_le (a b : ℕ) (ha : 1 ≤ a) :
    (∑ k ∈ Icc (a + 1) b, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) ≤ 1 / (a : ℝ) := by
  by_cases hab : a + 1 ≤ b
  · have hterm : ∀ k ∈ Icc (a + 1) b,
        (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      rw [mem_Icc] at hk
      have hk1 : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]
      field_simp [hk0.ne', (show (k : ℝ) - 1 ≠ 0 by linarith)]
      ring
    rw [sum_congr rfl hterm]
    have hico : Icc (a + 1) b = Ico (a + 1) (b + 1) := rfl
    rw [hico]
    have htel : (∑ k ∈ Ico (a + 1) (b + 1), (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) =
        1 / (a : ℝ) - 1 / (b : ℝ) := by
      have h := sum_Ico_sub_rev (fun k : ℕ => 1 / ((k - 1 : ℕ) : ℝ)) (by omega : a + 1 ≤ b + 1)
      simpa using h
    rw [htel]
    have : (0 : ℝ) ≤ 1 / (b : ℝ) := by positivity
    linarith
  · have hemp : Icc (a + 1) b = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
    rw [hemp, sum_empty]
    positivity

/-- Product of `E_p p (r - 1)` over all primes `p ≤ P₀` is at most `8^r`. -/
lemma prod_E_p_le_eight_pow (r P₀ : ℕ) (hr : 2 ≤ r) :
    (∏ p ∈ primesLE P₀, E_p p (r - 1)) ≤ (8 : ℝ) ^ r := by
  let S₁ := (primesLE P₀).filter (· ≤ r)
  let S₂ := (primesLE P₀).filter (r < ·)
  have hsplit : primesLE P₀ = S₁ ∪ S₂ := by
    ext p; simp only [S₁, S₂, mem_union, mem_filter]
    exact ⟨fun h => by by_cases hle : p ≤ r; exact Or.inl ⟨h, hle⟩; exact Or.inr ⟨h, by omega⟩,
           by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hdisj : Disjoint S₁ S₂ := disjoint_filter.mpr fun _ _ h1 h2 => by omega
  rw [hsplit, prod_union hdisj]
  -- Bound S₁: ∏_{p ∈ S₁} E_p p (r-1) ≤ ∏_{p ≤ r} p = primorial r ≤ 4^r
  have hS1_le : (∏ p ∈ S₁, E_p p (r - 1)) ≤ (4 : ℝ) ^ r := by
    calc (∏ p ∈ S₁, E_p p (r - 1))
        ≤ ∏ p ∈ S₁, (p : ℝ) :=
          prod_le_prod (fun p hp => E_p_nonneg (prime_of_mem_primesLE (mem_filter.mp hp).1) (r - 1))
            (fun p hp => E_p_le_self (prime_of_mem_primesLE (mem_filter.mp hp).1) (r - 1))
      _ ≤ ∏ p ∈ primesLE r, (p : ℝ) := by
          rw [← Nat.cast_prod, ← Nat.cast_prod]
          exact_mod_cast prod_le_prod_of_subset_of_one_le'
            (fun p hp => mem_filter.mpr ⟨mem_range.mpr (by have h1 := mem_filter.mp hp; omega),
              prime_of_mem_primesLE (mem_filter.mp hp).1⟩)
            (fun p hp _ => (prime_of_mem_primesLE hp).one_lt.le)
      _ = ((primorial r : ℕ) : ℝ) := by rw [primorial_eq_prod_primesLE, Nat.cast_prod]
      _ ≤ (4 : ℝ) ^ r := by exact_mod_cast primorial_le_four_pow r
  -- Bound S₂: ∏_{p ∈ S₂} E_p p (r-1) ≤ exp(r / 2) ≤ 2^r
  have hS2_le : (∏ p ∈ S₂, E_p p (r - 1)) ≤ (2 : ℝ) ^ r := by
    calc (∏ p ∈ S₂, E_p p (r - 1))
        ≤ ∏ p ∈ S₂, Real.exp (((r : ℝ) * ((r - 1 : ℕ) : ℝ)) / (2 * (p : ℝ) * ((p : ℝ) - 1))) := by
          refine prod_le_prod
            (fun p hp => E_p_nonneg (prime_of_mem_primesLE (mem_filter.mp hp).1) (r - 1))
            (fun p hp => ?_)
          have hhp := prime_of_mem_primesLE (mem_filter.mp hp).1
          have hgt : r < p := (mem_filter.mp hp).2
          have h := E_p_le_exp hhp (r - 1) (by omega)
          rwa [show r - 1 + 1 = r by omega] at h
      _ = Real.exp (∑ p ∈ S₂, ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) / (2 * (p : ℝ) * ((p : ℝ) - 1))) :=
          (Real.exp_sum _ _).symm
      _ ≤ Real.exp ((r : ℝ) / 2) := by
          apply Real.exp_le_exp.mpr
          have hsum_le : (∑ p ∈ S₂, ((r : ℝ) * ((r - 1 : ℕ) : ℝ)) / (2 * (p : ℝ) * ((p : ℝ) - 1))) =
              ((r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2) * ∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
            rw [mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_one_div, div_div, mul_assoc]
          rw [hsum_le]
          have hsub : S₂ ⊆ Icc (r + 1) P₀ := by
            intro p hp
            have h1 := mem_filter.mp hp
            have h2 := mem_filter.mp h1.1
            rw [mem_range] at h2
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have htail : (∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) ≤ 1 / (r : ℝ) := by
            calc (∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))
                ≤ ∑ k ∈ Icc (r + 1) P₀, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
                  sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
                    rw [mem_Icc] at hk
                    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
                    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
                    positivity
              _ ≤ 1 / (r : ℝ) := sum_inv_mul_pred_le r P₀ (by omega)
          have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
          calc ((r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2) * ∑ p ∈ S₂, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
              ≤ ((r : ℝ) * ((r - 1 : ℕ) : ℝ) / 2) * (1 / (r : ℝ)) :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ = ((r - 1 : ℕ) : ℝ) / 2 := by field_simp [hr_pos.ne']
            _ ≤ (r : ℝ) / 2 := by
                have : ((r - 1 : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast Nat.sub_le r 1
                linarith
      _ ≤ (2 : ℝ) ^ r := by
          have he2 : Real.exp (1 / 2) ≤ 2 := by
            have h1 := Real.exp_one_lt_d9
            have h2 : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by
              rw [← Real.exp_nat_mul]; norm_num
            nlinarith [Real.exp_pos (1 / 2)]
          calc Real.exp ((r : ℝ) / 2) = (Real.exp (1 / 2)) ^ r := by
                rw [← Real.exp_nat_mul]; congr 1; ring
            _ ≤ (2 : ℝ) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le he2 r
  calc _ ≤ (4 : ℝ) ^ r * (2 : ℝ) ^ r := mul_le_mul hS1_le hS2_le
        (prod_nonneg fun p hp => E_p_nonneg (prime_of_mem_primesLE (mem_filter.mp hp).1) (r - 1))
        (by positivity)
    _ = (8 : ℝ) ^ r := by rw [← mul_pow]; norm_num

/-- CRT factorization of the admissible residue-tuple sum over `Q = primorial P₀`. -/
lemma crt_factorize_residue_sum (t : ℕ) {Q : ℕ} (hQ : Squarefree Q) :
    ((1 : ℝ) / (Q : ℝ) ^ t) *
      ∑ a ∈ Fintype.piFinset (fun _ : Fin t => range Q),
        (if ∀ p ∈ Q.primeFactors, omegaTuple p a < p then
          ∏ p ∈ Q.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p a)
        else 0) =
    ∏ p ∈ Q.primeFactors, E_p p t := by
  have hQ0 : Q ≠ 0 := hQ.ne_zero
  induction hcard : Q.primeFactors.card generalizing Q with
  | zero =>
    have hQ1 : Q = 1 := by
      by_contra h1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h1
      have hmem : p ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hQ0⟩
      rw [Finset.card_eq_zero] at hcard
      rw [hcard] at hmem
      exact Finset.notMem_empty p hmem
    subst hQ1
    have huniq : Fintype.piFinset (fun _ : Fin t => range 1) = {fun _ => 0} := by
      ext a
      simp only [Fintype.mem_piFinset, mem_range, mem_singleton, funext_iff]
      exact ⟨fun h i => by have := h i; omega, fun h i => by rw [h i]; omega⟩
    rw [huniq, sum_singleton]
    simp
  | succ c ih =>
    have hne : Q.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_mem⟩ := hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hpd : p ∣ Q := Nat.dvd_of_mem_primeFactors hp_mem
    set M := Q / p
    have hpM : p * M = Q := Nat.mul_div_cancel' hpd
    have hM_sq : Squarefree M := Squarefree.squarefree_of_dvd ⟨p, by linarith⟩ hQ
    have hcop : p.Coprime M := by
      rw [hp.coprime_iff_not_dvd]
      intro hpM'
      exact hp.ne_one (Nat.isUnit_iff.mp (hQ p (by rw [← hpM]; exact mul_dvd_mul_left p hpM')))
    have hpf_M : M.primeFactors = Q.primeFactors.erase p := by
      have h1 : Q.primeFactors = p.primeFactors ∪ M.primeFactors := by
        rw [← hpM, Nat.primeFactors_mul hp.ne_zero hM_sq.ne_zero]
      rw [hp.primeFactors] at h1
      have hpM_not : p ∉ M.primeFactors := by
        intro h; exact (hp.coprime_iff_not_dvd.mp hcop) (Nat.dvd_of_mem_primeFactors h)
      ext q
      rw [mem_erase, h1, mem_union, mem_singleton]
      constructor
      · intro hq; exact ⟨fun heq => hpM_not (heq ▸ hq), Or.inr hq⟩
      · rintro ⟨hqne, rfl | hq⟩
        · exact absurd rfl hqne
        · exact hq
    have hcard_M : M.primeFactors.card = c := by
      rw [hpf_M, card_erase_of_mem hp_mem, hcard]; omega
    let S_Q := Fintype.piFinset (fun _ : Fin t => range Q)
    let S_p := Fintype.piFinset (fun _ : Fin t => range p)
    let S_M := Fintype.piFinset (fun _ : Fin t => range M)
    let splitMap : (Fin t → ℕ) → (Fin t → ℕ) × (Fin t → ℕ) :=
      fun a => (fun i => a i % p, fun i => a i % M)
    have hbij : (∑ a ∈ S_Q,
          if ∀ q ∈ Q.primeFactors, omegaTuple q a < q then
            ∏ q ∈ Q.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) ^ (t + 1 - omegaTuple q a)
          else 0) =
        (∑ v ∈ S_p,
          if omegaTuple p v < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) else 0) *
        (∑ b ∈ S_M,
          if ∀ q ∈ M.primeFactors, omegaTuple q b < q then
            ∏ q ∈ M.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) ^ (t + 1 - omegaTuple q b)
          else 0) := by
      rw [sum_mul_sum, ← sum_product']
      refine sum_nbij splitMap ?_ ?_ ?_ ?_
      · intro a _
        exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ hp.pos),
          Fintype.mem_piFinset.mpr fun i => mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hM_sq.ne_zero))⟩
      · intro a₁ h₁ a₂ h₂ heq
        simp only [mem_coe, S_Q, Fintype.mem_piFinset, mem_range] at h₁ h₂
        simp only [splitMap, Prod.mk.injEq] at heq
        funext i
        have h1 : a₁ i % p = a₂ i % p := congrFun heq.1 i
        have h2 : a₁ i % M = a₂ i % M := congrFun heq.2 i
        have hmod : a₁ i ≡ a₂ i [MOD p * M] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h1, h2⟩
        rw [hpM] at hmod
        exact Nat.ModEq.eq_of_lt_of_lt hmod (h₁ i) (h₂ i)
      · intro ⟨v, b⟩ hvb
        simp only [mem_coe, mem_product, S_p, S_M, Fintype.mem_piFinset, mem_range] at hvb
        let a : Fin t → ℕ := fun i => (Nat.chineseRemainder hcop (v i) (b i)).1 % Q
        refine ⟨a, mem_coe.mpr (Fintype.mem_piFinset.mpr fun i =>
          mem_range.mpr (Nat.mod_lt _ (Nat.pos_of_ne_zero hQ0))), ?_⟩
        simp only [splitMap, Prod.mk.injEq]
        constructor
        · funext i
          have hcr := (Nat.chineseRemainder hcop (v i) (b i)).2.1
          dsimp [a]; rw [← hpM, Nat.mod_mul_right_mod, show _ % p = v i % p from hcr,
            Nat.mod_eq_of_lt (hvb.1 i)]
        · funext i
          have hcr := (Nat.chineseRemainder hcop (v i) (b i)).2.2
          dsimp [a]; rw [← hpM, Nat.mod_mul_left_mod, show _ % M = b i % M from hcr,
            Nat.mod_eq_of_lt (hvb.2 i)]
      · intro a _
        have hom_p : omegaTuple p a = omegaTuple p (splitMap a).1 := by
          unfold omegaTuple splitMap
          congr 2; ext x; simp
        have hom_q : ∀ q ∈ M.primeFactors, omegaTuple q a = omegaTuple q (splitMap a).2 := by
          intro q hq
          have hqM : q ∣ M := Nat.dvd_of_mem_primeFactors hq
          unfold omegaTuple splitMap
          congr 2; ext x; simp [Nat.mod_mod_of_dvd _ hqM]
        have hcond : (∀ q ∈ Q.primeFactors, omegaTuple q a < q) ↔
            (omegaTuple p (splitMap a).1 < p ∧ ∀ q ∈ M.primeFactors, omegaTuple q (splitMap a).2 < q) := by
          constructor
          · intro h
            exact ⟨hom_p ▸ h p hp_mem, fun q hq => by
              rw [← hom_q q hq]; exact h q (by rw [hpf_M] at hq; exact mem_of_mem_erase hq)⟩
          · rintro ⟨h1, h2⟩ q hq
            by_cases hqp : q = p
            · subst hqp; rwa [hom_p]
            · have hqM : q ∈ M.primeFactors := by rw [hpf_M]; exact mem_erase.mpr ⟨hqp, hq⟩
              rw [hom_q q hqM]; exact h2 q hqM
        by_cases hc : ∀ q ∈ Q.primeFactors, omegaTuple q a < q
        · obtain ⟨hc1, hc2⟩ := hcond.mp hc
          rw [if_pos hc, if_pos hc1, if_pos hc2]
          rw [← prod_erase_mul _ _ hp_mem, ← hpf_M, mul_comm, hom_p]
          congr 1
          refine prod_congr rfl fun q hq => by rw [hom_q q hq]
        · rw [if_neg hc]
          by_cases hc1 : omegaTuple p (splitMap a).1 < p
          · have hc2 : ¬ ∀ q ∈ M.primeFactors, omegaTuple q (splitMap a).2 < q :=
              fun h2 => hc (hcond.mpr ⟨hc1, h2⟩)
            rw [if_pos hc1, if_neg hc2, mul_zero]
          · rw [if_neg hc1, zero_mul]
    rw [hbij]
    have hpowQ : (Q : ℝ) ^ t = (p : ℝ) ^ t * (M : ℝ) ^ t := by
      rw [← hpM, Nat.cast_mul, mul_pow]
    rw [hpowQ]
    have hsplit_lhs : ((1 : ℝ) / ((p : ℝ) ^ t * (M : ℝ) ^ t)) *
        ((∑ v ∈ S_p,
            if omegaTuple p v < p then ((p : ℝ) / ((p : ℝ) - 1)) ^ (t + 1 - omegaTuple p v) else 0) *
         (∑ b ∈ S_M,
            if ∀ q ∈ M.primeFactors, omegaTuple q b < q then
              ∏ q ∈ M.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) ^ (t + 1 - omegaTuple q b)
            else 0)) =
        E_p p t *
        (((1 : ℝ) / (M : ℝ) ^ t) *
          ∑ b ∈ S_M,
            if ∀ q ∈ M.primeFactors, omegaTuple q b < q then
              ∏ q ∈ M.primeFactors, ((q : ℝ) / ((q : ℝ) - 1)) ^ (t + 1 - omegaTuple q b)
            else 0) := by
      unfold E_p; ring
    rw [hsplit_lhs, ih hM_sq hM_sq.ne_zero hcard_M]
    rw [← prod_erase_mul _ _ hp_mem, ← hpf_M, mul_comm]

/- ### Section 5: Large-Prime Tail Bound and Full Average of `Ψ(H)` -/

/-- Large-prime tail factor `f(n) = ∏_{p ∣ n, p > P₀} p / (p - 1)`. -/
def tailFactor (P₀ n : ℕ) : ℝ :=
  ∏ p ∈ n.primeFactors.filter (P₀ < ·), (p : ℝ) / ((p : ℝ) - 1)

lemma tailFactor_nonneg (P₀ n : ℕ) : 0 ≤ tailFactor P₀ n := by
  unfold tailFactor
  refine prod_nonneg fun p hp => ?_
  have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
  have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  positivity

/-- Pointwise bound on `(tailFactor P₀ n)^m` via Bernoulli's inequality and squarefree divisors. -/
lemma tailFactor_pow_le_sum {P₀ m n : ℕ} (hP₀ : 2 * m < P₀) (hn : n ≠ 0) :
    (tailFactor P₀ n) ^ m ≤
      ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p),
        ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
  unfold tailFactor
  rw [← prod_pow]
  have hbernoulli : ∀ p ∈ n.primeFactors.filter (P₀ < ·),
      ((p : ℝ) / ((p : ℝ) - 1)) ^ m ≤ 1 + ((2 * m : ℕ) : ℝ) / (p : ℝ) := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
    have hp_gt : P₀ < p := (mem_filter.mp hp).2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
      linarith
    have hmp : (m : ℝ) / (p : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
      have : 2 * m < p := lt_trans hP₀ hp_gt
      have : (2 : ℝ) * m < p := by exact_mod_cast this
      linarith
    have hbern : 1 - (m : ℝ) / (p : ℝ) ≤ (1 - 1 / (p : ℝ)) ^ m := by
      have h := one_add_mul_le_pow (a := -(1 / (p : ℝ))) (by
        have : 1 / (p : ℝ) ≤ 1 := (div_le_one hp0).mpr (by exact_mod_cast hp'.one_lt.le)
        linarith) m
      have h1 : 1 + (m : ℝ) * -(1 / (p : ℝ)) = 1 - (m : ℝ) / (p : ℝ) := by ring
      have h2 : 1 + -(1 / (p : ℝ)) = 1 - 1 / (p : ℝ) := by ring
      rw [h1, h2] at h
      exact h
    have hpos1 : (0 : ℝ) < 1 - (m : ℝ) / (p : ℝ) := by linarith
    have heq : ((p : ℝ) / ((p : ℝ) - 1)) ^ m = ((1 - 1 / (p : ℝ)) ^ m)⁻¹ := by
      rw [← inv_pow]
      congr 1
      field_simp [hp0.ne', hp1.ne']
    rw [heq]
    calc ((1 - 1 / (p : ℝ)) ^ m)⁻¹
        ≤ (1 - (m : ℝ) / (p : ℝ))⁻¹ := inv_anti₀ hpos1 hbern
      _ ≤ 1 + ((2 * m : ℕ) : ℝ) / (p : ℝ) := by
          rw [inv_le_comm₀ hpos1 (by positivity)]
          rw [inv_eq_one_div, div_le_iff₀ (by positivity)]
          push_cast
          have h1 : (1 - (m : ℝ) / (p : ℝ)) * (1 + 2 * (m : ℝ) / (p : ℝ)) =
              1 + (m : ℝ) / (p : ℝ) * (1 - 2 * ((m : ℝ) / (p : ℝ))) := by ring
          have h2 : 0 ≤ (m : ℝ) / (p : ℝ) * (1 - 2 * ((m : ℝ) / (p : ℝ))) :=
            mul_nonneg (by positivity) (by linarith)
          nlinarith
  calc (∏ p ∈ n.primeFactors.filter (P₀ < ·), ((p : ℝ) / ((p : ℝ) - 1)) ^ m)
      ≤ ∏ p ∈ n.primeFactors.filter (P₀ < ·), (1 + ((2 * m : ℕ) : ℝ) / (p : ℝ)) :=
        prod_le_prod (fun p hp => by
          have hp' := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
          have : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
            linarith
          positivity) hbernoulli
    _ = ∑ s ∈ (n.primeFactors.filter (P₀ < ·)).powerset,
          ∏ p ∈ s, (((2 * m : ℕ) : ℝ) / (p : ℝ)) := by
        rw [Finset.prod_one_add]
    _ = ∑ d ∈ n.divisors.filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p),
          ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) := by
        refine sum_nbij (fun s => ∏ p ∈ s, p) ?_ ?_ ?_ ?_
        · intro s hs
          rw [mem_powerset] at hs
          have hsq : Squarefree (∏ p ∈ s, p) := by
            refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
              (fun p hp => (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hp)).1).squarefree)
            change IsRelPrime p q
            rw [← Nat.coprime_iff_isRelPrime]
            exact (Nat.coprime_primes
              (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hp)).1)
              (Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hq)).1)).mpr hpq
          have hdvd : (∏ p ∈ s, p) ∣ n :=
            (prod_dvd_prod_of_subset s n.primeFactors id (fun p hp => (mem_filter.mp (hs hp)).1)).trans
              (Nat.prod_primeFactors_dvd n)
          have hpf : (∏ p ∈ s, p).primeFactors = s :=
            Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hp)).1
          exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdvd, hn⟩, hsq, fun p hp =>
            (mem_filter.mp (hs (hpf ▸ hp))).2⟩
        · intro s₁ h₁ s₂ h₂ heq
          rw [mem_coe, mem_powerset] at h₁ h₂
          dsimp only at heq
          have hpf1 : (∏ p ∈ s₁, p).primeFactors = s₁ :=
            Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (h₁ hp)).1
          have hpf2 : (∏ p ∈ s₂, p).primeFactors = s₂ :=
            Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (h₂ hp)).1
          rw [← hpf1, ← hpf2, heq]
        · intro d hd
          simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
          refine ⟨d.primeFactors, mem_coe.mpr ?_, Nat.prod_primeFactors_of_squarefree hd.2.1⟩
          rw [mem_powerset]
          intro p hp
          exact mem_filter.mpr ⟨Nat.primeFactors_mono hd.1.1 hn hp, hd.2.2 p hp⟩
        · intro s hs
          rw [mem_powerset] at hs
          have hpf : (∏ p ∈ s, p).primeFactors = s :=
            Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (mem_filter.mp (hs hp)).1
          rw [hpf, prod_div_distrib, prod_const, Nat.cast_prod]

/-- Average of `(tailFactor P₀ n)^m` along any arithmetic progression mod `Q₀ = primorial P₀`. -/
lemma sum_tailFactor_pow_mod_le {r M : ℕ} (hr : 2 ≤ r)
    (hM_big : (1 + Real.log (M : ℝ)) ^ (2 * r.choose 2) ≤
      (1 / 2 : ℝ) * ((M : ℝ) / ((primorial (4 * r ^ 2) : ℕ) : ℝ)))
    (hM1 : 1 ≤ M) (c : ℕ) :
    let P₀ := 4 * r ^ 2
    let Q₀ := primorial P₀
    let m := r.choose 2
    (∑ n ∈ (Icc 1 M).filter (fun n => n % Q₀ = c % Q₀), (tailFactor P₀ n) ^ m) ≤
      2 * ((M : ℝ) / (Q₀ : ℝ)) := by
  intro P₀ Q₀ m
  have hQ₀_pos : 0 < Q₀ := primorial_pos P₀
  have h2m_lt : 2 * m < P₀ := by
    have hm : m = r * (r - 1) / 2 := Nat.choose_two_right r
    have hle : 2 * m ≤ r * (r - 1) := by rw [hm]; exact Nat.mul_div_le (r * (r - 1)) 2
    have h1 : r * (r - 1) ≤ r * r := Nat.mul_le_mul_left r (Nat.sub_le r 1)
    have h2 : r * r < 4 * r ^ 2 := by rw [sq]; nlinarith
    omega
  let Dgood := (Icc 1 M).filter (fun d => Squarefree d ∧ ∀ p ∈ d.primeFactors, P₀ < p)
  have hswap : (∑ n ∈ (Icc 1 M).filter (fun n => n % Q₀ = c % Q₀), (tailFactor P₀ n) ^ m) ≤
      ∑ d ∈ Dgood,
        (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
        (((Icc 1 M).filter (fun n => n % Q₀ = c % Q₀ ∧ d ∣ n)).card : ℝ) := by
    calc (∑ n ∈ (Icc 1 M).filter (fun n => n % Q₀ = c % Q₀), (tailFactor P₀ n) ^ m)
        ≤ ∑ n ∈ (Icc 1 M).filter (fun n => n % Q₀ = c % Q₀),
            ∑ d ∈ Dgood, if d ∣ n then ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 := by
          refine sum_le_sum fun n hn => ?_
          have hnIcc : n ∈ Icc 1 M := (mem_filter.mp hn).1
          have hn0 : n ≠ 0 := by rw [mem_Icc] at hnIcc; omega
          refine (tailFactor_pow_le_sum h2m_lt hn0).trans ?_
          rw [← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro d hd
          simp only [mem_filter, Nat.mem_divisors, Dgood, mem_Icc] at hd ⊢
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 (by omega)
          have hd_le : d ≤ M := (Nat.le_of_dvd (by omega) hd.1.1).trans (mem_Icc.mp hnIcc).2
          exact ⟨⟨⟨hd_pos, hd_le⟩, hd.2⟩, hd.1.1⟩
      _ = ∑ d ∈ Dgood,
            ∑ n ∈ (Icc 1 M).filter (fun n => n % Q₀ = c % Q₀),
              if d ∣ n then ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) else 0 := sum_comm
      _ = ∑ d ∈ Dgood,
            (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
            (((Icc 1 M).filter (fun n => n % Q₀ = c % Q₀ ∧ d ∣ n)).card : ℝ) := by
          refine sum_congr rfl fun d _ => ?_
          rw [← sum_filter, filter_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine hswap.trans ?_
  have hcrt_step : (∑ d ∈ Dgood,
        (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
        (((Icc 1 M).filter (fun n => n % Q₀ = c % Q₀ ∧ d ∣ n)).card : ℝ)) ≤
      ((M : ℝ) / (Q₀ : ℝ)) * (∑ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) +
      (∑ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd_info := mem_filter.mp hd
    have hd_pos : 0 < d := (mem_Icc.mp hd_info.1).1
    have hcop : d.Coprime Q₀ := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hgcd
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hgcd
      have hp_d : p ∈ d.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hd_pos.ne'⟩
      have hp_Q : p ∣ Q₀ := hpd.trans (Nat.gcd_dvd_right _ _)
      have hgt : P₀ < p := hd_info.2.2 p hp_d
      have hle : p ≤ P₀ := (hp.dvd_primorial_iff).mp hp_Q
      omega
    have hcard := card_filter_mod_and_dvd_le (M := M) hQ₀_pos hd_pos hcop c
    calc (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
          (((Icc 1 M).filter (fun n => n % Q₀ = c % Q₀ ∧ d ∣ n)).card : ℝ)
        ≤ (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) *
          ((M : ℝ) / ((d : ℝ) * (Q₀ : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left hcard (by positivity)
      _ = (M : ℝ) / (Q₀ : ℝ) * (((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) +
          ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) := by ring
  refine hcrt_step.trans ?_
  -- Term I: ∑_{d ∈ Dgood} (2m)^{ω(d)} / d² ≤ 3/2
  have hTermI : (∑ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2) ≤ 3 / 2 := by
    let fI : ℕ → ℕ → ℝ := fun p k => if k = 0 then 1 else ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2
    have hval : ∀ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ) ^ 2 = mulFn fI d := by
      intro d hd
      have hd_info := mem_filter.mp hd
      have hd0 : d ≠ 0 := hd_info.2.1.ne_zero
      simp only [mulFn, hd0, ↓reduceIte, fI]
      have hfac1 : ∀ p ∈ d.primeFactors, d.factorization p ≠ 0 := fun p hp =>
        Nat.one_le_iff_ne_zero.mp
          (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization hd0).mp
            (Nat.dvd_of_mem_primeFactors hp))
      have hprod : (∏ p ∈ d.primeFactors, if d.factorization p = 0 then (1 : ℝ) else
          ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2) =
          ∏ p ∈ d.primeFactors, ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2 :=
        prod_congr rfl fun p hp => if_neg (hfac1 p hp)
      rw [hprod, prod_div_distrib, prod_const, prod_pow]
      congr 2
      rw [← Nat.cast_prod]
      exact_mod_cast (Nat.prod_primeFactors_of_squarefree hd_info.2.1).symm
    rw [sum_congr rfl hval]
    let Pset := (primesLE M).filter (P₀ < ·)
    have hprod_le := sum_mulFn_le_prod_sum (f := fI) (fun _ => by simp [fI])
      (fun _ _ => by dsimp [fI]; split_ifs <;> positivity)
      Pset ({0, 1} : Finset ℕ) Dgood
      (fun d hd => (mem_filter.mp hd).2.1.ne_zero)
      (fun d hd p hp => by
        have hd_info := mem_filter.mp hd
        have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ M := (Nat.le_of_dvd (mem_Icc.mp hd_info.1).1
          (Nat.dvd_of_mem_primeFactors hp)).trans (mem_Icc.mp hd_info.1).2
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp'⟩, hd_info.2.2 p hp⟩)
      (fun d hd p _ => by
        have hd_sq : Squarefree d := (mem_filter.mp hd).2.1
        have hle : d.factorization p ≤ 1 := by
          by_cases hp' : p.Prime
          · by_contra hgt
            have hdvd : p ^ 2 ∣ d := (hp'.pow_dvd_iff_le_factorization hd_sq.ne_zero).mpr (by omega)
            rw [sq] at hdvd; exact hp'.ne_one (Nat.isUnit_iff.mp (hd_sq p hdvd))
          · rw [Nat.factorization_eq_zero_of_not_prime d hp']; omega
        simp only [mem_insert, mem_singleton]; omega)
    refine hprod_le.trans ?_
    calc (∏ p ∈ Pset, ∑ k ∈ ({0, 1} : Finset ℕ), fI p k)
        = ∏ p ∈ Pset, (1 + ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2) := by
          refine prod_congr rfl fun p _ => by simp [fI]
      _ ≤ ∏ p ∈ Pset, Real.exp (((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2) :=
          prod_le_prod (fun _ _ => by positivity) fun p _ => by
            linarith [Real.add_one_le_exp (((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2)]
      _ = Real.exp (∑ p ∈ Pset, ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (1 / 4) := by
          apply Real.exp_le_exp.mpr
          have hsub : Pset ⊆ Icc (P₀ + 1) M := by
            intro p hp
            have h1 := mem_filter.mp hp
            have h2 := mem_filter.mp h1.1
            rw [mem_range] at h2
            exact mem_Icc.mpr ⟨by omega, by omega⟩
          have h1 : (∑ p ∈ Pset, ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2) ≤
              ((2 * m : ℕ) : ℝ) * ∑ k ∈ Icc (P₀ + 1) M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) := by
            rw [mul_sum]
            calc (∑ p ∈ Pset, ((2 * m : ℕ) : ℝ) / (p : ℝ) ^ 2)
                ≤ ∑ p ∈ Pset, ((2 * m : ℕ) : ℝ) * ((1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
                  refine sum_le_sum fun p hp => ?_
                  have hp' := prime_of_mem_primesLE (mem_filter.mp hp).1
                  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp'.pos
                  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
                    have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
                    linarith
                  rw [mul_one_div]
                  refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
                  nlinarith
              _ ≤ ∑ k ∈ Icc (P₀ + 1) M, ((2 * m : ℕ) : ℝ) * ((1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))) :=
                  sum_le_sum_of_subset_of_nonneg hsub fun k hk _ => by
                    rw [mem_Icc] at hk
                    have : (1 : ℝ) < k := by exact_mod_cast (show 1 < k by omega)
                    have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
                    positivity
          refine h1.trans ?_
          have hP₀_pos : 1 ≤ P₀ := by nlinarith
          have htail := sum_inv_mul_pred_le P₀ M hP₀_pos
          calc ((2 * m : ℕ) : ℝ) * ∑ k ∈ Icc (P₀ + 1) M, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1))
              ≤ ((2 * m : ℕ) : ℝ) * (1 / (P₀ : ℝ)) :=
                mul_le_mul_of_nonneg_left htail (by positivity)
            _ ≤ 1 / 4 := by
                have hm_le : 2 * m ≤ r ^ 2 := by
                  have hm : m = r * (r - 1) / 2 := Nat.choose_two_right r
                  have h1 : 2 * m ≤ r * (r - 1) := by rw [hm]; exact Nat.mul_div_le _ 2
                  have h2 : r * (r - 1) ≤ r ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left r (Nat.sub_le r 1)
                  omega
                have hP0_eq : (P₀ : ℝ) = 4 * (r : ℝ) ^ 2 := by dsimp [P₀]; push_cast; ring
                have hr2_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
                rw [hP0_eq, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
                have hmR : ((2 * m : ℕ) : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hm_le
                linarith
      _ ≤ 3 / 2 := by
          by_contra hgt
          push Not at hgt
          have h1 := Real.exp_one_lt_d9
          have h4 : Real.exp (1 / 4) ^ 4 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          have hpow : ((3 / 2 : ℝ)) ^ 4 < Real.exp (1 / 4) ^ 4 :=
            pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
          rw [h4] at hpow
          norm_num at hpow
          linarith
  -- Term II: ∑_{d ∈ Dgood} (2m)^{ω(d)} / d ≤ (1 + log M)^{2m} ≤ (1/2) * (M / Q₀)
  have hTermII : (∑ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ)) ≤
      (1 / 2 : ℝ) * ((M : ℝ) / (Q₀ : ℝ)) := by
    calc (∑ d ∈ Dgood, ((2 * m : ℕ) : ℝ) ^ d.primeFactors.card / (d : ℝ))
        = ∑ d ∈ Dgood, divRecip (2 * m) d :=
          sum_congr rfl fun d hd => (divRecip_of_squarefree (mem_filter.mp hd).2.1).symm
      _ ≤ ∑ d ∈ Icc 1 M, divRecip (2 * m) d :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => divRecip_nonneg _ _
      _ ≤ (1 + Real.log (M : ℝ)) ^ (2 * m) := sum_divRecip_le_pow_harmonic (2 * m) M hM1
      _ ≤ (1 / 2 : ℝ) * ((M : ℝ) / (Q₀ : ℝ)) := hM_big
  have hMQ_nn : 0 ≤ (M : ℝ) / (Q₀ : ℝ) := by positivity
  nlinarith

/-- Ordered pairs `(i, j)` in `Fin r` with `i < j`. -/
def pairsFin (r : ℕ) : Finset (Fin r × Fin r) :=
  (univ : Finset (Fin r × Fin r)).filter (fun ij => ij.1 < ij.2)

/-- Extended `r`-tuple `0, h 0, ..., h (r-2)` indexed by `Fin r`. -/
def extTuple {r : ℕ} (h : Fin (r - 1) → ℕ) (i : Fin r) : ℕ :=
  if h0 : i.1 = 0 then 0 else h ⟨i.1 - 1, by omega⟩

/-- Admissibility of a residue tuple `a` modulo every prime dividing `Q`. -/
def IsAdmMod (Q : ℕ) {t : ℕ} (a : Fin t → ℕ) : Prop :=
  ∀ p ∈ Q.primeFactors, omegaTuple p a < p

/-- Collision count bound: `r - omegaH H p ≤ ∑_{i < j} 1_{p ∣ |h_j - h_i|}` for injective `h`. -/
lemma sub_omegaH_le_pair_div {r : ℕ} (hr : 2 ≤ r) (h : Fin (r - 1) → ℕ)
    (_hinj : Function.Injective h) (_hpos : ∀ i, 1 ≤ h i) (p : ℕ) (_hp : p.Prime) :
    r - omegaH (insert 0 (univ.image h)) p ≤
      ∑ ij ∈ pairsFin r,
        if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then 1 else 0 := by
  let H := insert 0 (univ.image h)
  have hext_img : H = univ.image (extTuple h) := by
    ext x
    simp only [H, mem_insert, mem_image, mem_univ, true_and, extTuple]
    constructor
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨⟨0, by omega⟩, by simp⟩
      · refine ⟨⟨k.1 + 1, by omega⟩, ?_⟩
        simp
    · rintro ⟨i, rfl⟩
      by_cases hi : i.1 = 0
      · left; simp [hi]
      · right; refine ⟨⟨i.1 - 1, by omega⟩, by simp [hi]⟩
  -- Induction on prefix length k ≤ r
  have hpref : ∀ k : ℕ, k ≤ r →
      k - ((range k).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)).card ≤
      ∑ j ∈ range k, ∑ i ∈ range j,
        if hi : i < r then
          if hj : j < r then
            if p ∣ Nat.dist (extTuple h ⟨i, hi⟩) (extTuple h ⟨j, hj⟩) then 1 else 0
          else 0
        else 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < r := by omega
      have hcard_step :
          ((range (k + 1)).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)).card =
          ((range k).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)).card +
          if (extTuple h ⟨k, hk_lt⟩ % p) ∈ (range k).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)
          then 0 else 1 := by
        rw [range_add_one, image_insert, dif_pos hk_lt]
        split_ifs with hmem
        · rw [insert_eq_of_mem hmem, add_zero]
        · rw [card_insert_of_notMem hmem]
      rw [hcard_step, sum_range_succ]
      have hih := ih (by omega)
      have hcard_le : ((range k).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)).card ≤ k :=
        card_image_le.trans (by simp)
      split_ifs with hmem
      · obtain ⟨i, hi_mem, hi_eq⟩ := mem_image.mp hmem
        have hi_lt : i < k := mem_range.mp hi_mem
        have hi_r : i < r := by omega
        rw [dif_pos hi_r] at hi_eq
        have hdvd : p ∣ Nat.dist (extTuple h ⟨i, hi_r⟩) (extTuple h ⟨k, hk_lt⟩) := by
          rw [Nat.dist, Nat.dvd_iff_mod_eq_zero]
          rcases le_total (extTuple h ⟨i, hi_r⟩) (extTuple h ⟨k, hk_lt⟩) with hle | hle
          · rw [Nat.sub_eq_zero_of_le hle, zero_add]
            exact Nat.sub_mod_eq_zero_of_mod_eq hi_eq.symm
          · rw [Nat.sub_eq_zero_of_le hle, add_zero]
            exact Nat.sub_mod_eq_zero_of_mod_eq hi_eq
        have h1_le : 1 ≤ ∑ i ∈ range k,
            if hi : i < r then
              if p ∣ Nat.dist (extTuple h ⟨i, hi⟩) (extTuple h ⟨k, hk_lt⟩) then 1 else 0
            else 0 := by
          calc 1 = (if hi : i < r then
                if p ∣ Nat.dist (extTuple h ⟨i, hi⟩) (extTuple h ⟨k, hk_lt⟩) then 1 else 0
              else 0) := by
                simp [hi_r, hdvd]
            _ ≤ _ := single_le_sum
                (f := fun i => if hi : i < r then
                  if p ∣ Nat.dist (extTuple h ⟨i, hi⟩) (extTuple h ⟨k, hk_lt⟩) then 1 else 0
                else 0)
                (fun _ _ => Nat.zero_le _) hi_mem
        omega
      · omega
  have hmain := hpref r le_rfl
  have hlhs : ((range r).image (fun j => if hj : j < r then extTuple h ⟨j, hj⟩ % p else 0)).card = omegaH H p := by
    unfold omegaH
    rw [hext_img, image_image]
    congr 1
    ext x
    simp only [mem_image, mem_range, mem_univ, true_and, Function.comp_apply]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, hj⟩, by simp [hj]⟩
    · rintro ⟨j, rfl⟩; exact ⟨j.1, j.2, by simp [j.2]⟩
  rw [hlhs] at hmain
  refine hmain.trans (le_of_eq ?_)
  rw [← Finset.sum_sigma (range r) (fun j => range j)
    (fun p_ij : Σ _ : ℕ, ℕ =>
      if hi : p_ij.2 < r then
        if hj : p_ij.1 < r then
          if p ∣ Nat.dist (extTuple h ⟨p_ij.2, hi⟩) (extTuple h ⟨p_ij.1, hj⟩) then 1 else 0
        else 0
      else 0)]
  symm
  unfold pairsFin
  refine sum_nbij (fun ij : Fin r × Fin r => (⟨ij.2.1, ij.1.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
  · intro ⟨i, j⟩ hij
    simp only [mem_filter, mem_univ, true_and] at hij
    exact mem_sigma.mpr ⟨mem_range.mpr j.2, mem_range.mpr hij⟩
  · intro ⟨i₁, j₁⟩ _ ⟨i₂, j₂⟩ _ heq
    simp only [Sigma.mk.injEq, heq_eq_eq] at heq
    exact Prod.ext (Fin.ext heq.2) (Fin.ext heq.1)
  · intro ⟨j, i⟩ hji
    simp only [mem_coe, mem_sigma, mem_range] at hji
    refine ⟨(⟨i, lt_trans hji.2 hji.1⟩, ⟨j, hji.1⟩),
      mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hji.2⟩), rfl⟩
  · intro ⟨i, j⟩ _
    simp [i.2, j.2]

lemma pairsFin_card (r : ℕ) : (pairsFin r).card = r.choose 2 := by
  have h1 : (pairsFin r).card = ((univ : Finset (Fin r)).powersetCard 2).card := by
    refine Finset.card_bij (fun ij _ => {ij.1, ij.2}) ?_ ?_ ?_
    · intro ⟨i, j⟩ hij
      have hlt : i < j := (mem_filter.mp hij).2
      rw [mem_powersetCard]
      exact ⟨subset_univ _, card_pair hlt.ne⟩
    · intro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
      have hlt1 : i₁ < j₁ := (mem_filter.mp h₁).2
      have hlt2 : i₂ < j₂ := (mem_filter.mp h₂).2
      have hi1 : i₁ ∈ ({i₂, j₂} : Finset (Fin r)) := heq ▸ mem_insert_self i₁ {j₁}
      have hj1 : j₁ ∈ ({i₂, j₂} : Finset (Fin r)) := heq ▸ mem_insert_of_mem (mem_singleton_self j₁)
      have hi2 : i₂ ∈ ({i₁, j₁} : Finset (Fin r)) := heq.symm ▸ mem_insert_self i₂ {j₂}
      simp only [mem_insert, mem_singleton] at hi1 hj1 hi2
      rcases hi1 with rfl | rfl
      · rcases hj1 with hj | rfl
        · exact absurd hj hlt1.ne'
        · rfl
      · rcases hi2 with h | h <;> omega
    · intro s hs
      rw [mem_powersetCard] at hs
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs.2
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), mem_filter.mpr ⟨mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), mem_filter.mpr ⟨mem_univ _, hgt⟩, pair_comm b a⟩
  rw [h1, card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Large-prime product bound in terms of pairwise `tailFactor`s. -/
lemma psiFactor_gt_le_prod_tailFactor {r W P₀ : ℕ} (hr : 2 ≤ r)
    {h : Fin (r - 1) → ℕ} (hmem : ∀ i, h i ∈ Icc 1 (2 * W)) (hinj : Function.Injective h) :
    (∏ p ∈ primesLE (2 * W) \ primesLE P₀,
      ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaH (insert 0 (univ.image h)) p)) ≤
    ∏ ij ∈ pairsFin r, tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2)) := by
  have h1 : (∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaH (insert 0 (univ.image h)) p)) ≤
      ∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        ((p : ℝ) / ((p : ℝ) - 1)) ^
          (∑ ij ∈ pairsFin r, if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then 1 else 0) := by
    refine prod_le_prod (fun p hp => by
      have hp' := prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
      have : (0 : ℝ) < (p : ℝ) - 1 := by
        have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
        linarith
      positivity) fun p hp => ?_
    have hp' := prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
      linarith
    refine pow_le_pow_right₀ (by rw [one_le_div hp1]; linarith) ?_
    exact sub_omegaH_le_pair_div hr h hinj (fun i => (mem_Icc.mp (hmem i)).1) p hp'
  have h2 : (∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        ((p : ℝ) / ((p : ℝ) - 1)) ^
          (∑ ij ∈ pairsFin r, if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then 1 else 0)) =
      ∏ ij ∈ pairsFin r, ∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then (p : ℝ) / ((p : ℝ) - 1) else 1 := by
    trans ∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        ∏ ij ∈ pairsFin r, ((p : ℝ) / ((p : ℝ) - 1)) ^
          (if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then 1 else 0)
    · exact prod_congr rfl fun p _ => (prod_pow_eq_pow_sum _ _ _).symm
    · rw [Finset.prod_comm]
      exact prod_congr rfl fun ij _ => prod_congr rfl fun p _ => by split_ifs <;> simp
  have h3 : (∏ ij ∈ pairsFin r, ∏ p ∈ primesLE (2 * W) \ primesLE P₀,
        if p ∣ Nat.dist (extTuple h ij.1) (extTuple h ij.2) then (p : ℝ) / ((p : ℝ) - 1) else 1) =
      ∏ ij ∈ pairsFin r, tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2)) := by
    refine prod_congr rfl fun ij hij => ?_
    rw [← prod_filter]
    unfold tailFactor
    congr 1
    ext p
    simp only [mem_filter, Finset.mem_sdiff, Nat.mem_primeFactors]
    have hdist_pos : 0 < Nat.dist (extTuple h ij.1) (extTuple h ij.2) := by
      have hne : extTuple h ij.1 ≠ extTuple h ij.2 := by
        have hlt : ij.1 < ij.2 := (mem_filter.mp hij).2
        intro heq
        unfold extTuple at heq
        split_ifs at heq with h1 h2
        · exact absurd (Fin.ext (by omega : ij.1.1 = ij.2.1)) hlt.ne
        · have := (mem_Icc.mp (hmem ⟨ij.2.1 - 1, by omega⟩)).1; omega
        · have := (mem_Icc.mp (hmem ⟨ij.1.1 - 1, by omega⟩)).1; omega
        · have hfin := hinj heq
          have : ij.1.1 - 1 = ij.2.1 - 1 := congrArg Fin.val hfin
          exact absurd (Fin.ext (by omega : ij.1.1 = ij.2.1)) hlt.ne
      rw [Nat.dist]; omega
    have hdist_le : Nat.dist (extTuple h ij.1) (extTuple h ij.2) ≤ 2 * W := by
      have hle1 : extTuple h ij.1 ≤ 2 * W := by
        unfold extTuple; split_ifs; exact Nat.zero_le _; exact (mem_Icc.mp (hmem _)).2
      have hle2 : extTuple h ij.2 ≤ 2 * W := by
        unfold extTuple; split_ifs; exact Nat.zero_le _; exact (mem_Icc.mp (hmem _)).2
      rw [Nat.dist]; omega
    constructor
    · rintro ⟨⟨hpW, hpP0⟩, hpd⟩
      have hp' : p.Prime := prime_of_mem_primesLE hpW
      have hp_gt : P₀ < p := by
        by_contra hle
        exact hpP0 (mem_filter.mpr ⟨mem_range.mpr (by omega), hp'⟩)
      exact ⟨⟨hp', hpd, hdist_pos.ne'⟩, hp_gt⟩
    · rintro ⟨⟨hp', hpd, _⟩, hp_gt⟩
      have hp_le : p ≤ 2 * W := (Nat.le_of_dvd hdist_pos hpd).trans hdist_le
      exact ⟨⟨mem_filter.mpr ⟨mem_range.mpr (by omega), hp'⟩, fun h => by
        have := mem_range.mp (mem_filter.mp h).1; omega⟩, hpd⟩
  exact h1.trans (h2.trans h3).le

/-- Generic max-to-sum inequality: `∏_{x ∈ s} f x ≤ ∑_{x ∈ s} (f x)^s.card` for `f ≥ 0` on nonempty `s`. -/
lemma prod_le_sum_pow_card {α : Type*} (s : Finset α) (f : α → ℝ)
    (hnn : ∀ x ∈ s, 0 ≤ f x) (hne : s.Nonempty) :
    (∏ x ∈ s, f x) ≤ ∑ x ∈ s, (f x) ^ s.card := by
  obtain ⟨x₀, hx₀, hmax⟩ := exists_max_image s f hne
  have h1 : (∏ x ∈ s, f x) ≤ ∏ _x ∈ s, f x₀ :=
    prod_le_prod hnn fun x hx => hmax x hx
  have h2 : (∏ _x ∈ s, f x₀) = (f x₀) ^ s.card := prod_const _
  have h3 : (f x₀) ^ s.card ≤ ∑ x ∈ s, (f x) ^ s.card :=
    single_le_sum (fun x hx => pow_nonneg (hnn x hx) _) hx₀
  exact (h1.trans_eq h2).trans h3

/-- Split `psiFactor` at `P₀ = 4 r²` and bound the large-prime part by a sum of pair tail factors. -/
lemma psiFactor_split_le {r W : ℕ} (hr : 2 ≤ r) (hW_P0 : 4 * r ^ 2 ≤ 2 * W)
    {h : Fin (r - 1) → ℕ} (hmem : ∀ i, h i ∈ Icc 1 (2 * W)) (hinj : Function.Injective h) :
    psiFactor W r (insert 0 (univ.image h)) ≤
      (∏ p ∈ primesLE (4 * r ^ 2), ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p h)) *
      ∑ ij ∈ pairsFin r, (tailFactor (4 * r ^ 2) (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ (r.choose 2) := by
  have hm_pos : 1 ≤ r.choose 2 := by
    have h2 : 2 ≤ r * (r - 1) := by
      have h1 : 1 ≤ r - 1 := by omega
      exact (show 2 = 2 * 1 by norm_num).le.trans (Nat.mul_le_mul hr h1)
    rw [Nat.choose_two_right r]
    exact Nat.div_pos h2 (by norm_num)
  have hom_eq : ∀ p, omegaH (insert 0 (univ.image h)) p = omegaTuple p h := fun p => by
    unfold omegaH omegaTuple
    rw [image_insert, Nat.zero_mod, image_image]; rfl
  have hsub_P0 : primesLE (4 * r ^ 2) ⊆ primesLE (2 * W) := fun p hp => by
    have hp' := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hp'.1; omega), hp'.2⟩
  unfold psiFactor
  rw [← Finset.prod_sdiff hsub_P0, mul_comm]
  have hsmall : (∏ p ∈ primesLE (4 * r ^ 2), ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaH (insert 0 (univ.image h)) p)) =
      ∏ p ∈ primesLE (4 * r ^ 2), ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p h) :=
    prod_congr rfl fun p _ => by rw [hom_eq]
  rw [hsmall]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p hp => by
    have hp' := prime_of_mem_primesLE hp
    have : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
      linarith
    positivity)
  refine (psiFactor_gt_le_prod_tailFactor hr hmem hinj).trans ?_
  have hPairs_ne : (pairsFin r).Nonempty := card_pos.mp (by rw [pairsFin_card]; omega)
  have hbound := prod_le_sum_pow_card (pairsFin r)
    (fun ij => tailFactor (4 * r ^ 2) (Nat.dist (extTuple h ij.1) (extTuple h ij.2)))
    (fun _ _ => tailFactor_nonneg _ _) hPairs_ne
  rw [pairsFin_card] at hbound
  exact hbound

/-- Average of `psiFactor W r H_h` over injective admissible tuples `h : Fin (r-1) → Icc 1 (2W)`. -/
lemma sum_psiFactor_admissible_le {r W : ℕ} (hr : 2 ≤ r)
    (hW_P0 : 4 * r ^ 2 ≤ 2 * W)
    (hW_Q0 : (r : ℝ) * ((primorial (4 * r ^ 2) : ℕ) : ℝ) ≤ (2 * W : ℝ))
    (hW_log : (1 + Real.log ((2 * W : ℕ) : ℝ)) ^ (2 * r.choose 2) ≤
      (1 / 2 : ℝ) * (((2 * W : ℕ) : ℝ) / ((primorial (4 * r ^ 2) : ℕ) : ℝ))) :
    (∑ h ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter
        (fun h => Function.Injective h ∧ IsAdmissible (insert 0 (univ.image h))),
      psiFactor W r (insert 0 (univ.image h))) ≤
      12 * (r.choose 2 : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r := by
  let P₀ := 4 * r ^ 2
  let Q₀ := primorial P₀
  let m := r.choose 2
  have hQ₀_sq : Squarefree Q₀ := squarefree_primorial P₀
  have hQ₀_pos : 0 < Q₀ := primorial_pos P₀
  have h2W1 : 1 ≤ 2 * W := by
    have : 16 ≤ 4 * r ^ 2 := by nlinarith
    omega
  have hpf_Q0 : Q₀.primeFactors = primesLE P₀ := primeFactors_primorial P₀
  let Pairs := pairsFin r
  have hPairs_card : Pairs.card = m := pairsFin_card r
  have hpsi_split : ∀ h ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter
      (fun h => Function.Injective h ∧ IsAdmissible (insert 0 (univ.image h))),
      psiFactor W r (insert 0 (univ.image h)) ≤
        (∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p h)) *
        ∑ ij ∈ Pairs, (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m := fun h hh => by
    have hh_info := mem_filter.mp hh
    rw [hpf_Q0]
    exact psiFactor_split_le hr hW_P0 (Fintype.mem_piFinset.mp hh_info.1) hh_info.2.1
  -- Step 2: Group by residue tuple `a ∈ piFinset (range Q₀)` and swap sum with `Pairs`
  let Hgood := (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter
    (fun h => Function.Injective h ∧ IsAdmissible (insert 0 (univ.image h)))
  let Aadm := (Fintype.piFinset (fun _ : Fin (r - 1) => range Q₀)).filter (IsAdmMod Q₀)
  let modMap : (Fin (r - 1) → ℕ) → (Fin (r - 1) → ℕ) := fun h k => h k % Q₀
  have hmod_maps : ∀ h ∈ Hgood, modMap h ∈ Aadm := by
    intro h hh
    have hh_info := mem_filter.mp hh
    refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => mem_range.mpr (Nat.mod_lt _ hQ₀_pos), ?_⟩
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp_Q0 : p ∣ Q₀ := Nat.dvd_of_mem_primeFactors hp
    have heq : omegaTuple p (modMap h) = omegaH (insert 0 (univ.image h)) p := by
      unfold omegaTuple omegaH modMap
      rw [image_insert, Nat.zero_mod, image_image]
      congr 2; ext x; simp [Nat.mod_mod_of_dvd _ hp_Q0]
    rw [heq]
    exact hh_info.2.2 p hp_prime
  -- Bound the fiber sum for each fixed `a ∈ Aadm` and each fixed pair `ij ∈ Pairs`
  have hfiber_pair : ∀ a ∈ Aadm, ∀ ij ∈ Pairs,
      (∑ h ∈ Hgood.filter (fun h => modMap h = a),
        (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m) ≤
      12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
    intro a ha ij hij
    have hij_lt : ij.1 < ij.2 := (mem_filter.mp hij).2
    have hMQ_bound : (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) ≤
        3 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 2) := by
      have hratio : (1 : ℝ) + (Q₀ : ℝ) / ((2 * W : ℕ) : ℝ) ≤ 1 + 1 / (r : ℝ) := by
        have h2W_pos : (0 : ℝ) < (2 * W : ℕ) := by exact_mod_cast h2W1
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have hW_Q0' : (r : ℝ) * (Q₀ : ℝ) ≤ ((2 * W : ℕ) : ℝ) := by
          simpa [Q₀, P₀, Nat.cast_mul, Nat.cast_ofNat] using hW_Q0
        have : (Q₀ : ℝ) / ((2 * W : ℕ) : ℝ) ≤ 1 / (r : ℝ) := by
          rw [div_le_div_iff₀ h2W_pos hr_pos]; linarith
        linarith
      have hfactor : ((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1 =
          (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (1 + (Q₀ : ℝ) / ((2 * W : ℕ) : ℝ)) := by
        have h2W_pos : (0 : ℝ) < (2 * W : ℕ) := by exact_mod_cast h2W1
        have hQ_pos : (0 : ℝ) < Q₀ := by exact_mod_cast hQ₀_pos
        field_simp [h2W_pos.ne', hQ_pos.ne']
      rw [hfactor, mul_pow]
      have hpow_le : (1 + (Q₀ : ℝ) / ((2 * W : ℕ) : ℝ)) ^ (r - 2) ≤ 3 := by
        calc (1 + (Q₀ : ℝ) / ((2 * W : ℕ) : ℝ)) ^ (r - 2)
            ≤ (1 + 1 / (r : ℝ)) ^ (r - 2) := pow_le_pow_left₀ (by positivity) hratio _
          _ ≤ (Real.exp (1 / (r : ℝ))) ^ (r - 2) :=
              pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (r : ℝ))]) _
          _ = Real.exp (((r - 2 : ℕ) : ℝ) / (r : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
          _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one (by positivity)).mpr
              (by exact_mod_cast Nat.sub_le r 2))
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) (r - 2)]
    -- Drop injectivity/admissibility except h_j ≠ h_i and coordinatewise residue class
    let Prog : ℕ → Finset ℕ := fun c => (Icc 1 (2 * W)).filter (fun n => n % Q₀ = c % Q₀)
    have hProg_card : ∀ c, ((Prog c).card : ℝ) ≤ ((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1 := fun c =>
      card_filter_mod_le hQ₀_pos c
    have hProg_tail : ∀ c, (∑ n ∈ Prog c, (tailFactor P₀ n) ^ m) ≤
        2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) := fun c =>
      sum_tailFactor_pow_mod_le hr hW_log h2W1 c
    let Fbox := Fintype.piFinset (fun k : Fin (r - 1) => Prog (a k))
    have hsub_box : Hgood.filter (fun h => modMap h = a) ⊆
        Fbox.filter (fun h => extTuple h ij.1 ≠ extTuple h ij.2) := by
      intro h hh
      have h1 := mem_filter.mp hh
      have h2 := mem_filter.mp h1.1
      refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
      · have hk1 := Fintype.mem_piFinset.mp h2.1 k
        have hk2 : h k % Q₀ = a k := congrFun h1.2 k
        have ha_mem : a ∈ Fintype.piFinset (fun _ : Fin (r - 1) => range Q₀) := (mem_filter.mp ha).1
        have hak_lt : a k < Q₀ := mem_range.mp (Fintype.mem_piFinset.mp ha_mem k)
        exact mem_filter.mpr ⟨hk1, by rw [hk2, Nat.mod_eq_of_lt hak_lt]⟩
      · intro heq
        unfold extTuple at heq
        split_ifs at heq with h01 h02
        · exact absurd (Fin.ext (by omega : ij.1.1 = ij.2.1)) hij_lt.ne
        · have := (mem_Icc.mp (Fintype.mem_piFinset.mp h2.1 ⟨ij.2.1 - 1, by omega⟩)).1; omega
        · have := (mem_Icc.mp (Fintype.mem_piFinset.mp h2.1 ⟨ij.1.1 - 1, by omega⟩)).1; omega
        · have hfin := h2.2.1 heq
          have : ij.1.1 - 1 = ij.2.1 - 1 := congrArg Fin.val hfin
          exact absurd (Fin.ext (by omega : ij.1.1 = ij.2.1)) hij_lt.ne
    refine (sum_le_sum_of_subset_of_nonneg hsub_box
      (fun _ _ _ => pow_nonneg (tailFactor_nonneg _ _) m)).trans ?_
    -- Split into Case 1 (`ij.1 = 0`) and Case 2 (`ij.1 > 0`)
    by_cases hi0 : ij.1.1 = 0
    · -- Case 1: extTuple h ij.1 = 0, extTuple h ij.2 = h j₀
      let j₀ : Fin (r - 1) := ⟨ij.2.1 - 1, by omega⟩
      have hdist_eq : ∀ h, Nat.dist (extTuple h ij.1) (extTuple h ij.2) = h j₀ := fun h => by
        have hij2_ne : ij.2.1 ≠ 0 := by omega
        unfold extTuple
        rw [dif_pos hi0, dif_neg hij2_ne, Nat.dist, Nat.zero_sub, zero_add, Nat.sub_zero]
      calc (∑ h ∈ Fbox.filter (fun h => extTuple h ij.1 ≠ extTuple h ij.2),
            (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m)
          ≤ ∑ h ∈ Fbox, (tailFactor P₀ (h j₀)) ^ m := by
            simp_rw [hdist_eq]
            exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
              (fun _ _ _ => pow_nonneg (tailFactor_nonneg _ _) m)
        _ = (∑ n ∈ Prog (a j₀), (tailFactor P₀ n) ^ m) *
            ∏ k ∈ univ.erase j₀, ((Prog (a k)).card : ℝ) := by
            -- Factor Fbox along coordinate j₀
            let e_j : (Fin (r - 1) → ℕ) ≃ ℕ × ({k : Fin (r - 1) // k ≠ j₀} → ℕ) :=
              { toFun := fun h => (h j₀, fun k => h k.1)
                invFun := fun p k => if hk : k = j₀ then p.1 else p.2 ⟨k, hk⟩
                left_inv := fun h => by funext k; by_cases hk : k = j₀ <;> simp [hk]
                right_inv := fun ⟨x, g⟩ => Prod.ext (by simp) (by funext ⟨k, hk⟩; simp [hk]) }
            let Frest := Fintype.piFinset (fun k : {k : Fin (r - 1) // k ≠ j₀} => Prog (a k.1))
            have hbij : (∑ h ∈ Fbox, (tailFactor P₀ (h j₀)) ^ m) =
                ∑ p ∈ Prog (a j₀) ×ˢ Frest, (tailFactor P₀ p.1) ^ m := by
              refine sum_nbij e_j ?_ ?_ ?_ ?_
              · intro h hh
                have hh' := Fintype.mem_piFinset.mp hh
                exact mem_product.mpr ⟨hh' j₀, Fintype.mem_piFinset.mpr fun k => hh' k.1⟩
              · exact e_j.injective.injOn
              · intro ⟨x, g⟩ hxg
                rw [mem_coe] at hxg
                obtain ⟨hx, hg⟩ := mem_product.mp hxg
                have hg' := Fintype.mem_piFinset.mp hg
                refine ⟨e_j.symm (x, g), mem_coe.mpr (Fintype.mem_piFinset.mpr fun k => ?_), e_j.right_inv (x, g)⟩
                dsimp [e_j]; split_ifs with hk
                · subst hk; exact hx
                · exact hg' ⟨k, hk⟩
              · intro h _; rfl
            rw [hbij, sum_product]
            simp_rw [sum_const, nsmul_eq_mul]
            rw [← mul_sum, mul_comm]
            congr 1
            rw [Fintype.card_piFinset, Nat.cast_prod]
            refine prod_nbij Subtype.val ?_ ?_ ?_ ?_
            · intro k _; exact mem_erase.mpr ⟨k.2, mem_univ _⟩
            · exact Subtype.val_injective.injOn
            · intro k hk; exact ⟨⟨k, (mem_erase.mp (mem_coe.mp hk)).1⟩, mem_coe.mpr (mem_univ _), rfl⟩
            · intro _ _; rfl
        _ ≤ (2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) *
            (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) := by
            refine mul_le_mul (hProg_tail (a j₀)) ?_ (prod_nonneg fun _ _ => by positivity) (by positivity)
            calc (∏ k ∈ univ.erase j₀, ((Prog (a k)).card : ℝ))
                ≤ ∏ _k ∈ univ.erase j₀, (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) :=
                  prod_le_prod (fun _ _ => by positivity) fun k _ => hProg_card (a k)
              _ = (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) := by
                  rw [prod_const, card_erase_of_mem (mem_univ j₀), Finset.card_univ, Fintype.card_fin, Nat.sub_sub]
        _ ≤ 12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
            have hpow : (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 2) =
                (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
              rw [← _root_.pow_succ', show r - 2 + 1 = r - 1 by omega]
            calc (2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2)
                ≤ (2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) * (3 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 2)) :=
                  mul_le_mul_of_nonneg_left hMQ_bound (by positivity)
              _ = 6 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by rw [← hpow]; ring
              _ ≤ 12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
                  linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ ((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) (r - 1)]
    · -- Case 2: ij.1 > 0, so both i₀ and j₀ are distinct indices in Fin (r - 1)
      let i₀ : Fin (r - 1) := ⟨ij.1.1 - 1, by omega⟩
      let j₀ : Fin (r - 1) := ⟨ij.2.1 - 1, by omega⟩
      have hij_ne : i₀ ≠ j₀ := fun h => by
        have : ij.1.1 - 1 = ij.2.1 - 1 := congrArg Fin.val h
        exact absurd (Fin.ext (by omega : ij.1.1 = ij.2.1)) hij_lt.ne
      have hr3 : 3 ≤ r := by omega
      have hdist_eq : ∀ h, Nat.dist (extTuple h ij.1) (extTuple h ij.2) = Nat.dist (h i₀) (h j₀) := fun h => by
        have hij2_ne : ij.2.1 ≠ 0 := by omega
        unfold extTuple
        rw [dif_neg hi0, dif_neg hij2_ne]
      have hcond_eq : ∀ h, (extTuple h ij.1 ≠ extTuple h ij.2) ↔ (h i₀ ≠ h j₀) := fun h => by
        have hij2_ne : ij.2.1 ≠ 0 := by omega
        unfold extTuple
        rw [dif_neg hi0, dif_neg hij2_ne]
      -- Factor Fbox along coordinates (i₀, j₀) and rest
      let e_ij : (Fin (r - 1) → ℕ) ≃ (ℕ × ℕ) × ({k : Fin (r - 1) // k ≠ i₀ ∧ k ≠ j₀} → ℕ) :=
        { toFun := fun h => ((h i₀, h j₀), fun k => h k.1)
          invFun := fun p k =>
            if hk1 : k = i₀ then p.1.1
            else if hk2 : k = j₀ then p.1.2
            else p.2 ⟨k, hk1, hk2⟩
          left_inv := fun h => by
            funext k
            by_cases hk1 : k = i₀
            · subst hk1; simp
            · by_cases hk2 : k = j₀
              · subst hk2; simp [hk1]
              · simp [hk1, hk2]
          right_inv := fun ⟨⟨x, y⟩, g⟩ =>
            Prod.ext (Prod.ext (by simp) (by simp [hij_ne.symm]))
              (by funext ⟨k, hk1, hk2⟩; simp [hk1, hk2]) }
      let Frest := Fintype.piFinset (fun k : {k : Fin (r - 1) // k ≠ i₀ ∧ k ≠ j₀} => Prog (a k.1))
      let PairBox := ((Prog (a i₀)) ×ˢ (Prog (a j₀))).filter (fun p => p.1 ≠ p.2)
      have hbij : (∑ h ∈ Fbox.filter (fun h => extTuple h ij.1 ≠ extTuple h ij.2),
            (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m) =
          ∑ q ∈ PairBox ×ˢ Frest, (tailFactor P₀ (Nat.dist q.1.1 q.1.2)) ^ m := by
        refine sum_nbij e_ij ?_ ?_ ?_ ?_
        · intro h hh
          have h1 := mem_filter.mp hh
          have hh' := Fintype.mem_piFinset.mp h1.1
          exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hh' i₀, hh' j₀⟩,
            (hcond_eq h).mp h1.2⟩, Fintype.mem_piFinset.mpr fun k => hh' k.1⟩
        · exact e_ij.injective.injOn
        · intro ⟨⟨x, y⟩, g⟩ hxyg
          rw [mem_coe] at hxyg
          obtain ⟨hxy, hg⟩ := mem_product.mp hxyg
          have hxy1 := mem_filter.mp hxy
          have hxy2 := mem_product.mp hxy1.1
          have hg' := Fintype.mem_piFinset.mp hg
          refine ⟨e_ij.symm ((x, y), g), mem_coe.mpr ?_, e_ij.right_inv ((x, y), g)⟩
          refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k => ?_, ?_⟩
          · dsimp [e_ij]
            split_ifs with hk1 hk2
            · subst hk1; exact hxy2.1
            · subst hk2; exact hxy2.2
            · exact hg' ⟨k, hk1, hk2⟩
          · rw [hcond_eq]
            have he1 : e_ij.symm ((x, y), g) i₀ = x := by simp [e_ij]
            have he2 : e_ij.symm ((x, y), g) j₀ = y := by simp [e_ij, hij_ne.symm]
            rw [he1, he2]; exact hxy1.2
        · intro h _; rw [hdist_eq]; rfl
      rw [hbij, sum_product]
      simp_rw [sum_const, nsmul_eq_mul]
      rw [← mul_sum, mul_comm]
      -- Bound ∑_{(x, y) ∈ PairBox} tailFactor(dist x y)^m ≤ card(Prog (a i₀)) * 4 * (2W / Q₀)
      have hpair_sum : (∑ p ∈ PairBox, (tailFactor P₀ (Nat.dist p.1 p.2)) ^ m) ≤
          ((Prog (a i₀)).card : ℝ) * (4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) := by
        have h1 : (∑ p ∈ PairBox, (tailFactor P₀ (Nat.dist p.1 p.2)) ^ m) =
            ∑ x ∈ Prog (a i₀), ∑ y ∈ (Prog (a j₀)).filter (· ≠ x),
              (tailFactor P₀ (Nat.dist x y)) ^ m := by
          trans ∑ x ∈ Prog (a i₀), ∑ y ∈ Prog (a j₀),
              if x ≠ y then (tailFactor P₀ (Nat.dist x y)) ^ m else 0
          · rw [← sum_product', sum_filter]
          · refine sum_congr rfl fun x _ => ?_
            symm
            rw [sum_filter]
            refine sum_congr rfl fun y _ => by
              by_cases hxy : y = x
              · subst hxy; simp
              · simp [hxy, Ne.symm hxy]
        rw [h1]
        have hinner : ∀ x ∈ Prog (a i₀),
            (∑ y ∈ (Prog (a j₀)).filter (· ≠ x), (tailFactor P₀ (Nat.dist x y)) ^ m) ≤
            4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) := by
          intro x hx
          have hx_mod : x % Q₀ = a i₀ % Q₀ := (mem_filter.mp hx).2
          have hx_icc : x ∈ Icc 1 (2 * W) := (mem_filter.mp hx).1
          let Yhi := ((Prog (a j₀)).filter (· ≠ x)).filter (x < ·)
          let Ylo := ((Prog (a j₀)).filter (· ≠ x)).filter (· < x)
          have hpart : (Prog (a j₀)).filter (· ≠ x) = Yhi ∪ Ylo := by
            ext y; simp only [Yhi, Ylo, mem_union, mem_filter]
            constructor
            · rintro ⟨hp, hne⟩
              rcases lt_or_gt_of_ne hne with hlt | hgt
              · exact Or.inr ⟨⟨hp, hne⟩, hlt⟩
              · exact Or.inl ⟨⟨hp, hne⟩, hgt⟩
            · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
          have hdisj : Disjoint Yhi Ylo := disjoint_filter.mpr fun _ _ h1 h2 => by omega
          rw [hpart, sum_union hdisj]
          -- Bound Yhi by Prog (Q₀ + a j₀ % Q₀ - a i₀ % Q₀)
          have hYhi : (∑ y ∈ Yhi, (tailFactor P₀ (Nat.dist x y)) ^ m) ≤
              2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) := by
            let c₁ := (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀
            have hinj : Set.InjOn (· - x) Yhi := fun y₁ hy₁ y₂ hy₂ h => by
              have h1 := (mem_filter.mp hy₁).2
              have h2 := (mem_filter.mp hy₂).2
              dsimp at h; omega
            have hmaps : Yhi.image (· - x) ⊆ Prog c₁ := by
              intro n hn
              obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
              have hy1 := mem_filter.mp hy
              have hy2 := mem_filter.mp hy1.1
              have hy3 := mem_filter.mp hy2.1
              have hy_icc := mem_Icc.mp hy3.1
              have hx_icc' := mem_Icc.mp hx_icc
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
              have hmod_eq : (y - x) % Q₀ = c₁ % Q₀ := by
                have hy_m : y % Q₀ = a j₀ % Q₀ := hy3.2
                have hlt1 : a i₀ % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
                have hlt2 : a j₀ % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
                have hadd : x + (y - x) = y := by omega
                have h1 : (x % Q₀ + (y - x) % Q₀) % Q₀ = y % Q₀ := by
                  rw [← Nat.add_mod, hadd]
                rw [hx_mod, hy_m] at h1
                have hlt3 : (y - x) % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
                dsimp [c₁]
                rw [Nat.mod_mod]
                have h2 : (a i₀ % Q₀ + (Q₀ + a j₀ % Q₀ - a i₀ % Q₀)) % Q₀ = a j₀ % Q₀ := by
                  rw [show a i₀ % Q₀ + (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) = Q₀ + a j₀ % Q₀ by omega,
                    Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
                have h3 : (a i₀ % Q₀ + (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀) % Q₀ = a j₀ % Q₀ := by
                  rw [Nat.add_mod, Nat.mod_mod (Q₀ + a j₀ % Q₀ - a i₀ % Q₀), ← Nat.add_mod (a i₀ % Q₀)]; exact h2
                have hlt4 : (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
                -- Both (y-x)%Q₀ and c₁ are < Q₀ and satisfy (a i₀ % Q₀ + z) % Q₀ = a j₀ % Q₀
                have hcong : (y - x) % Q₀ ≡ (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀ [MOD Q₀] := by
                  have hc : a i₀ % Q₀ + (y - x) % Q₀ ≡ a i₀ % Q₀ + (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀ [MOD Q₀] := by
                    change (a i₀ % Q₀ + (y - x) % Q₀) % Q₀ = (a i₀ % Q₀ + (Q₀ + a j₀ % Q₀ - a i₀ % Q₀) % Q₀) % Q₀
                    rw [h1, h3]
                  exact Nat.ModEq.add_left_cancel' (a i₀ % Q₀) hc
                exact Nat.ModEq.eq_of_lt_of_lt hcong hlt3 hlt4
              exact hmod_eq
            have hval : (∑ y ∈ Yhi, (tailFactor P₀ (Nat.dist x y)) ^ m) =
                ∑ n ∈ Yhi.image (· - x), (tailFactor P₀ n) ^ m := by
              rw [sum_image hinj]
              refine sum_congr rfl fun y hy => ?_
              have hlt : x < y := (mem_filter.mp hy).2
              rw [Nat.dist, Nat.sub_eq_zero_of_le hlt.le, zero_add]
            rw [hval]
            exact (sum_le_sum_of_subset_of_nonneg hmaps
              (fun _ _ _ => pow_nonneg (tailFactor_nonneg _ _) m)).trans (hProg_tail c₁)
          -- Bound Ylo symmetrically
          have hYlo : (∑ y ∈ Ylo, (tailFactor P₀ (Nat.dist x y)) ^ m) ≤
              2 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) := by
            let c₂ := (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) % Q₀
            have hinj : Set.InjOn (x - ·) Ylo := fun y₁ hy₁ y₂ hy₂ h => by
              have h1 := (mem_filter.mp hy₁).2
              have h2 := (mem_filter.mp hy₂).2
              dsimp at h; omega
            have hmaps : Ylo.image (x - ·) ⊆ Prog c₂ := by
              intro n hn
              obtain ⟨y, hy, rfl⟩ := mem_image.mp hn
              have hy1 := mem_filter.mp hy
              have hy2 := mem_filter.mp hy1.1
              have hy3 := mem_filter.mp hy2.1
              have hy_icc := mem_Icc.mp hy3.1
              have hx_icc' := mem_Icc.mp hx_icc
              refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
              have hy_m : y % Q₀ = a j₀ % Q₀ := hy3.2
              have hlt1 : a i₀ % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
              have hlt2 : a j₀ % Q₀ < Q₀ := Nat.mod_lt _ hQ₀_pos
              have hadd : y + (x - y) = x := by omega
              have h1 : (a j₀ % Q₀ + (x - y) % Q₀) % Q₀ = a i₀ % Q₀ := by
                rw [← hy_m, ← Nat.add_mod, hadd, hx_mod]
              have h2 : (a j₀ % Q₀ + (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) % Q₀) % Q₀ = a i₀ % Q₀ := by
                rw [Nat.add_mod, Nat.mod_mod (Q₀ + a i₀ % Q₀ - a j₀ % Q₀), ← Nat.add_mod (a j₀ % Q₀),
                  show a j₀ % Q₀ + (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) = Q₀ + a i₀ % Q₀ by omega,
                  Nat.add_mod_left, Nat.mod_eq_of_lt hlt1]
              have hcong : (x - y) % Q₀ ≡ (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) % Q₀ [MOD Q₀] := by
                have hc : a j₀ % Q₀ + (x - y) % Q₀ ≡ a j₀ % Q₀ + (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) % Q₀ [MOD Q₀] := by
                  change (a j₀ % Q₀ + (x - y) % Q₀) % Q₀ = (a j₀ % Q₀ + (Q₀ + a i₀ % Q₀ - a j₀ % Q₀) % Q₀) % Q₀
                  rw [h1, h2]
                exact Nat.ModEq.add_left_cancel' (a j₀ % Q₀) hc
              dsimp [c₂]
              rw [Nat.mod_mod]
              exact Nat.ModEq.eq_of_lt_of_lt hcong (Nat.mod_lt _ hQ₀_pos) (Nat.mod_lt _ hQ₀_pos)
            have hval : (∑ y ∈ Ylo, (tailFactor P₀ (Nat.dist x y)) ^ m) =
                ∑ n ∈ Ylo.image (x - ·), (tailFactor P₀ n) ^ m := by
              rw [sum_image hinj]
              refine sum_congr rfl fun y hy => ?_
              have hlt : y < x := (mem_filter.mp hy).2
              rw [Nat.dist, Nat.sub_eq_zero_of_le hlt.le, add_zero]
            rw [hval]
            exact (sum_le_sum_of_subset_of_nonneg hmaps
              (fun _ _ _ => pow_nonneg (tailFactor_nonneg _ _) m)).trans (hProg_tail c₂)
          linarith
        calc (∑ x ∈ Prog (a i₀), ∑ y ∈ (Prog (a j₀)).filter (· ≠ x),
              (tailFactor P₀ (Nat.dist x y)) ^ m)
            ≤ ∑ _x ∈ Prog (a i₀), (4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) :=
              sum_le_sum hinner
          _ = ((Prog (a i₀)).card : ℝ) * (4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ))) := by
              rw [sum_const, nsmul_eq_mul]
      -- Bound Frest.card
      have hrest_card : (Frest.card : ℝ) ≤ (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 3) := by
        rw [Fintype.card_piFinset, Nat.cast_prod]
        calc (∏ k : {k : Fin (r - 1) // k ≠ i₀ ∧ k ≠ j₀}, ((Prog (a k.1)).card : ℝ))
            ≤ ∏ _k : {k : Fin (r - 1) // k ≠ i₀ ∧ k ≠ j₀}, (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) :=
              prod_le_prod (fun _ _ => by positivity) fun k _ => hProg_card (a k.1)
          _ = (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 3) := by
              rw [prod_const, Finset.card_univ]
              congr 1
              have hcard_sub : Fintype.card {k : Fin (r - 1) // k ≠ i₀ ∧ k ≠ j₀} =
                  (((univ : Finset (Fin (r - 1))).erase i₀).erase j₀).card := by
                rw [Fintype.card_subtype]
                congr 1; ext k; simp only [mem_filter, mem_univ, true_and, mem_erase]; tauto
              rw [hcard_sub, card_erase_of_mem (mem_erase.mpr ⟨hij_ne.symm, mem_univ j₀⟩),
                card_erase_of_mem (mem_univ i₀), Finset.card_univ, Fintype.card_fin]
              omega
      have hcomb : (((Prog (a i₀)).card : ℝ) * (4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)))) * (Frest.card : ℝ) ≤
          4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) := by
        have h1 := mul_le_mul (hProg_card (a i₀)) hrest_card (by positivity) (by positivity)
        have hpow : (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 3) =
            (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) := by
          rw [← _root_.pow_succ', show r - 3 + 1 = r - 2 by omega]
        rw [hpow] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)))
        linarith
      calc (∑ p ∈ PairBox, (tailFactor P₀ (Nat.dist p.1 p.2)) ^ m) * (Frest.card : ℝ)
          ≤ (((Prog (a i₀)).card : ℝ) * (4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)))) * (Frest.card : ℝ) :=
            mul_le_mul_of_nonneg_right hpair_sum (by positivity)
        _ ≤ 4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2) := hcomb
        _ ≤ 12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
            have hpow : (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 2) =
                (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by
              rw [← _root_.pow_succ', show r - 2 + 1 = r - 1 by omega]
            calc 4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ) + 1) ^ (r - 2)
                ≤ 4 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) * (3 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 2)) :=
                  mul_le_mul_of_nonneg_left hMQ_bound (by positivity)
              _ = 12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1) := by rw [← hpow]; ring
  -- Step 3: Assemble over a ∈ Aadm and ij ∈ Pairs, then invoke CRT factorization + prod_E_p_le_eight_pow
  calc (∑ h ∈ Hgood, psiFactor W r (insert 0 (univ.image h)))
      ≤ ∑ h ∈ Hgood,
          (∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p h)) *
          ∑ ij ∈ Pairs, (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m :=
        sum_le_sum hpsi_split
    _ = ∑ a ∈ Aadm, ∑ h ∈ Hgood.filter (fun h => modMap h = a),
          (∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p h)) *
          ∑ ij ∈ Pairs, (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m :=
        (Finset.sum_fiberwise_of_maps_to hmod_maps _).symm
    _ = ∑ a ∈ Aadm, (∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p a)) *
          ∑ ij ∈ Pairs, ∑ h ∈ Hgood.filter (fun h => modMap h = a),
            (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m := by
        refine sum_congr rfl fun a ha => ?_
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun h hh => ?_
        have hmod : modMap h = a := (mem_filter.mp hh).2
        have hom_eq : ∀ p ∈ Q₀.primeFactors, omegaTuple p h = omegaTuple p a := fun p hp => by
          rw [← hmod]
          unfold omegaTuple modMap
          congr 2; ext x; simp [Nat.mod_mod_of_dvd _ (Nat.dvd_of_mem_primeFactors hp)]
        congr 1
        exact prod_congr rfl fun p hp => by rw [hom_eq p hp]
    _ ≤ ∑ a ∈ Aadm, (∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p a)) *
          (m * (12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1))) := by
        refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun p hp => by
          have hp' := Nat.prime_of_mem_primeFactors hp
          have : (0 : ℝ) < (p : ℝ) - 1 := by
            have : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
            linarith
          positivity)
        calc (∑ ij ∈ Pairs, ∑ h ∈ Hgood.filter (fun h => modMap h = a),
              (tailFactor P₀ (Nat.dist (extTuple h ij.1) (extTuple h ij.2))) ^ m)
            ≤ ∑ _ij ∈ Pairs, (12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1)) :=
              sum_le_sum fun ij hij => hfiber_pair a ha ij hij
          _ = (m : ℝ) * (12 * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) ^ (r - 1)) := by
              rw [sum_const, hPairs_card, nsmul_eq_mul]
    _ = 12 * (m : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) *
          (((1 : ℝ) / (Q₀ : ℝ) ^ (r - 1)) *
            ∑ a ∈ Fintype.piFinset (fun _ : Fin (r - 1) => range Q₀),
              if IsAdmMod Q₀ a then
                ∏ p ∈ Q₀.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) ^ (r - omegaTuple p a)
              else 0) := by
        rw [← sum_mul, div_pow, sum_filter]
        ring
    _ = 12 * (m : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) *
          ∏ p ∈ primesLE P₀, E_p p (r - 1) := by
        congr 1
        have hcrt := crt_factorize_residue_sum (r - 1) hQ₀_sq
        rw [show r - 1 + 1 = r by omega] at hcrt
        rw [← hpf_Q0, ← hcrt]
        congr 1
        refine sum_congr rfl fun a _ => ?_
        by_cases h : IsAdmMod Q₀ a
        · have h' : ∀ p ∈ Q₀.primeFactors, omegaTuple p a < p := h
          rw [if_pos h, if_pos h']
        · have h' : ¬ ∀ p ∈ Q₀.primeFactors, omegaTuple p a < p := h
          rw [if_neg h, if_neg h']
    _ ≤ 12 * (m : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r := by
        refine mul_le_mul_of_nonneg_left (prod_E_p_le_eight_pow r P₀ hr) (by positivity)

/- ### Section 6: Double-Counting Reduction and Final Assembly -/

/-- Non-admissible shift tuples have at most `r + 1` prime-tuple hits. -/
lemma piTuple_non_admissible_le {Y r : ℕ} {H : Finset ℕ} (hcard : H.card = r)
    (hnadm : ¬ IsAdmissible H) :
    piTuple Y H ≤ r + 1 := by
  unfold IsAdmissible at hnadm
  push Not at hnadm
  obtain ⟨p, hp, hge⟩ := hnadm
  have hle_p : omegaH H p ≤ p := by
    unfold omegaH
    calc (H.image (· % p)).card ≤ (range p).card := card_le_card fun x hx => by
          obtain ⟨a, _, rfl⟩ := mem_image.mp hx
          exact mem_range.mpr (Nat.mod_lt a hp.pos)
      _ = p := card_range p
  have heq_p : omegaH H p = p := le_antisymm hle_p hge
  have hp_le_r : p ≤ r := by
    have := omegaH_le_card H p
    omega
  have himg_eq : H.image (· % p) = range p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, _, rfl⟩ := mem_image.mp hx
      exact mem_range.mpr (Nat.mod_lt a hp.pos)
    · rw [card_range]; exact hge
  unfold piTuple
  calc ((range Y).filter (fun n => ∀ a ∈ H, Nat.Prime (n + a))).card
      ≤ (range (r + 1)).card := by
        refine card_le_card fun n hn => ?_
        have hn' := (mem_filter.mp hn).2
        let target := (p - n % p) % p
        have ht_mem : target ∈ H.image (· % p) := by
          rw [himg_eq]; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
        obtain ⟨a, haH, ha_mod⟩ := mem_image.mp ht_mem
        have hpa : p ∣ n + a := by
          rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, ha_mod]
          have hnp : n % p < p := Nat.mod_lt n hp.pos
          dsimp [target]
          by_cases hn0 : n % p = 0
          · simp [hn0]
          · have hlt : p - n % p < p := by omega
            rw [Nat.mod_eq_of_lt hlt]
            have : n % p + (p - n % p) = p := by omega
            rw [this, Nat.mod_self]
        have hprime := hn' a haH
        have heq : p = n + a := (Nat.prime_dvd_prime_iff_eq hp hprime).mp hpa
        exact mem_range.mpr (by omega)
    _ = r + 1 := card_range (r + 1)

/-- Double-counting bound from interval `choose r` moments to injective `(r-1)`-tuples in `[1, 2W]`. -/
lemma moment_le_sum_injective_tuples (X W r : ℕ) (hr : 2 ≤ r) :
    ((r - 1).factorial : ℝ) *
      (∑ x ∈ range X, (((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r : ℝ)) ≤
    ((2 * W + 1 : ℕ) : ℝ) *
      ∑ h ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter Function.Injective,
        (piTuple (X + W) (insert 0 (univ.image h)) : ℝ) := by
  -- Step 1: Bound ∑_x choose(|S(x)|, r) ≤ (2W + 1) * ∑_{T' ∈ powersetCard (r-1) (Icc 1 (2W))} piTuple(X+W, insert 0 T')
  have hnat1 : (∑ x ∈ range X, ((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r) ≤
      (2 * W + 1) * ∑ T' ∈ (Icc 1 (2 * W)).powersetCard (r - 1), piTuple (X + W) (insert 0 T') := by
    have hchoose : ∀ x ∈ range X,
        ((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r =
        (((Icc (x - W) (x + W)).filter Nat.Prime).powersetCard r).card := fun x _ =>
      (card_powersetCard r _).symm
    rw [sum_congr rfl hchoose, ← card_sigma]
    let LHS := (range X).sigma (fun x => ((Icc (x - W) (x + W)).filter Nat.Prime).powersetCard r)
    let RHS := ((Icc 1 (2 * W)).powersetCard (r - 1)).sigma (fun T' =>
      ((range (X + W)).filter (fun n => ∀ a ∈ insert 0 T', Nat.Prime (n + a))).sigma
        (fun n => Icc (n - W) (n + W)))
    have hRHS_card : RHS.card ≤
        (2 * W + 1) * ∑ T' ∈ (Icc 1 (2 * W)).powersetCard (r - 1), piTuple (X + W) (insert 0 T') := by
      rw [card_sigma, mul_sum]
      refine sum_le_sum fun T' _ => ?_
      rw [card_sigma]
      calc (∑ n ∈ (range (X + W)).filter (fun n => ∀ a ∈ insert 0 T', Nat.Prime (n + a)),
              (Icc (n - W) (n + W)).card)
          ≤ ∑ _n ∈ (range (X + W)).filter (fun n => ∀ a ∈ insert 0 T', Nat.Prime (n + a)),
              (2 * W + 1) := by
            refine sum_le_sum fun n _ => ?_
            rw [Nat.card_Icc]; omega
        _ = (2 * W + 1) * piTuple (X + W) (insert 0 T') := by
            rw [sum_const, smul_eq_mul, mul_comm]; rfl
    refine le_trans ?_ hRHS_card
    -- Inject LHS into RHS via (x, T) ↦ ⟨T', ⟨min' T, x⟩⟩
    refine card_le_card_of_injOn (fun p =>
      if hne : p.2.Nonempty then
        let p₁ := p.2.min' hne
        ⟨(p.2.erase p₁).image (· - p₁), ⟨p₁, p.1⟩⟩
      else ⟨∅, ⟨0, 0⟩⟩) ?_ ?_
    · intro ⟨x, T⟩ hp
      simp only [mem_coe, mem_sigma, mem_range, mem_powersetCard] at hp
      have hne : T.Nonempty := card_pos.mp (by omega)
      simp only [hne, ↓reduceDIte, mem_coe, RHS, mem_sigma, mem_powersetCard, mem_filter,
        mem_range, mem_Icc]
      set p₁ := T.min' hne
      have hp₁_mem : p₁ ∈ T := min'_mem T hne
      have hp₁_info := mem_filter.mp (hp.2.1 hp₁_mem)
      have hp₁_icc := mem_Icc.mp hp₁_info.1
      have hsub_T' : (T.erase p₁).image (· - p₁) ⊆ Icc 1 (2 * W) := by
        intro a ha
        obtain ⟨q, hq, rfl⟩ := mem_image.mp ha
        have hq_ne : q ≠ p₁ := (mem_erase.mp hq).1
        have hq_T : q ∈ T := (mem_erase.mp hq).2
        have hp₁_le_q : p₁ ≤ q := min'_le T q hq_T
        have hq_icc := mem_Icc.mp (mem_filter.mp (hp.2.1 hq_T)).1
        exact mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_T' : ((T.erase p₁).image (· - p₁)).card = r - 1 := by
        rw [Finset.card_image_of_injOn, card_erase_of_mem hp₁_mem, hp.2.2]
        intro q₁ hq₁ q₂ hq₂ h
        have h1 : p₁ ≤ q₁ := min'_le T q₁ (mem_erase.mp hq₁).2
        have h2 : p₁ ≤ q₂ := min'_le T q₂ (mem_erase.mp hq₂).2
        dsimp at h; omega
      refine ⟨⟨hsub_T', hcard_T'⟩, ⟨by omega, ?_⟩, by omega, by omega⟩
      intro a ha
      rcases mem_insert.mp ha with rfl | ha'
      · simpa using hp₁_info.2
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp ha'
        have hq_T : q ∈ T := (mem_erase.mp hq).2
        have hp₁_le_q : p₁ ≤ q := min'_le T q hq_T
        rw [show p₁ + (q - p₁) = q by omega]
        exact (mem_filter.mp (hp.2.1 hq_T)).2
    · intro ⟨x₁, T₁⟩ h₁ ⟨x₂, T₂⟩ h₂ heq
      simp only [mem_coe, mem_sigma, mem_powersetCard] at h₁ h₂
      have hne1 : T₁.Nonempty := card_pos.mp (by omega)
      have hne2 : T₂.Nonempty := card_pos.mp (by omega)
      simp only [hne1, hne2, ↓reduceDIte, Sigma.mk.inj_iff, heq_eq_eq] at heq
      obtain ⟨hT', hp1_eq, hx_eq⟩ := heq
      subst hx_eq
      have hrec : ∀ (T : Finset ℕ) (hne : T.Nonempty),
          T = (insert 0 ((T.erase (T.min' hne)).image (· - T.min' hne))).image (T.min' hne + ·) := by
        intro T hne
        ext q
        simp only [mem_image, mem_insert]
        constructor
        · intro hq
          by_cases hqm : q = T.min' hne
          · exact ⟨0, Or.inl rfl, by omega⟩
          · refine ⟨q - T.min' hne, Or.inr ⟨q, mem_erase.mpr ⟨hqm, hq⟩, rfl⟩, ?_⟩
            have := min'_le T q hq; omega
        · rintro ⟨a, rfl | ⟨y, hy, rfl⟩, rfl⟩
          · simpa using min'_mem T hne
          · have hyT := (mem_erase.mp hy).2
            have := min'_le T y hyT
            simpa [show T.min' hne + (y - T.min' hne) = y by omega] using hyT
      have hT_eq : T₁ = T₂ := by
        rw [hrec T₁ hne1, hrec T₂ hne2, hT', hp1_eq]
      subst hT_eq; rfl
  -- Step 2: Multiply by (r - 1)! and match fibers of `h ↦ univ.image h`
  have hnat2 : (r - 1).factorial *
      (∑ T' ∈ (Icc 1 (2 * W)).powersetCard (r - 1), piTuple (X + W) (insert 0 T')) =
      ∑ h ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter Function.Injective,
        piTuple (X + W) (insert 0 (univ.image h)) := by
    let InjSet := (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter Function.Injective
    have hmaps : ∀ h ∈ InjSet, univ.image h ∈ (Icc 1 (2 * W)).powersetCard (r - 1) := by
      intro h hh
      have hh' := mem_filter.mp hh
      rw [mem_powersetCard]
      refine ⟨fun x hx => ?_, ?_⟩
      · obtain ⟨i, _, rfl⟩ := mem_image.mp hx
        exact Fintype.mem_piFinset.mp hh'.1 i
      · rw [card_image_of_injective _ hh'.2, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, mul_sum]
    refine sum_congr rfl fun T' hT' => ?_
    have hT'_info := mem_powersetCard.mp hT'
    have hval : (∑ h ∈ InjSet.filter (fun h => univ.image h = T'),
        piTuple (X + W) (insert 0 (univ.image h))) =
        (InjSet.filter (fun h => univ.image h = T')).card * piTuple (X + W) (insert 0 T') := by
      trans ∑ _h ∈ InjSet.filter (fun h => univ.image h = T'), piTuple (X + W) (insert 0 T')
      · refine sum_congr rfl fun h hh => by rw [(mem_filter.mp hh).2]
      · rw [sum_const, smul_eq_mul]
    rw [hval]
    congr 1
    -- Cardinality of `{h : Fin (r-1) ↪ ℕ | image h = T'}` equals `(r-1)!`
    let eT : Fin (r - 1) ≃ {x // x ∈ T'} := (T'.equivFinOfCardEq hT'_info.2).symm
    have hcard_eq : (InjSet.filter (fun h => univ.image h = T')).card =
        Fintype.card (Equiv.Perm (Fin (r - 1))) := by
      rw [← Finset.card_univ]
      symm
      refine Finset.card_bij (fun σ _ => fun i => (eT (σ i)).1) ?_ ?_ ?_
      · intro σ _
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i =>
          hT'_info.1 (eT (σ i)).2, fun i j hij =>
            σ.injective (eT.injective (Subtype.ext hij))⟩, ?_⟩
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩; exact (eT (σ i)).2
        · intro hx
          refine ⟨σ.symm (eT.symm ⟨x, hx⟩), ?_⟩
          simp
      · intro σ₁ _ σ₂ _ heq
        ext i
        have hi := congrFun heq i
        exact congrArg Fin.val (eT.injective (Subtype.ext hi))
      · intro h hh
        have hh1 := mem_filter.mp hh
        have hh2 := mem_filter.mp hh1.1
        have hmem : ∀ i, h i ∈ T' := fun i => hh1.2 ▸ mem_image_of_mem h (mem_univ i)
        let f : Fin (r - 1) → Fin (r - 1) := fun i => eT.symm ⟨h i, hmem i⟩
        have hfinj : Function.Injective f := fun i j hij => by
          have h1 := eT.symm.injective hij
          exact hh2.2 (congrArg Subtype.val h1)
        let σ : Equiv.Perm (Fin (r - 1)) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
        refine ⟨σ, mem_univ _, ?_⟩
        funext i
        change (eT (eT.symm ⟨h i, hmem i⟩)).1 = h i
        simp
    rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]
  have hcomb : (r - 1).factorial *
      (∑ x ∈ range X, ((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r) ≤
      (2 * W + 1) * ∑ h ∈ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter Function.Injective,
        piTuple (X + W) (insert 0 (univ.image h)) := by
    calc (r - 1).factorial * (∑ x ∈ range X, ((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r)
        ≤ (r - 1).factorial * ((2 * W + 1) *
            ∑ T' ∈ (Icc 1 (2 * W)).powersetCard (r - 1), piTuple (X + W) (insert 0 T')) :=
          Nat.mul_le_mul_left _ hnat1
      _ = (2 * W + 1) * ((r - 1).factorial *
            ∑ T' ∈ (Icc 1 (2 * W)).powersetCard (r - 1), piTuple (X + W) (insert 0 T')) := by ring
      _ = _ := by rw [hnat2]
  exact_mod_cast hcomb

/-- Elementary exponential-over-polynomial bound: `36 * r^3 + 1 ≤ 20^r` for `r ≥ 2`. -/
lemma poly_le_twenty_pow (r : ℕ) (hr : 2 ≤ r) : 36 * (r : ℝ) ^ 3 + 1 ≤ (20 : ℝ) ^ r := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : 36 * ((k : ℝ) + 1) ^ 3 + 1 ≤ 20 * (36 * (k : ℝ) ^ 3 + 1) := by
      have hdiff : 20 * (36 * (k : ℝ) ^ 3 + 1) - (36 * ((k : ℝ) + 1) ^ 3 + 1) =
          36 * ((k : ℝ) - 2) * (19 * (k : ℝ) ^ 2 + 35 * (k : ℝ) + 67) + 4807 := by ring
      have hnn : 0 ≤ 36 * ((k : ℝ) - 2) * (19 * (k : ℝ) ^ 2 + 35 * (k : ℝ) + 67) := by
        have : 0 ≤ (k : ℝ) - 2 := by linarith
        positivity
      linarith
    rw [_root_.pow_succ' (20 : ℝ) k, Nat.cast_add, Nat.cast_one]
    linarith

/-- Asymptotic helper: `(log X)^k / X^(1/2) → 0`. -/
lemma tendsto_log_pow_div_rpow_zero (k : ℕ) :
    Tendsto (fun X : ℕ => (Real.log (X : ℝ)) ^ k / (X : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 (2 * k) one_ne_zero).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsqrt : Tendsto (fun X : ℕ => ((Real.log (X : ℝ)) ^ (2 * k) / (X : ℝ)) ^ ((1 : ℝ) / 2))
      atTop (𝓝 (0 ^ ((1 : ℝ) / 2))) := by
    have hcont : ContinuousAt (fun u : ℝ => u ^ ((1 : ℝ) / 2)) 0 :=
      Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2) (Or.inr (by norm_num))
    exact hcont.tendsto.comp (by simpa [Function.comp_def] using h1)
  rw [Real.zero_rpow (by norm_num)] at hsqrt
  refine hsqrt.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X by omega))
  rw [Real.div_rpow (pow_nonneg hlog_nn _) hXpos.le]
  congr 1
  rw [← Real.rpow_natCast (Real.log (X : ℝ)) (2 * k), ← Real.rpow_mul hlog_nn]
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (2 : ℝ) (k : ℝ), mul_assoc,
    mul_one_div_cancel (by norm_num : (2 : ℝ) ≠ 0), mul_one, Real.rpow_natCast]

/-- Asymptotic helper: `(1 + log(2 * ⌊log X⌋₊))^K / ⌊log X⌋₊ → 0`. -/
lemma tendsto_log_log_pow_div_W_zero (K : ℕ) :
    Tendsto (fun X : ℕ => (1 + Real.log ((2 * ⌊Real.log (X : ℝ)⌋₊ : ℕ) : ℝ)) ^ K /
      (⌊Real.log (X : ℝ)⌋₊ : ℝ)) atTop (𝓝 0) := by
  have hW_top : Tendsto (fun X : ℕ => ⌊Real.log (X : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have h2W_top : Tendsto (fun n : ℕ => ((2 * n : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun n => by dsimp; omega) tendsto_id)
  have hmain : Tendsto (fun n : ℕ => (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ K / (n : ℝ)) atTop (𝓝 0) := by
    have hlog := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 K one_ne_zero).comp h2W_top
    have hbase : Tendsto (fun n : ℕ => (2 : ℝ) ^ K * ((Real.log ((2 * n : ℕ) : ℝ)) ^ K / ((2 * n : ℕ) : ℝ)) * 2)
        atTop (𝓝 0) := by
      have h := (hlog.const_mul ((2 : ℝ) ^ K)).mul_const 2
      simpa [Function.comp_def] using h
    refine squeeze_zero' ?_ ?_ hbase
    · filter_upwards [eventually_ge_atTop 2] with n hn
      have h1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * n by omega)
      have h2 : 0 ≤ Real.log ((2 * n : ℕ) : ℝ) := Real.log_nonneg h1
      positivity
    · filter_upwards [h2W_top.eventually (Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))),
        eventually_ge_atTop 1] with n hlog1 hn1
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have h1add : 1 + Real.log ((2 * n : ℕ) : ℝ) ≤ 2 * Real.log ((2 * n : ℕ) : ℝ) := by linarith
      have hpow : (1 + Real.log ((2 * n : ℕ) : ℝ)) ^ K ≤
          (2 : ℝ) ^ K * (Real.log ((2 * n : ℕ) : ℝ)) ^ K := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (by linarith) h1add K
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [hcast] at hpow ⊢
      calc (1 + Real.log (2 * (n : ℝ))) ^ K / (n : ℝ)
          ≤ ((2 : ℝ) ^ K * (Real.log (2 * (n : ℝ))) ^ K) / (n : ℝ) :=
            div_le_div_of_nonneg_right hpow hn_pos.le
        _ = (2 : ℝ) ^ K * ((Real.log (2 * (n : ℝ))) ^ K / (2 * (n : ℝ))) * 2 := by
            field_simp [hn_pos.ne']
  exact hmain.comp hW_top

/-- Pointwise Selberg upper bound for an admissible shift tuple `h : Fin (r - 1) → Icc 1 (2W)`. -/
lemma piTuple_admissible_bound {Y W r z : ℕ} (hr : 2 ≤ r) (hz_ge2 : 2 ≤ z)
    {h : Fin (r - 1) → ℕ} (hmem : ∀ i, h i ∈ Icc 1 (2 * W)) (hinj : Function.Injective h)
    (hadm : IsAdmissible (insert 0 (univ.image h))) :
    (piTuple Y (insert 0 (univ.image h)) : ℝ) ≤
      ((z : ℝ) + 1 + (z : ℝ) ^ 4) +
      (Y : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
        psiFactor W r (insert 0 (univ.image h)) := by
  let H := insert 0 (univ.image h)
  have h0 : 0 ∈ H := mem_insert_self 0 _
  have h0_not : 0 ∉ univ.image h := by
    intro hm; obtain ⟨i, _, hi⟩ := mem_image.mp hm
    have := (mem_Icc.mp (hmem i)).1; omega
  have hcard : H.card = r := by
    rw [card_insert_of_notMem h0_not, card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    omega
  have hbound : ∀ a ∈ H, a ≤ 2 * W := by
    intro a ha
    rcases mem_insert.mp ha with rfl | ha'
    · exact Nat.zero_le _
    · obtain ⟨i, _, rfl⟩ := mem_image.mp ha'
      exact (mem_Icc.mp (hmem i)).2
  have hlogz_pos : 0 < Real.log (z : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  obtain ⟨hS_pos, hsieve⟩ := selberg_sieve_admissible (Y := Y) hz_ge2 h0 hadm
  have hS_lb := selberg_S_lower_bound hz_ge2 h0 hcard hbound hadm
  set S := ∑ l ∈ (divisors (primorial z)).filter (· ≤ z),
    (ArithmeticFunction.prodPrimeFactors (fun p => (omegaH H p : ℝ) / (p : ℝ)) l *
      ∏ p ∈ l.primeFactors,
        (1 - ArithmeticFunction.prodPrimeFactors (fun p => (omegaH H p : ℝ) / (p : ℝ)) p)⁻¹)
  have hinv_S : 1 / S ≤ ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * psiFactor W r H := by
    rw [div_le_iff₀ hS_pos]
    have h1 := mul_le_mul_of_nonneg_left hS_lb (by positivity : (0 : ℝ) ≤ (r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r)
    have hrf_ne : (r.factorial : ℝ) ≠ 0 := by positivity
    have hlz_ne : (Real.log (z : ℝ)) ^ r ≠ 0 := by positivity
    have heq1 : ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * ((Real.log (z : ℝ)) ^ r / (r.factorial : ℝ)) = 1 := by
      field_simp [hrf_ne, hlz_ne]
    rw [heq1] at h1
    linarith [show ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * (S * psiFactor W r H) =
      ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * psiFactor W r H * S by ring]
  have hY_div_S : (Y : ℝ) / S ≤
      (Y : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * psiFactor W r H := by
    calc (Y : ℝ) / S = (Y : ℝ) * (1 / S) := by ring
      _ ≤ (Y : ℝ) * (((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) * psiFactor W r H) :=
          mul_le_mul_of_nonneg_left hinv_S (by positivity)
      _ = _ := by ring
  linarith

/-- Pure algebraic bound for the total error term in `proof_H2_step`. -/
lemma proof_H2_err_bound {r X W z : ℕ} {C : ℝ} (hr : 2 ≤ r) (hX10 : 10 ≤ X)
    (hlog10 : (10 : ℝ) ≤ Real.log (X : ℝ))
    (hW_le_log : (W : ℝ) ≤ Real.log (X : ℝ))
    (hz_ge2 : 2 ≤ z)
    (hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10))
    (herr_lt1 : ((3 * Real.log (X : ℝ)) ^ r * ((r : ℝ) + 4)) / (X : ℝ) ^ ((1 : ℝ) / 2) < 1)
    (_hC_nn : 0 ≤ C) (hC_le : C ≤ ((2 * W : ℕ) : ℝ) ^ (r - 1)) :
    ((2 * W + 1 : ℕ) : ℝ) * (C * ((r : ℝ) + 1 + ((z : ℝ) + 1 + (z : ℝ) ^ 4))) ≤
      ((r - 1).factorial : ℝ) * (X : ℝ) := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have h2W1_le : ((2 * W + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by push_cast; linarith
  have h2W_le : ((2 * W : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by push_cast; linarith
  have hz4_le : (z : ℝ) + 1 + (z : ℝ) ^ 4 ≤ 3 * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    have hz_rpow : (z : ℝ) ^ 4 ≤ (X : ℝ) ^ ((4 : ℝ) / 10) := by
      calc (z : ℝ) ^ 4 ≤ ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 4 := pow_le_pow_left₀ (by positivity) hz_le_rpow 4
        _ = (X : ℝ) ^ ((4 : ℝ) / 10) := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul hXpos.le]; norm_num
    have hX12_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    have h410_le : (X : ℝ) ^ ((4 : ℝ) / 10) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
    have hz_le_z4 : (z : ℝ) ≤ (z : ℝ) ^ 4 := by
      have hz1 : (1 : ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [sq_nonneg ((z : ℝ) - 1)]
    linarith
  have hX12_ge1 : (1 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by norm_num)
  have hbracket : (r : ℝ) + 1 + ((z : ℝ) + 1 + (z : ℝ) ^ 4) ≤ ((r : ℝ) + 4) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    nlinarith
  have hpow_W : ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) ≤ (3 * Real.log (X : ℝ)) ^ r := by
    calc ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1)
        ≤ (3 * Real.log (X : ℝ)) * (3 * Real.log (X : ℝ)) ^ (r - 1) :=
          mul_le_mul h2W1_le (pow_le_pow_left₀ (by positivity) (by linarith) (r - 1))
            (by positivity) (by positivity)
      _ = (3 * Real.log (X : ℝ)) ^ r := by rw [← _root_.pow_succ', show r - 1 + 1 = r by omega]
  have h1 : ((2 * W + 1 : ℕ) : ℝ) * (C * ((r : ℝ) + 1 + ((z : ℝ) + 1 + (z : ℝ) ^ 4))) ≤
      ((3 * Real.log (X : ℝ)) ^ r * ((r : ℝ) + 4)) * (X : ℝ) ^ ((1 : ℝ) / 2) := by
    calc ((2 * W + 1 : ℕ) : ℝ) * (C * ((r : ℝ) + 1 + ((z : ℝ) + 1 + (z : ℝ) ^ 4)))
        ≤ (((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1)) *
          (((r : ℝ) + 4) * (X : ℝ) ^ ((1 : ℝ) / 2)) := by
          have ha := mul_le_mul hC_le hbracket (by positivity) (by positivity)
          have hb := mul_le_mul_of_nonneg_left ha (by positivity : (0 : ℝ) ≤ ((2 * W + 1 : ℕ) : ℝ))
          linarith
      _ ≤ (3 * Real.log (X : ℝ)) ^ r * (((r : ℝ) + 4) * (X : ℝ) ^ ((1 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_right hpow_W (by positivity)
      _ = _ := by ring
  have h2 : ((3 * Real.log (X : ℝ)) ^ r * ((r : ℝ) + 4)) ≤ (X : ℝ) ^ ((1 : ℝ) / 2) :=
    ((div_lt_one (Real.rpow_pos_of_pos hXpos _)).mp herr_lt1).le
  have hXsqrt_sq : (X : ℝ) ^ ((1 : ℝ) / 2) * (X : ℝ) ^ ((1 : ℝ) / 2) = (X : ℝ) := by
    rw [← Real.rpow_add hXpos]; norm_num
  have hfact1 : (1 : ℝ) ≤ ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
  nlinarith [Real.rpow_pos_of_pos hXpos ((1 : ℝ) / 2)]

/-- Pure algebraic bound for the main sieve term in `proof_H2_step`. -/
lemma proof_H2_main_bound {r X W z : ℕ} (hr : 2 ≤ r)
    (hlog10 : (10 : ℝ) ≤ Real.log (X : ℝ))
    (hW_le_log : (W : ℝ) ≤ Real.log (X : ℝ))
    (hlogz_ge : (1 / 11 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hW_lt_X : (W : ℝ) ≤ (X : ℝ)) :
    ((2 * W + 1 : ℕ) : ℝ) *
      (((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
        (12 * (r.choose 2 : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r)) ≤
      ((r - 1).factorial : ℝ) * ((X : ℝ) * (36 * (r : ℝ) ^ 3 * (176 : ℝ) ^ r)) := by
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hY_le_2X : ((X + W : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by push_cast; linarith
  have h2W1_le : ((2 * W + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by push_cast; linarith
  have h2W_le : ((2 * W : ℕ) : ℝ) ≤ 2 * Real.log (X : ℝ) := by push_cast; linarith
  have hfact_rel : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    have : r.factorial = r * (r - 1).factorial := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega, Nat.factorial_succ]
      rw [show r - 1 + 1 = r by omega]
    exact_mod_cast this
  have hchoose_le : (r.choose 2 : ℝ) ≤ (r : ℝ) ^ 2 := by
    have h1 : r.choose 2 ≤ r ^ 2 := by
      rw [Nat.choose_two_right]
      exact (Nat.div_le_self _ 2).trans (by rw [sq]; exact Nat.mul_le_mul_left r (Nat.sub_le r 1))
    exact_mod_cast h1
  have hlog_ratio : ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) / (Real.log (z : ℝ)) ^ r ≤
      (3 / 2 : ℝ) * (22 : ℝ) ^ r := by
    have hnum : ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) ≤
        (3 / 2 : ℝ) * (2 * Real.log (X : ℝ)) ^ r := by
      calc ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1)
          ≤ (3 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) ^ (r - 1) :=
            mul_le_mul h2W1_le (pow_le_pow_left₀ (by positivity) h2W_le _) (by positivity) (by positivity)
        _ = (3 / 2 : ℝ) * ((2 * Real.log (X : ℝ)) * (2 * Real.log (X : ℝ)) ^ (r - 1)) := by ring
        _ = (3 / 2 : ℝ) * (2 * Real.log (X : ℝ)) ^ r := by rw [← _root_.pow_succ', show r - 1 + 1 = r by omega]
    have hden : ((1 / 11 : ℝ) * Real.log (X : ℝ)) ^ r ≤ (Real.log (z : ℝ)) ^ r :=
      pow_le_pow_left₀ (by positivity) hlogz_ge r
    have hden_pos : 0 < ((1 / 11 : ℝ) * Real.log (X : ℝ)) ^ r := by positivity
    have h22 : (2 * Real.log (X : ℝ)) / ((1 / 11 : ℝ) * Real.log (X : ℝ)) = 22 := by
      have hlg_ne : Real.log (X : ℝ) ≠ 0 := by linarith
      field_simp [hlg_ne]; ring
    calc ((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) / (Real.log (z : ℝ)) ^ r
        ≤ ((3 / 2 : ℝ) * (2 * Real.log (X : ℝ)) ^ r) / (((1 / 11 : ℝ) * Real.log (X : ℝ)) ^ r) :=
          div_le_div₀ (by positivity) hnum hden_pos hden
      _ = (3 / 2 : ℝ) * ((2 * Real.log (X : ℝ)) / ((1 / 11 : ℝ) * Real.log (X : ℝ))) ^ r := by
          rw [mul_div_assoc, ← div_pow]
      _ = (3 / 2 : ℝ) * (22 : ℝ) ^ r := by rw [h22]
  calc ((2 * W + 1 : ℕ) : ℝ) *
        (((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
          (12 * (r.choose 2 : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r))
      = ((r - 1).factorial : ℝ) * (((X + W : ℕ) : ℝ) * (r : ℝ) * 12 * (r.choose 2 : ℝ) *
          (((2 * W + 1 : ℕ) : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) / (Real.log (z : ℝ)) ^ r) *
          (8 : ℝ) ^ r) := by rw [hfact_rel]; ring
    _ ≤ ((r - 1).factorial : ℝ) * ((2 * (X : ℝ)) * (r : ℝ) * 12 * ((r : ℝ) ^ 2) *
          ((3 / 2 : ℝ) * (22 : ℝ) ^ r) * (8 : ℝ) ^ r) := by
        gcongr
    _ = ((r - 1).factorial : ℝ) * ((X : ℝ) * (36 * (r : ℝ) ^ 3 * (176 : ℝ) ^ r)) := by
        have : (22 : ℝ) ^ r * (8 : ℝ) ^ r = (176 : ℝ) ^ r := by rw [← mul_pow]; norm_num
        linear_combination ((r - 1).factorial : ℝ) * (X : ℝ) * (36 * (r : ℝ) ^ 3) * this

/-- Quantitative finite-`X` moment bound given the asymptotic threshold inequalities. -/
lemma proof_H2_step {r X W z : ℕ} (hr : 2 ≤ r) (hX10 : 10 ≤ X)
    (hlog10 : (10 : ℝ) ≤ Real.log (X : ℝ))
    (hW_le_log : (W : ℝ) ≤ Real.log (X : ℝ))
    (hz_ge2 : 2 ≤ z)
    (hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10))
    (hlogz_ge : (1 / 11 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ))
    (hW_lt_X : (W : ℝ) ≤ (X : ℝ))
    (herr_lt1 : ((3 * Real.log (X : ℝ)) ^ r * ((r : ℝ) + 4)) / (X : ℝ) ^ ((1 : ℝ) / 2) < 1)
    (hW_P0 : 4 * r ^ 2 ≤ 2 * W)
    (hW_Q0 : (r : ℝ) * ((primorial (4 * r ^ 2) : ℕ) : ℝ) ≤ (2 * W : ℝ))
    (hW_log : (1 + Real.log ((2 * W : ℕ) : ℝ)) ^ (2 * r.choose 2) ≤
      (1 / 2 : ℝ) * (((2 * W : ℕ) : ℝ) / ((primorial (4 * r ^ 2) : ℕ) : ℝ))) :
    (∑ x ∈ range X, (((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r : ℝ)) ≤
      (X : ℝ) * (4000 : ℝ) ^ r := by
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hmoment := moment_le_sum_injective_tuples X W r hr
  let InjSet := (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter Function.Injective
  let AdmSet := InjSet.filter (fun h => IsAdmissible (insert 0 (univ.image h)))
  let NonAdmSet := InjSet.filter (fun h => ¬ IsAdmissible (insert 0 (univ.image h)))
  have hsplit_inj : (∑ h ∈ InjSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) =
      (∑ h ∈ AdmSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) +
      (∑ h ∈ NonAdmSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) := by
    rw [← sum_union (disjoint_filter.mpr fun _ _ h1 h2 => h2 h1)]
    congr 1; ext h; simp only [mem_union, mem_filter]; tauto
  have hadm_term : ∀ h ∈ AdmSet,
      (piTuple (X + W) (insert 0 (univ.image h)) : ℝ) ≤
        ((z : ℝ) + 1 + (z : ℝ) ^ 4) +
        ((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
          psiFactor W r (insert 0 (univ.image h)) := fun h hh => by
    have hh1 := mem_filter.mp hh
    have hh2 := mem_filter.mp hh1.1
    exact piTuple_admissible_bound hr hz_ge2 (Fintype.mem_piFinset.mp hh2.1) hh2.2 hh1.2
  have hnonadm_term : ∀ h ∈ NonAdmSet,
      (piTuple (X + W) (insert 0 (univ.image h)) : ℝ) ≤ (r : ℝ) + 1 := fun h hh => by
    have hh1 := mem_filter.mp hh
    have hh2 := mem_filter.mp hh1.1
    have h0_not : 0 ∉ univ.image h := by
      intro hm; obtain ⟨i, _, hi⟩ := mem_image.mp hm
      have := (mem_Icc.mp (Fintype.mem_piFinset.mp hh2.1 i)).1; omega
    have hcard : (insert 0 (univ.image h)).card = r := by
      rw [card_insert_of_notMem h0_not, card_image_of_injective _ hh2.2, Finset.card_univ, Fintype.card_fin]
      omega
    exact_mod_cast piTuple_non_admissible_le hcard hh1.2
  have hInj_card : (InjSet.card : ℝ) ≤ ((2 * W : ℕ) : ℝ) ^ (r - 1) := by
    have h1 : InjSet.card ≤ (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).card :=
      card_le_card (filter_subset _ _)
    rw [Fintype.card_piFinset] at h1
    simp only [Nat.card_Icc, Nat.add_sub_cancel, prod_const, Finset.card_univ, Fintype.card_fin] at h1
    exact_mod_cast h1
  have herr_total := proof_H2_err_bound hr hX10 hlog10 hW_le_log hz_ge2 hz_le_rpow herr_lt1
    (Nat.cast_nonneg InjSet.card) hInj_card
  have hpsi_avg := sum_psiFactor_admissible_le hr hW_P0 hW_Q0 hW_log
  have hAdm_eq : AdmSet = (Fintype.piFinset (fun _ : Fin (r - 1) => Icc 1 (2 * W))).filter
      (fun h => Function.Injective h ∧ IsAdmissible (insert 0 (univ.image h))) := by
    ext h; dsimp only [AdmSet, InjSet]; rw [mem_filter, mem_filter, mem_filter, and_assoc]
  rw [← hAdm_eq] at hpsi_avg
  have hsum_all : (∑ h ∈ InjSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) ≤
      (InjSet.card : ℝ) * ((r : ℝ) + 1 + ((z : ℝ) + 1 + (z : ℝ) ^ 4)) +
      ((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
        (12 * (r.choose 2 : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r) := by
    rw [hsplit_inj]
    have h1 : (∑ h ∈ AdmSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) ≤
        (AdmSet.card : ℝ) * ((z : ℝ) + 1 + (z : ℝ) ^ 4) +
        ((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
          ∑ h ∈ AdmSet, psiFactor W r (insert 0 (univ.image h)) := by
      refine (sum_le_sum hadm_term).trans (le_of_eq ?_)
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have h2 : (∑ h ∈ NonAdmSet, (piTuple (X + W) (insert 0 (univ.image h)) : ℝ)) ≤
        (NonAdmSet.card : ℝ) * ((r : ℝ) + 1) := by
      refine (sum_le_sum hnonadm_term).trans (le_of_eq ?_)
      rw [sum_const, nsmul_eq_mul]
    have hAdm_card : (AdmSet.card : ℝ) ≤ (InjSet.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have hNonAdm_card : (NonAdmSet.card : ℝ) ≤ (InjSet.card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset _ _)
    have h3 : ((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
          (∑ h ∈ AdmSet, psiFactor W r (insert 0 (univ.image h))) ≤
        ((X + W : ℕ) : ℝ) * ((r.factorial : ℝ) / (Real.log (z : ℝ)) ^ r) *
          (12 * (r.choose 2 : ℝ) * ((2 * W : ℕ) : ℝ) ^ (r - 1) * (8 : ℝ) ^ r) :=
      mul_le_mul_of_nonneg_left hpsi_avg (by positivity)
    nlinarith [show (0 : ℝ) ≤ (z : ℝ) + 1 + (z : ℝ) ^ 4 by positivity,
      show (0 : ℝ) ≤ (r : ℝ) + 1 by positivity]
  have hmain_bound := proof_H2_main_bound hr hlog10 hW_le_log hlogz_ge hW_lt_X
  have hrf_pos : (0 : ℝ) < ((r - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (r - 1)
  have hfinal_mul : ((r - 1).factorial : ℝ) *
      (∑ x ∈ range X, (((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r : ℝ)) ≤
      ((r - 1).factorial : ℝ) * ((X : ℝ) * (4000 : ℝ) ^ r) := by
    have h1 := hmoment.trans (mul_le_mul_of_nonneg_left hsum_all (Nat.cast_nonneg _))
    rw [mul_add] at h1
    have h2 : ((r - 1).factorial : ℝ) *
        (∑ x ∈ range X, (((Icc (x - W) (x + W)).filter Nat.Prime).card.choose r : ℝ)) ≤
        ((r - 1).factorial : ℝ) * ((X : ℝ) * (36 * (r : ℝ) ^ 3 * (176 : ℝ) ^ r + 1)) := by
      linarith [herr_total, hmain_bound]
    refine h2.trans (mul_le_mul_of_nonneg_left ?_ hrf_pos.le)
    refine mul_le_mul_of_nonneg_left ?_ hXpos.le
    have h176 : (1 : ℝ) ≤ (176 : ℝ) ^ r := one_le_pow₀ (by norm_num)
    have h20 := poly_le_twenty_pow r hr
    calc 36 * (r : ℝ) ^ 3 * (176 : ℝ) ^ r + 1
        ≤ (36 * (r : ℝ) ^ 3 + 1) * (176 : ℝ) ^ r := by nlinarith
      _ ≤ (20 : ℝ) ^ r * (176 : ℝ) ^ r := mul_le_mul_of_nonneg_right h20 (by positivity)
      _ = (3520 : ℝ) ^ r := by rw [← mul_pow]; norm_num
      _ ≤ (4000 : ℝ) ^ r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
  exact le_of_mul_le_mul_left hfinal_mul hrf_pos

/-- Main proof of `OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H2`. -/
theorem proof_H2 : OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H2 := by
  refine ⟨4000, by norm_num, ?_⟩
  intro r hr
  let P₀ := 4 * r ^ 2
  let Q₀ := primorial P₀
  let m := r.choose 2
  have hQ₀_pos : (0 : ℝ) < Q₀ := by exact_mod_cast primorial_pos P₀
  -- Gather asymptotic conditions as X → ∞ (for fixed r ≥ 2)
  have hlogX_top : Tendsto (fun X : ℕ => Real.log (X : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hW_top : Tendsto (fun X : ℕ => ⌊Real.log (X : ℝ)⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hlogX_top
  have hX10_top : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 10)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp tendsto_natCast_atTop_atTop
  have hlog_div_X : Tendsto (fun X : ℕ => Real.log (X : ℝ) / (X : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have herr_asymp : Tendsto (fun X : ℕ =>
      ((3 * Real.log (X : ℝ)) ^ r * ((r : ℝ) + 4)) / (X : ℝ) ^ ((1 : ℝ) / 2)) atTop (𝓝 0) := by
    have h := (tendsto_log_pow_div_rpow_zero r).const_mul ((3 : ℝ) ^ r * ((r : ℝ) + 4))
    rw [mul_zero] at h
    refine h.congr fun X => ?_
    rw [mul_pow]; ring
  have hW_log_asymp := tendsto_log_log_pow_div_W_zero (2 * m)
  have hX_pow_diff : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 10) - (X : ℝ) ^ ((1 : ℝ) / 11)) atTop atTop := by
    have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 110)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 110)).comp tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun X : ℕ => (X : ℝ) ^ ((1 : ℝ) / 11) * ((X : ℝ) ^ ((1 : ℝ) / 110) - 1)) atTop atTop :=
      Tendsto.atTop_mul_atTop₀
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 11)).comp tendsto_natCast_atTop_atTop)
        (h1.atTop_add tendsto_const_nhds)
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hXpos : (0 : ℝ) < X := by exact_mod_cast hX
    rw [mul_sub, mul_one, ← Real.rpow_add hXpos]
    congr 1; norm_num
  filter_upwards [
    eventually_ge_atTop 10,
    hlogX_top.eventually (eventually_ge_atTop (10 : ℝ)),
    hW_top.eventually (eventually_ge_atTop (P₀ + 1)),
    hW_top.eventually (eventually_ge_atTop (r * Q₀ + 1)),
    hX10_top.eventually (eventually_ge_atTop (3 : ℝ)),
    hX_pow_diff.eventually (eventually_ge_atTop (2 : ℝ)),
    hlog_div_X.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    herr_asymp.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
    hW_log_asymp.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / (Q₀ : ℝ) by positivity))
  ] with X hX10 hlog10 hW_P0_ev hW_Q0_ev hX10_ge3 hX_diff hlog_lt_X herr_lt1 hW_log_ev
  set W := ⌊Real.log (X : ℝ)⌋₊
  set z := ⌊(X : ℝ) ^ ((1 : ℝ) / 10)⌋₊
  have hXpos : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hW_le_log : (W : ℝ) ≤ Real.log (X : ℝ) := Nat.floor_le (by linarith)
  have hW_pos : 1 ≤ W := by
    have : 1 ≤ P₀ + 1 := by omega
    omega
  have hz_ge2 : 2 ≤ z := Nat.le_floor (by linarith)
  have hz_le_rpow : (z : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / 10) := Nat.floor_le (by positivity)
  have hz_ge_rpow11 : (X : ℝ) ^ ((1 : ℝ) / 11) ≤ (z : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / 10))
    linarith
  have hlogz_ge : (1 / 11 : ℝ) * Real.log (X : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 : Real.log ((X : ℝ) ^ ((1 : ℝ) / 11)) ≤ Real.log (z : ℝ) :=
      Real.log_le_log (Real.rpow_pos_of_pos hXpos _) hz_ge_rpow11
    rw [Real.log_rpow hXpos] at h1
    linarith
  have hW_lt_X : (W : ℝ) ≤ (X : ℝ) := by
    have : Real.log (X : ℝ) < (X : ℝ) := (div_lt_one hXpos).mp hlog_lt_X
    linarith
  have hW_P0 : 4 * r ^ 2 ≤ 2 * W := by omega
  have hW_Q0 : (r : ℝ) * ((primorial (4 * r ^ 2) : ℕ) : ℝ) ≤ (2 * W : ℝ) := by
    have : r * Q₀ ≤ 2 * W := by omega
    exact_mod_cast this
  have hW_log : (1 + Real.log ((2 * W : ℕ) : ℝ)) ^ (2 * r.choose 2) ≤
      (1 / 2 : ℝ) * (((2 * W : ℕ) : ℝ) / ((primorial (4 * r ^ 2) : ℕ) : ℝ)) := by
    have hW_posR : (0 : ℝ) < W := by exact_mod_cast hW_pos
    have h1 := (div_lt_iff₀ hW_posR).mp hW_log_ev
    have h2 : ((2 * W : ℕ) : ℝ) = 2 * (W : ℝ) := by push_cast; ring
    have h3 : (1 / (Q₀ : ℝ)) * (W : ℝ) = (1 / 2 : ℝ) * (((2 * W : ℕ) : ℝ) / (Q₀ : ℝ)) := by
      rw [h2]; ring
    exact h1.le.trans (le_of_eq h3)
  exact proof_H2_step hr hX10 hlog10 hW_le_log hz_ge2 hz_le_rpow hlogz_ge hW_lt_X herr_lt1 hW_P0 hW_Q0 hW_log

end

end OMA.Proof_Erdos218_H2

theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_ge_R2_H2_R2.H2 :=
  OMA.Proof_Erdos218_H2.proof_H2
