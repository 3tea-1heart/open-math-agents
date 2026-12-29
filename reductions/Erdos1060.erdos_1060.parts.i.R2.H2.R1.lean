import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R2

-- Reduction Erdos1060.erdos_1060.parts.i.R2.H2.R1 of step Erdos1060.erdos_1060.parts.i.R2.H2
-- Credit: @MonMothma1ABY

namespace OMA.R_Erdos1060_erdos_1060_parts_i_R2_H2_R1

/-
For each prime q, E q consists of the even exponents compatible with the
target valuation and the divisibility of the local divisor sum. An edge
q → p has weight W q p, the largest p-valuation supplied by a choice at q.

Two inputs with the same target must differ by at least two at any changed
coordinate. The valuation equations then require incoming weight at least
two from changed coordinates. After fixing the exceptional coordinates,
H1 isolates a subset with only unit edges. At its largest prime, the two
roots of the square-block polynomial force a higher power at that prime
or one predecessor away. H2 contradicts the two-predecessor requirement.

This rules out conflicts between positive exponents. To handle the remaining
choices of support, use the parent weighted rank bound with the coordinatewise
maximum profile. The proof bounds the entire fiber, hence also its image.
-/

open Finset ArithmeticFunction Filter Asymptotics
open scoped ArithmeticFunction.sigma BigOperators
open OMA.R_Erdos1060_erdos_1060_parts_i_R2


/-- Isolate a nonempty subset closed under incoming edges, with all these
edges of weight at most one. Only sets containing an exponent ambiguity matter. -/
def H1 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t ≤ N → Odd t →
    Real.sqrt (Real.log N) < ((t.primeFactors.filter fun p => 4 ≤ t.factorization p).card : ℝ) →
    let E (q : ℕ) := (range (t.factorization q + 1)).filter fun e => Even e ∧ σ 1 (q^e) ∣ t
    let P := t.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log N) < p ∧
      (t.factorization p : ℝ) * Real.log p < Real.log (Real.log N)^2 * Real.log (E p).card)
    let W (q p : ℕ) := (E q).sup fun e => (σ 1 (q^e)).factorization p
    ∃ A : Finset ℕ, ((∏ p ∈ A, (E p).card : ℕ) : ℝ) ≤
      (N:ℝ)^(1 / (Real.log (Real.log N))^2) ∧
      ∀ X ⊆ P \ A, (∃ p ∈ X, 2 ≤ ((E p).erase 0).card) →
      ∃ Y ⊆ X, Y.Nonempty ∧
       ∀ p ∈ Y, ∀ q ∈ X, 0 < W q p → q ∈ Y ∧ W q p ≤ 1

/-- A set with only simple edges and a high power entering the top two levels
has a vertex with at most one predecessor, after an independent small deletion. -/
def H2 : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ t : ℕ, t ≤ N → Odd t →
    Real.sqrt (Real.log N) < ((t.primeFactors.filter fun p => 4 ≤ t.factorization p).card : ℝ) →
    let E (q : ℕ) := (range (t.factorization q + 1)).filter fun e => Even e ∧ σ 1 (q^e) ∣ t
    let P := t.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log N) < p ∧
      (t.factorization p : ℝ) * Real.log p < Real.log (Real.log N)^2 * Real.log (E p).card)
    let W (q p : ℕ) := (E q).sup fun e => (σ 1 (q^e)).factorization p
    ∃ B : Finset ℕ, ((∏ p ∈ B, (E p).card : ℕ) : ℝ) ≤
      (N:ℝ)^(1 / (Real.log (Real.log N))^2) ∧
      ∀ Y ⊆ P \ B, Y.Nonempty →
      (∀ p ∈ Y, ∀ q ∈ Y, W q p ≤ 1) →
      ∀ m ∈ Y, (∀ p ∈ Y, p ≤ m) →
      (∃ r ∈ Y, (r = m ∨ m ∣ σ 1 (r^2)) ∧
        ∃ q ∈ Y, ∃ e ∈ E q, 4 ≤ e ∧ r ∣ σ 1 (q^e)) →
       ∃ p ∈ Y, (Y.filter fun q => 0 < W q p).card ≤ 1

/-- At an odd target every input exponent is even. -/
theorem odd_target_even {k t : ℕ} (ho : Odd t) (h : k * σ 1 k = t) (p : ℕ) :
    Even (k.factorization p) := by
  have ht := ho.pos
  have hk : k ≠ 0 := by rintro rfl; simp at h; omega
  by_contra he
  have hp : 0 < k.factorization p := (Nat.not_even_iff_odd.mp he).pos
  have hmem : p ∈ k.primeFactors := by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hp.ne'
  have hp2 : p ≠ 2 := by
    rintro rfl
    have hd : 2 ∣ t := (Nat.dvd_of_mem_primeFactors hmem).trans (h ▸ dvd_mul_right _ _)
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hcard : 0 < (k.primeFactors.filter (fun q => q ≠ 2 ∧ Odd (k.factorization q))).card :=
    card_pos.mpr ⟨p,mem_filter.mpr ⟨hmem,hp2,Nat.not_even_iff_odd.mp he⟩⟩
  have hh := two_pow_odd_blocks_dvd k hk
  rw [h] at hh
  exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((dvd_pow_self 2 hcard.ne').trans hh))

theorem product_on_target {k t : ℕ} (ht : 0 < t) (h : k * σ 1 k = t) :
    ∏ p ∈ t.primeFactors, p ^ k.factorization p = k := by
  have hd : k ∣ t := ⟨_,h.symm⟩
  have hk := ne_zero_of_dvd_ne_zero ht.ne' hd
  refine (prod_subset (Nat.primeFactors_mono hd ht.ne') ?_).symm.trans
    (Nat.prod_primeFactors_pow_factorization hk).symm
  intro p hp hp'
  have hnd : ¬p ∣ k := fun hh =>
    hp' (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,hh,hk⟩)
  rw [Nat.factorization_eq_zero_of_not_dvd hnd, pow_zero]

/-- All contributions to the p-adic valuation at the target, padded by zero exponents. -/
theorem valuation_balance {k t : ℕ} (ht : 0 < t) (h : k * σ 1 k = t) (p : ℕ) :
    t.factorization p = k.factorization p +
      ∑ q ∈ t.primeFactors, (σ 1 (q ^ k.factorization q)).factorization p := by
  have hd : k ∣ t := ⟨_,h.symm⟩
  have hk := ne_zero_of_dvd_ne_zero ht.ne' hd
  have hs : 0 < σ 1 k := sigma_pos_iff.mpr (Nat.pos_of_ne_zero hk)
  have ha : σ 1 k = ∏ q ∈ t.primeFactors, σ 1 (q ^ k.factorization q) := by
    refine (congrArg (σ 1) (product_on_target ht h).symm).trans ?_
    apply isMultiplicative_sigma.map_prod
    intro q hq r hr hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hq)
      (Nat.prime_of_mem_primeFactors hr)).mpr hne).pow _ _
  have hf : t.factorization = k.factorization + (σ 1 k).factorization :=
    (congrArg Nat.factorization h.symm).trans (Nat.factorization_mul hk hs.ne')
  rw [hf, Finsupp.add_apply, ha, Nat.factorization_prod, Finsupp.finsetSum_apply]
  intro q hq
  exact (sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors hq).pos _)).ne'

theorem diagonal_zero {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (σ 1 (p^e)).factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd ?_
  rw [sigma_one_apply_prime_pow hp, sum_range_succ', pow_zero]
  have hd : p ∣ ∑ i ∈ range e, p ^ (i+1) :=
    Finset.dvd_sum fun i _ => dvd_pow_self _ (Nat.succ_ne_zero i)
  rw [← Nat.dvd_add_iff_right hd]
  exact hp.not_dvd_one

theorem viable {t k q : ℕ} (ho : Odd t) (h : k * σ 1 k = t)
    (hq : q ∈ t.primeFactors) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    k.factorization q ∈ choices q := by
  intro choices
  have ht := ho.pos
  have hd : k ∣ t := ⟨_,h.symm⟩
  have hk := ne_zero_of_dvd_ne_zero ht.ne' hd
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    ((Nat.factorization_le_iff_dvd hk ht.ne').mpr hd q)), odd_target_even ho h q, ?_⟩
  have ha : σ 1 k = ∏ r ∈ t.primeFactors, σ 1 (r ^ k.factorization r) := by
    refine (congrArg (σ 1) (product_on_target ht h).symm).trans ?_
    apply isMultiplicative_sigma.map_prod
    intro r hr s hs hne
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hr)
      (Nat.prime_of_mem_primeFactors hs)).mpr hne).pow _ _
  have hdt : σ 1 k ∣ t := h ▸ dvd_mul_left _ _
  apply dvd_trans _ hdt
  rw [ha]
  exact dvd_prod_of_mem _ hq

theorem weight_diag {t p : ℕ} (hp : p.Prime) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    weight p p = 0 := by
  intro choices weight
  apply Nat.eq_zero_of_le_zero
  exact Finset.sup_le (fun e _ => (diagonal_zero hp e).le)

/-- Changing a coordinate requires a compensating change in other divisor sums. -/
theorem change_cost {t k l : ℕ} (ho : Odd t)
    (hk : k * σ 1 k = t) (hl : l * σ 1 l = t) (p : ℕ) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    k.factorization p ≤ l.factorization p +
      ∑ q ∈ t.primeFactors with k.factorization q ≠ l.factorization q, weight q p := by
  intro choices weight
  have hb := valuation_balance ho.pos hk p
  have hc := valuation_balance ho.pos hl p
  have hu : (∑ q ∈ t.primeFactors, (σ 1 (q ^ l.factorization q)).factorization p) ≤
      (∑ q ∈ t.primeFactors, (σ 1 (q ^ k.factorization q)).factorization p) +
        ∑ q ∈ t.primeFactors with k.factorization q ≠ l.factorization q, weight q p := by
    rw [sum_filter, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    by_cases h : k.factorization q = l.factorization q
    · simp [h]
    rw [if_pos h]
    have hw : (σ 1 (q ^ l.factorization q)).factorization p ≤ weight q p :=
      Finset.le_sup (f := fun e => (σ 1 (q^e)).factorization p) (viable ho hl hq)
    omega
  omega

theorem two_incoming {t k l p : ℕ} (ho : Odd t)
    (hk : k * σ 1 k = t) (hl : l * σ 1 l = t) (hp : k.factorization p ≠ l.factorization p) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    2 ≤ ∑ q ∈ t.primeFactors with k.factorization q ≠ l.factorization q, weight q p := by
  intro choices weight
  have ha := change_cost ho hk hl p
  have hb := change_cost ho hl hk p
  have symm (q : ℕ) : l.factorization q ≠ k.factorization q ↔ k.factorization q ≠ l.factorization q := ne_comm
  simp_rw [symm] at hb
  change k.factorization p ≤ l.factorization p +
    ∑ q ∈ t.primeFactors with k.factorization q ≠ l.factorization q, weight q p at ha
  change l.factorization p ≤ k.factorization p +
    ∑ q ∈ t.primeFactors with k.factorization q ≠ l.factorization q, weight q p at hb
  obtain ⟨i,hi⟩ := odd_target_even ho hk p
  obtain ⟨j,hj⟩ := odd_target_even ho hl p
  omega

theorem selected_exponent {k p : ℕ} {s : Finset ℕ} (hpr : p.Prime)
    (hs : s ⊆ k.primeFactors) (hkeep : p ∈ k.primeFactors → p ∈ s) :
    (∏ q ∈ s, q ^ k.factorization q).factorization p = k.factorization p := by
  rw [Nat.factorization_prod (by
    intro q hq
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hs hq)).ne_zero), Finsupp.finsetSum_apply]
  by_cases hp : p ∈ s
  · rw [sum_eq_single_of_mem p hp]
    · rw [hpr.factorization_pow, Finsupp.single_eq_same]
    intro q hq hne
    rw [(Nat.prime_of_mem_primeFactors (hs hq)).factorization_pow, Finsupp.single_eq_of_ne hne.symm]
  · have hn : p ∉ k.primeFactors := fun h => hp (hkeep h)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hn
    rw [hn]
    apply sum_eq_zero
    intro q hq
    have hne : p ≠ q := by rintro rfl; contradiction
    rw [(Nat.prime_of_mem_primeFactors (hs hq)).factorization_pow, Finsupp.single_eq_of_ne hne]

theorem read_code {k p : ℕ} {B : Finset ℕ} (hpr : p.Prime) (hp : p ∈ B) :
    let code (D : Finset ℕ) (k : ℕ) := ∏ p ∈ k.primeFactors ∩ D, p ^ k.factorization p
    (code B k).factorization p = k.factorization p := by
  intro code
  exact selected_exponent hpr inter_subset_left (fun h => mem_inter.mpr ⟨h,hp⟩)

/-- Whenever all shared positive exponents agree, the support choices form one binary profile. Its full product divides the target. -/
theorem fixed_positive_rank {t : ℕ} (ht : 0 < t) (F : Finset ℕ)
    (he : ∀ k ∈ F, k * σ 1 k = t)
    (hs : ∀ k ∈ F, ∀ l ∈ F, ∀ p ∈ t.primeFactors, p ∈ k.primeFactors →
      p ∈ l.primeFactors → k.factorization p = l.factorization p) :
    F.card ≤ (t.primeFactors.card + 1)^⌈Real.sqrt (1 + 2*Real.log t)⌉₊ := by
  classical
  let b (p : ℕ) := F.sup fun k => k.factorization p
  let q (p : ↥t.primeFactors) := p.val ^ b p.val
  let s (k : ↥F) := univ.filter fun p : ↥t.primeFactors => p.val ∈ k.val.primeFactors
  have hd (k : ℕ) (hk : k ∈ F) : k ∣ t := ⟨_, (he k hk).symm⟩
  have hle (p : ℕ) : b p ≤ t.factorization p := by
    apply Finset.sup_le
    intro k hk
    have hdv := hd k hk
    exact (Nat.factorization_le_iff_dvd (ne_zero_of_dvd_ne_zero ht.ne' hdv) ht.ne').mpr hdv p
  have hprod : (∏ p, q p) ≤ t := by
    have h := Nat.prod_primeFactors_coe_pow_factorization ht.ne'
    refine Nat.le_trans ?_ h.symm.le
    apply prod_le_prod'
    intro p _
    exact Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors p.property).pos (hle _)
  have hq (p : ↥t.primeFactors) : 0 < q p :=
    pow_pos (Nat.prime_of_mem_primeFactors p.property).pos _
  have hc (p r : ↥t.primeFactors) (h : p ≠ r) : (q p).Coprime (q r) := by
    apply Nat.Coprime.pow
    apply (Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
      (Nat.prime_of_mem_primeFactors r.property)).mpr
    exact fun hh => h (Subtype.ext hh)
  have repr (k : ↥F) : (∏ p ∈ s k, q p) = k.val := by
    refine Eq.trans ?_ (product_on_target ht (he k k.property))
    conv_rhs => rw [← Finset.prod_attach]
    change (∏ p ∈ s k, q p) = ∏ p : ↥t.primeFactors, p.val ^ k.val.factorization p.val
    unfold s
    rw [prod_filter]
    apply prod_congr rfl
    intro p _
    by_cases h : p.val ∈ k.val.primeFactors
    · rw [if_pos h]
      have heq : b p.val = k.val.factorization p.val := by
        refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f := fun x : ℕ => x.factorization p.val) k.property)
        intro l hl
        by_cases hm : p.val ∈ l.primeFactors
        · exact (hs l hl k k.property p.val p.property hm h).le
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hm
        exact hm.le.trans (Nat.zero_le _)
      exact congrArg (p.val ^ ·) heq
    · rw [if_neg h]
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at h
      rw [h, pow_zero]
  have H := bounded_profile q hq hc s (by
    intro k l heq
    exact Subtype.ext ((repr k).symm.trans (heq.trans (repr l)))) (by
    intro k l
    rw [repr, repr, he k k.property, he l l.property])
  simp only [Fintype.card_coe] at H
  refine H.trans (Nat.pow_le_pow_right (by omega) (Nat.ceil_mono (Real.sqrt_le_sqrt ?_)))
  have hlog := Real.log_le_log (by exact_mod_cast Finset.prod_pos (s := univ) (fun i _ => hq i) :
    0 < ((∏ p, q p : ℕ) : ℝ)) (by exact_mod_cast hprod : ((∏ p, q p : ℕ) : ℝ) ≤ t)
  have h0 := Real.log_nonneg (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
  linarith

/-- The next two logarithmic estimates adapt the argument by @andrewleber in the parent reduction, PR 148646. -/
private theorem target_prime_bound {t : ℕ} (ht : 0 < t) :
    (t.primeFactors.card : ℝ) ≤ 2 * Real.log t := by
  have hN : 2 ^ t.primeFactors.card ≤ t := calc
    _ = ∏ _p ∈ t.primeFactors, 2 := by simp
    _ ≤ ∏ p ∈ t.primeFactors, p :=
      Finset.prod_le_prod' fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ t := Nat.le_of_dvd ht t.prod_primeFactors_dvd
  have hr : (2 : ℝ) ^ t.primeFactors.card ≤ (t : ℝ) := by exact_mod_cast hN
  have hh := Real.log_le_log (by positivity) hr
  rw [Real.log_pow] at hh
  have h₂ : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t.primeFactors.card : (0:ℝ) ≤ _)]

theorem profile_uniform {n t : ℕ} (ht : 0 < t) (htn : t ≤ n) (hn : 4 ≤ Real.log n)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t)
    (hs : ∀ k ∈ F, ∀ l ∈ F, ∀ p ∈ t.primeFactors, p ∈ k.primeFactors →
      p ∈ l.primeFactors → k.factorization p = l.factorization p) :
    (F.card : ℝ) ≤ (n : ℝ)^(6 * Real.log (Real.log n) / Real.sqrt (Real.log n)) := by
  let L := Real.log (n : ℝ)
  have hL : 4 ≤ L := hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (ht.trans_le htn)
  have hL' : 0 < L := by linarith
  have hlog : Real.log (t : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast ht) (by exact_mod_cast htn)
  have hlt : 0 ≤ Real.log (t:ℝ) := Real.log_nonneg (show 1 ≤ (t:ℝ) by exact_mod_cast ht)
  let B := ⌈Real.sqrt (1 + 2*Real.log t)⌉₊
  let d := (t.primeFactors.card : ℝ) + 1
  have hd : 1 ≤ d := by dsimp [d]; linarith [Nat.cast_nonneg (α := ℝ) t.primeFactors.card]
  have hroot := Real.sq_sqrt hL'.le
  have hrpos := Real.sqrt_pos.mpr hL'
  have hB : (B : ℝ) ≤ 3 * Real.sqrt L := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (1+2*Real.log t))
    have h1 := Real.sq_sqrt (show 0 ≤ 1+2*Real.log (t:ℝ) by linarith)
    have h2 : Real.sqrt (1+2*Real.log (t:ℝ)) ≤ 2*Real.sqrt L := by
      nlinarith [Real.sqrt_nonneg (1+2*Real.log (t:ℝ)), Real.sqrt_nonneg L,
        sq_nonneg (Real.sqrt (1+2*Real.log (t:ℝ)) - 2*Real.sqrt L)]
    change (⌈_⌉₊ : ℝ) ≤ _
    nlinarith [sq_nonneg (Real.sqrt L - 1)]
  have hdL : d ≤ L^2 := by
    dsimp [d]
    nlinarith [target_prime_bound ht, sq_nonneg (L-2)]
  have hld : Real.log d ≤ 2*Real.log L := by
    simpa [Real.log_pow] using Real.log_le_log (by linarith : 0 < d) hdL
  have hF : (F.card : ℝ) ≤ d ^ B := by
    dsimp [d, B]
    exact_mod_cast fixed_positive_rank ht F he hs
  apply hF.trans
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by linarith : 0 < d), Real.rpow_def_of_pos hn']
  apply Real.exp_le_exp.mpr
  change Real.log d * B ≤ L * (6 * Real.log L / Real.sqrt L)
  calc Real.log d * B ≤ (2*Real.log L)*(3*Real.sqrt L) :=
         mul_le_mul hld hB (Nat.cast_nonneg _) (by have := Real.log_nonneg (show 1 ≤ L by linarith); linarith)
       _ = L * (6 * Real.log L / Real.sqrt L) := by field_simp; nlinarith only [congrArg (· * (6*Real.log L)) hroot]

theorem count_from_codes {α : Type} [DecidableEq α] {N t : ℕ} (ht : 0 < t) (htN : t ≤ N) (hL : 4 ≤ Real.log N)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t)
    (C : ℕ → α) (g : ℝ) (hc : ((F.image C).card : ℝ) ≤ (N : ℝ)^g)
    (hs : ∀ k ∈ F, ∀ l ∈ F, C k = C l → ∀ p ∈ t.primeFactors, p ∈ k.primeFactors →
      p ∈ l.primeFactors → k.factorization p = l.factorization p) :
    (F.card : ℝ) ≤ (N : ℝ)^(g + 6 * Real.log (Real.log N) / Real.sqrt (Real.log N)) := by
  let u := 6 * Real.log (Real.log N) / Real.sqrt (Real.log N)
  have hpos : 0 < (N : ℝ) := by exact_mod_cast ht.trans_le htN
  have hh (c : α) (_ : c ∈ F.image C) :
      ((F.filter fun k => C k = c).card : ℝ) ≤ (N : ℝ)^u := by
    apply profile_uniform ht htN hL _ (fun k hk => he k (mem_filter.mp hk).1)
    intro k hk l hl
    exact hs k (mem_filter.mp hk).1 l (mem_filter.mp hl).1
      ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm)
  rw [Real.rpow_add hpos]
  calc
    _ = ∑ c ∈ F.image C, ((F.filter fun k => C k = c).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_image C F
    _ ≤ ∑ _c ∈ F.image C, (N : ℝ)^u := sum_le_sum hh
    _ = ((F.image C).card : ℝ) * (N : ℝ)^u := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hc (by positivity)

/-- No weight exceeds one in a closed subset, so two distinct predecessors are needed. -/
theorem no_double_support {t : ℕ} {X Y : Finset ℕ} :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    ∀ (_hx : ∀ p ∈ X, 2 ≤ ∑ q ∈ X, weight q p)
    (_hsub : Y ⊆ X)
    (_hy : ∀ p ∈ Y, ∀ q ∈ X, 0 < weight q p → q ∈ Y ∧ weight q p ≤ 1)
    (p : ℕ) (_hp : p ∈ Y),
    2 ≤ (Y.filter (fun q => 0 < weight q p)).card := by
  intro choices weight hx hsub hy p hp
  have hc : X.filter (fun q => 0 < weight q p) ⊆ Y.filter (fun q => 0 < weight q p) := by
    intro q hq
    obtain ⟨hm,hn⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨(hy p hp q hm hn).1,hn⟩
  refine (hx p (hsub hp)).trans (le_trans ?_ (card_le_card hc))
  have hle : (∑ q ∈ X, weight q p) ≤ ∑ q ∈ X, if 0 < weight q p then 1 else 0 := by
    apply sum_le_sum
    intro q hq
    split
    · rename_i hw
      exact (hy p hp q hq hw).2
    · omega
  simpa only [← sum_filter, sum_const, smul_eq_mul, mul_one] using hle

/-- The contribution from a square has a cyclotomic restriction. -/
theorem divides_square_sum {q p : ℕ} (hq : q.Prime) (h : p ∣ σ 1 (q^2)) :
    (q : ZMod p)^2 + q + 1 = 0 := by
  rw [sigma_one_apply_prime_pow hq] at h
  have he : p ∣ q^2 + q + 1 := by
    convert h using 1
    norm_num [Finset.sum_range_succ]
    ring
  have hh := (ZMod.natCast_eq_zero_iff _ _).mpr he
  push_cast at hh
  exact hh

theorem square_receiver {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hp3 : 3 < p)
    (h : p ∣ σ 1 (q^2)) : p % 3 = 1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hu := divides_square_sum hq h
  have hc : (q : ZMod p)^3 = 1 := by linear_combination (↑q - 1) * hu
  have hx : (q : ZMod p) ≠ 0 := by
    intro hh
    simp [hh] at hu
  have hn : (q : ZMod p) ≠ 1 := by
    intro hh
    have hz : ((3:ℕ) : ZMod p) = 0 := by
      rw [hh] at hu
      push_cast
      linear_combination hu
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp hz
    exact hp3.not_ge (Nat.le_of_dvd (by decide) hd)
  have h3 : orderOf (q : ZMod p) = 3 := by
    rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp
      (orderOf_dvd_iff_pow_eq_one.mpr hc) with h1|h3
    · have he := pow_orderOf_eq_one (q : ZMod p)
      rw [h1, pow_one] at he
      exact (hn he).elim
    exact h3
  have hd : 3 ∣ p-1 := h3 ▸ orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hx)
  omega

theorem two_smaller_roots {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hqp : q < p) (hrp : r < p) (hne : q ≠ r)
    (hdq : p ∣ σ 1 (q^2)) (hdr : p ∣ σ 1 (r^2)) : p = q+r+1 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h1 := divides_square_sum hq hdq
  have h2 := divides_square_sum hr hdr
  have hh : ((q : ZMod p) - r) * (q + r + 1) = 0 := by linear_combination h1 - h2
  have hne' : (q : ZMod p) - r ≠ 0 := by
    intro hz
    have he := (ZMod.natCast_eq_natCast_iff q r p).mp (sub_eq_zero.mp hz)
    have he' : q%p = r%p := he
    rw [Nat.mod_eq_of_lt hqp, Nat.mod_eq_of_lt hrp] at he'
    contradiction
  have hz : ((q+r+1 : ℕ) : ZMod p) = 0 := by
    push_cast
    exact (mul_eq_zero.mp hh).resolve_left hne'
  have hd := (ZMod.natCast_eq_zero_iff (q+r+1) p).mp hz
  obtain ⟨k,hk⟩ := hd
  have hx : k < 2 := by
    by_contra! hn
    have := Nat.mul_le_mul_left p hn
    omega
  interval_cases k <;> simp_all

theorem witness_exponent {t q p : ℕ} :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    0 < weight q p →
    ∃ e ∈ choices q, (e = 2 ∨ 4 ≤ e) ∧ p ∣ σ 1 (q^e) := by
  intro choices weight hw
  by_contra h
  have hu : weight q p ≤ 0 := by
    apply Finset.sup_le
    intro e he
    obtain ⟨a,ha⟩ := (mem_filter.mp he).2.1
    by_cases hz : e = 0
    · simp [hz]
    have hn : ¬p ∣ σ 1 (q^e) := fun hd => h ⟨e,he,by omega,hd⟩
    exact (Nat.factorization_eq_zero_of_not_dvd hn).le
  omega

/-- Two smaller square predecessors of the maximum sum to one less than the maximum. They cannot both receive square contributions themselves. -/
theorem top_requires_high {t : ℕ} (Y : Finset ℕ)
    (hY : ∀ p ∈ Y, p.Prime ∧ 3 < p) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    ∀ (_hh : ∀ p ∈ Y, 2 ≤ (Y.filter fun q => 0 < weight q p).card)
    (m : ℕ) (_hm : m ∈ Y) (_hmax : ∀ p ∈ Y, p ≤ m),
    ∃ r ∈ Y, (r = m ∨ m ∣ σ 1 (r^2)) ∧
      ∃ q ∈ Y, ∃ e ∈ choices q, 4 ≤ e ∧ r ∣ σ 1 (q^e) := by
  intro choices weight hh m hm hmax
  by_contra hn
  have hsq (r : ℕ) (hr : r ∈ Y) (hrel : r = m ∨ m ∣ σ 1 (r^2))
      (q : ℕ) (hq : q ∈ Y) (hw : 0 < weight q r) : r ∣ σ 1 (q^2) := by
    obtain ⟨e,he,h0,hd⟩ := witness_exponent hw
    rcases h0 with h2|h4
    · rwa [← h2]
    exact (hn ⟨r,hr,hrel,q,hq,e,he,h4,hd⟩).elim
  obtain ⟨q,hq,r,hr,hne⟩ := Finset.one_lt_card.mp (hh m hm)
  obtain ⟨hq,hqm⟩ := mem_filter.mp hq
  obtain ⟨hr,hrm⟩ := mem_filter.mp hr
  have hprime := (hY m hm).1
  have hlt (s : ℕ) (hs : s ∈ Y) (hw : 0 < weight s m) : s < m := by
    refine lt_of_le_of_ne (hmax s hs) ?_
    rintro rfl
    have hz : weight s s = 0 := weight_diag (t := t) hprime
    omega
  have hdq := hsq m hm (.inl rfl) q hq hqm
  have hdr := hsq m hm (.inl rfl) r hr hrm
  have htwo := two_smaller_roots hprime (hY q hq).1 (hY r hr).1 (hlt q hq hqm)
    (hlt r hr hrm) hne hdq hdr
  have hcong (s : ℕ) (hs : s ∈ Y) (hd : m ∣ σ 1 (s^2)) : s % 3 = 1 := by
    obtain ⟨u,hu,_⟩ := Finset.one_lt_card.mp (hh s hs)
    obtain ⟨hu,hw⟩ := mem_filter.mp hu
    exact square_receiver (hY u hu).1 (hY s hs).1 (hY s hs).2 (hsq s hs (.inr hd) u hu hw)
  have hmq := hcong q hq hdq
  have hmr := hcong r hr hdr
  have hmm := square_receiver (hY q hq).1 hprime (hY m hm).2 hdq
  omega

/-- Fixing the deleted coordinates and those outside the active set leaves no pair of unequal positive exponents on a shared prime. -/
theorem common_positive_profile {N t k l : ℕ} (ho : Odd t) (hL : 9 ≤ Real.log N)
    (hk : k * σ 1 k = t) (hl : l * σ 1 l = t) (A B : Finset ℕ) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    let active := t.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log N) < p ∧
      (t.factorization p : ℝ) * Real.log p < Real.log (Real.log N)^2 * Real.log (choices p).card)
    ∀ (_hA : ∀ X ⊆ active \ A, (∃ p ∈ X, 2 ≤ ((choices p).erase 0).card) →
      ∃ Y ⊆ X, Y.Nonempty ∧
       ∀ p ∈ Y, ∀ q ∈ X, 0 < weight q p → q ∈ Y ∧ weight q p ≤ 1)
    (_hB : ∀ Y ⊆ active \ B, Y.Nonempty →
      (∀ p ∈ Y, ∀ q ∈ Y, weight q p ≤ 1) →
      ∀ m ∈ Y, (∀ p ∈ Y, p ≤ m) →
      (∃ r ∈ Y, (r = m ∨ m ∣ σ 1 (r^2)) ∧
        ∃ q ∈ Y, ∃ e ∈ choices q, 4 ≤ e ∧ r ∣ σ 1 (q^e)) →
       ∃ p ∈ Y, (Y.filter fun q => 0 < weight q p).card ≤ 1)
    (_he : ∀ p ∈ t.primeFactors, p ∉ (active \ A) ∩ (active \ B) →
      k.factorization p = l.factorization p)
    (p : ℕ) (_hp : p ∈ t.primeFactors) (_hk : p ∈ k.primeFactors) (_hl : p ∈ l.primeFactors),
    k.factorization p = l.factorization p := by
  intro choices weight active hA hB he p hp hk' hl'
  by_contra hne
  let X := t.primeFactors.filter (fun q => k.factorization q ≠ l.factorization q)
  have hX : X ⊆ (active \ A) ∩ (active \ B) := by
    intro q hq
    have h := mem_filter.mp hq
    by_contra h'
    exact h.2 (he q h.1 h')
  have ha : 2 ≤ ((choices p).erase 0).card := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hk' hl'
    have hs : ({k.factorization p, l.factorization p} : Finset ℕ) ⊆ (choices p).erase 0 := by
      rw [insert_subset_iff, singleton_subset_iff]
      exact ⟨mem_erase.mpr ⟨hk',viable ho hk hp⟩,mem_erase.mpr ⟨hl',viable ho hl hp⟩⟩
    simpa [hne] using card_le_card hs
  obtain ⟨Y,hsub,hneY,hy⟩ := hA X (hX.trans inter_subset_left)
    ⟨p, mem_filter.mpr ⟨hp,hne⟩,ha⟩
  have hdeg : ∀ q ∈ Y, 2 ≤ (Y.filter fun b => 0 < weight b q).card :=
    no_double_support (fun a h1 => two_incoming ho hk hl (mem_filter.mp h1).2) hsub hy
  have hlarge : ∀ r ∈ Y, r.Prime ∧ 3 < r := by
    intro r hr
    obtain ⟨ha,_⟩ := mem_inter.mp (hX (hsub hr))
    obtain ⟨hpr,hlt,_⟩ := mem_filter.mp (mem_sdiff.mp ha).1
    have h9 : (3:ℝ) ≤ Real.sqrt (Real.log N) :=
      Real.le_sqrt_of_sq_le (by norm_num; exact hL)
    exact ⟨Nat.prime_of_mem_primeFactors hpr,by exact_mod_cast h9.trans_lt hlt⟩
  let m := Y.max' hneY
  have hm : m ∈ Y := max'_mem Y hneY
  have hm' : ∀ p ∈ Y, p ≤ m := fun p hp => Y.le_max' p hp
  have hhi := top_requires_high Y hlarge hdeg m hm hm'
  obtain ⟨q,hq,hc⟩ := hB Y (hsub.trans (hX.trans inter_subset_right)) hneY (by
    intro a h1 b h2
    by_cases h : 0 < weight b a
    · exact (hy a h1 b (hsub h2) h).2
    · omega) m hm hm' hhi
  have h2 := hdeg q hq
  omega

theorem small_primes_count (N t : ℕ) :
    ((t.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log N)).card : ℝ) ≤
      Real.sqrt (Real.log N) := by
  have hs : (t.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log N)) ⊆
      Icc 1 ⌊Real.sqrt (Real.log N)⌋₊ := by
    intro p hp
    obtain ⟨hp,hle⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).pos, Nat.le_floor hle⟩
  have h := card_le_card hs
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact le_trans (Nat.cast_le.mpr h) (Nat.floor_le (Real.sqrt_nonneg _))

/-- Charge inexpensive coordinates to their share of the logarithm of the target. -/
theorem outside_cost {N t : ℕ} (ht : 0 < t) (htN : t ≤ N) (hL : 4 ≤ Real.log N) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let S := t.primeFactors.filter fun p =>
      Real.log (Real.log N)^2 * Real.log (choices p).card ≤
        (t.factorization p : ℝ) * Real.log p
    ((∏ p ∈ S, (choices p).card : ℕ) : ℝ) ≤
      (N:ℝ)^(1 / Real.log (Real.log N)^2) := by
  intro choices S
  have hS : S ⊆ t.primeFactors := filter_subset _ _
  have hprod : ∏ p ∈ S, p ^ t.factorization p ≤ N :=
    (Nat.le_of_dvd ht ((prod_dvd_prod_of_subset S t.primeFactors
      (fun p => p ^ t.factorization p) hS).trans
      (Nat.prod_primeFactors_pow_factorization ht.ne').symm.dvd)).trans htN
  have hpr (p : ℕ) (hp : p ∈ S) : 0 < (p : ℝ) ^ t.factorization p :=
    pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors (hS hp)).pos) _
  have hr : (∏ p ∈ S, (p:ℝ) ^ t.factorization p) ≤ N := by exact_mod_cast hprod
  have hlog := Real.log_le_log (prod_pos hpr) hr
  rw [Real.log_prod (fun p hp => (hpr p hp).ne')] at hlog
  simp_rw [Real.log_pow] at hlog
  have hcost : Real.log (Real.log N)^2 * (∑ p ∈ S, Real.log (choices p).card) ≤
      Real.log N := by
    rw [mul_sum]
    exact le_trans (sum_le_sum (fun p hp => (mem_filter.mp hp).2)) hlog
  have hn : 0 < (N:ℝ) := by exact_mod_cast ht.trans_le htN
  have hb (p : ℕ) (_ : p ∈ S) : 0 < ((choices p).card : ℝ) := by
    have hh : 0 ∈ choices p := by simp [choices]
    exact_mod_cast Finset.card_pos.mpr ⟨0,hh⟩
  have hpos := Real.log_pos (show 1 < Real.log N by linarith)
  rw [Nat.cast_prod]
  apply (Real.log_le_log_iff (prod_pos hb) (Real.rpow_pos_of_pos hn _)).mp
  rw [Real.log_prod (fun p hp => (hb p hp).ne'), Real.log_rpow hn,
    one_div, ← div_eq_inv_mul]
  exact (le_div_iff₀' (sq_pos_of_pos hpos)).mpr hcost

/-- Count only the locally admissible choices on the deleted coordinates. -/
theorem cut_cost {t : ℕ} (ho : Odd t) (F : Finset ℕ)
    (he : ∀ k ∈ F, k * σ 1 k = t) (B : Finset ℕ) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let code (D : Finset ℕ) (k : ℕ) := ∏ p ∈ k.primeFactors ∩ D, p ^ k.factorization p
    (F.image (code B)).card ≤ ∏ p ∈ B, (choices p).card := by
  intro choices code
  classical
  let T := (p : ↥B) → ↥(choices p.val)
  let f (x : T) := ∏ p : ↥B, p.val ^ (x p).val
  have hs : F.image (code B) ⊆ (univ : Finset T).image f := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    have hval (p : ↥B) : k.factorization p.val ∈ choices p.val := by
      by_cases hm : p.val ∈ t.primeFactors
      · exact viable ho (he k hk) hm
      have hkt : k ∣ t := ⟨_,(he k hk).symm⟩
      have hnot : p.val ∉ k.primeFactors := fun h => hm (Nat.primeFactors_mono hkt ho.pos.ne' h)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
      simp [hnot, choices]
    refine mem_image.mpr ⟨fun p => ⟨k.factorization p.val,hval p⟩,mem_univ _,?_⟩
    change (∏ p ∈ B.attach, p.val ^ k.factorization p.val) = _
    rw [prod_attach B (fun p => p ^ k.factorization p)]
    symm
    apply prod_subset (inter_subset_right : k.primeFactors ∩ B ⊆ B)
    intro p hp hn
    have hnot : p ∉ k.primeFactors := fun h => hn (mem_inter.mpr ⟨h,hp⟩)
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hnot
    rw [hnot, pow_zero]
  refine (card_le_card hs).trans (card_image_le.trans ?_)
  rw [card_univ]
  unfold T
  rw [Fintype.card_pi]
  simp only [Fintype.card_coe]
  exact (prod_attach B (fun p => (choices p).card)).le

theorem merge_codes {α β : Type} [DecidableEq α] [DecidableEq β] {N : ℕ} (hn : 0 < N) (F : Finset ℕ) (a : ℕ → α) (b : ℕ → β) (u v : ℝ)
    (ha : ((F.image a).card : ℝ) ≤ (N:ℝ)^u)
    (hb : ((F.image b).card : ℝ) ≤ (N:ℝ)^v) :
    ((F.image fun k => (a k,b k)).card : ℝ) ≤ (N:ℝ)^(u+v) := by
  have hs : (F.image fun k => (a k,b k)) ⊆
      (F.image a) ×ˢ (F.image b) := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    exact mem_product.mpr ⟨mem_image_of_mem _ hk,mem_image_of_mem _ hk⟩
  have hcard := card_le_card hs
  rw [card_product] at hcard
  rw [Real.rpow_add (by exact_mod_cast hn : 0 < (N:ℝ))]
  refine le_trans ?_ (mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity))
  exact_mod_cast hcard

theorem few_cost {N t : ℕ} (ht : 0 < t) (htN : t ≤ N) (hL : 4 ≤ Real.log N)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t) (B : Finset ℕ)
    (hb : (B.card:ℝ) ≤ Real.sqrt (Real.log N)) :
    let code (D : Finset ℕ) (k : ℕ) := ∏ p ∈ k.primeFactors ∩ D, p ^ k.factorization p
    ((F.image (code B)).card : ℝ) ≤
      (N : ℝ)^(6 * Real.log (Real.log N) / Real.sqrt (Real.log N)) := by
  intro code
  apply sparse_signature N t ht htN hL F (fun k hk => ⟨_,(he k hk).symm⟩)
    (fun k => k.primeFactors ∩ B) (fun _ _ => inter_subset_left)
  intro k _
  exact le_trans (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by linarith)

theorem cost_negligible :
    (fun n : ℕ => 1 / (Real.log (Real.log n))^2) =o[atTop]
      (fun n => 1 / Real.log (Real.log n)) := by
  have hlim : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply (isLittleO_iff_tendsto' _).mpr
  · refine (hlim.const_div_atTop 1).congr' ?_
    filter_upwards [hlim.eventually_gt_atTop 0] with n hn
    field_simp
  · filter_upwards [hlim.eventually_gt_atTop 0] with n hn
    intro h
    exact (one_div_ne_zero hn.ne' h).elim

/-- Combine the two graph deletions with the small-prime count, the charged coordinates and the weighted rank bound. -/
theorem uniform_from_deletions {N t : ℕ} (ho : Odd t) (ht : t ≤ N) (hL : 9 ≤ Real.log N)
    (F : Finset ℕ) (he : ∀ k ∈ F, k * σ 1 k = t) (A B : Finset ℕ) :
    let choices (q : ℕ) := (range (t.factorization q + 1)).filter fun e =>
      Even e ∧ σ 1 (q^e) ∣ t
    let weight (q p : ℕ) := (choices q).sup fun e => (σ 1 (q^e)).factorization p
    let active := t.primeFactors.filter (fun p : ℕ => Real.sqrt (Real.log N) < p ∧
      (t.factorization p : ℝ) * Real.log p < Real.log (Real.log N)^2 * Real.log (choices p).card)
    ∀ (_ca : ((∏ p ∈ A, (choices p).card : ℕ) : ℝ) ≤ (N:ℝ)^(1 / Real.log (Real.log N)^2))
    (_cb : ((∏ p ∈ B, (choices p).card : ℕ) : ℝ) ≤ (N:ℝ)^(1 / Real.log (Real.log N)^2))
    (_hA : ∀ X ⊆ active \ A, (∃ p ∈ X, 2 ≤ ((choices p).erase 0).card) →
      ∃ Y ⊆ X, Y.Nonempty ∧
       ∀ p ∈ Y, ∀ q ∈ X, 0 < weight q p → q ∈ Y ∧ weight q p ≤ 1)
    (_hB : ∀ Y ⊆ active \ B, Y.Nonempty →
      (∀ p ∈ Y, ∀ q ∈ Y, weight q p ≤ 1) →
      ∀ m ∈ Y, (∀ p ∈ Y, p ≤ m) →
      (∃ r ∈ Y, (r = m ∨ m ∣ σ 1 (r^2)) ∧
        ∃ q ∈ Y, ∃ e ∈ choices q, 4 ≤ e ∧ r ∣ σ 1 (q^e)) →
       ∃ p ∈ Y, (Y.filter fun q => 0 < weight q p).card ≤ 1),
    let e := 6 * Real.log (Real.log N) / Real.sqrt (Real.log N)
    let u := 1 / Real.log (Real.log N)^2
    (F.card : ℝ) ≤ (N:ℝ)^(((e+u)+(u+u))+e) := by
  intro choices weight active ca cb hA hB
  let code (D : Finset ℕ) (k : ℕ) := ∏ p ∈ k.primeFactors ∩ D, p ^ k.factorization p
  let S := t.primeFactors.filter fun p : ℕ => (p:ℝ) ≤ Real.sqrt (Real.log N)
  let T := t.primeFactors.filter fun p => Real.log (Real.log N)^2 * Real.log (choices p).card ≤
    (t.factorization p : ℝ) * Real.log p
  have h4 : 4 ≤ Real.log N := by linarith
  have hn := ho.pos.trans_le ht
  have s0 := few_cost ho.pos ht h4 F he S (small_primes_count N t)
  have t0 := (Nat.cast_le.mpr (cut_cost ho F he T)).trans (outside_cost ho.pos ht h4)
  have a0 := (Nat.cast_le.mpr (cut_cost ho F he A)).trans ca
  have b0 := (Nat.cast_le.mpr (cut_cost ho F he B)).trans cb
  have h0 := merge_codes hn F _ _ _ _ (merge_codes hn F _ _ _ _ s0 t0)
      (merge_codes hn F _ _ _ _ a0 b0)
  refine count_from_codes ho.pos ht h4 F he _ _ h0 ?_
  intro k hk l hl hc
  obtain ⟨h1,h2⟩ := Prod.mk.inj hc
  obtain ⟨hs,ht'⟩ := Prod.mk.inj h1
  obtain ⟨ha,hb⟩ := Prod.mk.inj h2
  apply common_positive_profile ho hL (he k hk) (he l hl) A B hA hB
  intro p hp hout
  have hpr := Nat.prime_of_mem_primeFactors hp
  have read (D : Finset ℕ) (hd : p ∈ D) (hc : code D k = code D l) :
      k.factorization p = l.factorization p :=
    (read_code hpr hd (k := k)).symm.trans
      ((congrArg (fun n => Nat.factorization n p) hc).trans (read_code hpr hd (k := l)))
  by_cases hs' : (p:ℝ) ≤ Real.sqrt (Real.log N)
  · exact read S (mem_filter.mpr ⟨hp,hs'⟩) hs
  by_cases ht'' : Real.log (Real.log N)^2 * Real.log (choices p).card ≤ (t.factorization p:ℝ) * Real.log p
  · exact read T (mem_filter.mpr ⟨hp,ht''⟩) ht'
  have hactive : p ∈ active :=
    mem_filter.mpr ⟨hp,lt_of_not_ge hs',lt_of_not_ge ht''⟩
  by_cases hpa : p ∈ A
  · exact read A hpa ha
  by_cases hpb : p ∈ B
  · exact read B hpb hb
  exact (hout (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hactive,hpa⟩,
    mem_sdiff.mpr ⟨hactive,hpb⟩⟩)).elim

theorem main : H1 → H2 → OMA.R_Erdos1060_erdos_1060_parts_i_R2.H2 := by
  intro hA hB
  let e := fun n : ℕ => 6 * Real.log (Real.log n) / Real.sqrt (Real.log n)
  let u := fun n : ℕ => 1 / (Real.log (Real.log n))^2
  have he := tail_exponent_negligible
  have hu := cost_negligible
  refine ⟨fun n => ((e n+u n)+(u n+u n))+e n,
    ((he.add hu).add (hu.add hu)).add he, ?_⟩
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hA, hB, hlog.eventually_ge_atTop 9] with N ha hb hL
  intro t ht ho hm
  obtain ⟨A,ca,h1⟩ := ha t ht ho hm
  obtain ⟨B,cb,h2⟩ := hb t ht ho hm
  let F := t.divisors.filter fun k => k * σ 1 k = t
  have hf := uniform_from_deletions ho ht hL F (fun k hk => (mem_filter.mp hk).2)
    A B ca cb h1 h2
  exact le_trans (Nat.cast_le.mpr card_image_le) hf

end OMA.R_Erdos1060_erdos_1060_parts_i_R2_H2_R1
