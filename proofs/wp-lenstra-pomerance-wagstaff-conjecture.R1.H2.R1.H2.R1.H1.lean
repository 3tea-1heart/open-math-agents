import OMAReductions.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1

-- Credit: @ordinarybob

/-!
# Upper bound for primes in a single arithmetic progression via the Selberg sieve

We prove `OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1.H1`:
there exists `C > 0` (explicitly `C = 145`) such that for every prime `p >= 64`,
the number of `k in [1, width p / p]` with `2*p*k + 1` prime satisfies
`card * p^2 <= C * width p`, where `width p = 2^((p + 1) / 2)`.

Method:
1. Elementary 1-dimensional Selberg upper-bound sieve at level `D = 2^(p / 8)` sifting
   by squarefree `d <= D` coprime to `M = 2*p`.
2. Exact CRT residue count: for `m` coprime to `2*p`, the number of `k in [1, N]` with
   `m | 2*p*k + 1` differs from `N / m` by at most `1`.
3. Selberg diagonalization gives main term `N / SD` and uniform weight bound `|lam d| <= 1`,
   bounding the total error by `D + D^2`.
4. Dyadic harmonic lower bound + square/squarefree factorization gives `SD >= p / 144`,
   while `D + D^2 <= width p / p^2` for all `p >= 64`.
-/

namespace LPWH1

open Finset
open scoped Classical

-- ### Part 1: Elementary arithmetic helpers

private lemma prime_ge_three_of_coprime_two_mul {p d q : ℕ}
    (hcop : d.Coprime (2 * p)) (hq : q ∈ d.primeFactors) : 3 ≤ q := by
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
  have h2 : q ≠ 2 := by
    rintro rfl
    have hdiv : 2 ∣ d.gcd (2 * p) := Nat.dvd_gcd hqd (dvd_mul_right 2 p)
    rw [hcop.gcd_eq_one] at hdiv
    omega
  have := hqp.two_le
  omega

private lemma prod_primeFactors_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : a.Coprime b) (φ : ℕ → ℝ) :
    ∏ q ∈ (a * b).primeFactors, φ q =
      (∏ q ∈ a.primeFactors, φ q) * (∏ q ∈ b.primeFactors, φ q) := by
  rw [Nat.primeFactors_mul ha hb]
  refine Finset.prod_union ?_
  rw [Finset.disjoint_left]
  intro q hqa hqb
  have hqp := Nat.prime_of_mem_primeFactors hqa
  have hdvd : q ∣ a.gcd b :=
    Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqa) (Nat.dvd_of_mem_primeFactors hqb)
  rw [hcop.gcd_eq_one] at hdvd
  exact hqp.ne_one (Nat.dvd_one.mp hdvd)

private lemma sum_divisors_prod_primeFactors {n : ℕ} (hn : Squarefree n) (φ : ℕ → ℝ) :
    ∑ d ∈ n.divisors, ∏ q ∈ d.primeFactors, φ q = ∏ q ∈ n.primeFactors, (1 + φ q) := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact absurd hn (by simp)
  | prime_pow p k hp =>
    rcases k with _ | _ | k
    · simp
    · rw [pow_one, hp.divisors, Finset.sum_pair hp.ne_one.symm,
          hp.primeFactors]
      simp
    · exfalso
      exact (Nat.squarefree_iff_prime_squarefree.mp hn) p hp
        ⟨p ^ k, by rw [pow_succ', pow_succ']; ring⟩
  | coprime a b ha hb hcop iha ihb =>
    have hsf := (Nat.squarefree_mul hcop).mp hn
    have ha0 : a ≠ 0 := hsf.1.ne_zero
    have hb0 : b ≠ 0 := hsf.2.ne_zero
    rw [hcop.divisors_mul, Finset.sum_map]
    change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach,
        ∏ q ∈ (x.1.1 * x.1.2).primeFactors, φ q = _
    rw [Finset.sum_attach (s := a.divisors ×ˢ b.divisors)
          (f := fun x => ∏ q ∈ (x.1 * x.2).primeFactors, φ q),
        Finset.sum_product,
        prod_primeFactors_mul_coprime ha0 hb0 hcop (fun q => 1 + φ q),
        ← iha hsf.1, ← ihb hsf.2, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    have hxa : x ∣ a := (Nat.mem_divisors.mp hx).1
    have hyb : y ∣ b := (Nat.mem_divisors.mp hy).1
    have hx0 : x ≠ 0 := (Nat.pos_of_dvd_of_pos hxa (Nat.pos_of_ne_zero ha0)).ne'
    have hy0 : y ≠ 0 := (Nat.pos_of_dvd_of_pos hyb (Nat.pos_of_ne_zero hb0)).ne'
    exact prod_primeFactors_mul_coprime hx0 hy0
      ((hcop.coprime_dvd_left hxa).coprime_dvd_right hyb) φ

private lemma sum_divisors_mobius {n : ℕ} (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (-1 : ℝ) ^ d.primeFactors.card = if n = 1 then 1 else 0 := by
  have h1 : ∀ d : ℕ, (-1 : ℝ) ^ d.primeFactors.card = ∏ _q ∈ d.primeFactors, (-1 : ℝ) :=
    fun d => by rw [Finset.prod_const]
  simp_rw [h1]
  rw [sum_divisors_prod_primeFactors hn]
  by_cases hn1 : n = 1
  · subst hn1; simp
  · rw [if_neg hn1]
    have hne : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Nat.prod_primeFactors_of_squarefree hn
      rw [hemp, Finset.prod_empty] at this
      exact hn1 this.symm
    obtain ⟨q, hq⟩ := hne
    exact Finset.prod_eq_zero hq (by norm_num)

private lemma exists_sq_mul_squarefree {n : ℕ} (hn : 0 < n) :
    ∃ b c : ℕ, 0 < b ∧ 0 < c ∧ Squarefree c ∧ n = b ^ 2 * c := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨1, n, one_pos, hn, hsf, by ring⟩
    · rw [Nat.squarefree_iff_prime_squarefree] at hsf
      push Not at hsf
      obtain ⟨q, hq, m, hm⟩ := hsf
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp at hm; omega
        · exact hpos
      have hm_lt : m < n := by
        have h4 : 4 ≤ q * q := Nat.mul_le_mul hq.two_le hq.two_le
        nlinarith
      obtain ⟨b, c, hb, hc, hcsf, hmeq⟩ := ih m hm_lt hm_pos
      refine ⟨q * b, c, mul_pos hq.pos hb, hc, hcsf, ?_⟩
      rw [hm, hmeq]; ring

private lemma sum_image_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) (f : β → ℝ) (hf : ∀ y, 0 ≤ f y) :
    ∑ y ∈ s.image g, f y ≤ ∑ x ∈ s, f (g x) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.image_insert, Finset.sum_insert ha]
    by_cases hmem : g a ∈ s.image g
    · rw [Finset.insert_eq_of_mem hmem]
      linarith [hf (g a)]
    · rw [Finset.sum_insert hmem]
      linarith

-- ### Part 2: Exact residue count for 2*p*k + 1 = 0 (mod m)

private lemma count_ap_div_approx {p N m : ℕ} (hm : 0 < m) (hcop : m.Coprime (2 * p)) :
    let cnt := ((Finset.Icc 1 N).filter (fun k => m ∣ 2 * p * k + 1)).card
    |(cnt : ℝ) - (N : ℝ) / (m : ℝ)| ≤ 1 := by
  intro cnt
  have : NeZero m := ⟨hm.ne'⟩
  have hu : IsUnit ((2 * p : ℕ) : ZMod m) :=
    (ZMod.isUnit_iff_coprime (2 * p) m).mpr hcop.symm
  obtain ⟨u, hu_eq⟩ := hu
  set r : ℕ := (-(u⁻¹ : ZMod m)).val
  have hr_lt : r < m := ZMod.val_lt _
  have hiff : ∀ k : ℕ, m ∣ 2 * p * k + 1 ↔ k % m = r := by
    intro k
    rw [← ZMod.natCast_eq_zero_iff]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ← hu_eq]
    constructor
    · intro h0
      have h1 : (u : ZMod m) * (k : ZMod m) = -1 := eq_neg_of_add_eq_zero_left h0
      have h2 : (k : ZMod m) = -(u⁻¹ : ZMod m) := by
        calc (k : ZMod m) = (u⁻¹ : ZMod m) * ((u : ZMod m) * (k : ZMod m)) := by
              rw [← mul_assoc]; simp
          _ = (u⁻¹ : ZMod m) * (-1) := by rw [h1]
          _ = -(u⁻¹ : ZMod m) := by ring
      have h3 : (k : ZMod m) = (r : ZMod m) := by
        rw [h2]; exact (ZMod.natCast_zmod_val _).symm
      have h4 := (ZMod.natCast_eq_natCast_iff' k r m).mp h3
      rwa [Nat.mod_eq_of_lt hr_lt] at h4
    · intro hmod
      have h3 : (k : ZMod m) = (r : ZMod m) :=
        (ZMod.natCast_eq_natCast_iff' k r m).mpr (by rwa [Nat.mod_eq_of_lt hr_lt])
      have h2 : (k : ZMod m) = -(u⁻¹ : ZMod m) := h3.trans (ZMod.natCast_zmod_val _)
      rw [h2, mul_neg]
      simp
  have hlo : N / m ≤ cnt := by
    have hcard : (Finset.range (N / m)).card = N / m := Finset.card_range _
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun j => j * m + if r = 0 then m else r) ?_ ?_
    · intro j hj
      have hj' : j < N / m := Finset.mem_range.mp hj
      rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
      have hval_le : j * m + (if r = 0 then m else r) ≤ N := by
        have hdm := Nat.div_mul_le_self N m
        have hj1 : (j + 1) * m ≤ (N / m) * m := Nat.mul_le_mul_right m hj'
        split_ifs <;> linarith
      have hval_pos : 1 ≤ j * m + (if r = 0 then m else r) := by split_ifs <;> omega
      have hmod : (j * m + (if r = 0 then m else r)) % m = r := by
        split_ifs with hr0
        · rw [hr0, show j * m + m = m * (j + 1) by ring, Nat.mul_mod_right]
        · rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
      exact ⟨⟨hval_pos, hval_le⟩, (hiff _).mpr hmod⟩
    · intro j₁ _ j₂ _ hEq
      dsimp only at hEq
      have hmul : j₁ * m = j₂ * m := by omega
      exact Nat.eq_of_mul_eq_mul_right hm hmul
  have hhi : cnt ≤ N / m + 1 := by
    have hcard : (Finset.range (N / m + 1)).card = N / m + 1 := Finset.card_range _
    rw [← hcard]
    refine Finset.card_le_card_of_injOn (fun k => k / m) ?_ ?_
    · intro k hk
      have hk' := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hk'.2)))
    · intro k₁ hk₁ k₂ hk₂ hEq
      dsimp only at hEq
      have hm1 : k₁ % m = r := (hiff k₁).mp (Finset.mem_filter.mp hk₁).2
      have hm2 : k₂ % m = r := (hiff k₂).mp (Finset.mem_filter.mp hk₂).2
      have hd1 := Nat.div_add_mod k₁ m
      have hd2 := Nat.div_add_mod k₂ m
      rw [← hd1, ← hd2, hEq, hm1, hm2]
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hq_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m := by
    rw [le_div_iff₀ hmR]
    exact_mod_cast Nat.div_mul_le_self N m
  have hq_ge : (N : ℝ) / m - 1 ≤ ((N / m : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hmR]
    have hdm := Nat.div_add_mod N m
    have hmod := Nat.mod_lt N hm
    have hnat : N ≤ (N / m + 1) * m := by nlinarith
    have hR : (N : ℝ) ≤ ((N / m + 1 : ℕ) : ℝ) * m := by exact_mod_cast hnat
    push_cast at hR
    linarith
  have hloR : ((N / m : ℕ) : ℝ) ≤ (cnt : ℝ) := by exact_mod_cast hlo
  have hhiR : (cnt : ℝ) ≤ ((N / m : ℕ) : ℝ) + 1 := by exact_mod_cast hhi
  rw [abs_le]
  constructor <;> linarith

-- ### Part 3: 1-dimensional Selberg sieve diagonalization and |lam_d| <= 1

private noncomputable def hSieve (d : ℕ) : ℝ := ∏ q ∈ d.primeFactors, ((q : ℝ) - 1)
private noncomputable def gSieve (d : ℕ) : ℝ := ∏ q ∈ d.primeFactors, (1 / ((q : ℝ) - 1))
private noncomputable def muSieve (d : ℕ) : ℝ := (-1 : ℝ) ^ d.primeFactors.card

private lemma gSieve_pos {p d : ℕ} (hcop : d.Coprime (2 * p)) : 0 < gSieve d := by
  unfold gSieve
  refine Finset.prod_pos fun q hq => ?_
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_ge_three_of_coprime_two_mul hcop hq
  have : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  positivity

private lemma hSieve_mul_gSieve {p d : ℕ} (hcop : d.Coprime (2 * p)) :
    hSieve d * gSieve d = 1 := by
  unfold hSieve gSieve
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun q hq => ?_
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_ge_three_of_coprime_two_mul hcop hq
  have hne : (q : ℝ) - 1 ≠ 0 := by linarith
  field_simp

private lemma sum_divisors_hSieve {d : ℕ} (hsf : Squarefree d) :
    ∑ e ∈ d.divisors, hSieve e = (d : ℝ) := by
  unfold hSieve
  rw [sum_divisors_prod_primeFactors hsf]
  have h1 : ∀ q ∈ d.primeFactors, 1 + ((q : ℝ) - 1) = (q : ℝ) := fun q _ => by ring
  rw [Finset.prod_congr rfl h1, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]

private lemma sum_divisors_gSieve {p d : ℕ} (hsf : Squarefree d) (hcop : d.Coprime (2 * p)) :
    ∑ a ∈ d.divisors, gSieve a = (d : ℝ) * gSieve d := by
  unfold gSieve
  rw [sum_divisors_prod_primeFactors hsf]
  have h1 : ∀ q ∈ d.primeFactors, 1 + 1 / ((q : ℝ) - 1) = (q : ℝ) * (1 / ((q : ℝ) - 1)) := by
    intro q hq
    have h3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_ge_three_of_coprime_two_mul hcop hq
    have hne : (q : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    ring
  rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, ← Nat.cast_prod,
      Nat.prod_primeFactors_of_squarefree hsf]

private lemma inv_le_gSieve {p d : ℕ} (hsf : Squarefree d) (hcop : d.Coprime (2 * p)) :
    (d : ℝ)⁻¹ ≤ gSieve d := by
  have hd_prod : (d : ℝ) = ∏ q ∈ d.primeFactors, (q : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsf]
  rw [hd_prod, ← Finset.prod_inv_distrib]
  unfold gSieve
  refine Finset.prod_le_prod (fun q _ => by positivity) fun q hq => ?_
  have h3 : (3 : ℝ) ≤ q := by exact_mod_cast prime_ge_three_of_coprime_two_mul hcop hq
  rw [one_div]
  exact inv_anti₀ (by linarith) (by linarith)

private lemma selberg_main_and_lam_bound {p D : ℕ} (hD : 1 ≤ D) :
    let U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime (2 * p))
    let SD : ℝ := ∑ e ∈ U, gSieve e
    let lam : ℕ → ℝ := fun d =>
      (muSieve d * (d : ℝ) / SD) * ∑ e ∈ U.filter (fun e => d ∣ e), gSieve e
    0 < SD ∧ lam 1 = 1 ∧
    (∀ d ∈ U, |lam d| ≤ 1) ∧
    (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹ = SD⁻¹) := by
  intro U SD lam
  have h1U : 1 ∈ U := by
    simp only [U, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨le_rfl, hD⟩, squarefree_one, Nat.coprime_one_left (2 * p)⟩
  have hg_pos : ∀ e ∈ U, 0 < gSieve e := fun e he =>
    gSieve_pos (Finset.mem_filter.mp he).2.2
  have hSD_pos : 0 < SD := by
    have h1 : gSieve 1 ≤ SD :=
      Finset.single_le_sum (fun e he => (hg_pos e he).le) h1U
    have hg1 : gSieve 1 = 1 := by simp [gSieve]
    linarith
  have hlam1 : lam 1 = 1 := by
    dsimp only [lam]
    have hfilt : U.filter (fun e => 1 ∣ e) = U := by ext e; simp
    rw [hfilt]
    have hmu1 : muSieve 1 = 1 := by simp [muSieve]
    rw [hmu1, Nat.cast_one, mul_one]
    change (1 / SD) * SD = 1
    field_simp [hSD_pos.ne']
  have hlam_le : ∀ d ∈ U, |lam d| ≤ 1 := by
    intro d hd
    obtain ⟨hd_icc, hd_sf, hd_cop⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd_icc).1
    have hd_le : d ≤ D := (Finset.mem_Icc.mp hd_icc).2
    have hdR_pos : (0 : ℝ) < d := by exact_mod_cast hd_pos
    have hsum_nn : 0 ≤ ∑ e ∈ U.filter (fun e => d ∣ e), gSieve e :=
      Finset.sum_nonneg fun e he => (hg_pos e (Finset.mem_filter.mp he).1).le
    have habs_mu : |muSieve d| = 1 := by
      unfold muSieve
      rw [abs_pow, abs_neg, abs_one, one_pow]
    have habs_lam : |lam d| = ((d : ℝ) * ∑ e ∈ U.filter (fun e => d ∣ e), gSieve e) / SD := by
      dsimp only [lam]
      rw [abs_mul, abs_div, abs_mul, habs_mu, one_mul, abs_of_pos hdR_pos,
          abs_of_pos hSD_pos, abs_of_nonneg hsum_nn]
      ring
    rw [habs_lam, div_le_one hSD_pos]
    set Ud := U.filter (fun m => m ≤ D / d ∧ m.Coprime d)
    have hsum_eq : ∑ e ∈ U.filter (fun e => d ∣ e), gSieve e = gSieve d * ∑ m ∈ Ud, gSieve m := by
      rw [Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun m _ => d * m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmU, hm_le, hm_cop⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm_icc, hm_sf, hm_copM⟩ := Finset.mem_filter.mp hmU
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_icc).1
        rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨⟨Nat.mul_pos hd_pos hm_pos, ?_⟩,
          (Nat.squarefree_mul hm_cop.symm).mpr ⟨hd_sf, hm_sf⟩,
          hd_cop.mul_left hm_copM⟩, dvd_mul_right d m⟩
        calc d * m ≤ d * (D / d) := Nat.mul_le_mul_left d hm_le
          _ ≤ D := Nat.mul_div_le D d
      · intro m₁ _ m₂ _ hEq
        exact Nat.eq_of_mul_eq_mul_left hd_pos hEq
      · intro e he
        obtain ⟨heU, hdvd⟩ := Finset.mem_filter.mp he
        obtain ⟨he_icc, he_sf, he_copM⟩ := Finset.mem_filter.mp heU
        have he_le : e ≤ D := (Finset.mem_Icc.mp he_icc).2
        set m := e / d
        have hem : d * m = e := Nat.mul_div_cancel' hdvd
        have hm_sf : Squarefree m := he_sf.squarefree_of_dvd (by rw [← hem]; exact dvd_mul_left m d)
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_sf.ne_zero
        have hm_leD : m ≤ D := (Nat.div_le_self e d).trans he_le
        have hm_leDd : m ≤ D / d := Nat.div_le_div_right he_le
        have hm_copM : m.Coprime (2 * p) := by
          rw [← hem] at he_copM; exact (Nat.coprime_mul_iff_left.mp he_copM).2
        have hm_copd : m.Coprime d := by
          rw [← hem] at he_sf
          exact ((Nat.squarefree_mul_iff.mp he_sf).1).symm
        exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_leD⟩,
          hm_sf, hm_copM⟩, hm_leDd, hm_copd⟩, hem⟩
      · intro m hm
        obtain ⟨hmU, _, hm_cop⟩ := Finset.mem_filter.mp hm
        have hm_pos : 0 < m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmU).1).1
        exact (prod_primeFactors_mul_coprime hd_pos.ne' hm_pos.ne' hm_cop.symm _).symm
    have hprod_le : (∑ a ∈ d.divisors, gSieve a) * (∑ m ∈ Ud, gSieve m) ≤ SD := by
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      have hinj : Set.InjOn (fun am : ℕ × ℕ => am.1 * am.2) ↑(d.divisors ×ˢ Ud) := by
        intro ⟨a₁, m₁⟩ h₁ ⟨a₂, m₂⟩ h₂ hEq
        dsimp only at hEq
        rw [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h₁ h₂
        have hm1_cop : m₁.Coprime d := (Finset.mem_filter.mp h₁.2).2.2
        have hm2_cop : m₂.Coprime d := (Finset.mem_filter.mp h₂.2).2.2
        have ha1_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos h₁.1.1 hd_pos
        have ha_eq : a₁ = a₂ := by
          have hg1 : (a₁ * m₁).gcd d = a₁ := by
            rw [hm1_cop.gcd_mul_right_cancel a₁, Nat.gcd_eq_left h₁.1.1]
          have hg2 : (a₂ * m₂).gcd d = a₂ := by
            rw [hm2_cop.gcd_mul_right_cancel a₂, Nat.gcd_eq_left h₂.1.1]
          rw [← hg1, hEq, hg2]
        subst ha_eq
        exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left ha1_pos hEq)
      have hsub : (d.divisors ×ˢ Ud).image (fun am : ℕ × ℕ => am.1 * am.2) ⊆ U := by
        intro x hx
        obtain ⟨⟨a, m⟩, ham, rfl⟩ := Finset.mem_image.mp hx
        rw [Finset.mem_product, Nat.mem_divisors] at ham
        obtain ⟨⟨ha_dvd, _⟩, hmUd⟩ := ham
        obtain ⟨hmU, hm_le, hm_copd⟩ := Finset.mem_filter.mp hmUd
        obtain ⟨hm_icc, hm_sf, hm_copM⟩ := Finset.mem_filter.mp hmU
        have ha_sf : Squarefree a := hd_sf.squarefree_of_dvd ha_dvd
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd hd_pos
        have ha_le : a ≤ d := Nat.le_of_dvd hd_pos ha_dvd
        have ha_copM : a.Coprime (2 * p) := hd_cop.coprime_dvd_left ha_dvd
        have ha_copm : a.Coprime m := hm_copd.symm.coprime_dvd_left ha_dvd
        have hm_pos : 0 < m := (Finset.mem_Icc.mp hm_icc).1
        rw [Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨Nat.mul_pos ha_pos hm_pos, ?_⟩,
          (Nat.squarefree_mul ha_copm).mpr ⟨ha_sf, hm_sf⟩, ha_copM.mul_left hm_copM⟩
        calc a * m ≤ d * (D / d) := Nat.mul_le_mul ha_le hm_le
          _ ≤ D := Nat.mul_div_le D d
      have hsum_img : ∑ am ∈ d.divisors ×ˢ Ud, gSieve am.1 * gSieve am.2 =
          ∑ x ∈ (d.divisors ×ˢ Ud).image (fun am : ℕ × ℕ => am.1 * am.2), gSieve x := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun ⟨a, m⟩ ham => ?_
        rw [Finset.mem_product, Nat.mem_divisors] at ham
        have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham.1.1 hd_pos
        have hm_pos : 0 < m :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ham.2).1).1).1
        have ha_copm : a.Coprime m :=
          (Finset.mem_filter.mp ham.2).2.2.symm.coprime_dvd_left ham.1.1
        exact (prod_primeFactors_mul_coprime ha_pos.ne' hm_pos.ne' ha_copm _).symm
      rw [hsum_img]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ => (hg_pos x hx).le
    rw [sum_divisors_gSieve hd_sf hd_cop] at hprod_le
    rw [hsum_eq]
    linarith
  have hdiag : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹ = SD⁻¹ := by
    have hye : ∀ e ∈ U, ∑ d ∈ U.filter (fun d => e ∣ d), lam d * (d : ℝ)⁻¹ =
        muSieve e * gSieve e / SD := by
      intro e he
      obtain ⟨he_icc, he_sf, he_cop⟩ := Finset.mem_filter.mp he
      have he_pos : 0 < e := (Finset.mem_Icc.mp he_icc).1
      have hrew : ∀ d ∈ U.filter (fun d => e ∣ d),
          lam d * (d : ℝ)⁻¹ = (muSieve d / SD) * ∑ k ∈ U.filter (fun k => d ∣ k), gSieve k := by
        intro d hd
        have hd_pos : 0 < d :=
          (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).1).1
        have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        dsimp only [lam]
        field_simp [hdR, hSD_pos.ne']
      rw [Finset.sum_congr rfl hrew]
      calc ∑ d ∈ U.filter (fun d => e ∣ d),
              (muSieve d / SD) * ∑ k ∈ U.filter (fun k => d ∣ k), gSieve k
          = ∑ d ∈ U.filter (fun d => e ∣ d),
              ∑ k ∈ U, if d ∣ k then (muSieve d / SD) * gSieve k else 0 := by
              refine Finset.sum_congr rfl fun d _ => ?_
              rw [Finset.mul_sum, ← Finset.sum_filter]
        _ = ∑ k ∈ U, ∑ d ∈ U.filter (fun d => e ∣ d),
              if d ∣ k then (muSieve d / SD) * gSieve k else 0 := Finset.sum_comm
        _ = ∑ k ∈ U, (if k = e then muSieve e * gSieve e / SD else 0) := by
              refine Finset.sum_congr rfl fun k hk => ?_
              obtain ⟨hk_icc, hk_sf, hk_cop⟩ := Finset.mem_filter.mp hk
              have hk_pos : 0 < k := (Finset.mem_Icc.mp hk_icc).1
              have hk_le : k ≤ D := (Finset.mem_Icc.mp hk_icc).2
              by_cases hek : e ∣ k
              · set q := k / e
                have hkq : e * q = k := Nat.mul_div_cancel' hek
                have hq_sf : Squarefree q :=
                  hk_sf.squarefree_of_dvd (by rw [← hkq]; exact dvd_mul_left q e)
                have hq_pos : 0 < q := Nat.pos_of_ne_zero hq_sf.ne_zero
                have heq_cop : e.Coprime q := by
                  rw [← hkq] at hk_sf; exact (Nat.squarefree_mul_iff.mp hk_sf).1
                have hinner : (∑ d ∈ U.filter (fun d => e ∣ d),
                    if d ∣ k then (muSieve d / SD) * gSieve k else 0) =
                    (muSieve e * gSieve k / SD) * ∑ r ∈ q.divisors, muSieve r := by
                  rw [← Finset.sum_filter, Finset.mul_sum]
                  symm
                  refine Finset.sum_bij (fun r _ => e * r) ?_ ?_ ?_ ?_
                  · intro r hr
                    obtain ⟨hrq, _⟩ := Nat.mem_divisors.mp hr
                    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrq hq_pos
                    have herdvd : e * r ∣ k := by rw [← hkq]; exact mul_dvd_mul_left e hrq
                    have her_sf : Squarefree (e * r) := hk_sf.squarefree_of_dvd herdvd
                    have her_cop : (e * r).Coprime (2 * p) := hk_cop.coprime_dvd_left herdvd
                    have her_le : e * r ≤ D := (Nat.le_of_dvd hk_pos herdvd).trans hk_le
                    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
                      ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos he_pos hr_pos, her_le⟩, her_sf, her_cop⟩,
                      dvd_mul_right e r⟩, herdvd⟩
                  · intro r₁ _ r₂ _ hEq; exact Nat.eq_of_mul_eq_mul_left he_pos hEq
                  · intro d hd
                    obtain ⟨hd1, hdk⟩ := Finset.mem_filter.mp hd
                    obtain ⟨_, hed⟩ := Finset.mem_filter.mp hd1
                    refine ⟨d / e, Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩, Nat.mul_div_cancel' hed⟩
                    have hmul : e * (d / e) ∣ e * q := by rwa [Nat.mul_div_cancel' hed, hkq]
                    exact (Nat.mul_dvd_mul_iff_left he_pos).mp hmul
                  · intro r hr
                    obtain ⟨hrq, _⟩ := Nat.mem_divisors.mp hr
                    have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hrq hq_pos
                    have her_cop : e.Coprime r := heq_cop.coprime_dvd_right hrq
                    have hmu_mul : muSieve (e * r) = muSieve e * muSieve r := by
                      unfold muSieve
                      have h1 : (e * r).primeFactors = e.primeFactors ∪ r.primeFactors :=
                        Nat.primeFactors_mul he_pos.ne' hr_pos.ne'
                      have hdisj : Disjoint e.primeFactors r.primeFactors := by
                        rw [Finset.disjoint_left]
                        intro q' hqe hqr
                        have hqp := Nat.prime_of_mem_primeFactors hqe
                        have hdvd : q' ∣ e.gcd r :=
                          Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hqe) (Nat.dvd_of_mem_primeFactors hqr)
                        rw [her_cop.gcd_eq_one] at hdvd
                        exact hqp.ne_one (Nat.dvd_one.mp hdvd)
                      rw [h1, Finset.card_union_of_disjoint hdisj, pow_add]
                    rw [hmu_mul]
                    ring
                rw [hinner]
                have hmob := sum_divisors_mobius hq_sf
                change ∑ r ∈ q.divisors, muSieve r = if q = 1 then 1 else 0 at hmob
                rw [hmob]
                by_cases hke : k = e
                · subst hke
                  have hq1 : q = 1 := Nat.div_self he_pos
                  rw [if_pos rfl, if_pos hq1, mul_one]
                · have hqne1 : q ≠ 1 := by
                    intro hq1; rw [hq1, mul_one] at hkq; exact hke hkq.symm
                  rw [if_neg hke, if_neg hqne1, mul_zero]
              · have hke : k ≠ e := fun h => hek (h ▸ dvd_rfl)
                rw [if_neg hke]
                refine Finset.sum_eq_zero fun d hd => ?_
                have hed : e ∣ d := (Finset.mem_filter.mp hd).2
                rw [if_neg fun hdk => hek (hed.trans hdk)]
        _ = muSieve e * gSieve e / SD := by simp [he]
    calc ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹
        = ∑ d₁ ∈ U, ∑ d₂ ∈ U,
            lam d₁ * lam d₂ * ((d₁ : ℝ)⁻¹ * (d₂ : ℝ)⁻¹ * ∑ e ∈ (d₁.gcd d₂).divisors, hSieve e) := by
            refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
            have hd1_sf := (Finset.mem_filter.mp hd₁).2.1
            have hd2_sf := (Finset.mem_filter.mp hd₂).2.1
            have hg_sf : Squarefree (d₁.gcd d₂) := hd1_sf.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)
            rw [sum_divisors_hSieve hg_sf]
            have hd10 : (d₁ : ℝ) ≠ 0 := by exact_mod_cast hd1_sf.ne_zero
            have hd20 : (d₂ : ℝ) ≠ 0 := by exact_mod_cast hd2_sf.ne_zero
            have hl0 : ((d₁.lcm d₂ : ℕ) : ℝ) ≠ 0 := by
              exact_mod_cast Nat.lcm_ne_zero hd1_sf.ne_zero hd2_sf.ne_zero
            have hmul : ((d₁.gcd d₂ : ℕ) : ℝ) * ((d₁.lcm d₂ : ℕ) : ℝ) = (d₁ : ℝ) * (d₂ : ℝ) := by
              exact_mod_cast Nat.gcd_mul_lcm d₁ d₂
            congr 1
            field_simp [hd10, hd20, hl0]
            linarith
      _ = ∑ d₁ ∈ U, ∑ d₂ ∈ U, ∑ e ∈ U,
            if e ∣ d₁ ∧ e ∣ d₂ then hSieve e * (lam d₁ * (d₁ : ℝ)⁻¹) * (lam d₂ * (d₂ : ℝ)⁻¹) else 0 := by
            refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
            obtain ⟨hd1_icc, hd1_sf, hd1_cop⟩ := Finset.mem_filter.mp hd₁
            have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd1_icc).1
            have hd1_le : d₁ ≤ D := (Finset.mem_Icc.mp hd1_icc).2
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_filter]
            have hfilt_eq : U.filter (fun e => e ∣ d₁ ∧ e ∣ d₂) = (d₁.gcd d₂).divisors := by
              ext e
              rw [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
              constructor
              · rintro ⟨_, h1, h2⟩; exact ⟨⟨h1, h2⟩, Nat.gcd_ne_zero_left hd1_sf.ne_zero⟩
              · rintro ⟨⟨h1, h2⟩, _⟩
                refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
                  ⟨Nat.pos_of_dvd_of_pos h1 hd1_pos, (Nat.le_of_dvd hd1_pos h1).trans hd1_le⟩,
                  hd1_sf.squarefree_of_dvd h1, hd1_cop.coprime_dvd_left h1⟩, h1, h2⟩
            rw [hfilt_eq]
            refine Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ e ∈ U, hSieve e * (∑ d ∈ U.filter (fun d => e ∣ d), lam d * (d : ℝ)⁻¹) ^ 2 := by
            trans ∑ d₁ ∈ U, ∑ e ∈ U, ∑ d₂ ∈ U,
                if e ∣ d₁ ∧ e ∣ d₂ then hSieve e * (lam d₁ * (d₁ : ℝ)⁻¹) * (lam d₂ * (d₂ : ℝ)⁻¹) else 0
            · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun e _ => ?_
              have hsq : hSieve e * (∑ d ∈ U.filter (fun d => e ∣ d), lam d * (d : ℝ)⁻¹) ^ 2 =
                  ∑ d₁ ∈ U.filter (fun d => e ∣ d), ∑ d₂ ∈ U.filter (fun d => e ∣ d),
                    hSieve e * (lam d₁ * (d₁ : ℝ)⁻¹) * (lam d₂ * (d₂ : ℝ)⁻¹) := by
                rw [sq, Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun d₁ _ => ?_
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun d₂ _ => by ring
              rw [hsq]
              conv_rhs => rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun d₁ _ => ?_
              by_cases h1 : e ∣ d₁
              · rw [if_pos h1]
                conv_rhs => rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun d₂ _ => ?_
                by_cases h2 : e ∣ d₂ <;> simp [h1, h2]
              · rw [if_neg h1]
                exact Finset.sum_eq_zero fun d₂ _ => by simp [h1]
      _ = ∑ e ∈ U, gSieve e / SD ^ 2 := by
            refine Finset.sum_congr rfl fun e he => ?_
            rw [hye e he]
            have hmu2 : muSieve e ^ 2 = 1 := by
              unfold muSieve; rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
            have hhg := hSieve_mul_gSieve (Finset.mem_filter.mp he).2.2
            have hcalc : hSieve e * (muSieve e * gSieve e / SD) ^ 2 =
                (hSieve e * gSieve e) * (muSieve e ^ 2) * gSieve e / SD ^ 2 := by ring
            rw [hcalc, hhg, hmu2, one_mul, one_mul]
      _ = SD⁻¹ := by
            rw [← Finset.sum_div]
            change SD / SD ^ 2 = SD⁻¹
            field_simp [hSD_pos.ne']
  exact ⟨hSD_pos, hlam1, hlam_le, hdiag⟩

-- ### Part 4: Elementary lower bound on SD

private lemma harmonic_two_pow_ge (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (1 : ℕ) (2 ^ k), (n : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Icc (2 ^ k + 1) (2 ^ (k + 1)) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      rw [pow_succ]
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Icc (2 ^ k + 1) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      have := (Finset.mem_Icc.mp h1).2
      have := (Finset.mem_Icc.mp h2).1
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hblock : (1 : ℝ) / 2 ≤ ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (n : ℝ)⁻¹ := by
      have hcard : (Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1))).card = 2 ^ k := by
        rw [Nat.card_Icc, pow_succ]; omega
      have hle : ∑ _n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ ≤
          ∑ n ∈ Finset.Icc (2 ^ k + 1 : ℕ) (2 ^ (k + 1)), (n : ℝ)⁻¹ := by
        refine Finset.sum_le_sum fun n hn => ?_
        have hn1 : (0 : ℝ) < n := by
          have := (Finset.mem_Icc.mp hn).1
          exact_mod_cast (show 0 < n by omega)
        have hn2 : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by
          exact_mod_cast (Finset.mem_Icc.mp hn).2
        exact inv_anti₀ hn1 hn2
      rw [Finset.sum_const, hcard, nsmul_eq_mul] at hle
      have hpow : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
        push_cast [pow_succ]; ring
      have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
      have heq : ((2 ^ k : ℕ) : ℝ) * ((2 ^ (k + 1) : ℕ) : ℝ)⁻¹ = 1 / 2 := by
        rw [hpow]; field_simp [hpos.ne']
      linarith
    push_cast
    linarith

private lemma sum_inv_sq_le_two (D : ℕ) :
    ∑ b ∈ Finset.Icc 1 D, ((b : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      ∑ b ∈ Finset.Icc 1 m, ((b : ℝ) ^ 2)⁻¹ ≤ 2 - (m : ℝ)⁻¹ := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
      have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      rw [hsplit, Finset.sum_insert hnot]
      have hmR : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1R : (0 : ℝ) < (m : ℝ) + 1 := by linarith
      have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (m : ℝ)⁻¹ - ((m + 1 : ℕ) : ℝ)⁻¹ := by
        push_cast
        rw [inv_sub_inv hmR.ne' hm1R.ne']
        have : (m : ℝ) + 1 - m = 1 := by ring
        rw [this, one_div]
        exact inv_anti₀ (mul_pos hmR hm1R) (by nlinarith)
      linarith
  rcases Nat.eq_zero_or_pos D with rfl | hpos
  · simp
  · have h := hstrong D hpos
    have : (0 : ℝ) ≤ (D : ℝ)⁻¹ := by positivity
    linarith

private lemma sum_div_inv_le {D q : ℕ} (hq : 0 < q) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => q ∣ n), (n : ℝ)⁻¹ ≤
      (q : ℝ)⁻¹ * ∑ j ∈ Finset.Icc 1 D, (j : ℝ)⁻¹ := by
  rw [Finset.mul_sum]
  have hinj : Set.InjOn (fun n => n / q) ↑((Finset.Icc 1 D).filter (fun n => q ∣ n)) := by
    intro a ha b hb hEq
    dsimp only at hEq
    have hda : q ∣ a := (Finset.mem_filter.mp ha).2
    have hdb : q ∣ b := (Finset.mem_filter.mp hb).2
    rw [← Nat.mul_div_cancel' hda, ← Nat.mul_div_cancel' hdb, hEq]
  have hsub : ((Finset.Icc 1 D).filter (fun n => q ∣ n)).image (fun n => n / q) ⊆ Finset.Icc 1 D := by
    intro j hj
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨hnicc, hqd⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hnicc
    have hqle : q ≤ n := Nat.le_of_dvd (by omega) hqd
    exact Finset.mem_Icc.mpr ⟨Nat.div_pos hqle hq, (Nat.div_le_self n q).trans hnD⟩
  have hrew : ∑ n ∈ (Finset.Icc 1 D).filter (fun n => q ∣ n), (n : ℝ)⁻¹ =
      ∑ j ∈ ((Finset.Icc 1 D).filter (fun n => q ∣ n)).image (fun n => n / q),
        (q : ℝ)⁻¹ * (j : ℝ)⁻¹ := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hqd : q ∣ n := (Finset.mem_filter.mp hn).2
    have heq : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hqd).symm
    rw [heq, mul_inv]
  rw [hrew]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity

private lemma sum_coprime_inv_le_two_mul_sqfree (D M : ℕ) :
    ∑ n ∈ (Finset.Icc 1 D).filter (fun n => n.Coprime M), (n : ℝ)⁻¹ ≤
      2 * ∑ c ∈ (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime M), (c : ℝ)⁻¹ := by
  set S_cop := (Finset.Icc 1 D).filter (fun n => n.Coprime M)
  set U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime M)
  set f : ℕ × ℕ → ℕ := fun bc => bc.1 ^ 2 * bc.2
  have hsub : S_cop ⊆ ((Finset.Icc 1 D) ×ˢ U).image f := by
    intro n hn
    obtain ⟨hnicc, hncop⟩ := Finset.mem_filter.mp hn
    obtain ⟨hn1, hnD⟩ := Finset.mem_Icc.mp hnicc
    obtain ⟨b, c, hb, hc, hcsf, hneq⟩ := exists_sq_mul_squarefree (by omega : 0 < n)
    have hb_le : b ≤ D := by
      have h1 : b ≤ b ^ 2 := by nlinarith
      have h2 : b ^ 2 ≤ b ^ 2 * c := Nat.le_mul_of_pos_right _ hc
      omega
    have hc_le : c ≤ D := by
      have h1 : 1 ≤ b ^ 2 := by nlinarith
      have h2 : c ≤ b ^ 2 * c := Nat.le_mul_of_pos_left _ h1
      omega
    have hc_cop : c.Coprime M := by
      rw [hneq] at hncop
      exact (Nat.coprime_mul_iff_left.mp hncop).2
    exact Finset.mem_image.mpr ⟨(b, c),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hb, hb_le⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hc, hc_le⟩, hcsf, hc_cop⟩⟩, hneq.symm⟩
  calc ∑ n ∈ S_cop, (n : ℝ)⁻¹
      ≤ ∑ n ∈ ((Finset.Icc 1 D) ×ˢ U).image f, (n : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ bc ∈ (Finset.Icc 1 D) ×ˢ U, ((f bc : ℕ) : ℝ)⁻¹ :=
        sum_image_le_of_nonneg _ f (fun n : ℕ => (n : ℝ)⁻¹) (fun _ => by positivity)
    _ = (∑ b ∈ Finset.Icc 1 D, ((b : ℝ) ^ 2)⁻¹) * (∑ c ∈ U, (c : ℝ)⁻¹) := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        dsimp only [f]
        push_cast
        rw [mul_inv]
    _ ≤ 2 * ∑ c ∈ U, (c : ℝ)⁻¹ := by
        refine mul_le_mul_of_nonneg_right (sum_inv_sq_le_two D) ?_
        exact Finset.sum_nonneg fun _ _ => by positivity

private lemma lower_bound_SD {p : ℕ} (h64 : 64 ≤ p) (hp : p.Prime) :
    let D := 2 ^ (p / 8)
    let U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime (2 * p))
    (p : ℝ) / 144 ≤ ∑ e ∈ U, gSieve e := by
  intro D U
  set H : ℝ := ∑ n ∈ Finset.Icc 1 D, (n : ℝ)⁻¹
  have hH_ge : (p : ℝ) / 18 ≤ H := by
    have hdy := harmonic_two_pow_ge (p / 8)
    have hpk : (p : ℝ) ≤ 9 * ((p / 8 : ℕ) : ℝ) := by
      have : p ≤ 9 * (p / 8) := by omega
      exact_mod_cast this
    linarith
  set S_cop := (Finset.Icc 1 D).filter (fun n => n.Coprime (2 * p))
  have hcop_ge : H / 4 ≤ ∑ n ∈ S_cop, (n : ℝ)⁻¹ := by
    set S2 := (Finset.Icc 1 D).filter (fun n => 2 ∣ n)
    set Sp := (Finset.Icc 1 D).filter (fun n => p ∣ n)
    have hcov : Finset.Icc 1 D ⊆ S_cop ∪ (S2 ∪ Sp) := by
      intro n hn
      by_cases h2 : 2 ∣ n
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, h2⟩))
      · by_cases hpd : p ∣ n
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hn, hpd⟩))
        · refine Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hn, ?_⟩)
          have hc2 : n.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
          have hcp : n.Coprime p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          exact hc2.mul_right hcp
    have hnn : ∀ n : ℕ, 0 ≤ (n : ℝ)⁻¹ := fun _ => by positivity
    have hunion : ∀ A B : Finset ℕ,
        ∑ n ∈ A ∪ B, (n : ℝ)⁻¹ ≤ (∑ n ∈ A, (n : ℝ)⁻¹) + ∑ n ∈ B, (n : ℝ)⁻¹ := by
      intro A B
      have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun n : ℕ => (n : ℝ)⁻¹)
      have h0 : 0 ≤ ∑ n ∈ A ∩ B, (n : ℝ)⁻¹ := Finset.sum_nonneg fun n _ => hnn n
      linarith
    have hle1 : H ≤ ∑ n ∈ S_cop ∪ (S2 ∪ Sp), (n : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hcov fun n _ _ => hnn n
    have hle2 : ∑ n ∈ S_cop ∪ (S2 ∪ Sp), (n : ℝ)⁻¹ ≤
        (∑ n ∈ S_cop, (n : ℝ)⁻¹) + ((∑ n ∈ S2, (n : ℝ)⁻¹) + (∑ n ∈ Sp, (n : ℝ)⁻¹)) := by
      linarith [hunion S_cop (S2 ∪ Sp), hunion S2 Sp]
    have hS2 : ∑ n ∈ S2, (n : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ * H := sum_div_inv_le (by decide)
    have hSp : ∑ n ∈ Sp, (n : ℝ)⁻¹ ≤ (p : ℝ)⁻¹ * H := sum_div_inv_le hp.pos
    have hp_inv : (p : ℝ)⁻¹ ≤ 1 / 4 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by exact_mod_cast (show 4 ≤ p by omega))
    have hHnn : 0 ≤ H := Finset.sum_nonneg fun _ _ => by positivity
    have hSp4 : (p : ℝ)⁻¹ * H ≤ (1 / 4 : ℝ) * H := mul_le_mul_of_nonneg_right hp_inv hHnn
    linarith
  have hfac : ∑ n ∈ S_cop, (n : ℝ)⁻¹ ≤ 2 * ∑ c ∈ U, (c : ℝ)⁻¹ :=
    sum_coprime_inv_le_two_mul_sqfree D (2 * p)
  have hU_le : ∑ c ∈ U, (c : ℝ)⁻¹ ≤ ∑ e ∈ U, gSieve e := by
    refine Finset.sum_le_sum fun c hc => ?_
    obtain ⟨_, hcsf, hccop⟩ := Finset.mem_filter.mp hc
    exact inv_le_gSieve hcsf hccop
  linarith

-- ### Part 5: Exponential vs polynomial error bound

private lemma error_bound_nat {p : ℕ} (h64 : 64 ≤ p) :
    (2 ^ (p / 8) + (2 ^ (p / 8)) ^ 2) * p ^ 2 ≤ 2 ^ ((p + 1) / 2) := by
  have hmain : ∀ m : ℕ, 16 ≤ m → 2 * (4 * m + 3) ^ 2 ≤ 2 ^ m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m hm ih =>
      rw [pow_succ' 2 m]
      have hquad : 2 * (4 * (m + 1) + 3) ^ 2 ≤ 2 * (2 * (4 * m + 3) ^ 2) := by nlinarith
      exact hquad.trans (Nat.mul_le_mul_left 2 ih)
  set m := p / 4
  have hm16 : 16 ≤ m := by dsimp [m]; omega
  have hp_le : p ≤ 4 * m + 3 := by dsimp [m]; omega
  have h1 : 2 ^ (p / 8) + (2 ^ (p / 8)) ^ 2 ≤ 2 * (2 ^ (p / 8)) ^ 2 := by
    have hpos : 1 ≤ 2 ^ (p / 8) := Nat.one_le_two_pow
    nlinarith
  have h2 : (2 ^ (p / 8)) ^ 2 = 2 ^ (2 * (p / 8)) := by rw [← pow_mul, mul_comm]
  have hexp : 2 * (p / 8) + m ≤ (p + 1) / 2 := by dsimp [m]; omega
  calc (2 ^ (p / 8) + (2 ^ (p / 8)) ^ 2) * p ^ 2
      ≤ (2 * 2 ^ (2 * (p / 8))) * (4 * m + 3) ^ 2 := by
        rw [← h2]
        exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left hp_le 2)
    _ = 2 ^ (2 * (p / 8)) * (2 * (4 * m + 3) ^ 2) := by ring
    _ ≤ 2 ^ (2 * (p / 8)) * 2 ^ m := Nat.mul_le_mul_left _ (hmain m hm16)
    _ = 2 ^ (2 * (p / 8) + m) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ ((p + 1) / 2) := Nat.pow_le_pow_right (by decide) hexp

-- ### Part 6: Combine sieve estimate to prove H1

private theorem main_proof :
    OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1.H1
  dsimp only
  refine ⟨145, by norm_num, fun p h64 hp => ?_⟩
  set W : ℕ := 2 ^ ((p + 1) / 2)
  set N : ℕ := W / p
  set D : ℕ := 2 ^ (p / 8)
  have hD : 1 ≤ D := Nat.one_le_two_pow
  set U := (Finset.Icc 1 D).filter (fun d => Squarefree d ∧ d.Coprime (2 * p))
  set SD : ℝ := ∑ e ∈ U, gSieve e
  let lam : ℕ → ℝ := fun d =>
    (muSieve d * (d : ℝ) / SD) * ∑ e ∈ U.filter (fun e => d ∣ e), gSieve e
  obtain ⟨hSD_pos, hlam1, hlam_le, hdiag⟩ := selberg_main_and_lam_bound (p := p) hD
  change 0 < SD at hSD_pos
  change lam 1 = 1 at hlam1
  change ∀ d ∈ U, |lam d| ≤ 1 at hlam_le
  change ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹ = SD⁻¹ at hdiag
  set I := (Finset.Icc 1 N).filter (fun k => (2 * p * k + 1).Prime)
  set I_small := I.filter (fun k => 2 * p * k + 1 ≤ D)
  set I_big := I.filter (fun k => ¬ (2 * p * k + 1 ≤ D))
  have hI_split : I.card = I_small.card + I_big.card :=
    (Finset.card_filter_add_card_filter_not (s := I) (fun k => 2 * p * k + 1 ≤ D)).symm
  have hsmall_le : I_small.card ≤ D := by
    have hsub : I_small ⊆ Finset.Icc 1 D := by
      intro k hk
      obtain ⟨hkI, hkD⟩ := Finset.mem_filter.mp hk
      have hk1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hkI).1).1
      exact Finset.mem_Icc.mpr ⟨hk1, by nlinarith [hp.pos]⟩
    exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
  have hbig_le : (I_big.card : ℝ) ≤
      ∑ k ∈ Finset.Icc 1 N, (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) ^ 2 := by
    have h1U : 1 ∈ U := by
      simp only [U, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨le_rfl, hD⟩, squarefree_one, Nat.coprime_one_left (2 * p)⟩
    have hsub : I_big ⊆ Finset.Icc 1 N := fun k hk =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).1
    calc (I_big.card : ℝ)
        = ∑ _k ∈ I_big, (1 : ℝ) := by simp
      _ = ∑ k ∈ I_big, (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) ^ 2 := by
          refine Finset.sum_congr rfl fun k hk => ?_
          obtain ⟨hkI, hkbig⟩ := Finset.mem_filter.mp hk
          have hqprime : (2 * p * k + 1).Prime := (Finset.mem_filter.mp hkI).2
          have hsum1 : (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) = lam 1 := by
            rw [Finset.sum_eq_single_of_mem 1 h1U]
            · simp
            · intro d hd hd1
              rw [if_neg]
              intro hdvd
              have hdD : d ≤ D := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
              rcases hqprime.eq_one_or_self_of_dvd d hdvd with h1 | hself
              · exact hd1 h1
              · omega
          rw [hsum1, hlam1, one_pow]
      _ ≤ ∑ k ∈ Finset.Icc 1 N, (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  have hexpand :
      (∑ k ∈ Finset.Icc 1 N, (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) ^ 2) =
      ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        (((Finset.Icc 1 N).filter (fun k => d₁.lcm d₂ ∣ 2 * p * k + 1)).card : ℝ) := by
    have hsq : ∀ k : ℕ, (∑ d ∈ U, if d ∣ 2 * p * k + 1 then lam d else 0) ^ 2 =
        ∑ d₁ ∈ U, ∑ d₂ ∈ U,
          if d₁.lcm d₂ ∣ 2 * p * k + 1 then lam d₁ * lam d₂ else 0 := by
      intro k
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h1 : d₁ ∣ 2 * p * k + 1 <;> by_cases h2 : d₂ ∣ 2 * p * k + 1 <;>
        simp [Nat.lcm_dvd_iff, h1, h2]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hsieve_le :
      (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
        (((Finset.Icc 1 N).filter (fun k => d₁.lcm d₂ ∣ 2 * p * k + 1)).card : ℝ)) ≤
      (N : ℝ) * SD⁻¹ + (D : ℝ) ^ 2 := by
    set R : ℕ → ℕ → ℝ := fun d₁ d₂ =>
      (((Finset.Icc 1 N).filter (fun k => d₁.lcm d₂ ∣ 2 * p * k + 1)).card : ℝ) -
        (N : ℝ) * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹
    have hsplit_sum :
        (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ *
          (((Finset.Icc 1 N).filter (fun k => d₁.lcm d₂ ∣ 2 * p * k + 1)).card : ℝ)) =
        (N : ℝ) * (∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * ((d₁.lcm d₂ : ℕ) : ℝ)⁻¹) +
          ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * R d₁ d₂ := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      dsimp only [R]
      ring
    rw [hsplit_sum, hdiag]
    have herr : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * R d₁ d₂ ≤ (D : ℝ) ^ 2 := by
      have hterm : ∀ d₁ ∈ U, ∀ d₂ ∈ U, lam d₁ * lam d₂ * R d₁ d₂ ≤ 1 := by
        intro d₁ hd₁ d₂ hd₂
        have hd1_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
        have hd2_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
        have hd1_cop : d₁.Coprime (2 * p) := (Finset.mem_filter.mp hd₁).2.2
        have hd2_cop : d₂.Coprime (2 * p) := (Finset.mem_filter.mp hd₂).2.2
        have hl_pos : 0 < d₁.lcm d₂ := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd1_pos.ne' hd2_pos.ne')
        have hl_cop : (d₁.lcm d₂).Coprime (2 * p) :=
          (hd1_cop.mul_left hd2_cop).coprime_dvd_left (Nat.lcm_dvd_mul d₁ d₂)
        have hR : |R d₁ d₂| ≤ 1 := by
          have h := count_ap_div_approx (N := N) hl_pos hl_cop
          simpa only [R, div_eq_mul_inv] using h
        calc lam d₁ * lam d₂ * R d₁ d₂
            ≤ |lam d₁ * lam d₂ * R d₁ d₂| := le_abs_self _
          _ = |lam d₁| * |lam d₂| * |R d₁ d₂| := by rw [abs_mul, abs_mul]
          _ ≤ 1 * 1 * 1 := by
              refine mul_le_mul (mul_le_mul (hlam_le d₁ hd₁) (hlam_le d₂ hd₂) (abs_nonneg _) zero_le_one)
                hR (abs_nonneg _) (by norm_num)
          _ = 1 := by norm_num
      have hsum1 : ∑ d₁ ∈ U, ∑ d₂ ∈ U, lam d₁ * lam d₂ * R d₁ d₂ ≤
          ∑ _d₁ ∈ U, ∑ _d₂ ∈ U, (1 : ℝ) :=
        Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂
      have hU_le : (U.card : ℝ) ≤ (D : ℝ) := by
        have hsub : U ⊆ Finset.Icc 1 D := Finset.filter_subset _ _
        have hc : U.card ≤ D := (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
        exact_mod_cast hc
      have hconst : (∑ _d₁ ∈ U, ∑ _d₂ ∈ U, (1 : ℝ)) = (U.card : ℝ) ^ 2 := by
        simp [sq]
      rw [hconst] at hsum1
      exact hsum1.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 2)
    linarith
  have hI_bound : (I.card : ℝ) ≤ (N : ℝ) * SD⁻¹ + (D : ℝ) + (D : ℝ) ^ 2 := by
    have hI_cast : (I.card : ℝ) = (I_small.card : ℝ) + (I_big.card : ℝ) := by exact_mod_cast hI_split
    have hsmR : (I_small.card : ℝ) ≤ (D : ℝ) := by exact_mod_cast hsmall_le
    rw [hI_cast]
    linarith [hbig_le.trans (hexpand.le.trans hsieve_le)]
  have hSD_lb : (p : ℝ) / 144 ≤ SD := lower_bound_SD h64 hp
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hmain_term : (N : ℝ) * SD⁻¹ * (p : ℝ) ^ 2 ≤ 144 * (W : ℝ) := by
    have hNp : (N : ℝ) * (p : ℝ) ≤ (W : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self W p
    have hinv : SD⁻¹ ≤ 144 / (p : ℝ) := by
      rw [inv_le_comm₀ hSD_pos (by positivity)]
      simpa [one_div, inv_div] using hSD_lb
    calc (N : ℝ) * SD⁻¹ * (p : ℝ) ^ 2
        ≤ (N : ℝ) * (144 / (p : ℝ)) * (p : ℝ) ^ 2 := by
          gcongr
      _ = 144 * ((N : ℝ) * (p : ℝ)) := by field_simp [hp_pos.ne']
      _ ≤ 144 * (W : ℝ) := by gcongr
  have herr_term : ((D : ℝ) + (D : ℝ) ^ 2) * (p : ℝ) ^ 2 ≤ (W : ℝ) := by
    exact_mod_cast error_bound_nat h64
  calc (I.card : ℝ) * (p : ℝ) ^ 2
      ≤ ((N : ℝ) * SD⁻¹ + (D : ℝ) + (D : ℝ) ^ 2) * (p : ℝ) ^ 2 := by gcongr
    _ = (N : ℝ) * SD⁻¹ * (p : ℝ) ^ 2 + ((D : ℝ) + (D : ℝ) ^ 2) * (p : ℝ) ^ 2 := by ring
    _ ≤ 144 * (W : ℝ) + (W : ℝ) := add_le_add hmain_term herr_term
    _ = 145 * (W : ℝ) := by ring

end LPWH1

theorem OMA.solution : OMA.R_wp_lenstra_pomerance_wagstaff_conjecture_R1_H2_R1_H2_R1.H1 :=
  LPWH1.main_proof
