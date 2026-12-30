import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
Proof of `TwinPrimes.twin_primes.R2.H1.R4.H4.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R2.H3.R1.H1.R1.H2.R1.H1.R1.H1.R1.H1.R1.H4`.

Bounds each Dirichlet convolution factor `f` in the Heath-Brown list `β false` (length `≤ 12`) by
`1 + log (2*x)` on divisors of `m ≤ 2*x`, and bounds `m.divisors.card ≤ 2^Ω(m) ≤ (log x)^2`
for `m` coprime to all primes `< z = x^(1 / log (log x))`, yielding
`|β false m| ≤ ((1 + log (2*x)) * (log x)^2)^12`.
-/

open Filter Finset Real
open scoped Classical BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

private lemma card_divisors_le_two_pow_primeFactorsList :
    ∀ m : ℕ, 0 < m → m.divisors.card ≤ 2 ^ m.primeFactorsList.length := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    rcases eq_or_ne m 1 with rfl | hm1
    · norm_num
    · set p := m.minFac
      have hp : p.Prime := Nat.minFac_prime hm1
      have hpm : p ∣ m := Nat.minFac_dvd m
      obtain ⟨k, hk_eq⟩ := hpm
      have hk_pos : 0 < k := by
        by_contra hk0
        have : k = 0 := by omega
        rw [this, mul_zero] at hk_eq
        omega
      have hk_lt : k < m := by
        have hp2 : 2 ≤ p := hp.two_le
        nlinarith
      have hsub : m.divisors ⊆ k.divisors ∪ k.divisors.image (p * ·) := by
        intro d hd
        have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
        rw [hk_eq] at hdm
        by_cases hpd : p ∣ d
        · obtain ⟨d', rfl⟩ := hpd
          have hd'k : d' ∣ k := (mul_dvd_mul_iff_left hp.ne_zero).mp hdm
          exact mem_union_right _ (mem_image.mpr ⟨d', Nat.mem_divisors.mpr ⟨hd'k, hk_pos.ne'⟩, rfl⟩)
        · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
          have hdk : d ∣ k := hcop.dvd_of_dvd_mul_left hdm
          exact mem_union_left _ (Nat.mem_divisors.mpr ⟨hdk, hk_pos.ne'⟩)
      have hcard : m.divisors.card ≤ 2 * k.divisors.card := by
        calc
          m.divisors.card ≤ (k.divisors ∪ k.divisors.image (p * ·)).card := card_le_card hsub
          _ ≤ k.divisors.card + (k.divisors.image (p * ·)).card := card_union_le _ _
          _ ≤ k.divisors.card + k.divisors.card := Nat.add_le_add_left card_image_le _
          _ = 2 * k.divisors.card := by ring
      have hlen : m.primeFactorsList.length = k.primeFactorsList.length + 1 := by
        rw [hk_eq]
        have hperm := Nat.perm_primeFactorsList_mul hp.ne_zero hk_pos.ne'
        rw [hperm.length_eq, List.length_append, Nat.primeFactorsList_prime hp]
        simp only [List.length_singleton]
        omega
      rw [hlen, pow_succ']
      exact hcard.trans (Nat.mul_le_mul_left 2 (ih k hk_lt hk_pos))

private lemma pow_length_le_list_prod {z : ℝ} (hz : 0 ≤ z) :
    ∀ l : List ℕ, (∀ p ∈ l, z ≤ (p : ℝ)) → z ^ l.length ≤ (l.prod : ℝ) := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons p t ih =>
    intro h
    simp only [List.length_cons, List.prod_cons, Nat.cast_mul, pow_succ']
    have hp : z ≤ (p : ℝ) := h p (List.mem_cons_self ..)
    have ht : z ^ t.length ≤ (t.prod : ℝ) := ih fun q hq => h q (List.mem_cons_of_mem p hq)
    exact mul_le_mul hp ht (pow_nonneg hz _) (le_trans hz hp)

private lemma list_prod_arith_bound (L : List (ArithmeticFunction ℝ)) (M D : ℝ)
    (hM : 0 ≤ M) (hD : 0 ≤ D) :
    ∀ m : ℕ, 0 < m → (m.divisors.card : ℝ) ≤ D →
      (∀ f ∈ L, ∀ d : ℕ, d ∣ m → |f d| ≤ M) →
      |L.prod m| ≤ (M * D) ^ L.length := by
  induction L with
  | nil =>
    intro m _ _ _
    simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
    split_ifs <;> norm_num
  | cons f L' ih =>
    intro m hm hDm hf
    rw [List.prod_cons, ArithmeticFunction.mul_apply, List.length_cons, pow_succ']
    have hstep :
        |∑ xy ∈ m.divisorsAntidiagonal, f xy.1 * L'.prod xy.2| ≤
        ∑ xy ∈ m.divisorsAntidiagonal, M * (M * D) ^ L'.length := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (sum_le_sum fun xy hxy => ?_)
      rw [abs_mul]
      obtain ⟨hxy_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hxy
      have hx_dvd : xy.1 ∣ m := ⟨xy.2, hxy_mul.symm⟩
      have hy_dvd : xy.2 ∣ m := ⟨xy.1, by rw [mul_comm]; exact hxy_mul.symm⟩
      have hy_pos : 0 < xy.2 := by
        by_contra hy0
        have : xy.2 = 0 := by omega
        rw [this, mul_zero] at hxy_mul
        omega
      have hDy : (xy.2.divisors.card : ℝ) ≤ D := by
        have hsub : xy.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hy_dvd
        have hle : (xy.2.divisors.card : ℝ) ≤ (m.divisors.card : ℝ) := by
          exact_mod_cast card_le_card hsub
        exact hle.trans hDm
      have hf1 : |f xy.1| ≤ M := hf f (List.mem_cons_self ..) xy.1 hx_dvd
      have hf2 : |L'.prod xy.2| ≤ (M * D) ^ L'.length :=
        ih xy.2 hy_pos hDy fun g hg d hd =>
          hf g (List.mem_cons_of_mem f hg) d (dvd_trans hd hy_dvd)
      exact mul_le_mul hf1 hf2 (abs_nonneg _) hM
    refine hstep.trans ?_
    rw [sum_const, nsmul_eq_mul]
    have hcard_anti : m.divisorsAntidiagonal.card ≤ m.divisors.card := by
      refine Finset.card_le_card_of_injOn Prod.fst (fun xy hxy => ?_) (fun xy₁ h₁ xy₂ h₂ heq => ?_)
      · obtain ⟨hmul, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hxy
        exact Nat.mem_divisors.mpr ⟨⟨xy.2, hmul.symm⟩, hne⟩
      · obtain ⟨hmul1, _⟩ := Nat.mem_divisorsAntidiagonal.mp h₁
        obtain ⟨hmul2, _⟩ := Nat.mem_divisorsAntidiagonal.mp h₂
        have hx1_ne : xy₁.1 ≠ 0 := by
          intro h0
          rw [h0, zero_mul] at hmul1
          omega
        ext
        · exact heq
        · exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hx1_ne) (hmul1.trans (by rw [heq]; exact hmul2.symm))
    have hcardR : (m.divisorsAntidiagonal.card : ℝ) ≤ D :=
      (by exact_mod_cast hcard_anti : (m.divisorsAntidiagonal.card : ℝ) ≤ (m.divisors.card : ℝ)).trans hDm
    have hnn : 0 ≤ M * (M * D) ^ L'.length := by positivity
    calc
      (m.divisorsAntidiagonal.card : ℝ) * (M * (M * D) ^ L'.length)
          ≤ D * (M * (M * D) ^ L'.length) := mul_le_mul_of_nonneg_right hcardR hnn
      _ = M * D * (M * D) ^ L'.length := by ring

private lemma mem_zipWith_exists {α β γ : Type*} (f : α → β → γ) :
    ∀ {l₁ : List α} {l₂ : List β} {c : γ}, c ∈ List.zipWith f l₁ l₂ →
      ∃ a ∈ l₁, ∃ b ∈ l₂, f a b = c
  | [], _, _, h => by simp at h
  | _, [], _, h => by simp at h
  | a :: t₁, b :: t₂, c, h => by
    simp only [List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | ht
    · exact ⟨a, List.mem_cons_self .., b, List.mem_cons_self .., rfl⟩
    · rcases mem_zipWith_exists f ht with ⟨a', ha', b', hb', rfl⟩
      exact ⟨a', List.mem_cons_of_mem a ha', b', List.mem_cons_of_mem b hb', rfl⟩

theorem OMA.solution :
    OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R2_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
  filter_upwards [eventually_ge_atTop (Real.exp (Real.exp 4))] with x hx
  intro z P G o b lab A W β m hm hmx hcop
  set L : List (ArithmeticFunction ℝ) :=
    ((W.zip lab).filter (fun p => p.2 == false)).map Prod.fst
  -- Basic bounds on log x, log (log x), z
  have hexp4 : (4 : ℝ) ≤ Real.exp 4 := by
    have := Real.add_one_le_exp (4 : ℝ)
    linarith
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
  have hlogx_ge : Real.exp 4 ≤ log x := by
    have := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at this
  have hlogx_ge4 : (4 : ℝ) ≤ log x := le_trans hexp4 hlogx_ge
  have hlogx_pos : 0 < log x := by linarith
  have hllx_ge4 : (4 : ℝ) ≤ log (log x) := by
    have := Real.log_le_log (Real.exp_pos _) hlogx_ge
    rwa [Real.log_exp] at this
  have hllx_pos : 0 < log (log x) := by linarith
  have hlog2_le1 : log 2 ≤ 1 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have := Real.log_le_log (by norm_num) h2e
    rwa [Real.log_exp] at this
  have hz_pos : 0 < z := Real.rpow_pos_of_pos hx_pos _
  have hlogz : log z = log x / log (log x) := by
    dsimp only [z]
    rw [Real.log_rpow hx_pos]
    ring
  have hlogz_pos : 0 < log z := by
    rw [hlogz]
    positivity
  -- Bound m.divisors.card ≤ (log x)^2
  have hdiv_le : (m.divisors.card : ℝ) ≤ (log x) ^ 2 := by
    have hprimes_ge : ∀ p ∈ m.primeFactorsList, z ≤ (p : ℝ) := by
      intro p hp
      have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
      have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
      by_contra hlt
      have hlt' : (p : ℝ) < z := lt_of_not_ge hlt
      have hp_mem : p ∈ (range (⌊z⌋₊ + 1)).filter (fun q : ℕ => q.Prime ∧ (q : ℝ) < z) := by
        refine mem_filter.mpr ⟨mem_range.mpr ?_, hp_pr, hlt'⟩
        have : p ≤ ⌊z⌋₊ := Nat.le_floor hlt'.le
        omega
      have hp_dvd_P : p ∣ P := Finset.dvd_prod_of_mem id hp_mem
      have hp_dvd_gcd : p ∣ Nat.gcd m P := Nat.dvd_gcd hp_dvd hp_dvd_P
      rw [hcop.gcd_eq_one] at hp_dvd_gcd
      exact hp_pr.not_dvd_one hp_dvd_gcd
    have hzpow : z ^ m.primeFactorsList.length ≤ (m : ℝ) := by
      have h1 := pow_length_le_list_prod hz_pos.le m.primeFactorsList hprimes_ge
      rwa [Nat.prod_primeFactorsList hm.ne'] at h1
    have hlog_bd : (m.primeFactorsList.length : ℝ) * log z ≤ log (2 * x) := by
      have hle : z ^ m.primeFactorsList.length ≤ 2 * x := hzpow.trans hmx
      have := Real.log_le_log (pow_pos hz_pos _) hle
      rwa [Real.log_pow] at this
    have hlog2x : log (2 * x) ≤ 2 * log x := by
      rw [Real.log_mul (by norm_num) hx_pos.ne']
      linarith
    have homega : (m.primeFactorsList.length : ℝ) ≤ 2 * log (log x) := by
      have h1 : (m.primeFactorsList.length : ℝ) * (log x / log (log x)) ≤ 2 * log x := by
        rw [← hlogz]
        exact hlog_bd.trans hlog2x
      have h2 : (m.primeFactorsList.length : ℝ) * log x ≤ 2 * log x * log (log x) := by
        have := mul_le_mul_of_nonneg_right h1 hllx_pos.le
        have hsimp : (m.primeFactorsList.length : ℝ) * (log x / log (log x)) * log (log x) =
            (m.primeFactorsList.length : ℝ) * log x := by
          field_simp [hllx_pos.ne']
        linarith
      nlinarith
    have hcard_le : (m.divisors.card : ℝ) ≤ (2 : ℝ) ^ m.primeFactorsList.length := by
      exact_mod_cast card_divisors_le_two_pow_primeFactorsList m hm
    calc
      (m.divisors.card : ℝ) ≤ (2 : ℝ) ^ m.primeFactorsList.length := hcard_le
      _ = Real.exp ((m.primeFactorsList.length : ℝ) * log 2) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        ring_nf
      _ ≤ Real.exp (2 * log (log x)) := by
        refine Real.exp_le_exp.mpr ?_
        have hlen_nn : (0 : ℝ) ≤ (m.primeFactorsList.length : ℝ) := Nat.cast_nonneg _
        nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
      _ = (log x) ^ 2 := by
        have hsq : 2 * log (log x) = log ((log x) ^ 2) := by
          rw [Real.log_pow]
          ring
        rw [hsq, Real.exp_log (pow_pos hlogx_pos 2)]
  -- Bound length of L ≤ 12
  have hL_len : L.length ≤ 12 := by
    have h1 : L.length ≤ (W.zip lab).length := by
      dsimp only [L]
      rw [List.length_map]
      exact List.length_filter_le _ _
    have h2 : (W.zip lab).length ≤ W.length := by
      rw [List.length_zip]
      exact Nat.min_le_left _ _
    have h3 : W.length ≤ A.length :=
      Nat.le_trans (le_of_eq List.length_zipWith) (Nat.min_le_left _ _)
    have hA : A.length = 2 * o.val + 2 := by
      simp only [A, List.length_append, List.length_replicate, List.length_singleton]
      omega
    have ho : o.val ≤ 5 := Nat.lt_succ_iff.mp o.isLt
    omega
  -- Bound each f ∈ L on divisors d ∣ m by 1 + log (2 * x)
  have hM_ge1 : (1 : ℝ) ≤ 1 + log (2 * x) := by
    have h2x1 : (1 : ℝ) ≤ 2 * x := by
      have : (1 : ℝ) ≤ x := le_trans (by linarith) (Real.add_one_le_exp (Real.exp 4) |>.trans (by linarith))
      linarith
    linarith [Real.log_nonneg h2x1]
  have hf_bd : ∀ f ∈ L, ∀ d : ℕ, d ∣ m → |f d| ≤ 1 + log (2 * x) := by
    intro f hf d hd
    have hfW : f ∈ W := by
      rcases List.mem_map.mp hf with ⟨⟨f', u⟩, hmem, rfl⟩
      have hzip : (f', u) ∈ W.zip lab := (List.mem_filter.mp hmem).1
      exact (List.of_mem_zip hzip).1
    rcases mem_zipWith_exists _ hfW with ⟨g, hgA, B, _, rfl⟩
    change |if d ∈ B ∧ d.Coprime P then g d else 0| ≤ 1 + log (2 * x)
    split_ifs
    · simp only [A, List.mem_append, List.mem_replicate, List.mem_singleton] at hgA
      rcases hgA with (⟨_, rfl⟩ | ⟨_, rfl⟩) | rfl
      · change |if d ≤ ⌊(2 * x) ^ (1 / 6 : ℝ)⌋₊ then (μ : ArithmeticFunction ℝ) d else 0| ≤
          1 + log (2 * x)
        split_ifs
        · have hmu : |((μ d : ℤ) : ℝ)| ≤ 1 := by
            have := ArithmeticFunction.abs_moebius_le_one (n := d)
            exact_mod_cast this
          have heq : (μ : ArithmeticFunction ℝ) d = ((μ d : ℤ) : ℝ) := by
            simp only [ArithmeticFunction.intCoe_apply]
          rw [heq]
          linarith
        · rw [abs_zero]
          linarith
      · have hzeta : |(ζ : ArithmeticFunction ℝ) d| ≤ 1 := by
          simp only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply]
          split_ifs <;> norm_num
        linarith
      · simp only [ArithmeticFunction.log_apply]
        rcases eq_or_ne d 0 with rfl | hd0
        · simp only [Nat.cast_zero, Real.log_zero, abs_zero]
          linarith
        · have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
          have hdm : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_dvd hm hd
          have hlogd_nn : 0 ≤ log (d : ℝ) := Real.log_nonneg hd1
          have hlogd_le : log (d : ℝ) ≤ log (2 * x) :=
            Real.log_le_log (by linarith) (hdm.trans hmx)
          rw [abs_of_nonneg hlogd_nn]
          linarith
    · rw [abs_zero]
      linarith
  have hD_ge1 : (1 : ℝ) ≤ (log x) ^ 2 := by nlinarith
  have hprod_ge1 : (1 : ℝ) ≤ (1 + log (2 * x)) * (log x) ^ 2 := by nlinarith
  have hmain := list_prod_arith_bound L (1 + log (2 * x)) ((log x) ^ 2) (by linarith) (by linarith)
    m hm hdiv_le hf_bd
  exact hmain.trans (pow_le_pow_right₀ hprod_ge1 hL_len)
