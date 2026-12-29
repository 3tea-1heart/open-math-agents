import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1

/-!
# Finite harmonic bound for Collatz sparse word certificates and excessive prefixes

Author: Xavier Butler (with AI research assistance)

We prove `OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1.H1` using
elementary rational (`ℚ`) harmonic estimates:

1. **Deterministic accelerated Collatz words:** Every odd integer `m` determines a unique
   2-adic valuation sequence `valOdd` and accelerated trajectory `stepOdd`. Any `m` satisfying
   `bad m` stays odd and `≥ 13` along every accelerated prefix, with `x_{i+1} % 3 ∈ {1, 2}`
   for all `i < k`.
2. **Sparse word certificates (`seed`):** For `m ≤ 2^40960`, dyadic block summing gives
   harmonic mass `≤ 40961`. For `m > 2^40960` in `(2^(L-1), 2^L]`, each fixed valuation word
   of sum `E ≤ L - 1` determines `m mod 2^E` uniquely, contributing at most `1 / 2^E` to the
   harmonic sum. Exponential tilting at `s = 2/5` gives `(5/4)^26 * (2/3)^15 < 4/5`, yielding
   a convergent geometric bound `≤ C_seed`.
3. **Excessive accelerated prefixes (`cut \ seed`):** Tracking predecessors backwards with
   exponential tilt `t = 3/2` (`u = 3/4`) and 2-state mod-3 Lyapunov weight `v(1) = 1`,
   `v(2) = 4/3` satisfies the uniform step contraction `37/10` with `(37/10)^3 / (3/2)^10 < 9/10`
   and `(3/2)^4 = 81/16 > 4`, bounding both the `seed (x k)` branch and the `(A, B)` branch
   by explicit finite constants.
-/

namespace OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1_H1

open CollatzConjecture Finset

/-! ## Part 1: Deterministic accelerated Collatz map and elementary bounds -/

/-- The 2-adic valuation of a natural number (`0` for `0`). -/
def v2 : ℕ → ℕ
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + v2 ((n + 1) / 2) else 0

lemma v2_spec : ∀ n : ℕ, 0 < n → 2 ^ v2 n ∣ n ∧ (n / 2 ^ v2 n) % 2 = 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    cases n with
    | zero => omega
    | succ m =>
      unfold v2
      split_ifs with hev
      · have hpos : 0 < (m + 1) / 2 := by omega
        have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (by omega) (by decide)
        obtain ⟨hdvd, hodd⟩ := ih ((m + 1) / 2) hlt hpos
        have hm : 2 * ((m + 1) / 2) = m + 1 := by omega
        constructor
        · conv_lhs => rw [add_comm 1, pow_succ']
          conv_rhs => rw [← hm]
          exact Nat.mul_dvd_mul_left 2 hdvd
        · rw [add_comm 1, pow_succ', ← Nat.div_div_eq_div_mul]
          exact hodd
      · refine ⟨by simp, by omega⟩

lemma v2_eq_of_odd_mul {n e y : ℕ} (hy : y % 2 = 1) (h : n = 2 ^ e * y) :
    v2 n = e ∧ n / 2 ^ v2 n = y := by
  have hnpos : 0 < n := by
    rw [h]
    have h1 : 0 < 2 ^ e := pow_pos (by decide) e
    have h2 : 0 < y := by omega
    exact Nat.mul_pos h1 h2
  obtain ⟨hdvd, hodd⟩ := v2_spec n hnpos
  let q := n / 2 ^ v2 n
  have hmul : 2 ^ v2 n * q = 2 ^ e * y := by
    dsimp only [q]
    rw [Nat.mul_div_cancel' hdvd, h]
  have heq : v2 n = e := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ e = 2 ^ v2 n * 2 ^ (e - v2 n) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hlt)]
      rw [hpow, mul_assoc] at hmul
      have hdiv := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) (v2 n)) hmul
      have h2dvd : 2 ∣ 2 ^ (e - v2 n) := dvd_pow_self 2 (by omega)
      have : 2 ∣ q := hdiv ▸ dvd_mul_of_dvd_left h2dvd y
      have hodd' : q % 2 = 1 := hodd
      omega
    · have hpow : 2 ^ v2 n = 2 ^ e * 2 ^ (v2 n - e) := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hgt)]
      rw [hpow, mul_assoc] at hmul
      have hdiv := Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e) hmul
      have h2dvd : 2 ∣ 2 ^ (v2 n - e) := dvd_pow_self 2 (by omega)
      have : 2 ∣ y := hdiv.symm ▸ dvd_mul_of_dvd_left h2dvd q
      omega
  refine ⟨heq, ?_⟩
  rw [heq] at hmul
  exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide : 0 < 2) e) hmul

/-- Deterministic accelerated odd Collatz step and valuation. -/
def valOdd (m : ℕ) : ℕ := v2 (3 * m + 1)
def stepOdd (m : ℕ) : ℕ := (3 * m + 1) / 2 ^ valOdd m
def valSum (k m : ℕ) : ℕ := ∑ i ∈ Finset.range k, valOdd (stepOdd^[i] m)

lemma valOdd_spec (m : ℕ) :
    2 ^ valOdd m * stepOdd m = 3 * m + 1 ∧ (stepOdd m) % 2 = 1 := by
  obtain ⟨hdvd, hodd⟩ := v2_spec (3 * m + 1) (by omega)
  exact ⟨Nat.mul_div_cancel' hdvd, hodd⟩

lemma valOdd_pos_of_odd {m : ℕ} (hm : m % 2 = 1) : 1 ≤ valOdd m := by
  obtain ⟨heq, hodd⟩ := valOdd_spec m
  by_contra h0
  have hv0 : valOdd m = 0 := by omega
  rw [hv0, pow_zero, one_mul] at heq
  omega

lemma valSum_succ (k m : ℕ) :
    valSum (k + 1) m = valOdd m + valSum k (stepOdd m) := by
  unfold valSum
  rw [Finset.sum_range_succ']
  simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]
  abel

lemma word_unique {m k : ℕ} {x e : ℕ → ℕ}
    (hw : x 0 = m ∧ ∀ i < k, x (i + 1) % 2 = 1 ∧ 3 * x i + 1 = 2 ^ e i * x (i + 1)) :
    (∀ i ≤ k, x i = stepOdd^[i] m) ∧
    (∀ i < k, e i = valOdd (stepOdd^[i] m)) ∧
    (∑ i ∈ Finset.range k, e i) = valSum k m := by
  have hx : ∀ i ≤ k, x i = stepOdd^[i] m := by
    intro i
    induction i with
    | zero => intro _; simpa using hw.1
    | succ j ih =>
      intro hj
      have hj' := ih (by omega)
      obtain ⟨hodd, heq⟩ := hw.2 j (by omega)
      rw [hj'] at heq
      obtain ⟨_, hstep⟩ := v2_eq_of_odd_mul hodd heq
      rw [Function.iterate_succ_apply']
      exact hstep.symm
  have he : ∀ i < k, e i = valOdd (stepOdd^[i] m) := by
    intro i hi
    obtain ⟨hodd, heq⟩ := hw.2 i hi
    rw [hx i (by omega)] at heq
    exact (v2_eq_of_odd_mul hodd heq).1.symm
  refine ⟨hx, he, ?_⟩
  unfold valSum
  exact Finset.sum_congr rfl fun i hi => he i (Finset.mem_range.mp hi)

lemma collatzStep_pow_two_mul : ∀ r y : ℕ, collatzStep^[r] (2 ^ r * y) = y
  | 0, y => by simp
  | r + 1, y => by
    rw [Function.iterate_succ_apply]
    have hev : Even (2 ^ (r + 1) * y) := by
      refine ⟨2 ^ r * y, ?_⟩
      ring
    have hstep : collatzStep (2 ^ (r + 1) * y) = 2 ^ r * y := by
      unfold collatzStep
      rw [if_pos hev]
      have h2 : 2 ^ (r + 1) * y = 2 * (2 ^ r * y) := by ring
      rw [h2, Nat.mul_div_right _ (by decide)]
    rw [hstep]
    exact collatzStep_pow_two_mul r y

lemma stepOdd_reach_collatz {m : ℕ} (hm : m % 2 = 1) :
    ∃ s : ℕ, collatzStep^[s] m = stepOdd m := by
  obtain ⟨heq, _⟩ := valOdd_spec m
  refine ⟨valOdd m + 1, ?_⟩
  rw [Function.iterate_succ_apply]
  have hodd : ¬ Even m := by
    rintro ⟨t, ht⟩; omega
  have h1 : collatzStep m = 2 ^ valOdd m * stepOdd m := by
    unfold collatzStep
    rw [if_neg hodd, heq]
  rw [h1]
  exact collatzStep_pow_two_mul (valOdd m) (stepOdd m)

lemma iterOdd_reach_collatz (k : ℕ) {m : ℕ} (hm : m % 2 = 1) :
    ∃ s : ℕ, collatzStep^[s] m = stepOdd^[k] m := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨s₁, hs₁⟩ := ih
    have hodd_j : (stepOdd^[j] m) % 2 = 1 := by
      cases j with
      | zero => simpa using hm
      | succ r =>
        rw [Function.iterate_succ_apply']
        exact (valOdd_spec _).2
    obtain ⟨s₂, hs₂⟩ := stepOdd_reach_collatz hodd_j
    refine ⟨s₂ + s₁, ?_⟩
    rw [Function.iterate_add_apply, hs₁, hs₂, Function.iterate_succ_apply']

lemma small_reaches_one {n : ℕ} (h1 : 1 ≤ n) (h12 : n ≤ 12) :
    ∃ s : ℕ, collatzStep^[s] n = 1 := by
  interval_cases n
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨7, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨5, by decide⟩
  · exact ⟨8, by decide⟩
  · exact ⟨16, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨19, by decide⟩
  · exact ⟨6, by decide⟩
  · exact ⟨14, by decide⟩
  · exact ⟨9, by decide⟩

lemma iterOdd_ge_thirteen {m : ℕ} (hm_odd : m % 2 = 1)
    (hno : ¬ ∃ s : ℕ, collatzStep^[s] m = 1) (k : ℕ) :
    13 ≤ stepOdd^[k] m ∧ (stepOdd^[k] m) % 2 = 1 ∧
      ¬ ∃ s : ℕ, collatzStep^[s] (stepOdd^[k] m) = 1 := by
  have hodd : (stepOdd^[k] m) % 2 = 1 := by
    cases k with
    | zero => simpa using hm_odd
    | succ r =>
      rw [Function.iterate_succ_apply']
      exact (valOdd_spec _).2
  have hno_k : ¬ ∃ s : ℕ, collatzStep^[s] (stepOdd^[k] m) = 1 := by
    rintro ⟨s₂, hs₂⟩
    obtain ⟨s₁, hs₁⟩ := iterOdd_reach_collatz k hm_odd
    exact hno ⟨s₂ + s₁, by rw [Function.iterate_add_apply, hs₁, hs₂]⟩
  have hge13 : 13 ≤ stepOdd^[k] m := by
    by_contra hlt
    exact hno_k (small_reaches_one (by omega) (by omega))
  exact ⟨hge13, hodd, hno_k⟩

lemma stepOdd_mod3_ne_zero (m : ℕ) : (stepOdd m) % 3 ≠ 0 := by
  obtain ⟨heq, _⟩ := valOdd_spec m
  intro h0
  have h3 : 3 ∣ stepOdd m := Nat.dvd_of_mod_eq_zero h0
  have h3' : 3 ∣ 3 * m + 1 := heq ▸ dvd_mul_of_dvd_right h3 _
  omega

/-! ## Part 2: Elementary rational series and dyadic harmonic bounds -/

lemma geom_sum_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.range N, r ^ i ≤ (1 - r)⁻¹ := by
  have hpos : (0 : ℚ) < 1 - r := sub_pos.mpr hr1
  have hmul : (1 - r) * ∑ i ∈ Finset.range N, r ^ i = 1 - r ^ N := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have hle1 : (1 - r) * ∑ i ∈ Finset.range N, r ^ i ≤ 1 := by
    rw [hmul]
    have : (0 : ℚ) ≤ r ^ N := pow_nonneg hr0 N
    linarith
  calc ∑ i ∈ Finset.range N, r ^ i
      = (1 - r)⁻¹ * ((1 - r) * ∑ i ∈ Finset.range N, r ^ i) := by
          rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hpos), one_mul]
    _ ≤ (1 - r)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr (le_of_lt hpos))
    _ = (1 - r)⁻¹ := mul_one _

lemma geom_sum_Icc_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, r ^ i ≤ r * (1 - r)⁻¹ := by
  have hsub :
      ∑ i ∈ Finset.Icc 1 N, r ^ i = r * ∑ i ∈ Finset.range N, r ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun a _ => a - 1) ?_ ?_ ?_ ?_
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Finset.mem_range]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      rw [Finset.mem_range] at hb
      refine ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      have h1 : a = (a - 1) + 1 := by omega
      conv_lhs => rw [h1, pow_succ']
  rw [hsub]
  exact mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 N) hr0

lemma sum_div_geom_le {r : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (d N : ℕ) (hd : 0 < d) :
    ∑ i ∈ Finset.range N, r ^ (i / d) ≤ (d : ℚ) * (1 - r)⁻¹ := by
  have hle :
      ∑ i ∈ Finset.range N, r ^ (i / d) ≤
      ∑ i ∈ Finset.range (d * (N / d + 1)), r ^ (i / d) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hr0 _)
    intro i hi
    rw [Finset.mem_range] at hi ⊢
    have := Nat.lt_mul_div_succ N hd
    omega
  refine hle.trans ?_
  have hblock : ∀ M : ℕ,
      ∑ i ∈ Finset.range (d * M), r ^ (i / d) = (d : ℚ) * ∑ q ∈ Finset.range M, r ^ q := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ, mul_add]
      congr 1
      have hconst : ∀ j ∈ Finset.range d, r ^ ((d * m + j) / d) = r ^ m := by
        intro j hj
        rw [Finset.mem_range] at hj
        have hdiv : (d * m + j) / d = m := by
          rw [Nat.mul_add_div hd, Nat.div_eq_of_lt hj, add_zero]
        rw [hdiv]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hblock]
  exact mul_le_mul_of_nonneg_left (geom_sum_le hr0 hr1 _) (Nat.cast_nonneg d)

lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ n ∈ Finset.range N, (1 : ℚ) / ((n + 1 : ℚ) ^ 2) ≤ 2 := by
  cases N with
  | zero => norm_num
  | succ M =>
    rw [Finset.sum_range_succ']
    have h0 : (1 : ℚ) / (((0 : ℕ) + 1 : ℚ) ^ 2) = 1 := by norm_num
    rw [h0]
    have hsum_tele : ∀ K : ℕ,
        ∑ k ∈ Finset.range K, ((1 : ℚ) / (k + 1 : ℚ) - (1 : ℚ) / (k + 2 : ℚ)) =
        1 - (1 : ℚ) / (K + 1 : ℚ) := by
      intro K
      induction K with
      | zero => norm_num
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        push_cast
        ring
    have htele :
        ∑ k ∈ Finset.range M, (1 : ℚ) / (((k + 1 : ℕ) + 1 : ℚ) ^ 2) ≤
        ∑ k ∈ Finset.range M, ((1 : ℚ) / (k + 1 : ℚ) - (1 : ℚ) / (k + 2 : ℚ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hk1 : (0 : ℚ) < (k : ℚ) + 1 := by positivity
      have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by positivity
      have hdiff : (1 : ℚ) / (k + 1 : ℚ) - (1 : ℚ) / (k + 2 : ℚ) =
          1 / (((k : ℚ) + 1) * ((k : ℚ) + 2)) := by
        field_simp
        ring
      rw [hdiff]
      push_cast
      have hsq : ((k : ℚ) + 1) * ((k : ℚ) + 2) ≤ ((k : ℚ) + 1 + 1) ^ 2 := by nlinarith
      exact one_div_le_one_div_of_le (mul_pos hk1 hk2) hsq
    have hst := hsum_tele M
    have hnonneg : (0 : ℚ) ≤ (1 : ℚ) / (M + 1 : ℚ) := by positivity
    linarith

lemma sum_union_le_of_nonneg {α : Type*} [DecidableEq α] (s₁ s₂ : Finset α) (f : α → ℚ)
    (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s₁ ∪ s₂, f x ≤ (∑ x ∈ s₁, f x) + (∑ x ∈ s₂, f x) := by
  have h := Finset.sum_union_inter (s₁ := s₁) (s₂ := s₂) (f := f)
  have hnn : 0 ≤ ∑ x ∈ s₁ ∩ s₂, f x := Finset.sum_nonneg fun x _ => hf x
  linarith

lemma sum_biUnion_le_of_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℚ) (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le_of_nonneg (t a) (s.biUnion t) f hf).trans (add_le_add le_rfl ih)

lemma sum_piFinset_prod_const (k : ℕ) (A : Finset ℕ) (f : ℕ → ℚ) :
    ∑ e ∈ Fintype.piFinset (fun _ : Fin k => A), ∏ i : Fin k, f (e i) =
    (∑ a ∈ A, f a) ^ k := by
  induction k with
  | zero =>
    have hpi : Fintype.piFinset (fun _ : Fin 0 => A) = {Fin.elim0} := by
      ext e
      simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      constructor
      · intro _; funext i; exact Fin.elim0 i
      · intro _ i; exact Fin.elim0 i
    rw [hpi, Finset.sum_singleton, Finset.univ_eq_empty, Finset.prod_empty, pow_zero]
  | succ j ih =>
    rw [pow_succ', ← ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_bij (fun p _ => Fin.cons p.1 p.2) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_product] at hp
      rw [Fintype.mem_piFinset]
      intro i
      refine Fin.cases hp.1 (fun r => (Fintype.mem_piFinset.mp hp.2) r) i
    · intro p₁ _ p₂ _ heq
      ext r
      · simpa using congrFun heq 0
      · simpa using congrFun heq r.succ
    · intro e he
      rw [Fintype.mem_piFinset] at he
      refine ⟨(e 0, fun r => e r.succ),
        Finset.mem_product.mpr ⟨he 0, Fintype.mem_piFinset.mpr fun r => he r.succ⟩, ?_⟩
      funext i
      refine Fin.cases rfl (fun _ => rfl) i
    · intro p _
      rw [Fin.prod_univ_succ]
      simp

lemma dyadic_block_harmonic_le_one (L : ℕ) (hL : 1 ≤ L) :
    ∑ m ∈ Finset.Ioc (2 ^ (L - 1) : ℕ) (2 ^ L), (1 : ℚ) / (m : ℚ) ≤ 1 := by
  have hle :
      ∑ m ∈ Finset.Ioc (2 ^ (L - 1) : ℕ) (2 ^ L), (1 : ℚ) / (m : ℚ) ≤
      ∑ _m ∈ Finset.Ioc (2 ^ (L - 1) : ℕ) (2 ^ L), (1 : ℚ) / (2 ^ (L - 1) : ℚ) := by
    refine Finset.sum_le_sum fun m hm => ?_
    rw [Finset.mem_Ioc] at hm
    have hpos : (0 : ℚ) < (2 ^ (L - 1) : ℚ) := by positivity
    have hml : (2 ^ (L - 1) : ℚ) ≤ (m : ℚ) := by
      have h1 : (2 ^ (L - 1) : ℕ) ≤ m := le_of_lt hm.1
      exact_mod_cast h1
    exact one_div_le_one_div_of_le hpos hml
  refine hle.trans ?_
  rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul]
  have hpow : 2 ^ L - 2 ^ (L - 1) = 2 ^ (L - 1) := by
    cases L with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      omega
  rw [hpow]
  have hne : ((2 ^ (L - 1) : ℕ) : ℚ) ≠ 0 := by positivity
  push_cast at hne ⊢
  rw [mul_one_div_cancel hne]

lemma harmonic_le_pow_two (N : ℕ) :
    ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ N), (1 : ℚ) / (m : ℚ) ≤ (N : ℚ) + 1 := by
  induction N with
  | zero => norm_num
  | succ k ih =>
    have hpart :
        Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      omega
    have hdisj : Disjoint (Finset.Icc (1 : ℕ) (2 ^ k)) (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))) := by
      rw [Finset.disjoint_left]
      intro m h1 h2
      rw [Finset.mem_Icc] at h1
      rw [Finset.mem_Ioc] at h2
      omega
    rw [hpart, Finset.sum_union hdisj]
    have hblk := dyadic_block_harmonic_le_one (k + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hblk
    push_cast
    linarith

/-! ## Part 3: Harmonic bound for sparse word certificates (`seed`) -/

/-- Exact affine relation along a Collatz word: `3^k * m` is determined mod `2^(valSum k m)`
by the valuation tuple `(valOdd (stepOdd^[0] m), ..., valOdd (stepOdd^[k-1] m))`. -/
lemma mod_pow_two_unique_of_same_vals :
    ∀ (k m₁ m₂ : ℕ),
      (∀ i < k, valOdd (stepOdd^[i] m₁) = valOdd (stepOdd^[i] m₂)) →
      m₁ ≡ m₂ [MOD 2 ^ valSum k m₁] := by
  intro k
  induction k with
  | zero =>
    intro m₁ m₂ _
    simp [valSum, Nat.ModEq, Nat.mod_one]
  | succ j ih =>
    intro m₁ m₂ hsame
    have he0 : valOdd m₁ = valOdd m₂ := by simpa using hsame 0 (by omega)
    have hrest : ∀ i < j, valOdd (stepOdd^[i] (stepOdd m₁)) = valOdd (stepOdd^[i] (stepOdd m₂)) := by
      intro i hi
      have h := hsame (i + 1) (by omega)
      simpa only [Function.iterate_succ_apply] using h
    have hstep_mod : stepOdd m₁ ≡ stepOdd m₂ [MOD 2 ^ valSum j (stepOdd m₁)] :=
      ih (stepOdd m₁) (stepOdd m₂) hrest
    rw [valSum_succ, pow_add]
    have hmul_mod :
        2 ^ valOdd m₁ * stepOdd m₁ ≡ 2 ^ valOdd m₁ * stepOdd m₂ [MOD 2 ^ valOdd m₁ * 2 ^ valSum j (stepOdd m₁)] :=
      Nat.ModEq.mul_left' (2 ^ valOdd m₁) hstep_mod
    have h1 := (valOdd_spec m₁).1
    have h2 := (valOdd_spec m₂).1
    rw [← he0] at h2
    rw [h1, h2] at hmul_mod
    have h3m : 3 * m₁ ≡ 3 * m₂ [MOD 2 ^ valOdd m₁ * 2 ^ valSum j (stepOdd m₁)] :=
      Nat.ModEq.add_right_cancel' 1 hmul_mod
    have hcop : Nat.Coprime (2 ^ valOdd m₁ * 2 ^ valSum j (stepOdd m₁)) 3 := by
      rw [← pow_add]
      exact (show Nat.Coprime 2 3 by decide).pow_left _
    exact Nat.ModEq.cancel_left_of_coprime hcop h3m

/-- Any congruence class mod `2^E` with `E ≤ L - 1` has at most `2^(L - 1 - E)` elements
in `(2^(L-1), 2^L]`. -/
lemma card_modEq_dyadic_le {L E m₀ : ℕ} (hL : 1 ≤ L) (hEL : E ≤ L - 1) (S : Finset ℕ)
    (hS_sub : S ⊆ Finset.Ioc (2 ^ (L - 1)) (2 ^ L))
    (hS_mod : ∀ m ∈ S, m ≡ m₀ [MOD 2 ^ E]) :
    S.card ≤ 2 ^ (L - 1 - E) := by
  have h2E_pos : 0 < 2 ^ E := pow_pos (by decide) E
  have hmul : 2 ^ E * 2 ^ (L - 1 - E) = 2 ^ (L - 1) := by
    rw [← pow_add, Nat.add_sub_of_le hEL]
  have hpowL : 2 ^ L = 2 ^ (L - 1) + 2 ^ (L - 1) := by
    have hL' : L = (L - 1) + 1 := by omega
    conv_lhs => rw [hL', pow_succ]
    omega
  rw [← Finset.card_range (2 ^ (L - 1 - E))]
  refine Finset.card_le_card_of_injOn (fun m => (m - (2 ^ (L - 1) + 1)) / 2 ^ E) ?_ ?_
  · intro m hm
    have hm_ioc := Finset.mem_Ioc.mp (hS_sub hm)
    simp only [Finset.mem_coe, Finset.mem_range]
    rw [Nat.div_lt_iff_lt_mul h2E_pos, mul_comm, hmul]
    omega
  · intro m₁ hm₁ m₂ hm₂ hdiv
    have h1_ioc := Finset.mem_Ioc.mp (hS_sub hm₁)
    have h2_ioc := Finset.mem_Ioc.mp (hS_sub hm₂)
    have hmod : m₁ ≡ m₂ [MOD 2 ^ E] := (hS_mod m₁ hm₁).trans (hS_mod m₂ hm₂).symm
    have hsub_mod : m₁ - (2 ^ (L - 1) + 1) ≡ m₂ - (2 ^ (L - 1) + 1) [MOD 2 ^ E] := by
      have hadd : (m₁ - (2 ^ (L - 1) + 1)) + (2 ^ (L - 1) + 1) ≡
                  (m₂ - (2 ^ (L - 1) + 1)) + (2 ^ (L - 1) + 1) [MOD 2 ^ E] := by
        have hc1 : m₁ - (2 ^ (L - 1) + 1) + (2 ^ (L - 1) + 1) = m₁ := Nat.sub_add_cancel (by omega)
        have hc2 : m₂ - (2 ^ (L - 1) + 1) + (2 ^ (L - 1) + 1) = m₂ := Nat.sub_add_cancel (by omega)
        rw [hc1, hc2]; exact hmod
      exact Nat.ModEq.add_right_cancel' (2 ^ (L - 1) + 1) hadd
    have hrem : (m₁ - (2 ^ (L - 1) + 1)) % 2 ^ E = (m₂ - (2 ^ (L - 1) + 1)) % 2 ^ E := hsub_mod
    dsimp only at hdiv
    have heq_sub : m₁ - (2 ^ (L - 1) + 1) = m₂ - (2 ^ (L - 1) + 1) := by
      rw [← Nat.div_add_mod (m₁ - (2 ^ (L - 1) + 1)) (2 ^ E),
          ← Nat.div_add_mod (m₂ - (2 ^ (L - 1) + 1)) (2 ^ E), hdiv, hrem]
    omega

/-- Exponential-tilting bound on the harmonic sum over odd `m ∈ (2^(L-1), 2^L]` whose
length-`k` valuation sum is at most `E_max ≤ L - 1`. -/
lemma dyadic_sparse_k_bound {L k E_max : ℕ} (hEL : E_max ≤ L - 1) (hL : 1 ≤ L)
    (S : Finset ℕ) (hS_sub : S ⊆ Finset.Ioc (2 ^ (L - 1)) (2 ^ L))
    (hS_odd : ∀ m ∈ S, m % 2 = 1)
    (hS_sum : ∀ m ∈ S, valSum k m ≤ E_max) :
    ∑ m ∈ S, (1 : ℚ) / m ≤ ((5 / 4 : ℚ) ^ E_max) * ((2 / 3 : ℚ) ^ k) := by
  let sig : ℕ → (Fin k → ℕ) := fun m i => valOdd (stepOdd^[i.val] m)
  let W : Finset (Fin k → ℕ) :=
    (Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 E_max)).filter (fun e => ∑ i : Fin k, e i ≤ E_max)
  have hsig_mem : ∀ m ∈ S, sig m ∈ W := by
    intro m hm
    have hsum_eq : ∑ i : Fin k, sig m i = valSum k m := by
      dsimp only [sig, valSum]
      rw [Fin.sum_univ_eq_sum_range (fun i => valOdd (stepOdd^[i] m))]
    refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have hodd_i : (stepOdd^[i.val] m) % 2 = 1 := by
        cases h : i.val with
        | zero => simpa using hS_odd m hm
        | succ r =>
          rw [Function.iterate_succ_apply']
          exact (valOdd_spec _).2
      exact valOdd_pos_of_odd hodd_i
    · have hle_sum : sig m i ≤ ∑ j : Fin k, sig m j :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [hsum_eq] at hle_sum
      exact hle_sum.trans (hS_sum m hm)
    · rw [hsum_eq]
      exact hS_sum m hm
  have hfiber :
      ∑ m ∈ S, (1 : ℚ) / m =
      ∑ e ∈ W, ∑ m ∈ S.filter (fun m => sig m = e), (1 : ℚ) / m := by
    rw [← Finset.sum_fiberwise_of_maps_to hsig_mem]
  rw [hfiber]
  have heach : ∀ e ∈ W,
      ∑ m ∈ S.filter (fun m => sig m = e), (1 : ℚ) / m ≤
      ((5 / 4 : ℚ) ^ E_max) * ∏ i : Fin k, (2 / 5 : ℚ) ^ (e i) := by
    intro e he
    let Fe := S.filter (fun m => sig m = e)
    by_cases hne : Fe.Nonempty
    · rcases hne with ⟨m₀, hm₀⟩
      have hm₀S : m₀ ∈ S := (Finset.mem_filter.mp hm₀).1
      have hm₀e : sig m₀ = e := (Finset.mem_filter.mp hm₀).2
      have hE_eq : valSum k m₀ = ∑ i : Fin k, e i := by
        rw [← hm₀e]
        dsimp only [sig, valSum]
        rw [Fin.sum_univ_eq_sum_range (fun i => valOdd (stepOdd^[i] m₀))]
      have hE_le : valSum k m₀ ≤ E_max := hS_sum m₀ hm₀S
      have hcard : Fe.card ≤ 2 ^ (L - 1 - valSum k m₀) := by
        refine card_modEq_dyadic_le (m₀ := m₀) hL (hE_le.trans hEL) Fe
          (fun m hm => hS_sub (Finset.mem_filter.mp hm).1) fun m hm => ?_
        have hme : sig m = e := (Finset.mem_filter.mp hm).2
        have hsame : ∀ i < k, valOdd (stepOdd^[i] m₀) = valOdd (stepOdd^[i] m) := by
          intro i hi
          have h1 := congrFun hm₀e ⟨i, hi⟩
          have h2 := congrFun hme ⟨i, hi⟩
          exact h1.trans h2.symm
        exact (mod_pow_two_unique_of_same_vals k m₀ m hsame).symm
      have hsum_le :
          ∑ m ∈ Fe, (1 : ℚ) / (m : ℚ) ≤ (1 : ℚ) / (2 ^ valSum k m₀ : ℚ) := by
        have h1 :
            ∑ m ∈ Fe, (1 : ℚ) / (m : ℚ) ≤ ∑ _m ∈ Fe, (1 : ℚ) / (2 ^ (L - 1) : ℚ) := by
          refine Finset.sum_le_sum fun m hm => ?_
          have hm_ioc := Finset.mem_Ioc.mp (hS_sub (Finset.mem_filter.mp hm).1)
          have hpos : (0 : ℚ) < (2 ^ (L - 1) : ℚ) := by positivity
          have hml : (2 ^ (L - 1) : ℚ) ≤ (m : ℚ) := by
            have hlt1 : (2 ^ (L - 1) : ℕ) ≤ m := le_of_lt hm_ioc.1
            exact_mod_cast hlt1
          exact one_div_le_one_div_of_le hpos hml
        refine h1.trans ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        have hcardQ : (Fe.card : ℚ) ≤ (2 ^ (L - 1 - valSum k m₀) : ℚ) := by exact_mod_cast hcard
        have hpos_inv : (0 : ℚ) ≤ (1 : ℚ) / (2 ^ (L - 1) : ℚ) := by positivity
        refine (mul_le_mul_of_nonneg_right hcardQ hpos_inv).trans ?_
        have hpow_eq : (2 : ℚ) ^ (L - 1) = (2 : ℚ) ^ valSum k m₀ * (2 : ℚ) ^ (L - 1 - valSum k m₀) := by
          rw [← pow_add, Nat.add_sub_of_le (hE_le.trans hEL)]
        have hne1 : (2 : ℚ) ^ valSum k m₀ ≠ 0 := by positivity
        have hne2 : (2 : ℚ) ^ (L - 1 - valSum k m₀) ≠ 0 := by positivity
        exact le_of_eq (by rw [hpow_eq]; field_simp)
      refine hsum_le.trans ?_
      rw [Finset.prod_pow_eq_pow_sum, ← hE_eq]
      have hident : (1 : ℚ) / (2 ^ valSum k m₀ : ℚ) =
          ((5 / 4 : ℚ) ^ valSum k m₀) * ((2 / 5 : ℚ) ^ valSum k m₀) := by
        rw [one_div, ← inv_pow, ← mul_pow]
        norm_num
      rw [hident]
      have hmono : (5 / 4 : ℚ) ^ valSum k m₀ ≤ (5 / 4 : ℚ) ^ E_max :=
        pow_le_pow_right₀ (by norm_num) hE_le
      exact mul_le_mul_of_nonneg_right hmono (by positivity)
    · change ∑ m ∈ Fe, (1 : ℚ) / (m : ℚ) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  refine (Finset.sum_le_sum heach).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hsub_prod :
      ∑ e ∈ W, ∏ i : Fin k, (2 / 5 : ℚ) ^ (e i) ≤
      ∑ e ∈ Fintype.piFinset (fun _ : Fin k => Finset.Icc 1 E_max), ∏ i : Fin k, (2 / 5 : ℚ) ^ (e i) := by
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => ?_
    exact Finset.prod_nonneg fun _ _ => by positivity
  refine hsub_prod.trans ?_
  rw [sum_piFinset_prod_const]
  have hterm : ∑ a ∈ Finset.Icc 1 E_max, (2 / 5 : ℚ) ^ a ≤ (2 / 3 : ℚ) := by
    have hg := geom_sum_Icc_le (r := (2 / 5 : ℚ)) (by norm_num) (by norm_num) E_max
    norm_num at hg
    exact hg
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hterm k

lemma pow_two_mono {a b : ℕ} (h : a ≤ b) : 2 ^ a ≤ 2 ^ b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) h

/-- Harmonic bound for the large (`L ≥ 40961`) dyadic scales of sparse word certificates. -/
lemma harmonic_seed_large_bound (T_large : Finset ℕ) (L_max : ℕ)
    (hodd : ∀ m ∈ T_large, m % 2 = 1)
    (hlarge_prop : ∀ m ∈ T_large,
      ∃ L ∈ Finset.Ico 40961 L_max, ∃ k ∈ Finset.Icc (30 * (L / 2048 - 2)) L,
        m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
        valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)) :
    ∑ m ∈ T_large, (1 : ℚ) / (m : ℚ) ≤ (256000000 : ℚ) := by
  have hcov :
      ∑ m ∈ T_large, (1 : ℚ) / (m : ℚ) ≤
      ∑ L ∈ Finset.Ico 40961 L_max, ∑ k ∈ Finset.Icc (30 * (L / 2048 - 2)) L,
        ∑ m ∈ T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
          valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)), (1 : ℚ) / (m : ℚ) := by
    have hsub_biUnion :
        T_large ⊆ (Finset.Ico 40961 L_max).biUnion fun L =>
          (Finset.Icc (30 * (L / 2048 - 2)) L).biUnion fun k =>
            T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
              valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)) := by
      intro m hm
      rw [Finset.mem_biUnion]
      obtain ⟨L, hL, k, hk, hioc, hvs⟩ := hlarge_prop m hm
      refine ⟨L, hL, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨k, hk, ?_⟩
      rw [Finset.mem_filter]
      exact ⟨hm, hioc, hvs⟩
    have hstep1 :
        ∑ m ∈ T_large, (1 : ℚ) / (m : ℚ) ≤
        ∑ m ∈ (Finset.Ico 40961 L_max).biUnion (fun L =>
          (Finset.Icc (30 * (L / 2048 - 2)) L).biUnion fun k =>
            T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
              valSum k m ≤ min (L - 1) (26 * (k / 15) + 28))), (1 : ℚ) / (m : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion
        (fun m _ _ => div_nonneg zero_le_one (Nat.cast_nonneg m))
    refine hstep1.trans ?_
    refine (sum_biUnion_le_of_nonneg (Finset.Ico 40961 L_max) _ (fun m : ℕ => (1 : ℚ) / (m : ℚ))
      (fun m => div_nonneg zero_le_one (Nat.cast_nonneg m))).trans ?_
    exact Finset.sum_le_sum fun L _ =>
      sum_biUnion_le_of_nonneg (Finset.Icc (30 * (L / 2048 - 2)) L) _ (fun m : ℕ => (1 : ℚ) / (m : ℚ))
        (fun m => div_nonneg zero_le_one (Nat.cast_nonneg m))
  refine hcov.trans ?_
  have hbase15 : ((5 / 4 : ℚ) ^ 26) * ((2 / 3 : ℚ) ^ 15) ≤ (4 / 5 : ℚ) := by norm_num
  have h54_28 : (5 / 4 : ℚ) ^ 28 ≤ (600 : ℚ) := by norm_num
  have hinner : ∀ L ∈ Finset.Ico 40961 L_max,
      ∑ k ∈ Finset.Icc (30 * (L / 2048 - 2)) L,
        ∑ m ∈ T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
          valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)), (1 : ℚ) / m ≤
      (45000 : ℚ) * ((16 / 25 : ℚ) ^ (L / 2048 - 2)) := by
    intro L hL
    rw [Finset.mem_Ico] at hL
    have hterm_k : ∀ k ∈ Finset.Icc (30 * (L / 2048 - 2)) L,
        ∑ m ∈ T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
          valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)), (1 : ℚ) / m ≤
        (600 : ℚ) * ((4 / 5 : ℚ) ^ (k / 15)) := by
      intro k hk
      have hdb := dyadic_sparse_k_bound (L := L) (k := k)
        (E_max := min (L - 1) (26 * (k / 15) + 28)) (Nat.min_le_left _ _) (by omega)
        (T_large.filter (fun m => m ∈ Finset.Ioc (2 ^ (L - 1)) (2 ^ L) ∧
          valSum k m ≤ min (L - 1) (26 * (k / 15) + 28)))
        (fun m hm => (Finset.mem_filter.mp hm).2.1)
        (fun m hm => hodd m (Finset.mem_filter.mp hm).1)
        (fun m hm => (Finset.mem_filter.mp hm).2.2)
      refine hdb.trans ?_
      have hpow1 : (5 / 4 : ℚ) ^ min (L - 1) (26 * (k / 15) + 28) ≤
          (5 / 4 : ℚ) ^ (26 * (k / 15) + 28) :=
        pow_le_pow_right₀ (by norm_num) (Nat.min_le_right _ _)
      have hpow2 : (2 / 3 : ℚ) ^ k ≤ (2 / 3 : ℚ) ^ (15 * (k / 15)) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      calc ((5 / 4 : ℚ) ^ min (L - 1) (26 * (k / 15) + 28)) * ((2 / 3 : ℚ) ^ k)
          ≤ ((5 / 4 : ℚ) ^ (26 * (k / 15) + 28)) * ((2 / 3 : ℚ) ^ (15 * (k / 15))) :=
            mul_le_mul hpow1 hpow2 (by positivity) (by positivity)
        _ = ((5 / 4 : ℚ) ^ 28) * (((5 / 4 : ℚ) ^ 26 * (2 / 3 : ℚ) ^ 15) ^ (k / 15)) := by
            rw [pow_add, pow_mul, pow_mul, mul_pow]; ring
        _ ≤ (600 : ℚ) * ((4 / 5 : ℚ) ^ (k / 15)) :=
            mul_le_mul h54_28 (pow_le_pow_left₀ (by positivity) hbase15 _) (by positivity) (by positivity)
    refine (Finset.sum_le_sum hterm_k).trans ?_
    rw [← Finset.mul_sum]
    let k0 := 30 * (L / 2048 - 2)
    have hshift :
        ∑ k ∈ Finset.Icc k0 L, (4 / 5 : ℚ) ^ (k / 15) ≤
        ((4 / 5 : ℚ) ^ (2 * (L / 2048 - 2))) * ∑ j ∈ Finset.range (L + 1), (4 / 5 : ℚ) ^ (j / 15) := by
      rw [Finset.mul_sum]
      have hbij :
          ∑ k ∈ Finset.Icc k0 L, (4 / 5 : ℚ) ^ (k / 15) =
          ∑ j ∈ Finset.range (L + 1 - k0), (4 / 5 : ℚ) ^ ((k0 + j) / 15) := by
        refine Finset.sum_bij (fun k _ => k - k0) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
        · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨k0 + j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k hk; rw [Finset.mem_Icc] at hk
          have heq : k / 15 = (k0 + (k - k0)) / 15 := by omega
          rw [heq]
      rw [hbij]
      have hsub_r : Finset.range (L + 1 - k0) ⊆ Finset.range (L + 1) :=
        Finset.range_mono (by omega)
      have hterm_j : ∀ j ∈ Finset.range (L + 1 - k0),
          (4 / 5 : ℚ) ^ ((k0 + j) / 15) =
          ((4 / 5 : ℚ) ^ (2 * (L / 2048 - 2))) * (4 / 5 : ℚ) ^ (j / 15) := by
        intro j _
        have hdiv : (k0 + j) / 15 = 2 * (L / 2048 - 2) + j / 15 := by
          have hk0_eq : k0 = 15 * (2 * (L / 2048 - 2)) := by dsimp only [k0]; omega
          rw [hk0_eq, Nat.mul_add_div (by decide)]
        rw [hdiv, pow_add]
      rw [Finset.sum_congr rfl hterm_j]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)
    have hgeom15 := sum_div_geom_le (r := (4 / 5 : ℚ)) (by norm_num) (by norm_num) 15 (L + 1) (by decide)
    have hpow16 : (4 / 5 : ℚ) ^ (2 * (L / 2048 - 2)) = (16 / 25 : ℚ) ^ (L / 2048 - 2) := by
      rw [pow_mul]; norm_num
    have h75 : (15 : ℚ) * (1 - (4 / 5 : ℚ))⁻¹ = 75 := by norm_num
    calc (600 : ℚ) * ∑ k ∈ Finset.Icc k0 L, (4 / 5 : ℚ) ^ (k / 15)
        ≤ (600 : ℚ) * (((4 / 5 : ℚ) ^ (2 * (L / 2048 - 2))) *
            ∑ j ∈ Finset.range (L + 1), (4 / 5 : ℚ) ^ (j / 15)) :=
          mul_le_mul_of_nonneg_left hshift (by norm_num)
      _ ≤ (600 : ℚ) * (((16 / 25 : ℚ) ^ (L / 2048 - 2)) * 75) := by
          rw [hpow16]
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
          linarith
      _ = (45000 : ℚ) * ((16 / 25 : ℚ) ^ (L / 2048 - 2)) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  have hL_sum :
      ∑ L ∈ Finset.Ico 40961 L_max, (16 / 25 : ℚ) ^ (L / 2048 - 2) ≤
      ∑ j ∈ Finset.range (L_max + 1), (16 / 25 : ℚ) ^ (j / 2048) := by
    have hbij :
        ∑ L ∈ Finset.Ico 40961 L_max, (16 / 25 : ℚ) ^ (L / 2048 - 2) =
        ∑ j ∈ Finset.Ico (40961 - 4096) (L_max - 4096), (16 / 25 : ℚ) ^ (j / 2048) := by
      refine Finset.sum_bij (fun L _ => L - 4096) ?_ ?_ ?_ ?_
      · intro L hL; rw [Finset.mem_Ico] at hL ⊢; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        exact ⟨j + 4096, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro L hL; rw [Finset.mem_Ico] at hL
        have heq : L / 2048 - 2 = (L - 4096) / 2048 := by omega
        rw [heq]
    rw [hbij]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg (by norm_num) _)
    intro j hj; rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega
  have hgeom2048 := sum_div_geom_le (r := (16 / 25 : ℚ)) (by norm_num) (by norm_num) 2048 (L_max + 1) (by decide)
  have hcalc : (45000 : ℚ) * ((2048 : ℚ) * (1 - (16 / 25 : ℚ))⁻¹) = 256000000 := by norm_num
  calc (45000 : ℚ) * ∑ L ∈ Finset.Ico 40961 L_max, (16 / 25 : ℚ) ^ (L / 2048 - 2)
      ≤ (45000 : ℚ) * ((2048 : ℚ) * (1 - (16 / 25 : ℚ))⁻¹) :=
        mul_le_mul_of_nonneg_left (hL_sum.trans hgeom2048) (by norm_num)
    _ = 256000000 := hcalc

/-- Harmonic bound for ALL odd integers satisfying `seed` (for any cutoff `B ≤ 2 ^ P`). -/
lemma harmonic_seed_bound_gen (P : ℕ) (hP : P = 40960) :
    ∃ C_seed : ℕ, ∀ (B : ℕ) (T : Finset ℕ),
      (∀ m ∈ T, 1 ≤ m ∧ m % 2 = 1 ∧
        (m ≤ B ∨
          ∃ (L k c : ℕ) (x e : ℕ → ℕ),
            (m ≤ 2 ^ L ∧ (L = 0 ∨ 2 ^ (L - 1) < m)) ∧ k ≤ L ∧
            L + c / 2 + 1 ≤ L - L / 2048 + 3 + k / 30 ∧
            5 * (k / 3) + 3 + 3 * (c / 2 + 1) ≤ L - L / 2048 + 10 ∧
            (x 0 = m ∧ ∀ i < k, x (i + 1) % 2 = 1 ∧ 3 * x i + 1 = 2 ^ e i * x (i + 1)) ∧
            (∑ i ∈ Finset.range k, e i) ≤ c + 5 * k / 3)) →
      B ≤ 2 ^ P →
      ∑ m ∈ T, (1 : ℚ) / (m : ℚ) ≤ (C_seed : ℚ) := by
  refine ⟨P + 1 + 256000000, fun B T hT hBP => ?_⟩
  let T_small := T.filter (fun m => m ≤ 2 ^ P)
  let T_large := T.filter (fun m => ¬ (m ≤ 2 ^ P))
  have hsplit : ∑ m ∈ T, (1 : ℚ) / (m : ℚ) =
      (∑ m ∈ T_small, (1 : ℚ) / (m : ℚ)) + (∑ m ∈ T_large, (1 : ℚ) / (m : ℚ)) :=
    (Finset.sum_filter_add_sum_filter_not T (fun m => m ≤ 2 ^ P) (fun m => (1 : ℚ) / (m : ℚ))).symm
  rw [hsplit]
  have hsmall : ∑ m ∈ T_small, (1 : ℚ) / (m : ℚ) ≤ (P : ℚ) + 1 := by
    have hsub : T_small ⊆ Finset.Icc (1 : ℕ) (2 ^ P) := by
      intro m hm
      rw [Finset.mem_filter] at hm
      exact Finset.mem_Icc.mpr ⟨(hT m hm.1).1, hm.2⟩
    have h1 : ∑ m ∈ T_small, (1 : ℚ) / (m : ℚ) ≤
        ∑ m ∈ Finset.Icc (1 : ℕ) (2 ^ P), (1 : ℚ) / (m : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun m _ _ => div_nonneg zero_le_one (Nat.cast_nonneg m))
    exact h1.trans (harmonic_le_pow_two P)
  have hlarge : ∑ m ∈ T_large, (1 : ℚ) / (m : ℚ) ≤ (256000000 : ℚ) := by
    refine harmonic_seed_large_bound T_large (T_large.sup id + 1)
      (fun m hm => (hT m (Finset.mem_filter.mp hm).1).2.1) ?_
    intro m hm
    have hm_f := Finset.mem_filter.mp hm
    have hgt : 2 ^ P < m := Nat.lt_of_not_ge hm_f.2
    rcases (hT m hm_f.1).2.2 with hleB | ⟨L, k, c, x, e, hbits, hkL, hineq1, hineq2, hword, hsumE⟩
    · exact absurd (hleB.trans hBP) (not_le.mpr hgt)
    · have hL_ge : 40961 ≤ L := by
        by_contra hlt
        have hle : L ≤ P := by omega
        exact not_le.mpr hgt (hbits.1.trans (pow_two_mono hle))
      have hlow_m : 2 ^ (L - 1) < m := by
        rcases hbits.2 with h0 | hpos
        · exact absurd h0 (by omega)
        · exact hpos
      have hL_lt : L < T_large.sup id + 1 := by
        have h2 : L - 1 < 2 ^ (L - 1) := Nat.lt_two_pow_self
        have h3 : m ≤ T_large.sup id := Finset.le_sup (f := id) hm
        omega
      have hval_eq := (word_unique hword).2.2
      have hval_le_c : valSum k m ≤ c + 5 * k / 3 := hval_eq ▸ hsumE
      have hk_low : 30 * (L / 2048 - 2) ≤ k := by omega
      have hE_bound_q : valSum k m ≤ 26 * (k / 15) + 28 := by omega
      have hE_le_L : valSum k m ≤ L - 1 := by omega
      exact ⟨L, Finset.mem_Ico.mpr ⟨hL_ge, hL_lt⟩, k, Finset.mem_Icc.mpr ⟨hk_low, hkL⟩,
        Finset.mem_Ioc.mpr ⟨hlow_m, hbits.1⟩, le_min hE_le_L hE_bound_q⟩
  push_cast
  linarith

/-! ## Part 4: Backward-tree 2-weight Lyapunov bound for excessive prefixes -/

/-- Two-state mod-3 Lyapunov weight: `1` for `y ≡ 1 (mod 3)`, `4/3` for `y ≡ 2 (mod 3)`. -/
def wMod3 (y : ℕ) : ℚ := if y % 3 = 1 then 1 else 4 / 3

lemma wMod3_ge_one (y : ℕ) : (1 : ℚ) ≤ wMod3 y := by
  unfold wMod3; split_ifs <;> norm_num

lemma wMod3_le_four_thirds (y : ℕ) : wMod3 y ≤ (4 / 3 : ℚ) := by
  unfold wMod3; split_ifs <;> norm_num

lemma pow_two_mod_nine (q r : ℕ) : (2 ^ (6 * q + r)) % 9 = (2 ^ r) % 9 := by
  induction q with
  | zero => simp
  | succ j ih =>
    have h1 : 6 * (j + 1) + r = (6 * j + r) + 6 := by omega
    rw [h1, pow_add, Nat.mul_mod, ih]
    norm_num

lemma inv_m_le_stepOdd {m y : ℕ} (hm : 13 ≤ m) (hstep : stepOdd m = y) :
    (3 / 2 : ℚ) ^ valOdd m / (m : ℚ) ≤
    (40 / 13 : ℚ) * ((3 / 4 : ℚ) ^ valOdd m) / (y : ℚ) := by
  obtain ⟨heq, _⟩ := valOdd_spec m
  rw [hstep] at heq
  have hm_pos : (0 : ℚ) < (m : ℚ) := by exact_mod_cast (by omega : 0 < m)
  have hy_pos : (0 : ℚ) < (y : ℚ) := by
    have h2 : 0 < 2 ^ valOdd m := pow_pos (by decide) _
    have : 0 < y := by
      by_contra h0
      have hy0 : y = 0 := by omega
      rw [hy0, mul_zero] at heq; omega
    exact_mod_cast this
  have h2_pos : (0 : ℚ) < (2 : ℚ) ^ valOdd m := by positivity
  have hineqN : 13 * (2 ^ valOdd m * y) ≤ 40 * m := by omega
  have hineqQ : (13 : ℚ) * ((2 : ℚ) ^ valOdd m * (y : ℚ)) ≤ 40 * (m : ℚ) := by
    exact_mod_cast hineqN
  have hinv : (1 : ℚ) / (m : ℚ) ≤ (40 / 13 : ℚ) / ((2 : ℚ) ^ valOdd m * (y : ℚ)) := by
    rw [div_le_div_iff₀ hm_pos (mul_pos h2_pos hy_pos)]
    linarith
  calc (3 / 2 : ℚ) ^ valOdd m / (m : ℚ)
      = (3 / 2 : ℚ) ^ valOdd m * ((1 : ℚ) / (m : ℚ)) := by ring
    _ ≤ (3 / 2 : ℚ) ^ valOdd m * ((40 / 13 : ℚ) / ((2 : ℚ) ^ valOdd m * (y : ℚ))) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = (40 / 13 : ℚ) * ((3 / 4 : ℚ) ^ valOdd m) / (y : ℚ) := by
        have h34 : (3 / 4 : ℚ) ^ valOdd m = (3 / 2 : ℚ) ^ valOdd m / (2 : ℚ) ^ valOdd m := by
          rw [← div_pow]; norm_num
        rw [h34]
        field_simp

lemma valOdd_injOn_preimage {y : ℕ} (S : Finset ℕ) (hS : ∀ m ∈ S, stepOdd m = y) :
    Set.InjOn valOdd (S : Set ℕ) := by
  intro m₁ hm₁ m₂ hm₂ hval
  have h1 := (valOdd_spec m₁).1
  have h2 := (valOdd_spec m₂).1
  rw [hS m₁ hm₁] at h1
  rw [hS m₂ hm₂, ← hval] at h2
  omega

/-- Final backward step (`i = 0`, allowing `m % 3 = 0`): factor `≤ 10`. -/
lemma backward_step_final {y : ℕ} (S : Finset ℕ)
    (hS : ∀ m ∈ S, 13 ≤ m ∧ m % 2 = 1 ∧ stepOdd m = y) :
    ∑ m ∈ S, (3 / 2 : ℚ) ^ valOdd m / (m : ℚ) ≤ (10 : ℚ) * (wMod3 y / (y : ℚ)) := by
  by_cases hne : S.Nonempty
  · have hy_pos : (0 : ℚ) < (y : ℚ) := by
      rcases hne with ⟨m₀, hm₀⟩
      have heq := (valOdd_spec m₀).1
      rw [(hS m₀ hm₀).2.2] at heq
      have : 0 < y := by
        by_contra h0; have hy0 : y = 0 := by omega
        rw [hy0, mul_zero] at heq; omega
      exact_mod_cast this
    have h1 :
        ∑ m ∈ S, (3 / 2 : ℚ) ^ valOdd m / (m : ℚ) ≤
        ((40 / 13 : ℚ) / (y : ℚ)) * ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun m hm => ?_
      have hstep := inv_m_le_stepOdd (hS m hm).1 (hS m hm).2.2
      linarith [show (40 / 13 : ℚ) * (3 / 4 : ℚ) ^ valOdd m / (y : ℚ) =
        (40 / 13 : ℚ) / (y : ℚ) * (3 / 4 : ℚ) ^ valOdd m by ring]
    refine h1.trans ?_
    let E_sup := (S.image valOdd).sup id
    have hsum_img :
        ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m = ∑ e ∈ S.image valOdd, (3 / 4 : ℚ) ^ e :=
      (Finset.sum_image (f := fun e => (3 / 4 : ℚ) ^ e)
        (valOdd_injOn_preimage S fun m hm => (hS m hm).2.2)).symm
    have hsub_icc : S.image valOdd ⊆ Finset.Icc 1 E_sup := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨m, hmS, rfl⟩
      exact Finset.mem_Icc.mpr ⟨valOdd_pos_of_odd (hS m hmS).2.1,
        Finset.le_sup (f := id) (Finset.mem_image_of_mem valOdd hmS)⟩
    have hgeom := geom_sum_Icc_le (r := (3 / 4 : ℚ)) (by norm_num) (by norm_num) E_sup
    have hsum_le3 : ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m ≤ (3 : ℚ) := by
      rw [hsum_img]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub_icc (fun _ _ _ => by positivity)).trans ?_
      norm_num at hgeom
      exact hgeom
    have hw1 := wMod3_ge_one y
    have h2 : ((40 / 13 : ℚ) / (y : ℚ)) * ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m ≤ (10 : ℚ) / (y : ℚ) := by
      calc ((40 / 13 : ℚ) / (y : ℚ)) * ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m
          ≤ ((40 / 13 : ℚ) / (y : ℚ)) * 3 := mul_le_mul_of_nonneg_left hsum_le3 (by positivity)
        _ = (120 / 13 : ℚ) / (y : ℚ) := by ring
        _ ≤ (10 : ℚ) / (y : ℚ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hy_pos)
    refine h2.trans ?_
    have : (10 : ℚ) / (y : ℚ) = (10 : ℚ) * (1 / (y : ℚ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hw1 (le_of_lt hy_pos)) (by norm_num)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hw0 : (0 : ℚ) ≤ wMod3 y := le_trans (by norm_num) (wMod3_ge_one y)
    positivity

/-- Residue-class sum along `e = 6 * q + r` (`r ∈ {1..6}`): bounded by `(3/4)^r * (1 - (3/4)^6)⁻¹`. -/
lemma sum_fiber_mod6 {y r : ℕ} (S : Finset ℕ)
    (hS : ∀ m ∈ S, stepOdd m = y ∧ 1 ≤ valOdd m ∧ (valOdd m - 1) % 6 + 1 = r) :
    ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m ≤ ((3 / 4 : ℚ) ^ r) * (1 - (3 / 4 : ℚ) ^ 6)⁻¹ := by
  let qf : ℕ → ℕ := fun m => (valOdd m - 1) / 6
  have hval_eq : ∀ m ∈ S, valOdd m = 6 * qf m + r := by
    intro m hm
    have h1 := (hS m hm).2.1
    have h2 := (hS m hm).2.2
    dsimp only [qf]; omega
  have hq_inj : Set.InjOn qf (S : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ hq
    apply valOdd_injOn_preimage S (fun m hm => (hS m hm).1) hm₁ hm₂
    rw [hval_eq m₁ hm₁, hval_eq m₂ hm₂, hq]
  have hrw :
      ∑ m ∈ S, (3 / 4 : ℚ) ^ valOdd m =
      ((3 / 4 : ℚ) ^ r) * ∑ m ∈ S, ((3 / 4 : ℚ) ^ 6) ^ (qf m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [hval_eq m hm, pow_add, pow_mul, mul_comm]
  rw [hrw]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have himg :
      ∑ m ∈ S, ((3 / 4 : ℚ) ^ 6) ^ (qf m) =
      ∑ q ∈ S.image qf, ((3 / 4 : ℚ) ^ 6) ^ q :=
    (Finset.sum_image (f := fun q => ((3 / 4 : ℚ) ^ 6) ^ q) hq_inj).symm
  rw [himg]
  let Q_sup := (S.image qf).sup id + 1
  have hsub : S.image qf ⊆ Finset.range Q_sup := by
    intro q hq
    rw [Finset.mem_range]
    have hle := Finset.le_sup (f := id) hq
    dsimp only [Q_sup, id] at hle ⊢; omega
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  exact geom_sum_le (r := (3 / 4 : ℚ) ^ 6) (by norm_num) (by norm_num) Q_sup

/-- Interior backward step (`i ≥ 1`, where every `m ∈ S` has `m % 3 ≠ 0`):
uniform contraction factor `37 / 10` for the 2-state weight `wMod3`. -/
lemma backward_step_interior {y : ℕ} (hy3 : y % 3 ≠ 0) (S : Finset ℕ)
    (hS : ∀ m ∈ S, 13 ≤ m ∧ m % 2 = 1 ∧ m % 3 ≠ 0 ∧ stepOdd m = y) :
    ∑ m ∈ S, (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ)) ≤
    (37 / 10 : ℚ) * (wMod3 y / (y : ℚ)) := by
  by_cases hne : S.Nonempty
  · have hy_pos : (0 : ℚ) < (y : ℚ) := by
      rcases hne with ⟨m₀, hm₀⟩
      have heq := (valOdd_spec m₀).1
      rw [(hS m₀ hm₀).2.2.2] at heq
      have : 0 < y := by
        by_contra h0; have hy0 : y = 0 := by omega
        rw [hy0, mul_zero] at heq; omega
      exact_mod_cast this
    -- Fiber S by r = (valOdd m - 1) % 6 + 1 ∈ {1, ..., 6}
    let rf : ℕ → ℕ := fun m => (valOdd m - 1) % 6 + 1
    have hrf_mem : ∀ m ∈ S, rf m ∈ Finset.Icc 1 6 := by
      intro m _; rw [Finset.mem_Icc]; dsimp only [rf]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hrf_mem]
    -- Target coefficient for each residue class r ∈ {1..6}
    let coeff : ℕ → ℚ := fun r =>
      let res := (2 ^ r * (y % 9)) % 9
      if res = 4 then 1 else if res = 7 then 4 / 3 else 0
    have hfiber_le : ∀ r ∈ Finset.Icc 1 6,
        ∑ m ∈ S.filter (fun m => rf m = r), (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ)) ≤
        ((40 / 13 : ℚ) / (y : ℚ)) * (coeff r * (((3 / 4 : ℚ) ^ r) * (1 - (3 / 4 : ℚ) ^ 6)⁻¹)) := by
      intro r hr
      rw [Finset.mem_Icc] at hr
      let Sr := S.filter (fun m => rf m = r)
      -- Every m ∈ Sr satisfies (3 * m + 1) % 9 = (2^r * (y % 9)) % 9, forcing wMod3 m = coeff r!
      have hSr_w : ∀ m ∈ Sr, wMod3 m = coeff r ∧ ((2 ^ r * (y % 9)) % 9 = 4 ∨ (2 ^ r * (y % 9)) % 9 = 7) := by
        intro m hm
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hmr : rf m = r := (Finset.mem_filter.mp hm).2
        have h1 := valOdd_pos_of_odd (hS m hmS).2.1
        have hval_decomp : valOdd m = 6 * ((valOdd m - 1) / 6) + r := by
          dsimp only [rf] at hmr; omega
        have heq := (valOdd_spec m).1
        rw [(hS m hmS).2.2.2, hval_decomp] at heq
        have hmod9 : (3 * m + 1) % 9 = (2 ^ r * (y % 9)) % 9 := by
          rw [← heq, Nat.mul_mod, pow_two_mod_nine, ← Nat.mul_mod, Nat.mul_mod_mod]
        have hm3 := (hS m hmS).2.2.1
        have h3m : (3 * m + 1) % 9 = 3 * (m % 3) + 1 := by omega
        rw [h3m] at hmod9
        have hcases : m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hcases with h1m | h2m
        · have hres4 : (2 ^ r * (y % 9)) % 9 = 4 := by omega
          refine ⟨?_, Or.inl hres4⟩
          dsimp only [wMod3, coeff]
          rw [h1m, hres4]
          norm_num
        · have hres7 : (2 ^ r * (y % 9)) % 9 = 7 := by omega
          refine ⟨?_, Or.inr hres7⟩
          dsimp only [wMod3, coeff]
          rw [h2m, hres7]
          norm_num
      have hSr_le :
          ∑ m ∈ Sr, (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ)) ≤
          ((40 / 13 : ℚ) / (y : ℚ)) * coeff r * ∑ m ∈ Sr, (3 / 4 : ℚ) ^ valOdd m := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun m hm => ?_
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        have hw := (hSr_w m hm).1
        have hinv := inv_m_le_stepOdd (hS m hmS).1 (hS m hmS).2.2.2
        have hc0 : (0 : ℚ) ≤ coeff r := by
          rw [← hw]; exact le_trans (by norm_num) (wMod3_ge_one m)
        calc (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ))
            = coeff r * ((3 / 2 : ℚ) ^ valOdd m / (m : ℚ)) := by rw [hw]; ring
          _ ≤ coeff r * ((40 / 13 : ℚ) * ((3 / 4 : ℚ) ^ valOdd m) / (y : ℚ)) :=
              mul_le_mul_of_nonneg_left hinv hc0
          _ = ((40 / 13 : ℚ) / (y : ℚ)) * coeff r * (3 / 4 : ℚ) ^ valOdd m := by ring
      refine hSr_le.trans ?_
      rw [mul_assoc]
      have hc0 : (0 : ℚ) ≤ coeff r := by dsimp only [coeff]; split_ifs <;> norm_num
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hc0) (by positivity)
      exact sum_fiber_mod6 Sr fun m hm => by
        have hmS : m ∈ S := (Finset.mem_filter.mp hm).1
        exact ⟨(hS m hmS).2.2.2, valOdd_pos_of_odd (hS m hmS).2.1, (Finset.mem_filter.mp hm).2⟩
    refine (Finset.sum_le_sum hfiber_le).trans ?_
    rw [← Finset.mul_sum]
    have hcoeff_bound :
        (40 / 13 : ℚ) * ∑ r ∈ Finset.Icc 1 6, coeff r * (((3 / 4 : ℚ) ^ r) * (1 - (3 / 4 : ℚ) ^ 6)⁻¹) ≤
        (37 / 10 : ℚ) * wMod3 y := by
      have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
      rw [hIcc]
      have hmod9_lt : y % 9 < 9 := Nat.mod_lt y (by decide)
      have hmod3_eq : y % 3 = (y % 9) % 3 := by omega
      dsimp only [coeff, wMod3]
      rw [hmod3_eq]
      generalize hrem : y % 9 = s at hmod9_lt hmod3_eq ⊢
      have hs3 : s % 3 ≠ 0 := by omega
      interval_cases s <;> (try contradiction) <;> norm_num
    calc ((40 / 13 : ℚ) / (y : ℚ)) *
            ∑ r ∈ Finset.Icc 1 6, coeff r * (((3 / 4 : ℚ) ^ r) * (1 - (3 / 4 : ℚ) ^ 6)⁻¹)
        = ((40 / 13 : ℚ) *
            ∑ r ∈ Finset.Icc 1 6, coeff r * (((3 / 4 : ℚ) ^ r) * (1 - (3 / 4 : ℚ) ^ 6)⁻¹)) / (y : ℚ) := by ring
      _ ≤ ((37 / 10 : ℚ) * wMod3 y) / (y : ℚ) :=
          div_le_div_of_nonneg_right hcoeff_bound (le_of_lt hy_pos)
      _ = (37 / 10 : ℚ) * (wMod3 y / (y : ℚ)) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    have hw0 : (0 : ℚ) ≤ wMod3 y := le_trans (by norm_num) (wMod3_ge_one y)
    positivity

/-- Induction for `k` interior steps (`m % 3 ≠ 0` along the entire prefix): factor `(37/10)^k`. -/
lemma backward_interior_iter :
    ∀ (k : ℕ) {y : ℕ} (_hy3 : y % 3 ≠ 0) (S : Finset ℕ),
      (∀ m ∈ S, m % 2 = 1 ∧ (¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧
        m % 3 ≠ 0 ∧ stepOdd^[k] m = y) →
      ∑ m ∈ S, (3 / 2 : ℚ) ^ valSum k m * (wMod3 m / (m : ℚ)) ≤
      (37 / 10 : ℚ) ^ k * (wMod3 y / (y : ℚ)) := by
  intro k
  induction k with
  | zero =>
    intro y _ S hS
    by_cases hyS : y ∈ S
    · have hS_eq : S = {y} := by
        ext m; simp only [Finset.mem_singleton]
        exact ⟨fun hm => by simpa using (hS m hm).2.2.2, fun h => h ▸ hyS⟩
      rw [hS_eq]; simp [valSum]
    · have hS_eq : S = ∅ := by
        ext m; simp only [Finset.notMem_empty, iff_false]
        intro hm
        have hmy : m = y := by simpa using (hS m hm).2.2.2
        exact hyS (hmy ▸ hm)
      rw [hS_eq, Finset.sum_empty]
      have hw0 : (0 : ℚ) ≤ wMod3 y := le_trans (by norm_num) (wMod3_ge_one y)
      positivity
  | succ j ih =>
    intro y hy3 S hS
    let Z := S.image stepOdd
    have hmap : ∀ m ∈ S, stepOdd m ∈ Z := fun m hm => Finset.mem_image_of_mem stepOdd hm
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    have hinner : ∀ z ∈ Z,
        ∑ m ∈ S.filter (fun m => stepOdd m = z),
          (3 / 2 : ℚ) ^ valSum (j + 1) m * (wMod3 m / (m : ℚ)) ≤
        (37 / 10 : ℚ) * ((3 / 2 : ℚ) ^ valSum j z * (wMod3 z / (z : ℚ))) := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨m₀, hm₀, rfl⟩
      have hz3 : (stepOdd m₀) % 3 ≠ 0 := stepOdd_mod3_ne_zero m₀
      have hfactor :
          ∑ m ∈ S.filter (fun m => stepOdd m = stepOdd m₀),
            (3 / 2 : ℚ) ^ valSum (j + 1) m * (wMod3 m / (m : ℚ)) =
          (3 / 2 : ℚ) ^ valSum j (stepOdd m₀) *
            ∑ m ∈ S.filter (fun m => stepOdd m = stepOdd m₀),
              (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm => ?_
        have hstep := (Finset.mem_filter.mp hm).2
        rw [valSum_succ, hstep, pow_add]; ring
      rw [hfactor]
      have hstep_bd := backward_step_interior hz3 (S.filter (fun m => stepOdd m = stepOdd m₀)) fun m hm => by
        have hmS := (Finset.mem_filter.mp hm).1
        have h13 := (iterOdd_ge_thirteen (hS m hmS).1 (hS m hmS).2.1 0).1
        exact ⟨by simpa using h13, (hS m hmS).1, (hS m hmS).2.2.1, (Finset.mem_filter.mp hm).2⟩
      calc (3 / 2 : ℚ) ^ valSum j (stepOdd m₀) *
              ∑ m ∈ S.filter (fun m => stepOdd m = stepOdd m₀),
                (3 / 2 : ℚ) ^ valOdd m * (wMod3 m / (m : ℚ))
          ≤ (3 / 2 : ℚ) ^ valSum j (stepOdd m₀) *
              ((37 / 10 : ℚ) * (wMod3 (stepOdd m₀) / (stepOdd m₀ : ℚ))) :=
            mul_le_mul_of_nonneg_left hstep_bd (by positivity)
        _ = (37 / 10 : ℚ) * ((3 / 2 : ℚ) ^ valSum j (stepOdd m₀) *
              (wMod3 (stepOdd m₀) / (stepOdd m₀ : ℚ))) := by ring
    refine (Finset.sum_le_sum hinner).trans ?_
    rw [← Finset.mul_sum]
    have houter := ih hy3 Z fun z hz => by
      rcases Finset.mem_image.mp hz with ⟨m, hmS, rfl⟩
      have h1 := iterOdd_ge_thirteen (hS m hmS).1 (hS m hmS).2.1 1
      have hiter : stepOdd^[j] (stepOdd m) = y := by
        have := (hS m hmS).2.2.2
        rwa [Function.iterate_succ_apply] at this
      exact ⟨by simpa using h1.2.1, by simpa using h1.2.2, stepOdd_mod3_ne_zero m, hiter⟩
    calc (37 / 10 : ℚ) * ∑ z ∈ Z, (3 / 2 : ℚ) ^ valSum j z * (wMod3 z / (z : ℚ))
        ≤ (37 / 10 : ℚ) * ((37 / 10 : ℚ) ^ j * (wMod3 y / (y : ℚ))) :=
          mul_le_mul_of_nonneg_left houter (by norm_num)
      _ = (37 / 10 : ℚ) ^ (j + 1) * (wMod3 y / (y : ℚ)) := by rw [pow_succ']; ring

/-- Full backward-tree bound for `k ≥ 1` (allowing `m % 3 = 0` at `i = 0`). -/
lemma backward_tree_bound {k y : ℕ} (hk : 1 ≤ k) (hy3 : y % 3 ≠ 0) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m % 2 = 1 ∧ (¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧ stepOdd^[k] m = y) :
    ∑ m ∈ S, (3 / 2 : ℚ) ^ valSum k m / (m : ℚ) ≤
    (14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1) / (y : ℚ) := by
  have hk_eq : k = (k - 1) + 1 := by omega
  let Z := S.image stepOdd
  have hmap : ∀ m ∈ S, stepOdd m ∈ Z := fun m hm => Finset.mem_image_of_mem stepOdd hm
  rw [← Finset.sum_fiberwise_of_maps_to hmap]
  have hinner : ∀ z ∈ Z,
      ∑ m ∈ S.filter (fun m => stepOdd m = z), (3 / 2 : ℚ) ^ valSum k m / (m : ℚ) ≤
      (10 : ℚ) * ((3 / 2 : ℚ) ^ valSum (k - 1) z * (wMod3 z / (z : ℚ))) := by
    intro z hz
    have hfactor :
        ∑ m ∈ S.filter (fun m => stepOdd m = z), (3 / 2 : ℚ) ^ valSum k m / (m : ℚ) =
        (3 / 2 : ℚ) ^ valSum (k - 1) z *
          ∑ m ∈ S.filter (fun m => stepOdd m = z), (3 / 2 : ℚ) ^ valOdd m / (m : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hstep := (Finset.mem_filter.mp hm).2
      conv_lhs => rw [hk_eq, valSum_succ, hstep, pow_add]
      ring
    rw [hfactor]
    have hfin := backward_step_final (y := z) (S.filter (fun m => stepOdd m = z)) fun m hm => by
      have hmS := (Finset.mem_filter.mp hm).1
      have h13 := (iterOdd_ge_thirteen (hS m hmS).1 (hS m hmS).2.1 0).1
      exact ⟨by simpa using h13, (hS m hmS).1, (Finset.mem_filter.mp hm).2⟩
    calc (3 / 2 : ℚ) ^ valSum (k - 1) z *
            ∑ m ∈ S.filter (fun m => stepOdd m = z), (3 / 2 : ℚ) ^ valOdd m / (m : ℚ)
        ≤ (3 / 2 : ℚ) ^ valSum (k - 1) z * ((10 : ℚ) * (wMod3 z / (z : ℚ))) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = (10 : ℚ) * ((3 / 2 : ℚ) ^ valSum (k - 1) z * (wMod3 z / (z : ℚ))) := by ring
  refine (Finset.sum_le_sum hinner).trans ?_
  rw [← Finset.mul_sum]
  have houter := backward_interior_iter (k - 1) hy3 Z fun z hz => by
    rcases Finset.mem_image.mp hz with ⟨m, hmS, rfl⟩
    have h1 := iterOdd_ge_thirteen (hS m hmS).1 (hS m hmS).2.1 1
    have hiter : stepOdd^[k - 1] (stepOdd m) = y := by
      have := (hS m hmS).2.2
      rw [hk_eq, Function.iterate_succ_apply] at this
      exact this
    exact ⟨by simpa using h1.2.1, by simpa using h1.2.2, stepOdd_mod3_ne_zero m, hiter⟩
  have hw43 := wMod3_le_four_thirds y
  calc (10 : ℚ) * ∑ z ∈ Z, (3 / 2 : ℚ) ^ valSum (k - 1) z * (wMod3 z / (z : ℚ))
      ≤ (10 : ℚ) * ((37 / 10 : ℚ) ^ (k - 1) * (wMod3 y / (y : ℚ))) :=
        mul_le_mul_of_nonneg_left houter (by norm_num)
    _ ≤ (10 : ℚ) * ((37 / 10 : ℚ) ^ (k - 1) * ((4 / 3 : ℚ) / (y : ℚ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by norm_num)
        exact div_le_div_of_nonneg_right hw43 (Nat.cast_nonneg y)
    _ = ((40 / 3 : ℚ) * (37 / 10 : ℚ) ^ (k - 1)) / (y : ℚ) := by ring
    _ ≤ ((14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1)) / (y : ℚ) := by
        refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg y)
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

/-- Combining `valSum k m ≥ 10 * k / 3 + extra` with `backward_tree_bound` gives
geometric decay `57 * (9/10)^((k - 1)/3) / (3/2)^extra / y`. -/
lemma backward_excess_bound {k extra y : ℕ} (hk : 1 ≤ k) (hy3 : y % 3 ≠ 0) (S : Finset ℕ)
    (hS : ∀ m ∈ S, m % 2 = 1 ∧ (¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧
      stepOdd^[k] m = y ∧ 10 * k / 3 + extra ≤ valSum k m) :
    ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
    (57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) / ((3 / 2 : ℚ) ^ extra) * ((1 : ℚ) / (y : ℚ)) := by
  have h1 :
      ((3 / 2 : ℚ) ^ (10 * k / 3 + extra)) * ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
      ∑ m ∈ S, (3 / 2 : ℚ) ^ valSum k m / (m : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm => ?_
    have hmono : (3 / 2 : ℚ) ^ (10 * k / 3 + extra) ≤ (3 / 2 : ℚ) ^ valSum k m :=
      pow_le_pow_right₀ (by norm_num) (hS m hm).2.2.2
    calc (3 / 2 : ℚ) ^ (10 * k / 3 + extra) * ((1 : ℚ) / (m : ℚ))
        = (3 / 2 : ℚ) ^ (10 * k / 3 + extra) / (m : ℚ) := by ring
      _ ≤ (3 / 2 : ℚ) ^ valSum k m / (m : ℚ) :=
          div_le_div_of_nonneg_right hmono (Nat.cast_nonneg m)
  have h2 := backward_tree_bound hk hy3 S fun m hm =>
    ⟨(hS m hm).1, (hS m hm).2.1, (hS m hm).2.2.1⟩
  have hpos_pow : (0 : ℚ) < (3 / 2 : ℚ) ^ (10 * k / 3 + extra) := by positivity
  have hdiv :
      ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
      ((14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1) / (3 / 2 : ℚ) ^ (10 * k / 3)) / ((3 / 2 : ℚ) ^ extra) *
        ((1 : ℚ) / (y : ℚ)) := by
    have h12 := h1.trans h2
    have hmul : ∑ m ∈ S, (1 : ℚ) / (m : ℚ) ≤
        ((14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1) / (y : ℚ)) / (3 / 2 : ℚ) ^ (10 * k / 3 + extra) :=
      (le_div_iff₀' hpos_pow).mpr h12
    refine hmul.trans_eq ?_
    rw [pow_add]
    ring
  refine hdiv.trans ?_
  have hdecay :
      (14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1) / (3 / 2 : ℚ) ^ (10 * k / 3) ≤
      (57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) := by
    let q := (k - 1) / 3
    have hk_le : k - 1 ≤ 3 * q + 2 := by dsimp only [q]; omega
    have h10_ge : 10 * q + 3 ≤ 10 * k / 3 := by dsimp only [q]; omega
    have hnum : (37 / 10 : ℚ) ^ (k - 1) ≤ (37 / 10 : ℚ) ^ (3 * q + 2) :=
      pow_le_pow_right₀ (by norm_num) hk_le
    have hden : (3 / 2 : ℚ) ^ (10 * q + 3) ≤ (3 / 2 : ℚ) ^ (10 * k / 3) :=
      pow_le_pow_right₀ (by norm_num) h10_ge
    have hstep1 :
        (14 : ℚ) * (37 / 10 : ℚ) ^ (k - 1) / (3 / 2 : ℚ) ^ (10 * k / 3) ≤
        (14 : ℚ) * (37 / 10 : ℚ) ^ (3 * q + 2) / (3 / 2 : ℚ) ^ (10 * q + 3) :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum (by norm_num))
        (by positivity) hden
    refine hstep1.trans ?_
    have hrew :
        (14 : ℚ) * (37 / 10 : ℚ) ^ (3 * q + 2) / (3 / 2 : ℚ) ^ (10 * q + 3) =
        ((14 : ℚ) * (37 / 10 : ℚ) ^ 2 / (3 / 2 : ℚ) ^ 3) *
          (((37 / 10 : ℚ) ^ 3 / (3 / 2 : ℚ) ^ 10) ^ q) := by
      rw [pow_add, pow_add, pow_mul, pow_mul]
      rw [div_pow ((37 / 10 : ℚ) ^ 3)]
      ring
    rw [hrew]
    have hc1 : (14 : ℚ) * (37 / 10 : ℚ) ^ 2 / (3 / 2 : ℚ) ^ 3 ≤ 57 := by norm_num
    have hc2 : (37 / 10 : ℚ) ^ 3 / (3 / 2 : ℚ) ^ 10 ≤ 9 / 10 := by norm_num
    exact mul_le_mul hc1 (pow_le_pow_left₀ (by positivity) hc2 q) (by positivity) (by norm_num)
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hdecay (by positivity)) (by positivity)

/-! ## Part 5: Final assembly of `H1` -/

lemma sum_k_geom_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) ≤ (1710 : ℚ) := by
  rw [← Finset.mul_sum]
  have hbij :
      ∑ k ∈ Finset.Icc 1 K, (9 / 10 : ℚ) ^ ((k - 1) / 3) =
      ∑ i ∈ Finset.range K, (9 / 10 : ℚ) ^ (i / 3) := by
    refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro i hi; rw [Finset.mem_range] at hi
      exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro _ _; rfl
  rw [hbij]
  have hg := sum_div_geom_le (r := (9 / 10 : ℚ)) (by norm_num) (by norm_num) 3 K (by decide)
  have h30 : (3 : ℚ) * (1 - (9 / 10 : ℚ))⁻¹ = 30 := by norm_num
  linarith

/-- Standalone bound for the `2A` (`seed (x k)`) branch, keeping `S_2A` abstract. -/
lemma bound_2A (C_seed : ℕ) (Pseed : ℕ → Prop)
    (hC_seed : ∀ T : Finset ℕ, (∀ m ∈ T, 1 ≤ m ∧ m % 2 = 1 ∧ Pseed m) →
      ∑ m ∈ T, (1 : ℚ) / (m : ℚ) ≤ (C_seed : ℚ))
    (S_2A : Finset ℕ)
    (hS : ∀ m ∈ S_2A, m % 2 = 1 ∧ (¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧
      ∃ k : ℕ, 1 ≤ k ∧ Pseed (stepOdd^[k] m) ∧ 10 * k / 3 ≤ valSum k m) :
    ∑ m ∈ S_2A, (1 : ℚ) / (m : ℚ) ≤ (1710 : ℚ) * (C_seed : ℚ) := by
  classical
  let kA : ℕ → ℕ := fun m => if h : m ∈ S_2A then (hS m h).2.2.choose else 1
  have hkA_spec : ∀ m ∈ S_2A, 1 ≤ kA m ∧ Pseed (stepOdd^[kA m] m) ∧ 10 * kA m / 3 ≤ valSum (kA m) m := by
    intro m hm; dsimp only [kA]; rw [dif_pos hm]; exact (hS m hm).2.2.choose_spec
  let K := (S_2A.image kA).sup id
  let U := S_2A.image (fun m => stepOdd^[kA m] m)
  have hU_seed : ∑ y ∈ U, (1 : ℚ) / (y : ℚ) ≤ (C_seed : ℚ) := by
    refine hC_seed U fun y hy => ?_
    rcases Finset.mem_image.mp hy with ⟨m, hm, rfl⟩
    have h13 := iterOdd_ge_thirteen (hS m hm).1 (hS m hm).2.1 (kA m)
    exact ⟨by omega, h13.2.1, (hkA_spec m hm).2.1⟩
  have hmapA : ∀ m ∈ S_2A, kA m ∈ Finset.Icc 1 K := fun m hm =>
    Finset.mem_Icc.mpr ⟨(hkA_spec m hm).1, Finset.le_sup (f := id) (Finset.mem_image_of_mem kA hm)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmapA]
  have hper_k : ∀ k ∈ Finset.Icc 1 K,
      ∑ m ∈ S_2A.filter (fun m => kA m = k), (1 : ℚ) / (m : ℚ) ≤
      ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3))) * ∑ y ∈ U, (1 : ℚ) / (y : ℚ) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let Fk := S_2A.filter (fun m => kA m = k)
    have hmapY : ∀ m ∈ Fk, stepOdd^[k] m ∈ U := by
      intro m hm
      have hm2A := (Finset.mem_filter.mp hm).1
      have hkm := (Finset.mem_filter.mp hm).2
      rw [← hkm]
      exact Finset.mem_image_of_mem _ hm2A
    rw [← Finset.sum_fiberwise_of_maps_to hmapY, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    let Fky := Fk.filter (fun m => stepOdd^[k] m = y)
    by_cases hne : Fky.Nonempty
    · rcases hne with ⟨m₀, hm₀⟩
      have hy3 : y % 3 ≠ 0 := by
        have hy_eq : stepOdd^[k] m₀ = y := (Finset.mem_filter.mp hm₀).2
        have hk_eq : k = (k - 1) + 1 := by omega
        rw [← hy_eq, hk_eq, Function.iterate_succ_apply']
        exact stepOdd_mod3_ne_zero _
      have hbd := backward_excess_bound (k := k) (extra := 0) (y := y) hk.1 hy3 Fky fun m hm => by
        have hmFk := (Finset.mem_filter.mp hm).1
        have hm2A := (Finset.mem_filter.mp hmFk).1
        have hkm := (Finset.mem_filter.mp hmFk).2
        have hsp := hkA_spec m hm2A
        rw [hkm] at hsp
        exact ⟨(hS m hm2A).1, (hS m hm2A).2.1, (Finset.mem_filter.mp hm).2, by omega⟩
      simpa only [pow_zero, div_one] using hbd
    · change ∑ m ∈ Fky, (1 : ℚ) / (m : ℚ) ≤ _
      rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  refine (Finset.sum_le_sum hper_k).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul (sum_k_geom_le K) hU_seed (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

/-- Standalone bound for the `2B` (`bits (x k) A ∧ bits (A + 1) B`) branch, keeping `S_2B` abstract. -/
lemma bound_2B (S_2B : Finset ℕ)
    (hS : ∀ m ∈ S_2B, m % 2 = 1 ∧ (¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧
      ∃ k A B : ℕ, 1 ≤ k ∧
        (stepOdd^[k] m ≤ 2 ^ A ∧ (A = 0 ∨ 2 ^ (A - 1) < stepOdd^[k] m)) ∧
        (A + 1 ≤ 2 ^ B ∧ (B = 0 ∨ 2 ^ (B - 1) < A + 1)) ∧
        10 * k / 3 + 4 * B ≤ valSum k m) :
    ∑ m ∈ S_2B, (1 : ℚ) / (m : ℚ) ≤ (3420 : ℚ) := by
  classical
  let kB : ℕ → ℕ := fun m => if h : m ∈ S_2B then (hS m h).2.2.choose else 1
  let AB : ℕ → ℕ := fun m => if h : m ∈ S_2B then (hS m h).2.2.choose_spec.choose else 0
  let BB : ℕ → ℕ := fun m => if h : m ∈ S_2B then (hS m h).2.2.choose_spec.choose_spec.choose else 0
  have hB_spec : ∀ m ∈ S_2B, 1 ≤ kB m ∧
      (stepOdd^[kB m] m ≤ 2 ^ AB m ∧ (AB m = 0 ∨ 2 ^ (AB m - 1) < stepOdd^[kB m] m)) ∧
      (AB m + 1 ≤ 2 ^ BB m ∧ (BB m = 0 ∨ 2 ^ (BB m - 1) < AB m + 1)) ∧
      10 * kB m / 3 + 4 * BB m ≤ valSum (kB m) m := by
    intro m hm
    dsimp only [kB, AB, BB]
    simp only [dif_pos hm]
    exact (hS m hm).2.2.choose_spec.choose_spec.choose_spec
  let K := (S_2B.image kB).sup id
  let A_max := (S_2B.image AB).sup id + 1
  have hmapK : ∀ m ∈ S_2B, kB m ∈ Finset.Icc 1 K := fun m hm =>
    Finset.mem_Icc.mpr ⟨(hB_spec m hm).1, Finset.le_sup (f := id) (Finset.mem_image_of_mem kB hm)⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmapK]
  have hper_k : ∀ k ∈ Finset.Icc 1 K,
      ∑ m ∈ S_2B.filter (fun m => kB m = k), (1 : ℚ) / (m : ℚ) ≤
      ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3))) * 2 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    let Fk := S_2B.filter (fun m => kB m = k)
    have hmapA : ∀ m ∈ Fk, AB m ∈ Finset.range A_max := by
      intro m hm
      rw [Finset.mem_range]
      have hle := Finset.le_sup (f := id) (Finset.mem_image_of_mem AB (Finset.mem_filter.mp hm).1)
      dsimp only [A_max, id] at hle ⊢; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmapA]
    have hper_A : ∀ A ∈ Finset.range A_max,
        ∑ m ∈ Fk.filter (fun m => AB m = A), (1 : ℚ) / (m : ℚ) ≤
        ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3))) * ((1 : ℚ) / ((A + 1 : ℚ) ^ 2)) := by
      intro A _
      let FkA := Fk.filter (fun m => AB m = A)
      by_cases hneA : FkA.Nonempty
      · have hA_pos : 1 ≤ A := by
          rcases hneA with ⟨m₀, hm₀⟩
          have hm2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).1
          have hkm := (Finset.mem_filter.mp (Finset.mem_filter.mp hm₀).1).2
          have hAm := (Finset.mem_filter.mp hm₀).2
          have h13 := (iterOdd_ge_thirteen (hS m₀ hm2B).1 (hS m₀ hm2B).2.1 k).1
          have hsp := hB_spec m₀ hm2B
          rw [hkm, hAm] at hsp
          have hle := hsp.2.1.1
          by_contra h0; have hA0 : A = 0 := by omega
          rw [hA0, pow_zero] at hle; omega
        have hmapY : ∀ m ∈ FkA, stepOdd^[k] m ∈ Finset.Ioc (2 ^ (A - 1) : ℕ) (2 ^ A) := by
          intro m hm
          have hm2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hkm := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
          have hAm := (Finset.mem_filter.mp hm).2
          have hsp := hB_spec m hm2B
          rw [hkm, hAm] at hsp
          refine Finset.mem_Ioc.mpr ⟨?_, hsp.2.1.1⟩
          rcases hsp.2.1.2 with h0 | hlt
          · omega
          · exact hlt
        rw [← Finset.sum_fiberwise_of_maps_to hmapY]
        have hB_uniq : ∀ {B₁ B₂ : ℕ},
            (A + 1 ≤ 2 ^ B₁ ∧ (B₁ = 0 ∨ 2 ^ (B₁ - 1) < A + 1)) →
            (A + 1 ≤ 2 ^ B₂ ∧ (B₂ = 0 ∨ 2 ^ (B₂ - 1) < A + 1)) → B₁ = B₂ := by
          intro B₁ B₂ h1 h2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · rcases h2.2 with h0 | hgt2
            · omega
            · have hpow : 2 ^ B₁ ≤ 2 ^ (B₂ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have := h1.1; omega
          · rcases h1.2 with h0 | hgt1
            · omega
            · have hpow : 2 ^ B₂ ≤ 2 ^ (B₁ - 1) := Nat.pow_le_pow_right (by decide) (by omega)
              have := h2.1; omega
        rcases hneA with ⟨m_ref, hm_ref⟩
        let B₀ := BB m_ref
        have hB0_bits : A + 1 ≤ 2 ^ B₀ ∧ (B₀ = 0 ∨ 2 ^ (B₀ - 1) < A + 1) := by
          have hm2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hm_ref).1).1
          have hAm := (Finset.mem_filter.mp hm_ref).2
          have hsp := hB_spec m_ref hm2B
          rw [hAm] at hsp; exact hsp.2.2.1
        have hB_eq : ∀ m ∈ FkA, BB m = B₀ := by
          intro m hm
          have hm2B := (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1
          have hAm := (Finset.mem_filter.mp hm).2
          have hsp := hB_spec m hm2B
          rw [hAm] at hsp
          exact hB_uniq hsp.2.2.1 hB0_bits
        have hper_y : ∀ y ∈ Finset.Ioc (2 ^ (A - 1) : ℕ) (2 ^ A),
            ∑ m ∈ FkA.filter (fun m => stepOdd^[k] m = y), (1 : ℚ) / (m : ℚ) ≤
            ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) / ((3 / 2 : ℚ) ^ (4 * B₀))) * ((1 : ℚ) / (y : ℚ)) := by
          intro y _
          let FkAy := FkA.filter (fun m => stepOdd^[k] m = y)
          by_cases hney : FkAy.Nonempty
          · rcases hney with ⟨m₀, hm₀⟩
            have hy3 : y % 3 ≠ 0 := by
              have hy_eq : stepOdd^[k] m₀ = y := (Finset.mem_filter.mp hm₀).2
              have hk_eq : k = (k - 1) + 1 := by omega
              rw [← hy_eq, hk_eq, Function.iterate_succ_apply']
              exact stepOdd_mod3_ne_zero _
            exact backward_excess_bound (k := k) (extra := 4 * B₀) (y := y) hk.1 hy3 FkAy fun m hm => by
              have hmFkA := (Finset.mem_filter.mp hm).1
              have hmFk := (Finset.mem_filter.mp hmFkA).1
              have hm2B := (Finset.mem_filter.mp hmFk).1
              have hkm := (Finset.mem_filter.mp hmFk).2
              have hsp := hB_spec m hm2B
              rw [hkm, hB_eq m hmFkA] at hsp
              exact ⟨(hS m hm2B).1, (hS m hm2B).2.1, (Finset.mem_filter.mp hm).2, hsp.2.2.2⟩
          · change ∑ m ∈ FkAy, (1 : ℚ) / (m : ℚ) ≤ _
            rw [Finset.not_nonempty_iff_eq_empty.mp hney, Finset.sum_empty]
            positivity
        refine (Finset.sum_le_sum hper_y).trans ?_
        rw [← Finset.mul_sum]
        have hdyad := dyadic_block_harmonic_le_one A hA_pos
        have hB0_pow : ((A + 1 : ℚ) ^ 2) ≤ (3 / 2 : ℚ) ^ (4 * B₀) := by
          have hA1 : (A + 1 : ℚ) ≤ (2 : ℚ) ^ B₀ := by exact_mod_cast hB0_bits.1
          have hsq : ((A + 1 : ℚ) ^ 2) ≤ ((2 : ℚ) ^ B₀) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hA1 2
          have h4 : ((2 : ℚ) ^ B₀) ^ 2 = (4 : ℚ) ^ B₀ := by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num
          have h81 : (4 : ℚ) ^ B₀ ≤ ((3 / 2 : ℚ) ^ 4) ^ B₀ :=
            pow_le_pow_left₀ (by norm_num) (by norm_num) B₀
          rw [← pow_mul] at h81
          linarith
        have hinv_pow : (1 : ℚ) / (3 / 2 : ℚ) ^ (4 * B₀) ≤ (1 : ℚ) / ((A + 1 : ℚ) ^ 2) :=
          one_div_le_one_div_of_le (by positivity) hB0_pow
        calc ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) / ((3 / 2 : ℚ) ^ (4 * B₀))) *
                ∑ y ∈ Finset.Ioc (2 ^ (A - 1) : ℕ) (2 ^ A), (1 : ℚ) / (y : ℚ)
            ≤ ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3)) / ((3 / 2 : ℚ) ^ (4 * B₀))) * 1 :=
              mul_le_mul_of_nonneg_left hdyad (by positivity)
          _ = ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3))) * ((1 : ℚ) / (3 / 2 : ℚ) ^ (4 * B₀)) := by ring
          _ ≤ ((57 : ℚ) * ((9 / 10 : ℚ) ^ ((k - 1) / 3))) * ((1 : ℚ) / ((A + 1 : ℚ) ^ 2)) :=
              mul_le_mul_of_nonneg_left hinv_pow (by positivity)
      · change ∑ m ∈ FkA, (1 : ℚ) / (m : ℚ) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hneA, Finset.sum_empty]
        positivity
    refine (Finset.sum_le_sum hper_A).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_sq_le_two A_max) (by positivity)
  refine (Finset.sum_le_sum hper_k).trans ?_
  rw [← Finset.sum_mul]
  have hK := sum_k_geom_le K
  linarith

lemma main_bound_of_subset (C_seed : ℕ) (seed : ℕ → Prop)
    (hC_seed : ∀ (T : Finset ℕ), (∀ m ∈ T, 1 ≤ m ∧ m % 2 = 1 ∧ seed m) →
      ∑ m ∈ T, (1 : ℚ) / (m : ℚ) ≤ (C_seed : ℚ))
    (S_all : Finset ℕ)
    (hS : ∀ m ∈ S_all,
      (13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧ ¬ ∃ s : ℕ, collatzStep^[s] m = 1) ∧
      (seed m ∨ ∃ (k : ℕ) (x e : ℕ → ℕ), 0 < k ∧
        (x 0 = m ∧ ∀ i < k, x (i + 1) % 2 = 1 ∧ 3 * x i + 1 = 2 ^ e i * x (i + 1)) ∧
        ((seed (x k) ∧ 10 * k / 3 ≤ ∑ i ∈ Finset.range k, e i) ∨
         ∃ A B : ℕ, (x k ≤ 2 ^ A ∧ (A = 0 ∨ 2 ^ (A - 1) < x k)) ∧
           (A + 1 ≤ 2 ^ B ∧ (B = 0 ∨ 2 ^ (B - 1) < A + 1)) ∧
           10 * k / 3 + 4 * B ≤ ∑ i ∈ Finset.range k, e i))) :
    ∑ m ∈ S_all, (1 : ℚ) / (m : ℚ) ≤ ((C_seed + 1710 * C_seed + 3420 : ℕ) : ℚ) := by
  classical
  let P_2A : ℕ → Prop := fun m =>
    ∃ (k : ℕ) (x e : ℕ → ℕ), 0 < k ∧
      (x 0 = m ∧ ∀ i < k, x (i + 1) % 2 = 1 ∧ 3 * x i + 1 = 2 ^ e i * x (i + 1)) ∧
      seed (x k) ∧ 10 * k / 3 ≤ ∑ i ∈ Finset.range k, e i
  let P_2B : ℕ → Prop := fun m =>
    ∃ (k : ℕ) (x e : ℕ → ℕ), 0 < k ∧
      (x 0 = m ∧ ∀ i < k, x (i + 1) % 2 = 1 ∧ 3 * x i + 1 = 2 ^ e i * x (i + 1)) ∧
      ∃ A B : ℕ, (x k ≤ 2 ^ A ∧ (A = 0 ∨ 2 ^ (A - 1) < x k)) ∧
        (A + 1 ≤ 2 ^ B ∧ (B = 0 ∨ 2 ^ (B - 1) < A + 1)) ∧
        10 * k / 3 + 4 * B ≤ ∑ i ∈ Finset.range k, e i
  let S_1 := S_all.filter seed
  let S_2A := S_all.filter P_2A
  let S_2B := S_all.filter P_2B
  have hcover : S_all ⊆ S_1 ∪ (S_2A ∪ S_2B) := by
    intro m hm
    rcases (hS m hm).2 with hs | ⟨k, x, e, hk, hw, h2a | h2b⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hs⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, k, x, e, hk, hw, h2a⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, k, x, e, hk, hw, h2b⟩))
  have hsum_split :
      ∑ m ∈ S_all, (1 : ℚ) / (m : ℚ) ≤
      (∑ m ∈ S_1, (1 : ℚ) / (m : ℚ)) + (∑ m ∈ S_2A, (1 : ℚ) / (m : ℚ)) + (∑ m ∈ S_2B, (1 : ℚ) / (m : ℚ)) := by
    have h1 : ∑ m ∈ S_all, (1 : ℚ) / (m : ℚ) ≤
        ∑ m ∈ S_1 ∪ (S_2A ∪ S_2B), (1 : ℚ) / (m : ℚ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hcover (fun m _ _ => by positivity)
    have h2 := sum_union_le_of_nonneg S_1 (S_2A ∪ S_2B) (fun m : ℕ => (1 : ℚ) / (m : ℚ))
      (fun _ => by positivity)
    have h3 := sum_union_le_of_nonneg S_2A S_2B (fun m : ℕ => (1 : ℚ) / (m : ℚ))
      (fun _ => by positivity)
    linarith
  have hB1 : ∑ m ∈ S_1, (1 : ℚ) / (m : ℚ) ≤ (C_seed : ℚ) := by
    refine hC_seed S_1 fun m hm => ?_
    have hbad := (hS m (Finset.mem_filter.mp hm).1).1
    have hodd : m % 2 = 1 := by rcases hbad.2.1 with h | h <;> omega
    exact ⟨by omega, hodd, (Finset.mem_filter.mp hm).2⟩
  have hB2A : ∑ m ∈ S_2A, (1 : ℚ) / (m : ℚ) ≤ (1710 : ℚ) * (C_seed : ℚ) := by
    refine bound_2A C_seed seed hC_seed S_2A fun m hm => ?_
    have hbad := (hS m (Finset.mem_filter.mp hm).1).1
    have hodd : m % 2 = 1 := by rcases hbad.2.1 with h | h <;> omega
    rcases (Finset.mem_filter.mp hm).2 with ⟨k, x, e, hk, hw, hsd, hsum⟩
    have hu := word_unique hw
    exact ⟨hodd, hbad.2.2, k, hk, hu.1 k le_rfl ▸ hsd, hu.2.2 ▸ hsum⟩
  have hB2B : ∑ m ∈ S_2B, (1 : ℚ) / (m : ℚ) ≤ (3420 : ℚ) := by
    refine bound_2B S_2B fun m hm => ?_
    have hbad := (hS m (Finset.mem_filter.mp hm).1).1
    have hodd : m % 2 = 1 := by rcases hbad.2.1 with h | h <;> omega
    rcases (Finset.mem_filter.mp hm).2 with ⟨k, x, e, hk, hw, A, B, hA, hB, hsum⟩
    have hu := word_unique hw
    exact ⟨hodd, hbad.2.2, k, A, B, hk, hu.1 k le_rfl ▸ hA, hB, hu.2.2 ▸ hsum⟩
  push_cast
  linarith

lemma sum_filter_le_of_bound (C : ℕ) (p : ℕ → Prop) (d : DecidablePred p) (S : Finset ℕ)
    (h : ∀ T : Finset ℕ, (∀ m ∈ T, p m) → ∑ m ∈ T, (1 : ℚ) / (m : ℚ) ≤ (C : ℚ)) :
    ∑ m ∈ @Finset.filter ℕ p d S, (1 : ℚ) / (m : ℚ) ≤ (C : ℚ) :=
  h _ fun m hm => ((@Finset.mem_filter ℕ p d S m).mp hm).2

theorem main_harmonic_bound :
    OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1.H1 := by
  obtain ⟨C_seed, hC_seed⟩ := harmonic_seed_bound_gen 40960 rfl
  unfold OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1.H1
  intro bits word seed cut bad
  refine ⟨C_seed + 1710 * C_seed + 3420, fun Y =>
    sum_filter_le_of_bound _ _ _ _ fun T hT =>
      main_bound_of_subset C_seed seed
        (fun U hU => hC_seed _ U (fun m hm => hU m hm) (pow_two_mono (by decide))) T hT⟩

end OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1.H1 :=
  OMA.P_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1_H1_R1_H1.main_harmonic_bound

