import OMAReductions.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1

-- Step minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H1: hypothesis H1 of reduction minc-greenstein-permanent-spectrum-cubic-zero-one.R1
-- Credit: @PythonProgrammer77
-- Pure-GMP generic n-order lex-maximal prefix search with verified block-aligned
-- pruning and radix-2^16 Kronecker permanent extraction for orders 3 through 10.

namespace OMA.P_minc_greenstein_R1_H1

open Finset
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (digit_of_sum)

-- Generic radix-2^16 Kronecker permanent extraction for 1 ≤ n ≤ 10

private lemma sum_pow_two_range (n : ℕ) : (∑ u ∈ range n, (2 : ℕ) ^ u) = 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma no_carry_n {α : Type} [DecidableEq α] (n : ℕ) (s : Finset α) (f : α → ℕ)
    (small : s.card ≤ n) (eq : (∑ i ∈ s, (2 : ℕ) ^ (f i)) = 2 ^ n - 1) :
    s.card = n ∧ Set.InjOn f s := by
  by_cases hi : Set.InjOn f s
  · have bounded : s.image f ⊆ range n := by
      intro j hj
      obtain ⟨i, mem, rfl⟩ := mem_image.mp hj
      have le : 2 ^ (f i) ≤ ∑ u ∈ s, (2 : ℕ) ^ (f u) :=
        single_le_sum (f := fun u => (2 : ℕ) ^ (f u)) (fun _ _ => Nat.zero_le _) mem
      rw [eq] at le
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      exact mem_range.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by omega))
    have full : s.image f = range n := by
      by_contra h
      obtain ⟨j, hj, out⟩ := (ssubset_iff_of_subset bounded).mp (lt_of_le_of_ne bounded h)
      have sub : s.image f ⊆ (range n).erase j := by
        intro u hu
        exact mem_erase.mpr ⟨fun e => out (e ▸ hu), bounded hu⟩
      have le := sum_le_sum_of_subset (f := fun u : ℕ => (2 : ℕ) ^ u) sub
      rw [sum_image hi, eq] at le
      have e := sum_erase_add (range n) (fun u => (2 : ℕ) ^ u) hj
      rw [sum_pow_two_range] at e
      have h2j : 0 < 2 ^ j := by positivity
      omega
    have size := congrArg Finset.card full
    rw [card_image_of_injOn hi, card_range] at size
    exact ⟨size, hi⟩
  unfold Set.InjOn at hi
  push Not at hi
  obtain ⟨i, hi, j, hj, same, ne⟩ := hi
  let g := Function.update f i (f i + 1)
  have mem : i ∈ s.erase j := mem_erase.mpr ⟨ne, hi⟩
  have dec := card_erase_add_one (show j ∈ s from hj)
  have smaller : (∑ u ∈ s.erase j, (2 : ℕ) ^ (g u)) = 2 ^ n - 1 := by
    have e₁ := sum_erase_add s (fun u => (2 : ℕ) ^ (f u)) (show j ∈ s from hj)
    have e₂ := sum_erase_add (s.erase j) (fun u => (2 : ℕ) ^ (f u)) mem
    have e₃ := sum_erase_add (s.erase j) (fun u => (2 : ℕ) ^ (g u)) mem
    have rest : (∑ u ∈ (s.erase j).erase i, (2 : ℕ) ^ (g u)) =
        ∑ u ∈ (s.erase j).erase i, (2 : ℕ) ^ (f u) := by
      refine sum_congr rfl fun u hu => ?_
      rw [show g u = f u from Function.update_of_ne (mem_erase.mp hu).1 _ _]
    rw [rest, show g i = f i + 1 by simp [g], pow_succ] at e₃
    rw [← same] at e₁
    omega
  have impossible := (no_carry_n n (s.erase j) g (by omega) smaller).1
  omega
termination_by s.card
decreasing_by omega

private lemma coefficient_n (n : ℕ) (w : (Fin n → Fin n) → ℕ) :
    (∑ f ∈ univ.filter (fun f : Fin n → Fin n => (∑ i, (2 : ℕ) ^ (f i).val) = 2 ^ n - 1), w f)
      = ∑ σ : Equiv.Perm (Fin n), w σ := by
  symm
  refine sum_bij (fun σ _ => (σ : Fin n → Fin n)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro σ _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    rw [Equiv.sum_comp σ (fun j : Fin n => (2 : ℕ) ^ j.val),
      Fin.sum_univ_eq_sum_range (fun j => (2 : ℕ) ^ j), sum_pow_two_range]
  · intro σ _ τ _ eq
    exact Equiv.ext fun i => congrFun eq i
  · intro f hf
    have eq := (mem_filter.mp hf).2
    have hj := (no_carry_n n univ (fun i => (f i).val) (by simp) eq).2
    have inj : Function.Injective f :=
      fun {a b} h => hj (mem_univ a) (mem_univ b) (congrArg Fin.val h)
    have bij := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj, rfl⟩
    exact ⟨Equiv.ofBijective f bij, mem_univ _, rfl⟩

private lemma read_permanent_n (n : ℕ) (hn1 : 1 ≤ n) (hn10 : n ≤ 10)
    (A : Fin n → Fin n → ℕ) (row : ∀ i, (∑ j, A i j) = 3) :
    ((∏ i : Fin n, ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val)) / (2 ^ (16 * (2 ^ n - 1)))) % 65536 =
      ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  let b : ℕ := 2 ^ 16
  let w := fun f : Fin n → Fin n => ∏ i, A i (f i)
  let score := fun f : Fin n → Fin n => ∑ i, (2 : ℕ) ^ (f i).val
  have mass : (∑ f, w f) < b := by
    have total := Fintype.prod_sum (fun i j : Fin n => A i j)
    rw [show (∑ f, w f) = _ from total.symm]
    simp only [row, prod_const, card_univ, Fintype.card_fin]
    have hpow : 3 ^ n ≤ 3 ^ 10 := Nat.pow_le_pow_right (by decide) hn10
    have hlt : 3 ^ 10 < 2 ^ 16 := by decide
    exact lt_of_le_of_lt hpow hlt
  have pack : (∏ i : Fin n, ∑ j : Fin n, A i j * b ^ (2 ^ j.val)) =
      ∑ f : Fin n → Fin n, w f * b ^ (score f) := by
    rw [Fintype.prod_sum (fun i j : Fin n => A i j * b ^ (2 ^ j.val))]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn1
  have hsub : 2 ^ n - 1 = (2 ^ n - 2) + 1 := by omega
  have hpoweq : (2 : ℕ) ^ (16 * (2 ^ n - 1)) = b ^ (2 ^ n - 1) := by
    simp only [b, pow_mul]
  change ((∏ i : Fin n, ∑ j : Fin n, A i j * b ^ (2 ^ j.val)) / (2 ^ (16 * (2 ^ n - 1)))) % b = _
  rw [hpoweq, pack, hsub]
  have hd := digit_of_sum univ w score b (2 ^ n - 2) mass
  rw [hd, ← hsub]
  exact coefficient_n n w

-- Base-b digit extraction and lex-maximal canonicalization

private lemma digits_lt (b : ℕ) (x : ℕ → ℕ) (hx : ∀ i, x i < b) :
    ∀ k, (∑ i ∈ range k, x i * b ^ i) < b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h1 : x k + 1 ≤ b := hx k
    have hmul : (x k + 1) * b ^ k ≤ b * b ^ k := Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul, mul_comm b (b ^ k)] at hmul
    omega

private lemma base_digit {n b : ℕ} (hb : 2 ≤ b) (f : Fin n → ℕ) (hf : ∀ l, f l < b) (j : Fin n) :
    ((∑ l : Fin n, f l * b ^ l.val) / b ^ j.val) % b = f j := by
  let ext (i : ℕ) := if hi : i < n then f ⟨i, hi⟩ else 0
  have hext : ∀ i, ext i < b := by
    intro i; by_cases hi : i < n
    · simpa [ext, hi] using hf ⟨i, hi⟩
    · simp [ext, hi]; omega
  have hsum : (∑ l : Fin n, f l * b ^ l.val) = ∑ i ∈ range n, ext i * b ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [ext]
  rw [hsum]
  have hsub1 : range (j.val + 1) ⊆ range n := range_mono (by omega)
  have hsplit : (∑ i ∈ range n, ext i * b ^ i) =
      (∑ i ∈ range j.val, ext i * b ^ i) + ext j.val * b ^ j.val +
      ∑ i ∈ range n \ range (j.val + 1), ext i * b ^ i := by
    conv_lhs => rw [← sum_sdiff hsub1]
    rw [sum_range_succ]
    omega
  have hlow : (∑ i ∈ range j.val, ext i * b ^ i) < b ^ j.val := digits_lt b ext hext j.val
  have hdvd : b ^ (j.val + 1) ∣ ∑ i ∈ range n \ range (j.val + 1), ext i * b ^ i := by
    refine dvd_sum fun i hi => ?_
    have hge : j.val + 1 ≤ i := by
      have hnot := (mem_sdiff.mp hi).2
      rw [mem_range] at hnot
      omega
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b hge) _
  obtain ⟨t, ht⟩ := hdvd
  have hbp : 0 < b ^ j.val := Nat.pow_pos (by omega)
  have hhigh : (∑ i ∈ range n \ range (j.val + 1), ext i * b ^ i) = (t * b) * b ^ j.val := by
    rw [ht, pow_succ]; ring
  rw [hsplit, hhigh, Nat.add_mul_div_right _ _ hbp, Nat.add_mul_div_right _ _ hbp,
    Nat.div_eq_of_lt hlow, zero_add, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (hext j.val)]
  simp [ext, j.isLt]

private def word (n : ℕ) (A : Fin n → Fin n → ℕ) : ℕ :=
  ∑ i, ∑ j, A i j * 2 ^ (n * i.val + j.val)

private def rowCode (n : ℕ) (A : Fin n → Fin n → ℕ) (i : Fin n) : ℕ :=
  ∑ j, A i j * 2 ^ j.val

private def colCode (n : ℕ) (A : Fin n → Fin n → ℕ) (j : Fin n) : ℕ :=
  ∑ i, A i j * (2 ^ n) ^ i.val

private lemma word_rows (n : ℕ) (A : Fin n → Fin n → ℕ) :
    word n A = ∑ i, rowCode n A i * (2 ^ n) ^ i.val := by
  unfold word rowCode
  simp only [Finset.sum_mul, ← pow_mul, pow_add]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ac_rfl

private lemma word_cols (n : ℕ) (A : Fin n → Fin n → ℕ) :
    word n A = ∑ j, colCode n A j * 2 ^ j.val := by
  unfold word colCode
  rw [sum_comm]
  apply sum_congr rfl; intro j _
  simp only [Finset.sum_mul, ← pow_mul, pow_add, mul_assoc]

private lemma improving_swap (n : ℕ) (v w : Fin n → ℕ) {a b : Fin n}
    (hv : v a > v b) (hw : w a < w b) :
    (∑ i, v i * w i) < ∑ i, v (Equiv.swap a b i) * w i := by
  have hne : a ≠ b := by intro h; subst b; omega
  let s : Finset (Fin n) := (univ.erase a).erase b
  have ha : a ∈ (univ : Finset (Fin n)) := mem_univ a
  have hb : b ∈ (univ : Finset (Fin n)).erase a := by simp [hne.symm]
  have hsplit (f : Fin n → ℕ) : ∑ i, f i = (∑ i ∈ s, f i) + f b + f a := by
    rw [sum_erase_add _ _ hb, sum_erase_add _ _ ha]
  rw [hsplit, hsplit (fun i => v (Equiv.swap a b i) * w i)]
  have hrest : ∑ i ∈ s, v (Equiv.swap a b i) * w i = ∑ i ∈ s, v i * w i := by
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_erase.mp hi
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hh.2).1 hh.1]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmul : 0 < ((v a : ℤ) - v b) * ((w b : ℤ) - w a) := by apply mul_pos <;> omega
  zify; linarith only [hmul]

private def Maximal (n : ℕ) (A : Fin n → Fin n → ℕ) : Prop :=
  ∀ ρ τ : Equiv.Perm (Fin n), word n (fun i j => A (ρ i) (τ j)) ≤ word n A

private lemma row_mono {n : ℕ} (hn : 1 ≤ n) {A : Fin n → Fin n → ℕ} (hm : Maximal n A)
    {a b : Fin n} (hab : a < b) : rowCode n A a ≤ rowCode n A b := by
  by_contra! h
  have h2n : 1 < 2 ^ n := lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
  have hl := improving_swap n (rowCode n A) (fun i => (2 ^ n) ^ i.val) h (Nat.pow_lt_pow_right h2n hab)
  have hmax := hm (Equiv.swap a b) (Equiv.refl _)
  simp only [Equiv.refl_apply, word_rows] at hmax
  exact (not_lt_of_ge hmax) hl

private lemma col_mono {n : ℕ} {A : Fin n → Fin n → ℕ} (hm : Maximal n A)
    {a b : Fin n} (hab : a < b) : colCode n A a ≤ colCode n A b := by
  by_contra! h
  have hl := improving_swap n (colCode n A) (fun i => 2 ^ i.val) h (Nat.pow_lt_pow_right (by decide) hab)
  have hmax := hm (Equiv.refl _) (Equiv.swap a b)
  simp only [Equiv.refl_apply, word_cols] at hmax
  exact (not_lt_of_ge hmax) hl

private lemma digit_gt (n b : ℕ) (hb : 2 ≤ b) (x y : Fin n → ℕ) (hx : ∀ i, x i ≤ 1)
    (k : Fin n) (hkx : x k = 0) (hky : y k = 1)
    (hh : ∀ i : Fin n, k < i → x i = y i) :
    (∑ i, x i * b ^ i.val) < ∑ i, y i * b ^ i.val := by
  let ext (u : Fin n → ℕ) (i : ℕ) := if hi : i < n then u ⟨i, hi⟩ else 0
  have hc (u : Fin n → ℕ) : (∑ i : Fin n, u i * b ^ i.val) = ∑ i ∈ range n, ext u i * b ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]; simp [ext]
  have hsub : range (k.val + 1) ⊆ range n := range_mono (by omega)
  have hrest : ∑ i ∈ range n \ range (k.val + 1), ext x i * b ^ i =
      ∑ i ∈ range n \ range (k.val + 1), ext y i * b ^ i := by
    refine sum_congr rfl fun i hi => ?_
    have hmem := mem_sdiff.mp hi
    have ht := mem_range.mp hmem.1
    have hlt : k < (⟨i, ht⟩ : Fin n) := by
      have hn : ¬ i < k.val + 1 := fun hh => hmem.2 (mem_range.mpr hh)
      change k.val < i; omega
    simp [ext, ht, hh _ hlt]
  simp only [hc]
  conv_lhs => rw [← sum_sdiff hsub]
  conv_rhs => rw [← sum_sdiff hsub]
  rw [hrest]
  have hx0 : ext x k.val = 0 := by simpa [ext, k.isLt] using hkx
  have hy1 : ext y k.val = 1 := by simpa [ext, k.isLt] using hky
  simp only [sum_range_succ, hx0, hy1, zero_mul, one_mul]
  have hsf : ∀ i, ext x i < b := by
    intro i; by_cases hi : i < n
    · have := hx ⟨i, hi⟩; simp [ext, hi]; omega
    · simp [ext, hi]; omega
  have hlt := digits_lt b (ext x) hsf k.val
  omega

private lemma exists_maximal (n : ℕ) (A : Fin n → Fin n → ℕ)
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3) :
    ∃ B : Fin n → Fin n → ℕ,
      (∀ i j, B i j ≤ 1) ∧ (∀ i, ∑ j, B i j = 3) ∧ (∀ j, ∑ i, B i j = 3) ∧
      Maximal n B ∧
      (∑ σ : Equiv.Perm (Fin n), ∏ i, B i (σ i)) =
        ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  classical
  obtain ⟨⟨ρ₀, τ₀⟩, -, hmax⟩ := Finset.exists_max_image
    (univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))
    (fun p => word n (fun i j => A (p.1 i) (p.2 j)))
    univ_nonempty
  refine ⟨fun i j => A (ρ₀ i) (τ₀ j), fun i j => bit _ _, ?_, ?_, ?_, ?_⟩
  · intro i; rw [Equiv.sum_comp τ₀ (fun j => A (ρ₀ i) j)]; exact row (ρ₀ i)
  · intro j; rw [Equiv.sum_comp ρ₀ (fun i => A i (τ₀ j))]; exact col (τ₀ j)
  · intro ρ τ; exact hmax (ρ.trans ρ₀, τ.trans τ₀) (mem_univ _)
  · have hterm : ∀ σ : Equiv.Perm (Fin n),
        (∏ i, A (ρ₀ i) (τ₀ (σ i))) = ∏ i, A i ((τ₀ * (σ * ρ₀⁻¹)) i) := by
      intro σ
      rw [← Equiv.prod_comp ρ₀ (fun i => A i ((τ₀ * (σ * ρ₀⁻¹)) i))]
      refine prod_congr rfl fun i _ => ?_
      simp [Equiv.Perm.mul_apply]
    simp_rw [hterm]
    let g : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      (Equiv.mulRight ρ₀⁻¹).trans (Equiv.mulLeft τ₀)
    exact Equiv.sum_comp g (fun π : Equiv.Perm (Fin n) => ∏ i, A i (π i))

private def past (n r : ℕ) : Finset (Fin n) := univ.filter fun i => r ≤ i.val
private def future (n r : ℕ) : Finset (Fin n) := univ.filter fun i => i.val < r

private lemma mem_past {n : ℕ} {i : Fin n} {r : ℕ} : i ∈ past n r ↔ r ≤ i.val := by simp [past]
private lemma mem_future {n : ℕ} {i : Fin n} {r : ℕ} : i ∈ future n r ↔ i.val < r := by simp [future]

private lemma past_step {n r : ℕ} (hr : r < n) : past n r = insert ⟨r, hr⟩ (past n (r + 1)) := by
  ext i; simp only [mem_past, mem_insert, Fin.ext_iff]; omega

private lemma past_compl (n r : ℕ) : (past n r)ᶜ = future n r := by
  ext i; simp [mem_past, mem_future]

private lemma sums_split (n r : ℕ) (f : Fin n → ℕ) :
    (∑ i ∈ past n r, f i) + ∑ i ∈ future n r, f i = ∑ i, f i := by
  rw [← past_compl]; exact sum_add_sum_compl (past n r) f

private lemma card_future_le (n r : ℕ) : (future n r).card ≤ r := by
  rw [← card_image_of_injective (future n r) Fin.val_injective]
  have hh : (future n r).image Fin.val ⊆ range r := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_future.mp hi)
  simpa using card_le_card hh

private lemma future_total_le {n : ℕ} {A : Fin n → Fin n → ℕ} (bit : ∀ i j, A i j ≤ 1)
    (r : ℕ) (j : Fin n) : ∑ i ∈ future n r, A i j ≤ r := by
  refine (sum_le_sum (fun i _ => bit i j)).trans ?_
  simpa using card_future_le n r

private lemma rowCode_bound {n : ℕ} {A : Fin n → Fin n → ℕ} (bit : ∀ i j, A i j ≤ 1) (i : Fin n) :
    rowCode n A i < 2 ^ n := by
  let ext (j : ℕ) := if hj : j < n then A i ⟨j, hj⟩ else 0
  have he : rowCode n A i = ∑ j ∈ range n, ext j * 2 ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]; simp [rowCode, ext]
  rw [he]
  exact digits_lt 2 ext (fun j => by by_cases hj : j < n <;> simp [ext, hj]; have := bit i ⟨j, hj⟩; omega) n

private lemma lower_bound {n : ℕ} {A : Fin n → Fin n → ℕ} (bit : ∀ i j, A i j ≤ 1) :
    ∀ r ≤ n, (∑ i ∈ future n r, rowCode n A i * (2 ^ n) ^ i.val) < (2 ^ n) ^ r := by
  intro r
  induction r with
  | zero =>
    intro _
    have h : future n 0 = ∅ := by ext i; simp [mem_future]
    simp [h]
  | succ r ih =>
    intro hr
    have hlt : r < n := by omega
    have hfut : future n (r + 1) = insert ⟨r, hlt⟩ (future n r) := by
      ext i; simp only [mem_future, mem_insert, Fin.ext_iff]; omega
    have hni : (⟨r, hlt⟩ : Fin n) ∉ future n r := by simp [mem_future]
    rw [hfut, sum_insert hni]
    have h1 := rowCode_bound bit ⟨r, hlt⟩
    have h2 := ih (by omega)
    have hmul : (rowCode n A ⟨r, hlt⟩ + 1) * (2 ^ n) ^ r ≤ 2 ^ n * (2 ^ n) ^ r :=
      Nat.mul_le_mul_right _ h1
    rw [add_mul, one_mul, ← pow_succ'] at hmul
    dsimp only [] at hmul ⊢
    omega

private def prefixPart (n : ℕ) (A : Fin n → Fin n → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ past n r, rowCode n A i * (2 ^ n) ^ (i.val - r)

private lemma word_parts (n : ℕ) (A : Fin n → Fin n → ℕ) (r : ℕ) :
    word n A = prefixPart n A r * (2 ^ n) ^ r +
      ∑ i ∈ future n r, rowCode n A i * (2 ^ n) ^ i.val := by
  rw [word_rows, ← sums_split n r (fun i => rowCode n A i * (2 ^ n) ^ i.val)]
  congr 1
  unfold prefixPart
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have hir := mem_past.mp hi
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hir]

private lemma row_from_sum {n : ℕ} (a : Fin n → ℕ) (hb : ∀ j, a j ≤ 1) (hs : ∑ j, a j = 3) :
    ∃ a₀ a₁ a₂ : Fin n, a₀ < a₁ ∧ a₁ < a₂ ∧
      ∀ j, a j = (if j = a₀ then 1 else 0) + (if j = a₁ then 1 else 0) + (if j = a₂ then 1 else 0) := by
  classical
  let support := univ.filter fun j => a j = 1
  have hite (j) : a j = if a j = 1 then 1 else 0 := by split <;> have := hb j <;> omega
  have hcard : support.card = 3 := by
    have he : ∑ j ∈ support, 1 = ∑ j, a j := by
      rw [sum_filter]; exact sum_congr rfl (fun j _ => (hite j).symm)
    simpa [hs] using he
  obtain ⟨x, y, z, hxy, hxz, hyz, hsupport⟩ := Finset.card_eq_three.mp hcard
  have hin (j) : a j = 1 ↔ j = x ∨ j = y ∨ j = z := by
    have h := congrArg (fun F : Finset (Fin n) => j ∈ F) hsupport
    simpa [support] using h
  have hentry (j) : a j = (if j = x then 1 else 0) + (if j = y then 1 else 0) + (if j = z then 1 else 0) := by
    by_cases hx : j = x
    · subst j; simp [hxy, hxz, (hin x).mpr (Or.inl rfl)]
    by_cases hy : j = y
    · subst j; simp [hx, hyz, (hin y).mpr (Or.inr (Or.inl rfl))]
    by_cases hz : j = z
    · subst j; simp [hx, hy, (hin z).mpr (Or.inr (Or.inr rfl))]
    have ha := hb j
    have hn : a j ≠ 1 := fun hh => (hin j).mp hh |>.elim hx (fun h => h.elim hy hz)
    simp [hx, hy, hz]; omega
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hxz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hyz with h₃ | h₃
  · exact ⟨x, y, z, h₁, h₃, hentry⟩
  · exact ⟨x, z, y, h₂, h₃, fun j => by rw [hentry]; ac_rfl⟩
  · exact False.elim ((not_lt_of_ge h₂.le) (h₁.trans h₃))
  · exact ⟨z, x, y, h₂, h₁, fun j => by rw [hentry]; ac_rfl⟩
  · exact ⟨y, x, z, h₁, h₂, fun j => by rw [hentry]; ac_rfl⟩
  · exact False.elim ((not_lt_of_ge h₃.le) (h₁.trans h₂))
  · exact ⟨y, z, x, h₃, h₂, fun j => by rw [hentry]; ac_rfl⟩
  · exact ⟨z, y, x, h₃, h₁, fun j => by rw [hentry]; ac_rfl⟩

-- Pure-GMP computable search engine

private def pow2 : ℕ → ℕ
  | 0 => 1 | 1 => 2 | 2 => 4 | 3 => 8 | 4 => 16
  | 5 => 32 | 6 => 64 | 7 => 128 | 8 => 256 | 9 => 512 | _ => 1024

private def pow4 : ℕ → ℕ
  | 0 => 1 | 1 => 4 | 2 => 16 | 3 => 64 | 4 => 256
  | 5 => 1024 | 6 => 4096 | 7 => 16384 | 8 => 65536 | 9 => 262144 | _ => 1048576

private lemma pow2_eq (j : ℕ) (hj : j ≤ 10) : pow2 j = 2 ^ j := by
  interval_cases j <;> decide

private lemma pow4_eq (j : ℕ) (hj : j ≤ 10) : pow4 j = 4 ^ j := by
  interval_cases j <;> decide

private def packMul (a b c : ℕ) : ℕ :=
  Nat.add (Nat.add (Nat.pow 2 (Nat.mul 16 (pow2 a))) (Nat.pow 2 (Nat.mul 16 (pow2 b))))
    (Nat.pow 2 (Nat.mul 16 (pow2 c)))

private def bitOf (x j : ℕ) : ℕ := Nat.mod (Nat.div x (pow2 j)) 2
private def testBitG (x k : ℕ) : Bool := Nat.beq (Nat.mod (Nat.div x (Nat.pow 2 k)) 2) 1
private def rowMask (a b c : ℕ) : ℕ := Nat.add (Nat.add (pow2 a) (pow2 b)) (pow2 c)
private def getDeg (degs j : ℕ) : ℕ := Nat.mod (Nat.div degs (pow4 j)) 4

private def initCols : ℕ → List ℕ
  | 0 => []
  | n + 1 => n :: initCols n

private def findPivot (degs : ℕ) : ℕ → Option ℕ
  | 0 => none
  | j + 1 => match Nat.ble (getDeg degs j) 2 with
    | true => some j
    | false => findPivot degs j

private def allMasksEq (j l : ℕ) : List ℕ → Bool
  | [] => true
  | m :: ms => match Nat.beq (bitOf m j) (bitOf m l) with
    | true => allMasksEq j l ms
    | false => false

private def alignedGo (masks : List ℕ) (code j : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, l =>
    match Nat.beq (bitOf code l) 0 with
    | true =>
      match allMasksEq j l masks with
      | true => false
      | false => alignedGo masks code j fuel (Nat.add l 1)
    | false => alignedGo masks code j fuel (Nat.add l 1)

private def alignedFast (n : ℕ) (masks : List ℕ) (code j : ℕ) : Bool :=
  alignedGo masks code j (Nat.sub (Nat.sub n 1) j) (Nat.add j 1)

private def reqOkGo (degs rem code : ℕ) : ℕ → Bool
  | 0 => true
  | j + 1 =>
    match Nat.ble (Nat.add (getDeg degs j) rem) 2 with
    | true =>
      match Nat.beq (bitOf code j) 1 with
      | true => reqOkGo degs rem code j
      | false => false
    | false => reqOkGo degs rem code j

private def splitBlock (mask : ℕ) : List ℕ → List ℕ × List ℕ
  | [] => ([], [])
  | j :: js =>
    let (os, zs) := splitBlock mask js
    match Nat.beq (bitOf mask j) 1 with
    | true => (j :: os, zs)
    | false => (os, j :: zs)

private def placeRowG (mask : ℕ) (blocks : List (List ℕ)) : ℕ × List (List ℕ) :=
  let (w, rev) := blocks.foldl (fun (w, rev) blk =>
    let (os, zs) := splitBlock mask blk
    let n1 := os.length
    let n0 := zs.length
    let w' := Nat.add (Nat.mul w (pow2 (Nat.add n1 n0))) (Nat.mul (Nat.sub (pow2 n1) 1) (pow2 n0))
    let rev' := match os with | [] => rev | _ => os :: rev
    let rev'' := match zs with | [] => rev' | _ => zs :: rev'
    (w', rev'')) (0, [])
  (w, rev.reverse)

private def containsNat (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => match Nat.beq x y with | true => true | false => containsNat x ys

private def dedupPairs : List (ℕ × ℕ) → List ℕ → List (ℕ × ℕ)
  | [], _ => []
  | (i, m) :: xs, seen => match containsNat m seen with
    | true => dedupPairs xs seen
    | false => (i, m) :: dedupPairs xs (m :: seen)

private def eraseIdx (idx : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | (i, m) :: xs => match Nat.beq i idx with | true => xs | false => (i, m) :: eraseIdx idx xs

private def findUpgradeG (r : ℕ) :
    List ℕ → List (ℕ × ℕ) → List ℕ → List (List ℕ) → Option (List ℕ × List ℕ)
  | [], _, _, _ => none
  | target :: rest, pool, picked, blocks =>
    (dedupPairs pool []).findSome? fun (i, m) =>
      let (w, next) := placeRowG m blocks
      match Nat.ble (Nat.add target 1) w with
      | true => some (picked.reverse ++ i :: (eraseIdx i pool).map Prod.fst ++ initCols r, next.flatten)
      | false => match Nat.beq w target with
        | true => findUpgradeG r rest (eraseIdx i pool) (i :: picked) next
        | false => none

private def orderOKG (n : ℕ) (l : List ℕ) : Bool :=
  Nat.beq l.length n && (initCols n).all (fun k => containsNat k l)

private def permRowCode (m : ℕ) (cp : List ℕ) : ℕ :=
  cp.foldl (fun acc col => Nat.add (Nat.mul acc 2) (bitOf m col)) 0

private def getMask (masks : List ℕ) (r i : ℕ) : ℕ :=
  masks[Nat.sub i r]?.getD 0

private def fastPrefixOrig (n : ℕ) (masks : List ℕ) : ℕ :=
  masks.reverse.foldl (fun acc m => Nat.add (Nat.mul acc (pow2 n)) m) 0

private def fastPrefixPerm (n : ℕ) (masks : List ℕ) (r : ℕ) (rp cp : List ℕ) : ℕ :=
  (rp.take (Nat.sub n r)).foldl
    (fun acc i => Nat.add (Nat.mul acc (pow2 n)) (permRowCode (getMask masks r i) cp)) 0

private def zipDesc : List ℕ → ℕ → List (ℕ × ℕ)
  | [], _ => []
  | m :: ms, idx => (idx, m) :: zipDesc ms (Nat.sub idx 1)

private def canPruneG (n : ℕ) (initBlk : List (List ℕ)) (masks : List ℕ) (r : ℕ) : Bool :=
  let rev := masks.reverse
  let pool := zipDesc rev (Nat.sub n 1)
  match findUpgradeG r rev pool [] initBlk with
  | none => false
  | some (rp, cp) =>
    orderOKG n rp && orderOKG n cp &&
    (rp.take (Nat.sub n r)).all (fun i => Nat.ble r i) &&
    Nat.ble (Nat.add (fastPrefixOrig n masks) 1) (fastPrefixPerm n masks r rp cp)

private structure StateG where
  masks : List ℕ
  degs : ℕ
  prevCode : ℕ
  weight : ℕ

private def startG : StateG := ⟨[], 0, 10000, 1⟩

private def loopAList (f : ℕ → ℕ → Option StateG) (degs b : ℕ) : ℕ → List StateG → List StateG
  | 0, acc => acc
  | a + 1, acc =>
    let acc' := match Nat.ble (getDeg degs a) 2 with
      | true => match f a b with | some s => s :: acc | none => acc
      | false => acc
    loopAList f degs b a acc'

private def loopBList (f : ℕ → ℕ → Option StateG) (degs : ℕ) : ℕ → List StateG → List StateG
  | 0, acc => acc
  | b + 1, acc =>
    let acc' := match Nat.ble (getDeg degs b) 2 with
      | true => loopAList f degs b b acc
      | false => acc
    loopBList f degs b acc'

private def advanceG (n : ℕ) (initBlk : List (List ℕ)) (rem : ℕ) (s : StateG) : List StateG :=
  match findPivot s.degs n with
  | none => []
  | some c =>
    loopBList (fun a b =>
      let code := rowMask a b c
      match Nat.ble code s.prevCode with
      | false => none
      | true =>
      match reqOkGo s.degs rem code n with
      | false => none
      | true =>
      match alignedFast n s.masks code a with
      | false => none
      | true =>
      match alignedFast n s.masks code b with
      | false => none
      | true =>
      match alignedFast n s.masks code c with
      | false => none
      | true =>
        let masks' := code :: s.masks
        let degs' := Nat.add s.degs (Nat.add (Nat.add (pow4 a) (pow4 b)) (pow4 c))
        let pruned := match Nat.ble 3 rem with
          | true => canPruneG n initBlk masks' rem
          | false => false
        match pruned with
        | true => none
        | false => some ⟨masks', degs', code, Nat.mul s.weight (packMul a b c)⟩) s.degs c []

private def walkG (n valMask fullDiv : ℕ) (initBlk : List (List ℕ)) : ℕ → StateG → Bool
  | 0, s => testBitG valMask (Nat.mod (Nat.div s.weight fullDiv) 65536)
  | r + 1, s => (advanceG n initBlk r s).all (walkG n valMask fullDiv initBlk r)

private def frontier (n : ℕ) (initBlk : List (List ℕ)) : ℕ → ℕ → List StateG → List StateG
  | _, 0, ss => ss
  | r, k + 1, ss => frontier n initBlk (Nat.sub r 1) k (ss.flatMap (advanceG n initBlk (Nat.sub r 1)))

-- Soundness of pure-GMP search engine

private lemma raw_beq_true {a b : ℕ} : Nat.beq a b = true ↔ a = b :=
  ⟨Nat.eq_of_beq_eq_true, fun h => by subst h; exact Nat.beq_refl a⟩
private lemma raw_ble_true {a b : ℕ} : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq

private lemma mem_initCols {n k : ℕ} : k ∈ initCols n ↔ k < n := by
  induction n with
  | zero => simp [initCols]
  | succ n ih =>
    simp only [initCols, List.mem_cons, ih]
    omega

private lemma containsNat_eq_true {x : ℕ} {l : List ℕ} : containsNat x l = true ↔ x ∈ l := by
  induction l with
  | nil => simp [containsNat]
  | cons y ys ih =>
    unfold containsNat
    cases h : Nat.beq x y
    · simp only [List.mem_cons, ih]
      have hne : x ≠ y := fun he => by subst he; simp at h
      tauto
    · have he := Nat.eq_of_beq_eq_true h
      subst he
      simp

private lemma orderOKG_props {n : ℕ} {l : List ℕ} (h : orderOKG n l = true) :
    l.length = n ∧ (∀ k < n, k ∈ l) ∧ (∀ x ∈ l, x < n) := by
  unfold orderOKG at h
  rw [Bool.and_eq_true, raw_beq_true, List.all_eq_true] at h
  obtain ⟨hlen, hall⟩ := h
  have hmem : ∀ k < n, k ∈ l := fun k hk =>
    containsNat_eq_true.mp (hall k (mem_initCols.mpr hk))
  have hsub : range n ⊆ l.toFinset := by
    intro k hk
    exact List.mem_toFinset.mpr (hmem k (mem_range.mp hk))
  have hcard : l.toFinset.card ≤ (range n).card := by
    rw [card_range, ← hlen]
    exact List.toFinset_card_le l
  have heq : range n = l.toFinset := Finset.eq_of_subset_of_card_le hsub hcard
  refine ⟨hlen, hmem, fun x hx => ?_⟩
  exact mem_range.mp (heq ▸ List.mem_toFinset.mpr hx)

private def fromOrderG (n : ℕ) (hn : 0 < n) (l : List ℕ) (i : Fin n) : Fin n :=
  let v := l[n - 1 - i.val]?.getD 0
  if hv : v < n then ⟨v, hv⟩ else ⟨0, hn⟩

private lemma fromOrderG_val {n : ℕ} (hn : 0 < n) {l : List ℕ} (h : orderOKG n l = true) (i : Fin n) :
    (fromOrderG n hn l i).val = l[n - 1 - i.val]'(by have := (orderOKG_props h).1; omega) := by
  obtain ⟨hlen, _, hlt⟩ := orderOKG_props h
  have hi : n - 1 - i.val < l.length := by omega
  have hmem : l[n - 1 - i.val]'hi < n := hlt _ (List.getElem_mem hi)
  simp [fromOrderG, List.getElem?_eq_getElem hi, hmem]

private lemma fromOrderG_surj {n : ℕ} (hn : 0 < n) {l : List ℕ} (h : orderOKG n l = true) :
    Function.Surjective (fromOrderG n hn l) := by
  obtain ⟨hlen, hmem, _⟩ := orderOKG_props h
  intro y
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (hmem y.val y.isLt)
  let i : Fin n := ⟨n - 1 - idx, by omega⟩
  refine ⟨i, Fin.ext ?_⟩
  rw [fromOrderG_val hn h i]
  have heq : n - 1 - i.val = idx := by dsimp [i]; omega
  simp only [heq, hget]

private noncomputable def orderPermG (n : ℕ) (hn : 0 < n) (l : List ℕ) (h : orderOKG n l = true) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fromOrderG n hn l) (Finite.surjective_iff_bijective.mp (fromOrderG_surj hn h))

private lemma foldl_base {α : Type} (B : ℕ) (f : α → ℕ) (xs : List α) :
    ∀ acc : ℕ, xs.foldl (fun a x => Nat.add (Nat.mul a B) (f x)) acc =
      acc * B ^ xs.length + ∑ k : Fin xs.length, f (xs[xs.length - 1 - k.val]'(by omega)) * B ^ k.val := by
  induction xs with
  | nil => intro acc; simp
  | cons y ys ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (Nat.add (Nat.mul acc B) (f y))]
    change (acc * B + f y) * B ^ ys.length + _ = _
    rw [add_mul, mul_assoc, ← pow_succ']
    rw [Fin.sum_univ_castSucc]
    have hterm_last : (y :: ys)[ys.length + 1 - 1 - (Fin.last ys.length).val]'(by simp) = y := by
      simp
    have hrest : (∑ k : Fin ys.length, f (ys[ys.length - 1 - k.val]'(by omega)) * B ^ k.val) =
        ∑ k : Fin ys.length, f ((y :: ys)[ys.length + 1 - 1 - (Fin.castSucc k).val]'(by simp only [Fin.val_castSucc, List.length_cons]; omega)) * B ^ (Fin.castSucc k).val := by
      refine sum_congr rfl fun k _ => ?_
      have hi : ys.length + 1 - 1 - (Fin.castSucc k).val = (ys.length - 1 - k.val) + 1 := by
        simp; omega
      congr 1
      simp only [hi, List.getElem_cons_succ]
    rw [hterm_last, ← hrest]
    simp only [Fin.val_last]
    ring

private lemma bitOf_rowCode {n : ℕ} (hn10 : n ≤ 10) {A : Fin n → Fin n → ℕ}
    (bit : ∀ i j, A i j ≤ 1) (i j : Fin n) :
    bitOf (rowCode n A i) j.val = A i j := by
  unfold bitOf rowCode
  rw [pow2_eq j.val (by omega)]
  exact base_digit (by decide) (fun l => A i l) (fun l => by have := bit i l; omega) j

private lemma permRowCode_eq {n : ℕ} (hn : 0 < n) (hn10 : n ≤ 10) {A : Fin n → Fin n → ℕ}
    (bit : ∀ i j, A i j ≤ 1) {cp : List ℕ} (hcp : orderOKG n cp = true) (i : Fin n) :
    permRowCode (rowCode n A i) cp = rowCode n (fun r c => A r (orderPermG n hn cp hcp c)) i := by
  unfold permRowCode
  rw [foldl_base 2 (fun col => bitOf (rowCode n A i) col) cp 0, zero_mul, zero_add]
  have hlen : cp.length = n := (orderOKG_props hcp).1
  conv_rhs => unfold rowCode
  let e : Fin cp.length ≃ Fin n := finCongr hlen
  rw [← Equiv.sum_comp e (fun j : Fin n => A i (orderPermG n hn cp hcp j) * 2 ^ j.val)]
  refine sum_congr rfl fun k _ => ?_
  have hv : (orderPermG n hn cp hcp (e k)).val = cp[cp.length - 1 - k.val]'(by omega) := by
    change (fromOrderG n hn cp (e k)).val = _
    rw [fromOrderG_val hn hcp (e k)]
    simp [e, hlen]
  rw [← hv, bitOf_rowCode hn10 bit i (orderPermG n hn cp hcp (e k))]
  simp [e]

private def FitsG (n : ℕ) (A : Fin n → Fin n → ℕ) (r : ℕ) (s : StateG) : Prop :=
  s.masks.length = n - r ∧
  (∀ i : Fin n, r ≤ i.val → ∀ hi : i.val - r < s.masks.length,
    s.masks[i.val - r]'hi = rowCode n A i) ∧
  s.degs = ∑ j : Fin n, (∑ i ∈ past n r, A i j) * 4 ^ j.val ∧
  (r = n → 1024 ≤ s.prevCode) ∧
  (∀ h : r < n, s.prevCode = rowCode n A ⟨r, h⟩) ∧
  s.weight = ∏ i ∈ past n r, ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val)

private lemma fitsG_start (n : ℕ) (A : Fin n → Fin n → ℕ) : FitsG n A n startG := by
  have he : past n n = ∅ := by ext i; simp [mem_past, Nat.not_le_of_gt i.isLt]
  refine ⟨by simp [startG], fun i hi => by omega, by simp [startG, he],
    fun _ => by decide, fun h => by omega, by simp [startG, he]⟩

private lemma getDeg_eq {n r : ℕ} (hn10 : n ≤ 10) {A : Fin n → Fin n → ℕ}
    (col : ∀ j, ∑ i, A i j = 3) {s : StateG} (hf : FitsG n A r s) (j : Fin n) :
    getDeg s.degs j.val = ∑ i ∈ past n r, A i j := by
  unfold getDeg
  rw [pow4_eq j.val (by omega), hf.2.2.1]
  refine base_digit (by decide) (fun l => ∑ i ∈ past n r, A i l) (fun l => ?_) j
  have hle : ∑ i ∈ past n r, A i l ≤ ∑ i, A i l := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  rw [col l] at hle
  omega

private lemma fastPrefixOrig_eq {n r : ℕ} (hn10 : n ≤ 10) (hr : r ≤ n)
    {A : Fin n → Fin n → ℕ} {s : StateG} (hf : FitsG n A r s) :
    fastPrefixOrig n s.masks = prefixPart n A r := by
  unfold fastPrefixOrig
  change s.masks.reverse.foldl (fun a x => Nat.add (Nat.mul a (pow2 n)) (id x)) 0 = _
  rw [foldl_base (pow2 n) id s.masks.reverse 0, zero_mul, zero_add, pow2_eq n hn10]
  have hlen : s.masks.reverse.length = n - r := by simp [hf.1]
  unfold prefixPart
  refine sum_bij (fun k _ => (⟨r + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; exact mem_past.mpr (by dsimp; omega)
  · intro k₁ _ k₂ _ he; exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · intro i hi
    have hir := mem_past.mp hi
    refine ⟨⟨i.val - r, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro k _
    have hk : k.val < s.masks.length := by rw [hf.1]; omega
    have hrev : s.masks.reverse[s.masks.reverse.length - 1 - k.val]'(by omega) = s.masks[k.val]'hk := by
      rw [List.getElem_reverse]
      congr 1
      simp only [List.length_reverse]
      omega
    simp only [id, hrev]
    have hidx : (⟨r + k.val, by omega⟩ : Fin n).val - r = k.val := by dsimp; omega
    have hmk := hf.2.1 ⟨r + k.val, by omega⟩ (by dsimp; omega) (by rw [hidx]; exact hk)
    simp only [hidx] at hmk
    rw [hmk, Nat.add_sub_cancel_left]

private lemma fastPrefixPerm_eq {n r : ℕ} (hn : 0 < n) (hn10 : n ≤ 10) (hr : r ≤ n)
    {A : Fin n → Fin n → ℕ} (bit : ∀ i j, A i j ≤ 1) {s : StateG} (hf : FitsG n A r s)
    {rp cp : List ℕ} (hrp : orderOKG n rp = true) (hcp : orderOKG n cp = true)
    (hmap : (rp.take (n - r)).all (fun i => Nat.ble r i) = true) :
    fastPrefixPerm n s.masks r rp cp =
      prefixPart n (fun i j => A (orderPermG n hn rp hrp i) (orderPermG n hn cp hcp j)) r := by
  unfold fastPrefixPerm
  have hlen_rp : rp.length = n := (orderOKG_props hrp).1
  have hlen_take : (rp.take (n - r)).length = n - r := by simp [hlen_rp]
  change (rp.take (n - r)).foldl
    (fun a x => Nat.add (Nat.mul a (pow2 n)) (permRowCode (getMask s.masks r x) cp)) 0 = _
  rw [foldl_base (pow2 n) (fun i => permRowCode (getMask s.masks r i) cp) (rp.take (n - r)) 0,
    zero_mul, zero_add, pow2_eq n hn10]
  unfold prefixPart
  refine sum_bij (fun k _ => (⟨r + k.val, by omega⟩ : Fin n)) ?_ ?_ ?_ ?_
  · intro k _; exact mem_past.mpr (by dsimp; omega)
  · intro k₁ _ k₂ _ he; exact Fin.ext (by have := congrArg Fin.val he; dsimp at this; omega)
  · intro i hi
    have hir := mem_past.mp hi
    refine ⟨⟨i.val - r, by omega⟩, mem_univ _, Fin.ext (by dsimp; omega)⟩
  · intro k _
    let i : Fin n := ⟨r + k.val, by omega⟩
    have hidx_take : (rp.take (n - r)).length - 1 - k.val < (rp.take (n - r)).length := by omega
    have hget_take : (rp.take (n - r))[(rp.take (n - r)).length - 1 - k.val]'hidx_take =
        rp[n - 1 - i.val]'(by omega) := by
      rw [List.getElem_take]
      congr 1; dsimp [i]; omega
    have hρ : (orderPermG n hn rp hrp i).val = rp[n - 1 - i.val]'(by omega) := by
      change (fromOrderG n hn rp i).val = _
      exact fromOrderG_val hn hrp i
    have hge : r ≤ (orderPermG n hn rp hrp i).val := by
      have hm := List.all_eq_true.mp hmap _ (List.getElem_mem hidx_take)
      rw [hget_take, ← hρ] at hm
      exact raw_ble_true.mp hm
    have hmask_lt : (orderPermG n hn rp hrp i).val - r < s.masks.length := by
      rw [hf.1]; omega
    have hgetM : getMask s.masks r (orderPermG n hn rp hrp i).val =
        rowCode n A (orderPermG n hn rp hrp i) := by
      unfold getMask
      change (s.masks[(orderPermG n hn rp hrp i).val - r]?).getD 0 = _
      rw [List.getElem?_eq_getElem hmask_lt, Option.getD_some]
      exact hf.2.1 (orderPermG n hn rp hrp i) hge hmask_lt
    rw [hget_take, ← hρ, hgetM, permRowCode_eq hn hn10 bit hcp (orderPermG n hn rp hrp i)]
    dsimp only [i]
    rw [Nat.add_sub_cancel_left]
    rfl

private lemma canPruneG_false {n r : ℕ} (hn : 0 < n) (hn10 : n ≤ 10) (hr : r ≤ n)
    (initBlk : List (List ℕ)) {A : Fin n → Fin n → ℕ}
    (bit : ∀ i j, A i j ≤ 1) (hm : Maximal n A) {s : StateG} (hf : FitsG n A r s) :
    canPruneG n initBlk s.masks r = false := by
  unfold canPruneG
  dsimp only []
  split
  · rfl
  · next rp cp _ =>
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, raw_ble_true] at hc
    obtain ⟨⟨⟨hrp, hcp⟩, hmap⟩, hlt⟩ := hc
    let ρ := orderPermG n hn rp hrp
    let τ := orderPermG n hn cp hcp
    let B := fun i j => A (ρ i) (τ j)
    rw [fastPrefixOrig_eq hn10 hr hf, fastPrefixPerm_eq hn hn10 hr bit hf hrp hcp hmap] at hlt
    have hle := hm ρ τ
    change word n B ≤ word n A at hle
    rw [word_parts n B r, word_parts n A r] at hle
    have hb := lower_bound bit r hr
    have hlt' : prefixPart n A r + 1 ≤ prefixPart n B r := hlt
    have hmul := Nat.mul_le_mul_right ((2 ^ n) ^ r) hlt'
    rw [add_mul, one_mul] at hmul
    omega

private lemma findPivot_spec {n : ℕ} (degs : ℕ) :
    ∀ k ≤ n,
      (findPivot degs k = none → ∀ j < k, 3 ≤ getDeg degs j) ∧
      (∀ c, findPivot degs k = some c → c < k ∧ getDeg degs c ≤ 2 ∧
        ∀ j, c < j → j < k → 3 ≤ getDeg degs j) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun _ j hj => by omega, fun c hc => by simp [findPivot] at hc⟩
  | succ k ih =>
    intro hk
    obtain ⟨ih_none, ih_some⟩ := ih (by omega)
    constructor
    · intro hnone j hj
      unfold findPivot at hnone
      cases hle : Nat.ble (getDeg degs k) 2
      · rw [hle] at hnone
        have hk3 : 3 ≤ getDeg degs k := by
          have : ¬ getDeg degs k ≤ 2 := fun h => by rw [raw_ble_true.mpr h] at hle; cases hle
          omega
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | rfl
        · exact ih_none hnone j hlt
        · exact hk3
      · rw [hle] at hnone; cases hnone
    · intro c hsome
      unfold findPivot at hsome
      cases hle : Nat.ble (getDeg degs k) 2
      · rw [hle] at hsome
        have hk3 : 3 ≤ getDeg degs k := by
          have : ¬ getDeg degs k ≤ 2 := fun h => by rw [raw_ble_true.mpr h] at hle; cases hle
          omega
        obtain ⟨hc1, hc2, hc3⟩ := ih_some c hsome
        refine ⟨by omega, hc2, fun j hj1 hj2 => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj2) with hlt | rfl
        · exact hc3 j hj1 hlt
        · exact hk3
      · rw [hle] at hsome
        injection hsome with heq
        subst heq
        exact ⟨by omega, raw_ble_true.mp hle, fun j hj1 hj2 => by omega⟩

private lemma reqOkGo_of_all (degs rem code : ℕ) :
    ∀ k, (∀ j < k, getDeg degs j + rem ≤ 2 → bitOf code j = 1) → reqOkGo degs rem code k = true := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hall
    unfold reqOkGo
    cases hle : Nat.ble (Nat.add (getDeg degs k) rem) 2
    · simp only []
      exact ih fun j hj h => hall j (by omega) h
    · have h1 := hall k (by omega) (raw_ble_true.mp hle)
      simp only [raw_beq_true.mpr h1]
      exact ih fun j hj h => hall j (by omega) h

private lemma allMasksEq_eq_true {j l : ℕ} {masks : List ℕ} :
    allMasksEq j l masks = true → ∀ m ∈ masks, bitOf m j = bitOf m l := by
  induction masks with
  | nil => intro _ m hm; simp at hm
  | cons x xs ih =>
    intro h m hm
    unfold allMasksEq at h
    cases heq : Nat.beq (bitOf x j) (bitOf x l)
    · rw [heq] at h; cases h
    · rw [heq] at h
      rcases List.mem_cons.mp hm with rfl | hmem
      · exact raw_beq_true.mp heq
      · exact ih h m hmem

private lemma alignedGo_of_all (masks : List ℕ) (code j : ℕ) :
    ∀ fuel start,
      (∀ l, start ≤ l → l < start + fuel → bitOf code l = 0 → allMasksEq j l masks ≠ true) →
      alignedGo masks code j fuel start = true := by
  intro fuel
  induction fuel with
  | zero => intro _ _; rfl
  | succ fuel ih =>
    intro start hall
    unfold alignedGo
    cases hz : Nat.beq (bitOf code start) 0
    · exact ih (Nat.add start 1) fun l hl1 hl2 => by
        change start + 1 ≤ l at hl1; change l < start + 1 + fuel at hl2
        exact hall l (by omega) (by omega)
    · have hne := hall start le_rfl (by omega) (raw_beq_true.mp hz)
      cases ha : allMasksEq j start masks
      · exact ih (Nat.add start 1) fun l hl1 hl2 => by
          change start + 1 ≤ l at hl1; change l < start + 1 + fuel at hl2
          exact hall l (by omega) (by omega)
      · exact absurd ha hne

private lemma mem_loopAList_acc (f : ℕ → ℕ → Option StateG) (degs b : ℕ) :
    ∀ k acc x, x ∈ acc → x ∈ loopAList f degs b k acc := by
  intro k
  induction k with
  | zero => intro acc x hx; exact hx
  | succ k ih =>
    intro acc x hx
    unfold loopAList
    apply ih
    cases Nat.ble (getDeg degs k) 2
    · exact hx
    · cases f k b
      · exact hx
      · exact List.mem_cons_of_mem _ hx

private lemma mem_loopAList (f : ℕ → ℕ → Option StateG) (degs b a : ℕ) (x : StateG)
    (hdeg : getDeg degs a ≤ 2) (hf : f a b = some x) :
    ∀ k acc, a < k → x ∈ loopAList f degs b k acc := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro acc ha
    unfold loopAList
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with hlt | rfl
    · exact ih _ hlt
    · simp only [raw_ble_true.mpr hdeg, hf]
      exact mem_loopAList_acc f degs b a _ x (List.mem_cons_self ..)

private lemma mem_loopBList_acc (f : ℕ → ℕ → Option StateG) (degs : ℕ) :
    ∀ k acc x, x ∈ acc → x ∈ loopBList f degs k acc := by
  intro k
  induction k with
  | zero => intro acc x hx; exact hx
  | succ k ih =>
    intro acc x hx
    unfold loopBList
    apply ih
    cases Nat.ble (getDeg degs k) 2
    · exact hx
    · exact mem_loopAList_acc f degs k k acc x hx

private lemma mem_loopBList (f : ℕ → ℕ → Option StateG) (degs a b : ℕ) (x : StateG)
    (hab : a < b) (hdega : getDeg degs a ≤ 2) (hdegb : getDeg degs b ≤ 2) (hf : f a b = some x) :
    ∀ k acc, b < k → x ∈ loopBList f degs k acc := by
  intro k
  induction k with
  | zero => intro _ h; omega
  | succ k ih =>
    intro acc hb
    unfold loopBList
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | rfl
    · exact ih _ hlt
    · simp only [raw_ble_true.mpr hdegb]
      exact mem_loopBList_acc f degs b _ x (mem_loopAList f degs b a x hdega hf b acc hab)

private lemma advanceG_cover {n r : ℕ} (hn : 1 ≤ n) (hn10 : n ≤ 10) (hr : r < n)
    (initBlk : List (List ℕ)) {A : Fin n → Fin n → ℕ}
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3)
    (hm : Maximal n A) {s : StateG} (hf : FitsG n A (r + 1) s) :
    ∃ s' ∈ advanceG n initBlk r s, FitsG n A r s' := by
  -- Show pivot exists
  have hsum_deg : ∑ j : Fin n, getDeg s.degs j.val < 3 * n := by
    simp_rw [getDeg_eq hn10 col hf]
    rw [sum_comm]
    simp_rw [row]
    simp only [sum_const, smul_eq_mul]
    have hne : (⟨r, hr⟩ : Fin n) ∉ past n (r + 1) := by simp [mem_past]
    have hss : past n (r + 1) ⊂ univ := Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun h =>
      hne (h ▸ mem_univ _)⟩
    have hcard : (past n (r + 1)).card < n := by simpa using card_lt_card hss
    omega
  have hpiv_ne : findPivot s.degs n ≠ none := by
    intro hnone
    have hall := (findPivot_spec s.degs n le_rfl).1 hnone
    have hge : ∀ j : Fin n, 3 ≤ getDeg s.degs j.val := fun j => hall j.val j.isLt
    have hle := sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin n))) => hge j)
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hle
    omega
  obtain ⟨cVal, hpiv⟩ := Option.ne_none_iff_exists'.mp hpiv_ne
  obtain ⟨hc_lt, hc_deg, hc_above⟩ := (findPivot_spec s.degs n le_rfl).2 cVal hpiv
  let c : Fin n := ⟨cVal, hc_lt⟩
  have hzer : ∀ i : Fin n, i.val ≤ r → ∀ j : Fin n, c < j → A i j = 0 := by
    intro i hi j hj
    have hdeg3 : 3 ≤ ∑ u ∈ past n (r + 1), A u j := by
      rw [← getDeg_eq hn10 col hf j]; exact hc_above j.val hj j.isLt
    have htot := sums_split n (r + 1) (fun u => A u j)
    rw [col j] at htot
    have hfut : ∑ u ∈ future n (r + 1), A u j = 0 := by omega
    exact (sum_eq_zero_iff.mp hfut) i (mem_future.mpr (by omega))
  have hic : A ⟨r, hr⟩ c = 1 := by
    by_contra hne1
    have hz : A ⟨r, hr⟩ c = 0 := by have := bit ⟨r, hr⟩ c; omega
    have hdeg2 : ∑ u ∈ past n (r + 1), A u c ≤ 2 := by
      rw [← getDeg_eq hn10 col hf c]; exact hc_deg
    have htot := sums_split n (r + 1) (fun u => A u c)
    rw [col c] at htot
    have hpos : 0 < ∑ u ∈ future n (r + 1), A u c := by omega
    obtain ⟨i, hi, hipos⟩ := exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hpos)
    have hiv : i.val ≤ r := by have := mem_future.mp hi; omega
    have hlt : i < ⟨r, hr⟩ := by
      change i.val < r
      by_contra hge
      have heq : i = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
      subst heq; exact hipos hz
    have hv : A i c = 1 := by have := bit i c; omega
    have hh := digit_gt n 2 (by decide) (A ⟨r, hr⟩) (A i) (bit _) c hz hv
      (fun j hj => (hzer ⟨r, hr⟩ le_rfl j hj).trans (hzer i hiv j hj).symm)
    exact (not_lt_of_ge (row_mono hn hm hlt)) hh
  -- Decompose row r as (a, b, c')
  obtain ⟨a, b, c', hab, hbc', hrow_r⟩ := row_from_sum (A ⟨r, hr⟩) (bit _) (row _)
  have hc_eq : c' = c := by
    apply le_antisymm
    · by_contra! hgt
      have hz := hzer ⟨r, hr⟩ le_rfl c' hgt
      have h1 := hrow_r c'
      simp at h1; omega
    · by_contra! hlt
      have hca : c ≠ a := ne_of_gt (hab.trans (hbc'.trans hlt))
      have hcb : c ≠ b := ne_of_gt (hbc'.trans hlt)
      have hcc : c ≠ c' := ne_of_gt hlt
      have h0 := hrow_r c
      simp [hca, hcb, hcc] at h0; omega
  subst hc_eq
  -- Compute code, degs', weight'
  have hcode : rowMask a.val b.val c.val = rowCode n A ⟨r, hr⟩ := by
    unfold rowMask rowCode
    rw [pow2_eq a.val (by omega), pow2_eq b.val (by omega), pow2_eq c.val (by omega)]
    change 2 ^ a.val + 2 ^ b.val + 2 ^ c.val = _
    simp only [hrow_r, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have hdega : getDeg s.degs a.val ≤ 2 := by
    rw [getDeg_eq hn10 col hf a]
    have h1 : A ⟨r, hr⟩ a = 1 := by rw [hrow_r]; simp [ne_of_lt hab, ne_of_lt (hab.trans hbc')]
    have hne : (⟨r, hr⟩ : Fin n) ∉ past n (r + 1) := by simp [mem_past]
    have hle : ∑ i ∈ past n r, A i a ≤ ∑ i, A i a := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [past_step hr, sum_insert hne, h1, col a] at hle; omega
  have hdegb : getDeg s.degs b.val ≤ 2 := by
    rw [getDeg_eq hn10 col hf b]
    have h1 : A ⟨r, hr⟩ b = 1 := by rw [hrow_r]; simp [ne_of_gt hab, ne_of_lt hbc']
    have hne : (⟨r, hr⟩ : Fin n) ∉ past n (r + 1) := by simp [mem_past]
    have hle : ∑ i ∈ past n r, A i b ≤ ∑ i, A i b := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    rw [past_step hr, sum_insert hne, h1, col b] at hle; omega
  have hprev : rowMask a.val b.val c.val ≤ s.prevCode := by
    rw [hcode]
    rcases Nat.eq_or_lt_of_le (show r + 1 ≤ n by omega) with htop | hlt
    · have h1 := rowCode_bound bit ⟨r, hr⟩
      have h2n : 2 ^ n ≤ 1024 := by
        calc 2 ^ n ≤ 2 ^ 10 := Nat.pow_le_pow_right (by decide) hn10
          _ = 1024 := by decide
      have h1024 := hf.2.2.2.1 htop
      omega
    · rw [hf.2.2.2.2.1 hlt]
      exact row_mono hn hm (a := ⟨r, hr⟩) (b := ⟨r + 1, hlt⟩) (by exact Nat.lt_succ_self r)
  have hreq : reqOkGo s.degs r (rowMask a.val b.val c.val) n = true := by
    refine reqOkGo_of_all _ _ _ n fun j hj hsum => ?_
    let jf : Fin n := ⟨j, hj⟩
    rw [hcode, bitOf_rowCode hn10 bit ⟨r, hr⟩ jf]
    have hdeg : getDeg s.degs j = ∑ i ∈ past n (r + 1), A i jf := getDeg_eq hn10 col hf jf
    have hne : (⟨r, hr⟩ : Fin n) ∉ past n (r + 1) := by simp [mem_past]
    have htot := sums_split n r (fun u => A u jf)
    rw [col jf, past_step hr, sum_insert hne, ← hdeg] at htot
    have hfut := future_total_le bit r jf
    have hb := bit ⟨r, hr⟩ jf
    omega
  have halign (j : Fin n) (hj1 : A ⟨r, hr⟩ j = 1) :
      alignedFast n s.masks (rowMask a.val b.val c.val) j.val = true := by
    unfold alignedFast
    refine alignedGo_of_all _ _ _ _ _ fun l hl1 hl2 hlz hall => ?_
    change j.val + 1 ≤ l at hl1
    change l < (j.val + 1) + ((n - 1) - j.val) at hl2
    have hln : l < n := by omega
    let lf : Fin n := ⟨l, hln⟩
    rw [hcode, bitOf_rowCode hn10 bit ⟨r, hr⟩ lf] at hlz
    have hjl : j < lf := by change j.val < l; omega
    have h2n : 2 ≤ 2 ^ n := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hn)
    have heq_above : ∀ i : Fin n, (⟨r, hr⟩ : Fin n) < i → A i lf = A i j := by
      intro i hi
      have hir : r + 1 ≤ i.val := by change r < i.val at hi; omega
      have hidx : i.val - (r + 1) < s.masks.length := by rw [hf.1]; omega
      have hmem : s.masks[i.val - (r + 1)]'hidx ∈ s.masks := List.getElem_mem hidx
      have hbit := allMasksEq_eq_true hall _ hmem
      rw [hf.2.1 i hir hidx, bitOf_rowCode hn10 bit i j, bitOf_rowCode hn10 bit i lf] at hbit
      exact hbit.symm
    have hgt := digit_gt n (2 ^ n) h2n (fun i => A i lf) (fun i => A i j)
      (fun i => bit i lf) ⟨r, hr⟩ hlz hj1 heq_above
    exact (not_lt_of_ge (col_mono hm hjl)) hgt
  have hha : A ⟨r, hr⟩ a = 1 := by rw [hrow_r]; simp [ne_of_lt hab, ne_of_lt (hab.trans hbc')]
  have hhb : A ⟨r, hr⟩ b = 1 := by rw [hrow_r]; simp [ne_of_gt hab, ne_of_lt hbc']
  -- Construct next state s' and prove FitsG n A r s'
  let s' : StateG :=
    ⟨rowMask a.val b.val c.val :: s.masks,
     Nat.add s.degs (Nat.add (Nat.add (pow4 a.val) (pow4 b.val)) (pow4 c.val)),
     rowMask a.val b.val c.val,
     Nat.mul s.weight (packMul a.val b.val c.val)⟩
  have hfit' : FitsG n A r s' := by
    have hne : (⟨r, hr⟩ : Fin n) ∉ past n (r + 1) := by simp [mem_past]
    refine ⟨by simp [s', hf.1]; omega, ?_, ?_, fun h => by omega, ?_, ?_⟩
    · intro i hi hidx
      rcases Nat.eq_or_lt_of_le hi with heq | hgt
      · have hi_eq : i = ⟨r, hr⟩ := Fin.ext heq.symm
        subst hi_eq
        simp [s', hcode]
      · have hsub : i.val - r = (i.val - (r + 1)) + 1 := by omega
        have hlt2 : i.val - (r + 1) < s.masks.length := by rw [hf.1]; omega
        simp only [s', hsub, List.getElem_cons_succ]
        exact hf.2.1 i (by omega) hlt2
    · change s.degs + (pow4 a.val + pow4 b.val + pow4 c.val) = _
      rw [hf.2.2.1, pow4_eq a.val (by omega), pow4_eq b.val (by omega), pow4_eq c.val (by omega)]
      have hadd_row : ∑ j : Fin n, A ⟨r, hr⟩ j * 4 ^ j.val = 4 ^ a.val + 4 ^ b.val + 4 ^ c.val := by
        simp only [hrow_r, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [← hadd_row, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [past_step hr, sum_insert hne, add_mul, add_comm]
    · intro _; simp [s', hcode]
    · change s.weight * packMul a.val b.val c.val = _
      rw [hf.2.2.2.2.2, past_step hr, prod_insert hne, mul_comm]
      congr 1
      unfold packMul
      rw [pow2_eq a.val (by omega), pow2_eq b.val (by omega), pow2_eq c.val (by omega)]
      have hp : ∀ k, (2 : ℕ) ^ (16 * 2 ^ k) = (2 ^ 16) ^ (2 ^ k) := fun k => by rw [pow_mul]
      change (2 ^ (16 * 2 ^ a.val) + 2 ^ (16 * 2 ^ b.val) + 2 ^ (16 * 2 ^ c.val)) = _
      simp only [hp, hrow_r, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]
  have hpr : canPruneG n initBlk s'.masks r = false :=
    canPruneG_false (by omega) hn10 (by omega) initBlk bit hm hfit'
  refine ⟨s', ?_, hfit'⟩
  unfold advanceG
  rw [hpiv]
  refine mem_loopBList _ s.degs a.val b.val s' hab hdega hdegb ?_ c.val [] hbc'
  dsimp only []
  rw [raw_ble_true.mpr hprev, hreq, halign a hha, halign b hhb, halign c hic]
  dsimp only []
  cases h3 : Nat.ble 3 r
  · rfl
  · dsimp only [s'] at hpr; rw [hpr]

private lemma walkG_sound {n : ℕ} (hn : 1 ≤ n) (hn10 : n ≤ 10) (valMask : ℕ)
    (initBlk : List (List ℕ)) {A : Fin n → Fin n → ℕ}
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3)
    (hm : Maximal n A) :
    ∀ r ≤ n, ∀ s : StateG, FitsG n A r s →
      walkG n valMask (Nat.pow 2 (16 * (2 ^ n - 1))) initBlk r s = true →
      testBitG valMask (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) = true := by
  intro r
  induction r with
  | zero =>
    intro _ s hf hwalk
    have he : past n 0 = univ := by ext i; simp [mem_past]
    have hw := hf.2.2.2.2.2
    rw [he] at hw
    simp only [walkG] at hwalk
    rw [hw] at hwalk
    have hperm := read_permanent_n n hn hn10 A row
    change testBitG valMask (((∏ i : Fin n, ∑ j : Fin n, A i j * (2 ^ 16) ^ (2 ^ j.val)) /
      (2 ^ (16 * (2 ^ n - 1)))) % 65536) = true at hwalk
    rwa [hperm] at hwalk
  | succ r ih =>
    intro hr s hf hwalk
    obtain ⟨s', hs', hf'⟩ := advanceG_cover hn hn10 (by omega) initBlk bit row col hm hf
    exact ih (by omega) s' hf' (List.all_eq_true.mp hwalk s' hs')

-- Frontier expansion and slice helpers

private lemma walkG_of_frontier (n valMask fullDiv : ℕ) (initBlk : List (List ℕ)) :
    ∀ k r (ss : List StateG), k ≤ r →
      (frontier n initBlk r k ss).all (walkG n valMask fullDiv initBlk (r - k)) = true →
      ss.all (walkG n valMask fullDiv initBlk r) = true := by
  intro k
  induction k with
  | zero =>
    intro r ss _ h; simpa [frontier] using h
  | succ k ih =>
    intro r ss hk h
    cases r with
    | zero => omega
    | succ r =>
      simp only [frontier] at h
      have hsub : r - k = r + 1 - (k + 1) := by omega
      rw [← hsub] at h
      have hflat := ih r (ss.flatMap (advanceG n initBlk r)) (by omega) h
      rw [List.all_eq_true]
      intro s hs
      simp only [walkG]
      rw [List.all_eq_true]
      intro t ht
      exact List.all_eq_true.mp hflat t (List.mem_flatMap.mpr ⟨s, hs, ht⟩)

private lemma all_of_drop {α : Type} (p : α → Bool) (l : List α) (lo cnt : ℕ)
    (h1 : ((l.drop lo).take cnt).all p = true)
    (h2 : (l.drop (lo + cnt)).all p = true) :
    (l.drop lo).all p = true := by
  rw [← List.take_append_drop cnt (l.drop lo), List.all_append, Bool.and_eq_true, List.drop_drop]
  exact ⟨h1, by simpa [Nat.add_comm] using h2⟩

private lemma all_drop_of_ge {α : Type} (p : α → Bool) (l : List α) (N : ℕ) (h : l.length ≤ N) :
    (l.drop N).all p = true := by
  rw [List.drop_eq_nil_of_le h]; rfl

private lemma mem_list_of_mask {mask bound : ℕ} {vs : List ℕ}
    (hbd : mask < 2 ^ bound)
    (htab : (List.range bound).all (fun u => !testBitG mask u || vs.contains u) = true)
    {v : ℕ} (hv : testBitG mask v = true) : v ∈ vs := by
  have hlt : v < bound := by
    by_contra! hge
    have hpow : 2 ^ bound ≤ (2 : ℕ) ^ v := Nat.pow_le_pow_right (by decide) hge
    have hdiv : mask / 2 ^ v = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hbd hpow)
    unfold testBitG at hv
    change Nat.beq ((mask / 2 ^ v) % 2) 1 = true at hv
    rw [hdiv] at hv
    cases hv
  have ht := List.all_eq_true.mp htab v (List.mem_range.mpr hlt)
  simp [hv] at ht
  exact ht

-- Value bitmasks and kernel verification for orders 3 through 10

private def mask3 : ℕ := 64
private def mask4 : ℕ := 512
private def mask5 : ℕ := 12288
private def mask6 : ℕ := 68720918528
private def mask7 : ℕ := 18014406277332992
private def mask8 : ℕ := 2724805466025373907025920
private def mask9 : ℕ := 105312291668557186697918027685166143403328836448259638069362163712
private def mask10 : ℕ := 34175792574734561318320347298712833833649649072406226339024593532238904108513491609943046713507840

private def vals3 : List ℕ := [6]
private def vals4 : List ℕ := [9]
private def vals5 : List ℕ := [12, 13]
private def vals6 : List ℕ := [17, 18, 20, 36]
private def vals7 : List ℕ := [24, 25, 26, 27, 30, 31, 32, 54]
private def vals8 : List ℕ := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 44, 45, 48, 49, 52, 72, 78, 81]
private def vals9 : List ℕ := [42, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 66, 68, 70, 72, 78, 84, 102, 108, 117, 120, 216]
private def vals10 : List ℕ := [60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 92, 93, 94, 96, 97, 98, 100, 101, 102, 104, 105, 106, 108, 110, 112, 114, 117, 125, 126, 136, 144, 150, 153, 156, 162, 169, 180, 186, 192, 324]

private lemma mask3_ok {v : ℕ} (h : testBitG mask3 v = true) : v ∈ vals3 :=
  mem_list_of_mask (bound := 7) (by decide +kernel) (by decide +kernel) h
private lemma mask4_ok {v : ℕ} (h : testBitG mask4 v = true) : v ∈ vals4 :=
  mem_list_of_mask (bound := 10) (by decide +kernel) (by decide +kernel) h
private lemma mask5_ok {v : ℕ} (h : testBitG mask5 v = true) : v ∈ vals5 :=
  mem_list_of_mask (bound := 14) (by decide +kernel) (by decide +kernel) h
private lemma mask6_ok {v : ℕ} (h : testBitG mask6 v = true) : v ∈ vals6 :=
  mem_list_of_mask (bound := 37) (by decide +kernel) (by decide +kernel) h
private lemma mask7_ok {v : ℕ} (h : testBitG mask7 v = true) : v ∈ vals7 :=
  mem_list_of_mask (bound := 55) (by decide +kernel) (by decide +kernel) h
private lemma mask8_ok {v : ℕ} (h : testBitG mask8 v = true) : v ∈ vals8 :=
  mem_list_of_mask (bound := 82) (by decide +kernel) (by decide +kernel) h
private lemma mask9_ok {v : ℕ} (h : testBitG mask9 v = true) : v ∈ vals9 :=
  mem_list_of_mask (bound := 217) (by decide +kernel) (by decide +kernel) h
private lemma mask10_ok {v : ℕ} (h : testBitG mask10 v = true) : v ∈ vals10 :=
  mem_list_of_mask (bound := 325) (by decide +kernel) (by decide +kernel) h

private lemma check_walk3 :
    walkG 3 mask3 (Nat.pow 2 (16 * (2 ^ 3 - 1))) [initCols 3] 3 startG = true := by decide +kernel
private lemma check_walk4 :
    walkG 4 mask4 (Nat.pow 2 (16 * (2 ^ 4 - 1))) [initCols 4] 4 startG = true := by decide +kernel
private lemma check_walk5 :
    walkG 5 mask5 (Nat.pow 2 (16 * (2 ^ 5 - 1))) [initCols 5] 5 startG = true := by decide +kernel
private lemma check_walk6 :
    walkG 6 mask6 (Nat.pow 2 (16 * (2 ^ 6 - 1))) [initCols 6] 6 startG = true := by decide +kernel
private lemma check_walk7 :
    walkG 7 mask7 (Nat.pow 2 (16 * (2 ^ 7 - 1))) [initCols 7] 7 startG = true := by decide +kernel

set_option maxHeartbeats 4000000 in
private lemma check_walk8 :
    walkG 8 mask8 (Nat.pow 2 (16 * (2 ^ 8 - 1))) [initCols 8] 8 startG = true := by decide +kernel

-- Sliced kernel verification for n = 9 (depth-3 frontier, 8 states)

private def div9 : ℕ := Nat.pow 2 (16 * (2 ^ 9 - 1))
private def blk9 : List (List ℕ) := [initCols 9]
private def front9 : List StateG := frontier 9 blk9 9 3 [startG]
private def pred9 : StateG → Bool := walkG 9 mask9 div9 blk9 6

set_option maxHeartbeats 4000000 in
private lemma w9_0 : ((front9.drop 0).take 2).all pred9 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w9_2 : ((front9.drop 2).take 2).all pred9 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w9_4 : ((front9.drop 4).take 2).all pred9 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w9_6 : ((front9.drop 6).take 2).all pred9 = true := by decide +kernel
private lemma w9_len : front9.length ≤ 8 := by decide +kernel

private lemma check_walk9 :
    walkG 9 mask9 div9 blk9 9 startG = true := by
  have hall : front9.all pred9 = true := by
    have h0 : (front9.drop 0).all pred9 = true :=
      all_of_drop pred9 front9 0 2 w9_0 <|
      all_of_drop pred9 front9 2 2 w9_2 <|
      all_of_drop pred9 front9 4 2 w9_4 <|
      all_of_drop pred9 front9 6 2 w9_6 <|
      all_drop_of_ge pred9 front9 8 w9_len
    simpa using h0
  have h1 := walkG_of_frontier 9 mask9 div9 blk9 3 9 [startG] (by decide) hall
  simpa using h1

-- Sliced kernel verification for n = 10 (depth-5 frontier, 73 states)

private def div10 : ℕ := Nat.pow 2 (16 * (2 ^ 10 - 1))
private def blk10 : List (List ℕ) := [initCols 10]
private def front10 : List StateG := frontier 10 blk10 10 5 [startG]
private def pred10 : StateG → Bool := walkG 10 mask10 div10 blk10 5

set_option maxHeartbeats 4000000 in
private lemma w10_00 : ((front10.drop 0).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_04 : ((front10.drop 4).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_08 : ((front10.drop 8).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_12 : ((front10.drop 12).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_16 : ((front10.drop 16).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_20 : ((front10.drop 20).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_24 : ((front10.drop 24).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_28 : ((front10.drop 28).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_32 : ((front10.drop 32).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_36 : ((front10.drop 36).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_40 : ((front10.drop 40).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_44 : ((front10.drop 44).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_48 : ((front10.drop 48).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_52 : ((front10.drop 52).take 4).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_56 : ((front10.drop 56).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_58 : ((front10.drop 58).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_60 : ((front10.drop 60).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_62 : ((front10.drop 62).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_64 : ((front10.drop 64).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_66 : ((front10.drop 66).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_68 : ((front10.drop 68).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_70 : ((front10.drop 70).take 2).all pred10 = true := by decide +kernel
set_option maxHeartbeats 4000000 in
private lemma w10_72 : ((front10.drop 72).take 2).all pred10 = true := by decide +kernel
private lemma w10_len : front10.length ≤ 74 := by decide +kernel

private lemma check_walk10 :
    walkG 10 mask10 div10 blk10 10 startG = true := by
  have hall : front10.all pred10 = true := by
    have h0 : (front10.drop 0).all pred10 = true :=
      all_of_drop pred10 front10 0 4 w10_00 <|
      all_of_drop pred10 front10 4 4 w10_04 <|
      all_of_drop pred10 front10 8 4 w10_08 <|
      all_of_drop pred10 front10 12 4 w10_12 <|
      all_of_drop pred10 front10 16 4 w10_16 <|
      all_of_drop pred10 front10 20 4 w10_20 <|
      all_of_drop pred10 front10 24 4 w10_24 <|
      all_of_drop pred10 front10 28 4 w10_28 <|
      all_of_drop pred10 front10 32 4 w10_32 <|
      all_of_drop pred10 front10 36 4 w10_36 <|
      all_of_drop pred10 front10 40 4 w10_40 <|
      all_of_drop pred10 front10 44 4 w10_44 <|
      all_of_drop pred10 front10 48 4 w10_48 <|
      all_of_drop pred10 front10 52 4 w10_52 <|
      all_of_drop pred10 front10 56 2 w10_56 <|
      all_of_drop pred10 front10 58 2 w10_58 <|
      all_of_drop pred10 front10 60 2 w10_60 <|
      all_of_drop pred10 front10 62 2 w10_62 <|
      all_of_drop pred10 front10 64 2 w10_64 <|
      all_of_drop pred10 front10 66 2 w10_66 <|
      all_of_drop pred10 front10 68 2 w10_68 <|
      all_of_drop pred10 front10 70 2 w10_70 <|
      all_of_drop pred10 front10 72 2 w10_72 <|
      all_drop_of_ge pred10 front10 74 w10_len
    simpa using h0
  have h1 := walkG_of_frontier 10 mask10 div10 blk10 5 10 [startG] (by decide) hall
  simpa using h1

private lemma solve_order {n : ℕ} (hn1 : 1 ≤ n) (hn10 : n ≤ 10) (mask : ℕ)
    (initBlk : List (List ℕ)) (vs : List ℕ)
    (hwalk : walkG n mask (Nat.pow 2 (16 * (2 ^ n - 1))) initBlk n startG = true)
    (hmask : ∀ {v}, testBitG mask v = true → v ∈ vs)
    (A : Fin n → Fin n → ℕ)
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i)) ∈ vs := by
  obtain ⟨B, hbit, hrow, hcol, hmax, hperm⟩ := exists_maximal n A bit row col
  rw [← hperm]
  exact hmask (walkG_sound hn1 hn10 mask initBlk hbit hrow hcol hmax n le_rfl startG (fitsG_start n B) hwalk)

end OMA.P_minc_greenstein_R1_H1

theorem OMA.solution : OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1.H1 := by
  intro n hlo hhi A bit row col
  have hcases : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk3 OMA.P_minc_greenstein_R1_H1.mask3_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk4 OMA.P_minc_greenstein_R1_H1.mask4_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk5 OMA.P_minc_greenstein_R1_H1.mask5_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk6 OMA.P_minc_greenstein_R1_H1.mask6_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk7 OMA.P_minc_greenstein_R1_H1.mask7_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk8 OMA.P_minc_greenstein_R1_H1.mask8_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk9 OMA.P_minc_greenstein_R1_H1.mask9_ok A bit row col
  · exact OMA.P_minc_greenstein_R1_H1.solve_order (by decide) (by decide) _ _ _
      OMA.P_minc_greenstein_R1_H1.check_walk10 OMA.P_minc_greenstein_R1_H1.mask10_ok A bit row col
