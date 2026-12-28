import OMAReductions.R_good_permutations_composite_mersenne_R1

-- Reduction good-permutations-composite-mersenne.R1.H3.R1: rigidity of good permutations by induction on m.
-- Credit: @Vigants. Uses the L = 3 forcing lemma of @hjamet and the E(s) reformulation of @Harry-Jing (desk notes).
-- Each H becomes its own step once this file is accepted. Proving both closes the step R1.H3.
--
-- Notation: n = 2^m - 1, q = 2^(m-1). The weak hypothesis IRhyp(m, a) used below says that a is a 2-adic
-- isometry of 1..n (a bijection of 1..n with s = t mod 2^j implying a s = a t mod 2^j, 1 <= j < m) and that
-- every interior block s..e (2 <= s < e <= n - 1, both end entries dropped) has a sum not divisible by its
-- length. Good permutations satisfy IRhyp. IR(m) is the rigidity statement: IRhyp(m, a) forces
-- a = e1 t + 2 e2 [t odd] (mod 2^m) with e1, e2 = 1 or -1 (the four structured maps).
--
-- Proved here, with no gaps:
-- * IR(m - 1) and H1 at m give IR(m), for m >= 5: under H1 the top bits a t / q are constant on 2..q-2, so
--   each interior block of a mod q has the same residue mod its length as the block of a (inheritance);
--   a mod q is again an isometry; IR(m - 1) makes a mod q structured; the one-layer lifting (blocks of
--   lengths 3, q - 1, q + 1 only) then makes a structured mod 2^m, in all four sign cases (the case
--   t + 2 [t odd] directly, the other three by complement t -> n + 1 - a t and reversal t -> a (n + 1 - t)).
-- * By induction from H2 (m = 4), IR(m) for every m >= 4; a good permutation of 1..2^m-1 satisfies IRhyp,
--   and the structured maps are not good when 2^m - 1 is composite (an end block of divisor length), so
--   the step R1.H3 follows.
-- Steps:
-- H1 (open, the core): IRhyp(m, a) with m >= 5 forces the top bit [a t >= q] to be constant on 2..q-2.
--     Checked by computer for m = 5, 6 (IR(m) holds there by exhaustive search).
-- H2 (finite): IR(4), a statement about the 2048 isometries of 1..15 (exhaustive search: exactly the four
--     structured maps satisfy IRhyp).

namespace OMA.R_good_permutations_composite_mersenne_R1_H3_R1
open OMA.S_good_permutations_composite_mersenne Finset

/-- Open (the top-bit lemma): let `m ≥ 5` and let `a` be a 2-adic isometry of `1, …, 2^m - 1` all of whose
interior blocks `s..e` (`2 ≤ s < e ≤ 2^m - 2`) have a sum not divisible by their length. Then the top bit
`[a t ≥ 2^(m-1)]` is the same for all `t` in `2, …, 2^(m-1) - 2`. -/
def H1 : Prop := ∀ m : ℕ, 5 ≤ m → ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) →
    (∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Finset.Icc s e, a i) →
    ∀ t, 2 ≤ t → t ≤ 2 ^ (m - 1) - 2 → (2 ^ (m - 1) ≤ a t ↔ 2 ^ (m - 1) ≤ a 2)

/-- Finite (rigidity for `n = 15`): a 2-adic isometry of `1, …, 15` all of whose interior blocks `s..e`
(`2 ≤ s < e ≤ 14`) have a sum not divisible by their length is `≡ e₁ t + 2 e₂ [t odd] (mod 16)`, `e₁, e₂ = ±1`. -/
def H2 : Prop := ∀ a : ℕ → ℕ,
    Set.BijOn a (Set.Icc 1 15) (Set.Icc 1 15) →
    (∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 15 → 1 ≤ t → t ≤ 15 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
    (∀ s e, 2 ≤ s → s < e → e ≤ 14 → ¬ (e - s + 1) ∣ ∑ i ∈ Finset.Icc s e, a i) →
    ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
      ∀ t, 1 ≤ t → t ≤ 15 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 16]

/-! ## 1. Block sums -/

/-- Splitting a block sum at an inner point `m`. -/
theorem sum_Icc_split {M : Type*} [AddCommMonoid M] (a : ℕ → M) {s m e : ℕ} (h1 : s ≤ m + 1)
    (h2 : m ≤ e) :
    ∑ i ∈ Icc s e, a i = ∑ i ∈ Icc s m, a i + ∑ i ∈ Icc (m + 1) e, a i := by
  have h := Finset.sum_Ico_consecutive a h1 (show m + 1 ≤ e + 1 by omega)
  have hI : ∀ x y : ℕ, Icc x y = Ico x (y + 1) := fun x y => by ext; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
  rw [hI, hI, hI]
  exact h.symm

/-- Peeling off the first entry of a block. -/
theorem sum_Icc_first (a : ℕ → ℕ) {s e : ℕ} (h : s ≤ e) :
    ∑ i ∈ Icc s e, a i = a s + ∑ i ∈ Icc (s + 1) e, a i := by
  rw [sum_Icc_split a (m := s) (by omega) h, Finset.Icc_self, Finset.sum_singleton]

/-- Peeling off the last entry of a block. -/
theorem sum_Icc_last (a : ℕ → ℕ) {s e : ℕ} (h : s ≤ e + 1) :
    ∑ i ∈ Icc s (e + 1), a i = ∑ i ∈ Icc s e, a i + a (e + 1) := by
  rw [sum_Icc_split a (m := e) h (by omega), Finset.Icc_self, Finset.sum_singleton]

/-- Shifting the index of a block sum. -/
theorem sum_Icc_shift (a : ℕ → ℕ) (s e d : ℕ) :
    ∑ i ∈ Icc (s + d) (e + d), a i = ∑ i ∈ Icc s e, a (i + d) := by
  rw [← Finset.map_add_right_Icc, Finset.sum_map]
  rfl

/-- Gauss: `2 * (1 + ⋯ + n) = n (n + 1)`. -/
theorem two_mul_sum_Icc_id (n : ℕ) : 2 * ∑ i ∈ Icc 1 n, i = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Icc_last (fun i => i) (by omega), mul_add, ih]
    ring

/-- A bijection of `{1, …, n}` has the same sum as the identity. -/
theorem sum_bij_eq_sum_id {n : ℕ} {a : ℕ → ℕ} (h : Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)) :
    ∑ i ∈ Icc 1 n, a i = ∑ i ∈ Icc 1 n, i := by
  refine Finset.sum_nbij a (fun x hx => ?_) (by rw [Finset.coe_Icc]; exact h.injOn)
    (by simp only [Finset.coe_Icc]; exact h.surjOn) (fun _ _ => rfl)
  have := h.mapsTo (by simpa using hx)
  simpa using this

/-- The total sum of a good permutation (indeed of any bijection of `{1, …, n}`): `2 * Σ = n (n + 1)`. -/
theorem two_mul_total_sum {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) :
    2 * ∑ i ∈ Icc 1 n, a i = n * (n + 1) := by
  rw [sum_bij_eq_sum_id ha.1, two_mul_sum_Icc_id]

/-- Values of a bijection of `1..n`. -/
theorem bmem {n : ℕ} {a : ℕ → ℕ} (hb : Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)) {t : ℕ} (h1 : 1 ≤ t)
    (h2 : t ≤ n) : 1 ≤ a t ∧ a t ≤ n :=
  hb.mapsTo (show t ∈ Set.Icc 1 n from ⟨h1, h2⟩)

/-- Injectivity of a bijection of `1..n`. -/
theorem binj {n : ℕ} {a : ℕ → ℕ} (hb : Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)) {s t : ℕ} (hs1 : 1 ≤ s)
    (hs2 : s ≤ n) (ht1 : 1 ≤ t) (ht2 : t ≤ n) (h : a s = a t) : s = t :=
  hb.injOn (show s ∈ Set.Icc 1 n from ⟨hs1, hs2⟩) (show t ∈ Set.Icc 1 n from ⟨ht1, ht2⟩) h

/-- Surjectivity of a bijection of `1..n`. -/
theorem bsurj {n : ℕ} {a : ℕ → ℕ} (hb : Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)) {v : ℕ} (h1 : 1 ≤ v)
    (h2 : v ≤ n) : ∃ t, 1 ≤ t ∧ t ≤ n ∧ a t = v := by
  obtain ⟨t, ht, htv⟩ := hb.surjOn (show v ∈ Set.Icc 1 n from ⟨h1, h2⟩)
  exact ⟨t, ht.1, ht.2, htv⟩

/-- Values of a good permutation at positions `1..n` lie in `1..n`. -/
theorem mem_range {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ n) :
    1 ≤ a t ∧ a t ≤ n :=
  ha.1.mapsTo (show t ∈ Set.Icc 1 n from ⟨h1, h2⟩)

/-- A good permutation is injective on positions `1..n`. -/
theorem inj {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {s t : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ n)
    (ht1 : 1 ≤ t) (ht2 : t ≤ n) (h : a s = a t) : s = t :=
  ha.1.injOn (show s ∈ Set.Icc 1 n from ⟨hs1, hs2⟩) (show t ∈ Set.Icc 1 n from ⟨ht1, ht2⟩) h

/-- Every value `1..n` is taken at some position `1..n`. -/
theorem surj {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {v : ℕ} (h1 : 1 ≤ v) (h2 : v ≤ n) :
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ a t = v := by
  obtain ⟨t, ht, htv⟩ := ha.1.surjOn (show v ∈ Set.Icc 1 n from ⟨h1, h2⟩)
  exact ⟨t, ht.1, ht.2, htv⟩

/-- The block condition, stated with start `s` and length `L` (block `s, …, s + L - 1`). -/
theorem not_dvd_block {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {s L : ℕ} (hs : 1 ≤ s)
    (hsL : s + L ≤ n + 1) (hL2 : 2 ≤ L) (hLn : L ≤ n - 1) :
    ¬ L ∣ ∑ i ∈ Icc s (s + L - 1), a i := by
  have := ha.2 s (s + L - 1) hs (by omega) (by omega) (by omega) (by omega)
  rwa [show s + L - 1 - s + 1 = L by omega] at this

/-! ## Congruences of sums -/

/-- Termwise congruence gives congruence of sums. -/
theorem sum_modEq {ι : Type*} {s : Finset ι} {f g : ι → ℕ} {M : ℕ}
    (h : ∀ i ∈ s, f i ≡ g i [MOD M]) : ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [MOD M] := by
  unfold Nat.ModEq
  rw [Finset.sum_nat_mod, Finset.sum_congr rfl h, ← Finset.sum_nat_mod]

/-- `2^k ∣ x`, `2^(k+1) ∤ x` give `x % 2^(k+1) = 2^k`. -/
theorem mod_two_pow_of_dvd {x k : ℕ} (h1 : 2 ^ k ∣ x) (h2 : ¬ 2 ^ (k + 1) ∣ x) :
    x % 2 ^ (k + 1) = 2 ^ k := by
  obtain ⟨y, rfl⟩ := h1
  have hy : y % 2 = 1 := by
    by_contra hc
    apply h2
    obtain ⟨z, hz⟩ : 2 ∣ y := by omega
    exact ⟨z, by rw [hz, pow_succ]; ring⟩
  rw [pow_succ, Nat.mul_mod_mul_left, hy, mul_one]

/-- If all blocks of length `L ≥ 1` inside `1..n` have the same residue mod `M`, then entries `L` apart are
congruent mod `M`. -/
theorem shift_of_blocks {n L M r : ℕ} {a : ℕ → ℕ} (hL : 1 ≤ L)
    (h : ∀ s, 1 ≤ s → s + L ≤ n + 1 → (∑ i ∈ Icc s (s + L - 1), a i) % M = r)
    {t : ℕ} (ht : 1 ≤ t) (htn : t + L ≤ n) : a (t + L) ≡ a t [MOD M] := by
  have h1 := h t ht (by omega)
  have h2 := h (t + 1) (by omega) (by omega)
  rw [sum_Icc_first a (by omega : t ≤ t + L - 1)] at h1
  rw [show t + 1 + L - 1 = (t + L - 1) + 1 by omega, sum_Icc_last a (by omega),
    show t + L - 1 + 1 = t + L by omega] at h2
  have : a t + ∑ i ∈ Icc (t + 1) (t + L - 1), a i ≡ a (t + L) + ∑ i ∈ Icc (t + 1) (t + L - 1), a i [MOD M] := by
    unfold Nat.ModEq; rw [h1, add_comm, h2]
  exact (Nat.ModEq.add_right_cancel' _ this).symm

/-- If entries `L` apart are congruent mod `M`, a block of length `2L` is congruent to twice its first half. -/
theorem block_double {n L M : ℕ} {a : ℕ → ℕ} (hL : 1 ≤ L)
    (hsh : ∀ t, 1 ≤ t → t + L ≤ n → a (t + L) ≡ a t [MOD M])
    {s : ℕ} (hs : 1 ≤ s) (hsn : s + 2 * L ≤ n + 1) :
    ∑ i ∈ Icc s (s + 2 * L - 1), a i ≡ 2 * ∑ i ∈ Icc s (s + L - 1), a i [MOD M] := by
  rw [sum_Icc_split a (m := s + L - 1) (by omega) (by omega),
    show s + L - 1 + 1 = s + L by omega, show s + 2 * L - 1 = (s + L - 1) + L by omega,
    sum_Icc_shift a s (s + L - 1) L, two_mul]
  exact Nat.ModEq.add_left _ (sum_modEq fun i hi => by
    rw [Finset.mem_Icc] at hi
    exact hsh i (by omega) (by omega))

/-! ## 2. The 2-adic structure -/

/-- For a good permutation of `1..n`: if `2^(k+1) < n`, every block of length `2^(k+1)` has sum `≡ 2^k`
mod `2^(k+1)`, and entries `2^(k+1)` apart are congruent mod `2^(k+1)`. -/
theorem pow_block_shift {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) (k : ℕ) (hk : 2 ^ (k + 1) < n) :
    (∀ s, 1 ≤ s → s + 2 ^ (k + 1) ≤ n + 1 →
      (∑ i ∈ Icc s (s + 2 ^ (k + 1) - 1), a i) % 2 ^ (k + 1) = 2 ^ k) ∧
    (∀ t, 1 ≤ t → t + 2 ^ (k + 1) ≤ n → a (t + 2 ^ (k + 1)) ≡ a t [MOD 2 ^ (k + 1)]) := by
  have hpos : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
  suffices hb : ∀ s, 1 ≤ s → s + 2 ^ (k + 1) ≤ n + 1 →
      (∑ i ∈ Icc s (s + 2 ^ (k + 1) - 1), a i) % 2 ^ (k + 1) = 2 ^ k from
    ⟨hb, fun t ht htn => shift_of_blocks hpos hb ht htn⟩
  induction k with
  | zero =>
    intro s hs hsn
    refine mod_two_pow_of_dvd (by simp) ?_
    exact not_dvd_block ha hs hsn (by norm_num) (by simp at hk ⊢; omega)
  | succ k ih =>
    have hk' : 2 ^ (k + 1) < n := lt_of_le_of_lt (Nat.pow_le_pow_right (by norm_num) (by omega)) hk
    have ih' := ih hk' Nat.one_le_two_pow
    have hsh := fun t ht htn => shift_of_blocks (M := 2 ^ (k + 1)) Nat.one_le_two_pow ih' (t := t) ht htn
    intro s hs hsn
    have e2 : 2 ^ (k + 1 + 1) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
    refine mod_two_pow_of_dvd ?_ (not_dvd_block ha hs hsn (by rw [e2]; omega) (by omega))
    rw [e2] at hsn ⊢
    have hd := block_double Nat.one_le_two_pow hsh hs hsn
    have hB := ih' s hs (by omega)
    have hB' : ∑ i ∈ Icc s (s + 2 ^ (k + 1) - 1), a i ≡ 2 ^ k [MOD 2 ^ (k + 1)] := by
      unfold Nat.ModEq
      rw [hB, Nat.mod_eq_of_lt (by rw [pow_succ]; have := @Nat.one_le_two_pow k; omega)]
    apply (Nat.modEq_zero_iff_dvd).1
    refine hd.trans ((Nat.ModEq.mul_left 2 hB').trans ?_)
    rw [← pow_succ']
    exact Nat.modEq_zero_iff_dvd.2 dvd_rfl

/-- Entries `2^j` apart (`1 ≤ j`, `2^j < n`) of a good permutation are congruent mod `2^j`. -/
theorem shift_mod {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {j : ℕ} (hj : 1 ≤ j) (hjn : 2 ^ j < n)
    {t : ℕ} (ht : 1 ≤ t) (htn : t + 2 ^ j ≤ n) : a (t + 2 ^ j) ≡ a t [MOD 2 ^ j] := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (pow_block_shift ha k hjn).2 t ht htn

/-- Blocks of length `2^j` (`1 ≤ j`, `2^j < n`) of a good permutation have sum `≡ 2^(j-1)` mod `2^j`. -/
theorem pow_block {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {j : ℕ} (hj : 1 ≤ j) (hjn : 2 ^ j < n)
    {s : ℕ} (hs : 1 ≤ s) (hsn : s + 2 ^ j ≤ n + 1) :
    (∑ i ∈ Icc s (s + 2 ^ j - 1), a i) % 2 ^ j = 2 ^ (j - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  exact (pow_block_shift ha k hjn).1 s hs hsn

/-- Entries `c * 2^j` apart are congruent mod `2^j` (iterating `shift_mod`). -/
theorem shift_mod_mul {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {j : ℕ} (hj : 1 ≤ j) (hjn : 2 ^ j < n)
    (c : ℕ) {t : ℕ} (ht : 1 ≤ t) (htn : t + c * 2 ^ j ≤ n) : a (t + c * 2 ^ j) ≡ a t [MOD 2 ^ j] := by
  induction c with
  | zero => simp; rfl
  | succ c ih =>
    have e1 : t + (c + 1) * 2 ^ j = t + c * 2 ^ j + 2 ^ j := by ring
    rw [e1] at htn ⊢
    have h1 := ih (le_trans (Nat.le_add_right _ _) htn)
    have h2 := shift_mod ha hj hjn (t := t + c * 2 ^ j) (le_trans ht (Nat.le_add_right _ _)) htn
    exact h2.trans h1

/-- Entries at positions congruent mod `2^j` (`1 ≤ j`, `2^j < n`) are congruent mod `2^j`. -/
theorem modEq_of_modEq {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) {j : ℕ} (hj : 1 ≤ j) (hjn : 2 ^ j < n)
    {s t : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) (ht : 1 ≤ t) (htn : t ≤ n) (hst : s ≡ t [MOD 2 ^ j]) :
    a s ≡ a t [MOD 2 ^ j] := by
  rcases le_total s t with h | h
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h).1 hst
    have := shift_mod_mul ha hj hjn c hs (by rw [mul_comm, ← hc]; omega)
    rw [mul_comm, ← hc, Nat.add_sub_cancel' h] at this
    exact this.symm
  · obtain ⟨c, hc⟩ := (Nat.modEq_iff_dvd' h).1 hst.symm
    have := shift_mod_mul ha hj hjn c ht (by rw [mul_comm, ← hc]; omega)
    rw [mul_comm, ← hc, Nat.add_sub_cancel' h] at this
    exact this

/-! ## 3. The half shift for `n = 2^m - 1` -/

/-- Two distinct numbers in `1..2q-1` congruent mod `q` differ by exactly `q`. -/
theorem eq_add_or_of_modEq {q x y : ℕ} (hx : x < 2 * q) (hy : y < 2 * q) (hxy : x ≠ y)
    (h : x ≡ y [MOD q]) : x = y + q ∨ y = x + q := by
  have hq : 0 < q := by omega
  have dx := Nat.div_add_mod x q
  have dy := Nat.div_add_mod y q
  have qx : x / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by linarith)
  have qy : y / q < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by linarith)
  unfold Nat.ModEq at h
  interval_cases hx' : x / q <;> interval_cases hy' : y / q <;> omega

/-- For `n = 2^m - 1`, `m ≥ 2`, `q = 2^(m-1)`: `a (t + q) = a t + q` or `a t = a (t + q) + q`, `1 ≤ t < q`. -/
theorem half_shift {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : IsGoodPerm (2 ^ m - 1) a) {t : ℕ}
    (ht : 1 ≤ t) (htq : t < 2 ^ (m - 1)) :
    a (t + 2 ^ (m - 1)) = a t + 2 ^ (m - 1) ∨ a t = a (t + 2 ^ (m - 1)) + 2 ^ (m - 1) := by
  have e : 2 ^ m = 2 * 2 ^ (m - 1) := by
    rw [← pow_succ']; congr 1; omega
  have h4 : 2 ≤ 2 ^ (m - 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsh := shift_mod ha (j := m - 1) (by omega) (by omega) ht (by omega)
  have r1 := mem_range ha (t := t) ht (by omega)
  have r2 := mem_range ha (t := t + 2 ^ (m - 1)) (by omega) (by omega)
  have hne : a (t + 2 ^ (m - 1)) ≠ a t := fun h => by
    have := inj ha (by omega) (by omega) ht (by omega) h
    omega
  exact eq_add_or_of_modEq (by omega) (by omega) hne hsh

/-! ## 3b. Residue classes: the 2-adic isometry for `n = 2^m - 1` -/

/-- At most `K` numbers in `1..n` (`n < K M`) lie in a given residue class mod `M`. -/
theorem card_class_le {n K M c : ℕ} (hM : 0 < M) (hn : n < K * M) :
    ((Icc 1 n).filter (fun v => v % M = c)).card ≤ K := by
  calc _ ≤ ((range K).image (fun i => c + i * M)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_Icc] at hv
        simp only [Finset.mem_image, Finset.mem_range]
        refine ⟨v / M, (Nat.div_lt_iff_lt_mul hM).2 (by omega), ?_⟩
        have := Nat.div_add_mod v M
        rw [hv.2] at this
        linarith [mul_comm (v / M) M]
    _ ≤ K := Finset.card_image_le.trans (by simp)

/-- At most `K - 1` numbers in `1..n` (`n < K M`) are multiples of `M`. -/
theorem card_class_zero_le {n K M : ℕ} (hM : 0 < M) (hn : n < K * M) :
    ((Icc 1 n).filter (fun v => v % M = 0)).card ≤ K - 1 := by
  calc _ ≤ ((range (K - 1)).image (fun i => (i + 1) * M)).card := by
        apply Finset.card_le_card
        intro v hv
        simp only [Finset.mem_filter, Finset.mem_Icc] at hv
        simp only [Finset.mem_image, Finset.mem_range]
        have hd := Nat.div_add_mod v M
        rw [hv.2, add_zero] at hd
        have h1 : 1 ≤ v / M := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hd; omega)
        have h2 := (Nat.div_lt_iff_lt_mul hM).2 (show v < K * M by omega)
        refine ⟨v / M - 1, by omega, ?_⟩
        rw [Nat.sub_add_cancel h1]
        linarith [mul_comm (v / M) M]
    _ ≤ K - 1 := Finset.card_image_le.trans (by simp)

/-- A set of positions whose values all lie in one class mod `M` is no larger than that class. -/
theorem card_le_class {n M c : ℕ} {a : ℕ → ℕ} (hb : Set.BijOn a (Set.Icc 1 n) (Set.Icc 1 n)) {X : Finset ℕ}
    (hX : ∀ x ∈ X, 1 ≤ x ∧ x ≤ n) (hc : ∀ x ∈ X, a x % M = c) :
    X.card ≤ ((Icc 1 n).filter (fun v => v % M = c)).card := by
  apply Finset.card_le_card_of_injOn a
  · intro x hx
    have r := bmem hb (hX x hx).1 (hX x hx).2
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 r, hc x hx⟩
  · intro x hx y hy hxy
    exact binj hb (hX x hx).1 (hX x hx).2 (hX y hy).1 (hX y hy).2 hxy

/-- The `K` positions `r, r + M, …, r + (K-1) M` (`1 ≤ r < M`) of the class of `r`, inside `1..KM-1`. -/
theorem class_positions {K M r : ℕ} (hr1 : 1 ≤ r) (hrM : r < M) :
    ((range K).image (fun i => r + i * M)).card = K ∧
    ∀ x ∈ (range K).image (fun i => r + i * M), 1 ≤ x ∧ x ≤ K * M - 1 ∧ x % M = r := by
  have hM : 0 < M := by omega
  constructor
  · rw [Finset.card_image_of_injective _ (fun i1 i2 h => by
      have : i1 * M = i2 * M := by simpa using h
      exact Nat.eq_of_mul_eq_mul_right hM this), Finset.card_range]
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have h1 : i * M ≤ (K - 1) * M := Nat.mul_le_mul_right _ (by omega)
    have h2 : (K - 1) * M = K * M - M := Nat.sub_one_mul K M
    have h3 : M ≤ K * M := Nat.le_mul_of_pos_left M (by omega)
    refine ⟨by omega, by omega, ?_⟩
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hrM]

/-- Arithmetic of the setting `n = 2^m - 1`, `M = 2^j`, `1 ≤ j < m`. -/
theorem setting {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) :
    2 ^ (m - j) * 2 ^ j = 2 ^ m ∧ 2 ≤ 2 ^ j ∧ 2 ≤ 2 ^ (m - j) ∧ 2 ^ j < 2 ^ m - 1 := by
  have e : 2 ^ (m - j) * 2 ^ j = 2 ^ m := by rw [← pow_add, Nat.sub_add_cancel hjm.le]
  have h1 : 2 ≤ 2 ^ j := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
  have h2 : 2 ≤ 2 ^ (m - j) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (m - j) := Nat.pow_le_pow_right (by norm_num) (by omega)
  refine ⟨e, h1, h2, ?_⟩
  have : 2 * 2 ^ j ≤ 2 ^ (m - j) * 2 ^ j := Nat.mul_le_mul_right _ h2
  omega

/-- A good permutation of `1..2^m-1` satisfies the isometry hypothesis. -/
theorem isIso_of_good {m : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm (2 ^ m - 1) a) : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) :=
  ⟨ha.1, fun _ hj hjm _ _ hs1 hs2 ht1 ht2 hst =>
    modEq_of_modEq ha hj (setting hj hjm).2.2.2 hs1 hs2 ht1 ht2 hst⟩

/-- For `n = 2^m - 1`, `1 ≤ j < m`: `2^j ∣ a t` forces `2^j ∣ t` (as residues: `a t % 2^j = 0 → t % 2^j = 0`). -/
theorem iso_zero {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]))
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ m - 1) (h0 : a t % 2 ^ j = 0) : t % 2 ^ j = 0 := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting hj hjm
  by_contra hr
  have hrM : t % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by omega)
  obtain ⟨hcard, hmem⟩ := class_positions (K := 2 ^ (m - j)) (by omega : 1 ≤ t % 2 ^ j) hrM
  have hle := card_le_class (M := 2 ^ j) (c := 0) ha.1
    (X := (range (2 ^ (m - j))).image (fun i => t % 2 ^ j + i * 2 ^ j))
    (fun x hx => by have := hmem x hx; rw [e] at this; exact ⟨this.1, this.2.1⟩)
    (fun x hx => by
      have hx' := hmem x hx
      rw [e] at hx'
      have := ha.2 j hj hjm _ _ hx'.1 hx'.2.1 ht1 ht2 (by unfold Nat.ModEq; rw [hx'.2.2])
      unfold Nat.ModEq at this
      rw [this, h0])
  have hz := card_class_zero_le (n := 2 ^ m - 1) (K := 2 ^ (m - j)) (M := 2 ^ j) (by omega) (by omega)
  omega

/-- For `n = 2^m - 1`, `1 ≤ j < m`: `2^j ∣ t` forces `2^j ∣ a t`. -/
theorem iso_zero' {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]))
    {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ m - 1) (h0 : t % 2 ^ j = 0) : a t % 2 ^ j = 0 := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting hj hjm
  obtain ⟨t', ht'1, ht'2, ht'⟩ := bsurj ha.1 (v := 2 ^ j) (by omega) (by omega)
  have h1 : a t' % 2 ^ j = 0 := by rw [ht', Nat.mod_self]
  have h2 := iso_zero hj hjm ha ht'1 ht'2 h1
  have := ha.2 j hj hjm _ _ ht1 ht2 ht'1 ht'2 (by unfold Nat.ModEq; rw [h0, h2])
  unfold Nat.ModEq at this
  rw [this, h1]

/-- The 2-adic isometry, for `n = 2^m - 1`, `1 ≤ j < m`: `a s ≡ a t (mod 2^j) ↔ s ≡ t (mod 2^j)`. -/
theorem iso_iff {m j : ℕ} (hj : 1 ≤ j) (hjm : j < m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]))
    {s t : ℕ} (hs1 : 1 ≤ s) (hs2 : s ≤ 2 ^ m - 1) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ m - 1) :
    a s ≡ a t [MOD 2 ^ j] ↔ s ≡ t [MOD 2 ^ j] := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting hj hjm
  refine ⟨fun h => ?_, ha.2 j hj hjm _ _ hs1 hs2 ht1 ht2⟩
  unfold Nat.ModEq at h ⊢
  by_contra hne
  -- a zero class on either side is handled by `iso_zero`, `iso_zero'`
  by_cases hs0 : s % 2 ^ j = 0
  · exact hne (by rw [hs0, iso_zero hj hjm ha ht1 ht2 (by rw [← h, iso_zero' hj hjm ha hs1 hs2 hs0])])
  by_cases ht0 : t % 2 ^ j = 0
  · exact hne (by rw [ht0, iso_zero hj hjm ha hs1 hs2 (by rw [h, iso_zero' hj hjm ha ht1 ht2 ht0])])
  have hsM : s % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by omega)
  have htM : t % 2 ^ j < 2 ^ j := Nat.mod_lt _ (by omega)
  obtain ⟨hc1, hm1⟩ := class_positions (K := 2 ^ (m - j)) (by omega : 1 ≤ s % 2 ^ j) hsM
  obtain ⟨hc2, hm2⟩ := class_positions (K := 2 ^ (m - j)) (by omega : 1 ≤ t % 2 ^ j) htM
  set X1 := (range (2 ^ (m - j))).image (fun i => s % 2 ^ j + i * 2 ^ j)
  set X2 := (range (2 ^ (m - j))).image (fun i => t % 2 ^ j + i * 2 ^ j)
  have hdisj : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    have := (hm1 x hx1).2.2
    rw [(hm2 x hx2).2.2] at this
    exact hne this.symm
  have hcl : ∀ x ∈ X1 ∪ X2, 1 ≤ x ∧ x ≤ 2 ^ m - 1 ∧ a x % 2 ^ j = a s % 2 ^ j := by
    intro x hx
    rcases Finset.mem_union.1 hx with hx | hx
    · have hx' := hm1 x hx
      rw [e] at hx'
      refine ⟨hx'.1, hx'.2.1, ?_⟩
      exact ha.2 j hj hjm _ _ hx'.1 hx'.2.1 hs1 hs2 (by unfold Nat.ModEq; rw [hx'.2.2])
    · have hx' := hm2 x hx
      rw [e] at hx'
      refine ⟨hx'.1, hx'.2.1, ?_⟩
      rw [h]
      exact ha.2 j hj hjm _ _ hx'.1 hx'.2.1 ht1 ht2 (by unfold Nat.ModEq; rw [hx'.2.2])
  have hle := card_le_class (M := 2 ^ j) (c := a s % 2 ^ j) ha.1 (X := X1 ∪ X2)
    (fun x hx => ⟨(hcl x hx).1, (hcl x hx).2.1⟩) (fun x hx => (hcl x hx).2.2)
  rw [Finset.card_union_of_disjoint hdisj, hc1, hc2] at hle
  have hz := card_class_le (n := 2 ^ m - 1) (K := 2 ^ (m - j)) (M := 2 ^ j) (c := a s % 2 ^ j)
    (by omega) (by omega)
  omega

/-- For `n = 2^m - 1`, `m ≥ 2`, the middle entry is fixed: `a (2^(m-1)) = 2^(m-1)`. -/
theorem a_half {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) :
    a (2 ^ (m - 1)) = 2 ^ (m - 1) := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting (m := m) (j := m - 1) (by omega) (by omega)
  rw [show m - (m - 1) = 1 by omega, pow_one] at e
  have h0 := iso_zero' (m := m) (j := m - 1) (by omega) (by omega) ha (t := 2 ^ (m - 1)) (by omega)
    (by omega) (Nat.mod_self _)
  have r := bmem ha.1 (t := 2 ^ (m - 1)) (by omega) (by omega)
  have hd := Nat.div_add_mod (a (2 ^ (m - 1))) (2 ^ (m - 1))
  rw [h0, add_zero] at hd
  have hq : a (2 ^ (m - 1)) / 2 ^ (m - 1) < 2 :=
    (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  interval_cases hc : a (2 ^ (m - 1)) / 2 ^ (m - 1) <;> omega

/-- 2-adic valuations agree, for `n = 2^m - 1`, `m ≥ 2`: `2^j ∣ a t ↔ 2^j ∣ t` for every `j`. -/
theorem pow_dvd_iff {m : ℕ} {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ m - 1) (j : ℕ) : 2 ^ j ∣ a t ↔ 2 ^ j ∣ t := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rcases lt_or_ge j m with hjm | hjm
  · rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero]
    exact ⟨iso_zero hj hjm ha ht1 ht2, iso_zero' hj hjm ha ht1 ht2⟩
  · have hp : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hjm
    have r := bmem ha.1 ht1 ht2
    constructor <;> intro h <;> exfalso
    · have := Nat.le_of_dvd (by omega) h; omega
    · have := Nat.le_of_dvd (by omega) h; omega

/-- 2-adic valuations agree: `v₂ (a t) = v₂ t` for `n = 2^m - 1`, `m ≥ 2`, `1 ≤ t ≤ n`. -/
theorem padicValNat_eq {m : ℕ} {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) {t : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ m - 1) : padicValNat 2 (a t) = padicValNat 2 t := by
  have r := bmem ha.1 ht1 ht2
  have key : ∀ j, j ≤ padicValNat 2 (a t) ↔ j ≤ padicValNat 2 t := fun j => by
    rw [← padicValNat_dvd_iff_le (by omega), ← padicValNat_dvd_iff_le (by omega)]
    exact pow_dvd_iff ha ht1 ht2 j
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

/-! ## 3c. Top-bit decomposition (rigidity Lemma 1), paired blocks (Lemma 3 / P), first half (Lemma 4) -/

/-- Top-bit decomposition (`m ≥ 2`, `q = 2^(m-1)`, `1 ≤ t < q`): `a t mod q ≠ 0`, `a (t+q) ≡ a t (mod q)`, and
exactly one of `a t`, `a (t+q)` is `≥ q` (`a t / q + a (t+q) / q = 1`, `a t / q ≤ 1`). -/
theorem top_bit {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) {t : ℕ} (ht1 : 1 ≤ t)
    (htq : t < 2 ^ (m - 1)) :
    1 ≤ a t % 2 ^ (m - 1) ∧ a (t + 2 ^ (m - 1)) % 2 ^ (m - 1) = a t % 2 ^ (m - 1) ∧
    a t / 2 ^ (m - 1) + a (t + 2 ^ (m - 1)) / 2 ^ (m - 1) = 1 ∧ a t / 2 ^ (m - 1) ≤ 1 := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting (m := m) (j := m - 1) (by omega) (by omega)
  rw [show m - (m - 1) = 1 by omega, pow_one] at e
  have r1 := bmem ha.1 (t := t) ht1 (by omega)
  have r2 := bmem ha.1 (t := t + 2 ^ (m - 1)) (by omega) (by omega)
  have hc : a (t + 2 ^ (m - 1)) ≡ a t [MOD 2 ^ (m - 1)] :=
    ha.2 (m - 1) (by omega) (by omega) _ _ (by omega) (by omega) ht1 (by omega)
      (by unfold Nat.ModEq; simp)
  have hne : a (t + 2 ^ (m - 1)) ≠ a t := fun h => by
    have := binj ha.1 (by omega) (by omega) ht1 (by omega) h
    omega
  have h0 : a t % 2 ^ (m - 1) ≠ 0 := fun h => by
    have := iso_zero (m := m) (j := m - 1) (by omega) (by omega) ha ht1 (by omega) h
    rw [Nat.mod_eq_of_lt htq] at this
    omega
  have hq : 0 < 2 ^ (m - 1) := by omega
  have d1 := Nat.div_add_mod (a t) (2 ^ (m - 1))
  have d2 := Nat.div_add_mod (a (t + 2 ^ (m - 1))) (2 ^ (m - 1))
  have q1 : a t / 2 ^ (m - 1) < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  have q2 : a (t + 2 ^ (m - 1)) / 2 ^ (m - 1) < 2 := (Nat.div_lt_iff_lt_mul hq).2 (by omega)
  unfold Nat.ModEq at hc
  refine ⟨by omega, hc, ?_, by omega⟩
  interval_cases h1 : a t / 2 ^ (m - 1) <;> interval_cases h2 : a (t + 2 ^ (m - 1)) / 2 ^ (m - 1) <;> omega

/-- The low part `a mod 2^(m-1)` is an isometry at level `m - 1` (`m ≥ 2`). -/
theorem isIso_bar {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) :
    (Set.BijOn (fun t => a t % 2 ^ (m - 1)) (Set.Icc 1 (2 ^ (m - 1) - 1)) (Set.Icc 1 (2 ^ (m - 1) - 1)) ∧
      ∀ j, 1 ≤ j → j < (m - 1) → ∀ s t, 1 ≤ s → s ≤ 2 ^ (m - 1) - 1 → 1 ≤ t → t ≤ 2 ^ (m - 1) - 1 →
        s ≡ t [MOD 2 ^ j] → a s % 2 ^ (m - 1) ≡ a t % 2 ^ (m - 1) [MOD 2 ^ j]) := by
  obtain ⟨e, hM2, hK2, hjn⟩ := setting (m := m) (j := m - 1) (by omega) (by omega)
  rw [show m - (m - 1) = 1 by omega, pow_one] at e
  have hq : 0 < 2 ^ (m - 1) := by omega
  refine ⟨⟨fun t ht => ?_, fun s hs t ht h => ?_, fun v hv => ?_⟩,
    fun j hj hjm s t hs1 hs2 ht1 ht2 hst => ?_⟩
  · simp only [Set.mem_Icc] at ht ⊢
    have := (top_bit hm ha ht.1 (by omega)).1
    have := Nat.mod_lt (a t) hq
    omega
  · simp only [Set.mem_Icc] at hs ht
    have h' : a s ≡ a t [MOD 2 ^ (m - 1)] := h
    have := (iso_iff (m := m) (j := m - 1) (by omega) (by omega) ha hs.1 (by omega) ht.1 (by omega)).1 h'
    unfold Nat.ModEq at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  · simp only [Set.mem_Icc] at hv
    obtain ⟨t, ht1, ht2, htv⟩ := bsurj ha.1 (v := v) hv.1 (by omega)
    have htq : t ≠ 2 ^ (m - 1) := fun h => by
      rw [h, a_half hm ha] at htv
      omega
    rcases lt_or_gt_of_ne htq with h | h
    · refine ⟨t, ⟨ht1, by omega⟩, ?_⟩
      show a t % 2 ^ (m - 1) = v
      rw [htv]
      exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨t - 2 ^ (m - 1), ⟨by omega, by omega⟩, ?_⟩
      show a (t - 2 ^ (m - 1)) % 2 ^ (m - 1) = v
      have := (top_bit hm ha (t := t - 2 ^ (m - 1)) (by omega) (by omega)).2.1
      rw [Nat.sub_add_cancel h.le, htv, Nat.mod_eq_of_lt (show v < 2 ^ (m - 1) by omega)] at this
      exact this.symm
  · have hdvd : 2 ^ j ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    have := ha.2 j hj (by omega) s t hs1 (by omega) ht1 (by omega) hst
    unfold Nat.ModEq at this ⊢
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.mod_mod_of_dvd _ hdvd]
    exact this

/-- Paired blocks: for a block `s..e` inside `1..q-1` (`q = 2^(m-1)`), with `abar = a mod q`, `eps = a / q`:
`Σ a = Σ abar + q Σ eps` on the block, and `Σ a + q Σ eps = Σ abar + q L` on the block shifted by `q`. -/
theorem paired_sums {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) {s e : ℕ} (hs : 1 ≤ s)
    (he : e < 2 ^ (m - 1)) :
    ∑ t ∈ Icc s e, a t =
        ∑ t ∈ Icc s e, a t % 2 ^ (m - 1) + 2 ^ (m - 1) * ∑ t ∈ Icc s e, a t / 2 ^ (m - 1) ∧
    ∑ t ∈ Icc (s + 2 ^ (m - 1)) (e + 2 ^ (m - 1)), a t + 2 ^ (m - 1) * ∑ t ∈ Icc s e, a t / 2 ^ (m - 1) =
      ∑ t ∈ Icc s e, a t % 2 ^ (m - 1) + 2 ^ (m - 1) * (e + 1 - s) := by
  constructor
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun t _ => (Nat.mod_add_div _ _).symm)
  · rw [sum_Icc_shift a s e (2 ^ (m - 1)), Finset.mul_sum, ← Finset.sum_add_distrib]
    have key : ∀ t ∈ Icc s e, a (t + 2 ^ (m - 1)) + 2 ^ (m - 1) * (a t / 2 ^ (m - 1)) =
        a t % 2 ^ (m - 1) + 2 ^ (m - 1) := by
      intro t ht
      rw [Finset.mem_Icc] at ht
      obtain ⟨_, h2, h3, _⟩ := top_bit hm ha (t := t) (by omega) (by omega)
      have hq4 := Nat.mod_add_div (a (t + 2 ^ (m - 1))) (2 ^ (m - 1))
      rw [h2] at hq4
      generalize a t / 2 ^ (m - 1) = E at h3 ⊢
      generalize a (t + 2 ^ (m - 1)) / 2 ^ (m - 1) = E' at h3 hq4
      rcases (by omega : E = 0 ∨ E = 1) with h | h
      · subst h
        rw [show E' = 1 by omega] at hq4
        omega
      · subst h
        rw [show E' = 0 by omega] at hq4
        omega
    rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    ring

/-- The first half `1..q-1` (rigidity Lemma 4): its sum is `2^(m-2) (q - 1) + q E0`, `E0 = Σ eps`. -/
theorem sum_first_half {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) :
    ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t =
      2 ^ (m - 2) * (2 ^ (m - 1) - 1) + 2 ^ (m - 1) * ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) := by
  have hq : 2 ^ (m - 1) = 2 * 2 ^ (m - 2) := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; ring
  have hpos : 1 ≤ 2 ^ (m - 1) := Nat.one_le_two_pow
  have h1 := (paired_sums hm ha (s := 1) (e := 2 ^ (m - 1) - 1) le_rfl (by omega)).1
  have h2 : ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t % 2 ^ (m - 1) = ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), t :=
    sum_bij_eq_sum_id (isIso_bar hm ha).1
  have h3 := two_mul_sum_Icc_id (2 ^ (m - 1) - 1)
  rw [Nat.sub_add_cancel hpos] at h3
  have h4 : ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), t = 2 ^ (m - 2) * (2 ^ (m - 1) - 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 by norm_num)
    rw [h3, hq]
    ring
  rw [h1, h2, h4]

/-- Rigidity Lemma 4: if the block `1..q-1` (`m ≥ 3`) is good, then `1 ≤ E0 ≤ q - 2`. -/
theorem E0_bounds {m : ℕ} (hm : 3 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]))
    (hB : ¬ (2 ^ (m - 1) - 1) ∣ ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t) :
    1 ≤ ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) ∧
      ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) ≤ 2 ^ (m - 1) - 2 := by
  have h := sum_first_half (by omega) ha
  have hle : ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) ≤ 2 ^ (m - 1) - 1 := by
    calc _ ≤ ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), 1 := Finset.sum_le_sum (fun t ht => by
            rw [Finset.mem_Icc] at ht
            exact (top_bit (by omega) ha (t := t) ht.1 (by omega)).2.2.2)
      _ = 2 ^ (m - 1) - 1 := by simp
  rw [h] at hB
  constructor
  · by_contra h0
    rw [show ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) = 0 by omega, mul_zero, add_zero] at hB
    exact hB (dvd_mul_left _ _)
  · by_contra h0
    rw [show ∑ t ∈ Icc 1 (2 ^ (m - 1) - 1), a t / 2 ^ (m - 1) = 2 ^ (m - 1) - 1 by omega] at hB
    exact hB (Dvd.dvd.add (dvd_mul_left _ _) (dvd_mul_left _ _))

/-! ## 5. Symmetries: reversal and complement -/

/-- Reflecting the index of a block sum: `Σ_{i=s}^{e} a (n+1-i) = Σ_{i=n+1-e}^{n+1-s} a i`. -/
theorem sum_Icc_reflect (a : ℕ → ℕ) {n s e : ℕ} (hs : 1 ≤ s) (hse : s ≤ e) (he : e ≤ n) :
    ∑ i ∈ Icc s e, a (n + 1 - i) = ∑ i ∈ Icc (n + 1 - e) (n + 1 - s), a i := by
  apply Finset.sum_nbij' (fun i => n + 1 - i) (fun i => n + 1 - i)
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
  · intro i _; rfl

/-- The reflection `t ↦ n + 1 - t` is a bijection of `1..n`. -/
theorem reflect_bijOn (n : ℕ) : Set.BijOn (fun t => n + 1 - t) (Set.Icc 1 n) (Set.Icc 1 n) := by
  refine ⟨fun t ht => ?_, fun s hs t ht h => ?_, fun v hv => ⟨n + 1 - v, ?_, ?_⟩⟩
  · simp only [Set.mem_Icc] at ht ⊢; omega
  · have h' : n + 1 - s = n + 1 - t := h
    simp only [Set.mem_Icc] at hs ht; omega
  · simp only [Set.mem_Icc] at hv ⊢; omega
  · show n + 1 - (n + 1 - v) = v
    simp only [Set.mem_Icc] at hv; omega

/-- Reversal symmetry: `t ↦ a (n + 1 - t)` is good if `a` is. -/
theorem rev_good {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) : IsGoodPerm n (fun t => a (n + 1 - t)) := by
  refine ⟨ha.1.comp (reflect_bijOn n), fun s e hs hse hen hL hLn => ?_⟩
  show ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, a (n + 1 - i)
  rw [sum_Icc_reflect a hs hse hen]
  have := ha.2 (n + 1 - e) (n + 1 - s) (by omega) (by omega) (by omega) (by omega) (by omega)
  rwa [show n + 1 - s - (n + 1 - e) + 1 = e - s + 1 by omega] at this

/-- Complement symmetry: `t ↦ n + 1 - a t` is good if `a` is. -/
theorem compl_good {n : ℕ} {a : ℕ → ℕ} (ha : IsGoodPerm n a) : IsGoodPerm n (fun t => n + 1 - a t) := by
  refine ⟨(reflect_bijOn n).comp ha.1, fun s e hs hse hen hL hLn hd => ?_⟩
  have hd' : e - s + 1 ∣ ∑ i ∈ Icc s e, (n + 1 - a i) := hd
  apply ha.2 s e hs hse hen hL hLn
  have hle : ∀ i ∈ Icc s e, a i ≤ n + 1 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have := mem_range ha (t := i) (by omega) (by omega)
    omega
  have hsum : ∑ i ∈ Icc s e, (n + 1 - a i) + ∑ i ∈ Icc s e, a i = (e - s + 1) * (n + 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hle i hi)),
      Finset.sum_const, Nat.card_Icc, smul_eq_mul, show e + 1 - s = e - s + 1 by omega]
  exact (Nat.dvd_add_right hd').1 (by rw [hsum]; exact dvd_mul_right _ _)

/-! ## 6. The structured maps `±t ± 2[t odd]` fail when `2^m - 1` is composite -/

/-- `a + b n ≡ a (mod n)` over ℤ. -/
theorem add_mul_modEq_self' {a b n : ℤ} : a + b * n ≡ a [ZMOD n] := by
  unfold Int.ModEq; simp

/-- Two integers in `1..N-1` congruent mod `N` are equal. -/
theorem eq_of_modEq_of_range {N x y : ℤ} (hx1 : 1 ≤ x) (hx2 : x ≤ N - 1) (hy1 : 1 ≤ y)
    (hy2 : y ≤ N - 1) (h : x ≡ y [ZMOD N]) : x = y := by
  have hd : N ∣ y - x := Int.ModEq.dvd h
  have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- `Σ_{t=s}^{s+2u-1} (t + 2 [t odd]) = u (2s + 2u + 1)` for odd `s`. -/
theorem sum_sigma2 (s u : ℕ) (hs : s % 2 = 1) :
    ∑ t ∈ Icc s (s + 2 * u - 1), (t + 2 * (t % 2)) = u * (2 * s + 2 * u + 1) := by
  induction u with
  | zero => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ u ih =>
    have e : s + 2 * (u + 1) - 1 = (s + 2 * u - 1 + 1) + 1 := by omega
    rw [e, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    have e1 : s + 2 * u - 1 + 1 = s + 2 * u := by omega
    have e2 : (s + 2 * u) % 2 = 1 := by omega
    have e3 : (s + 2 * u + 1) % 2 = 0 := by omega
    rw [e1, e2, e3]
    ring

/-- The map `a ≡ t + 2 [t odd] (mod 2^m)` is not good when `d ∣ 2^m - 1`, `2 ≤ d < 2^m - 1`: the final block
of length `d` has sum divisible by `d`. -/
theorem sigma2_fails {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : IsGoodPerm (2 ^ m - 1) a)
    (h : ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (a t : ℤ) ≡ t + 2 * ((t % 2 : ℕ) : ℤ) [ZMOD 2 ^ m])
    {d : ℕ} (hd : d ∣ 2 ^ m - 1) (hd2 : 2 ≤ d) (hdn : d < 2 ^ m - 1) : False := by
  obtain ⟨q, hq⟩ : ∃ q, 2 ^ m = 2 * q := ⟨2 ^ (m - 1), by rw [← pow_succ']; congr 1; omega⟩
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have hN : ((2 : ℤ) ^ m) = ((2 ^ m : ℕ) : ℤ) := by norm_num
  rw [hN] at h
  obtain ⟨k, hk⟩ := hd
  have hdodd : d % 2 = 1 := by
    rcases Nat.even_or_odd d with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      have : 2 ^ m - 1 = 2 * (r * k) := by rw [hk, hr]; ring
      omega
    · omega
  generalize 2 ^ m = N at *
  -- the values of `a` on `1..N-1`
  have hval : ∀ t, 1 ≤ t → t < N - 1 → a t = t + 2 * (t % 2) := by
    intro t ht1 ht2
    have r := mem_range ha ht1 (by omega)
    have := eq_of_modEq_of_range (N := (N : ℤ)) (x := (a t : ℤ)) (y := ((t + 2 * (t % 2) : ℕ) : ℤ))
      (by have := r.1; omega) (by have := r.2; omega) (by omega)
      (by omega) (by have := h t ht1 (by omega); push_cast at this ⊢; exact this)
    exact_mod_cast this
  have hlast : a (N - 1) = 1 := by
    have r := mem_range ha (t := N - 1) (by omega) le_rfl
    have h1 := h (N - 1) (by omega) le_rfl
    rw [show (N - 1) % 2 = 1 by omega,
      show ((N - 1 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ) = 1 + 1 * (N : ℤ) by omega] at h1
    have := eq_of_modEq_of_range (N := (N : ℤ)) (x := (a (N - 1) : ℤ)) (y := 1)
      (by have := r.1; omega) (by have := r.2; omega) le_rfl (by omega)
      (h1.trans add_mul_modEq_self')
    exact_mod_cast this
  -- the final block of length `d`
  obtain ⟨u, rfl⟩ : ∃ u, d = 2 * u + 1 := ⟨d / 2, by omega⟩
  have hblock := not_dvd_block ha (s := N - (2 * u + 1)) (L := 2 * u + 1) (by omega) (by omega)
    hd2 (by omega)
  apply hblock
  rw [show N - (2 * u + 1) + (2 * u + 1) - 1 = (N - (2 * u + 1) + 2 * u - 1) + 1 by omega,
    sum_Icc_last a (by omega), show N - (2 * u + 1) + 2 * u - 1 + 1 = N - 1 by omega, hlast]
  have hcongr : ∑ t ∈ Icc (N - (2 * u + 1)) (N - (2 * u + 1) + 2 * u - 1), a t =
      ∑ t ∈ Icc (N - (2 * u + 1)) (N - (2 * u + 1) + 2 * u - 1), (t + 2 * (t % 2)) :=
    Finset.sum_congr rfl (fun t ht => by
      rw [Finset.mem_Icc] at ht
      exact hval t (by omega) (by omega))
  rw [hcongr, sum_sigma2 _ _ (by omega)]
  -- `u (2 (N - d) + 2u + 1) + 1 = d (2uk' + u + 1)` using `N - 1 = d (k' + 1)`
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · rw [h0, mul_zero] at hk; omega
    · exact ⟨k - 1, by omega⟩
  have hk2 : N = (2 * u + 1) * (k' + 1) + 1 := by omega
  have e1 : N - (2 * u + 1) = (2 * u + 1) * k' + 1 := Nat.sub_eq_of_eq_add (by rw [hk2]; ring)
  refine ⟨2 * u * k' + u + 1, ?_⟩
  rw [e1]
  ring

/-- The four structured maps `a ≡ e₁ t + 2 e₂ [t odd] (mod 2^m)`, `e₁, e₂ = ±1`, are not good when `2^m - 1` is
composite (`m ≥ 2`). -/
theorem structured_not_good {m : ℕ} (hm : 2 ≤ m) (hn : ¬ (2 ^ m - 1).Prime) {a : ℕ → ℕ}
    (ha : IsGoodPerm (2 ^ m - 1) a) (e1 e2 : ℤ) (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1)
    (h : ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) :
    False := by
  have h4 : 4 ≤ 2 ^ m := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  obtain ⟨d, hd, hd2, hdn⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hn
  have hpow : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel Nat.one_le_two_pow
  -- `e₂ = 1`: `e₁ = 1` is `sigma2_fails`; `e₁ = -1` is its reversal
  have step1 : ∀ b : ℕ → ℕ, IsGoodPerm (2 ^ m - 1) b → ∀ f1 : ℤ, (f1 = 1 ∨ f1 = -1) →
      (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (b t : ℤ) ≡ f1 * t + 2 * ((t % 2 : ℕ) : ℤ) [ZMOD 2 ^ m]) → False := by
    intro b hb f1 hf1 hbt
    rcases hf1 with rfl | rfl
    · exact sigma2_fails hm hb (fun t h1 h2 => by have := hbt t h1 h2; rwa [one_mul] at this) hd hd2 hdn
    · refine sigma2_fails hm (rev_good hb) (fun t h1 h2 => ?_) hd hd2 hdn
      show ((b (2 ^ m - 1 + 1 - t) : ℕ) : ℤ) ≡ _ [ZMOD 2 ^ m]
      have := hbt (2 ^ m - 1 + 1 - t) (by omega) (by omega)
      have hpar : (2 ^ m - 1 + 1 - t) % 2 = t % 2 := by
        obtain ⟨q, hq⟩ : ∃ q, 2 ^ m = 2 * q := ⟨2 ^ (m - 1), by rw [← pow_succ']; congr 1; omega⟩
        omega
      rw [hpar] at this
      refine this.trans ?_
      have hc : ((2 ^ m - 1 + 1 - t : ℕ) : ℤ) = 2 ^ m - t := by
        rw [hpow, Nat.cast_sub (by omega)]; norm_num
      rw [hc]
      have : (-1 : ℤ) * (2 ^ m - t) + 2 * ((t % 2 : ℕ) : ℤ) =
          (t + 2 * ((t % 2 : ℕ) : ℤ)) + (-1) * 2 ^ m := by ring
      rw [this]
      exact add_mul_modEq_self'
  rcases he2 with rfl | rfl
  · exact step1 a ha e1 he1 (fun t h1 h2 => by have := h t h1 h2; rwa [one_mul] at this)
  · refine step1 _ (compl_good ha) (-e1) (by rcases he1 with rfl | rfl <;> simp) (fun t h1 h2 => ?_)
    have r := mem_range ha h1 h2
    have hc : ((2 ^ m - 1 + 1 - a t : ℕ) : ℤ) = 2 ^ m - a t := by
      rw [hpow, Nat.cast_sub (by omega)]; norm_num
    show ((2 ^ m - 1 + 1 - a t : ℕ) : ℤ) ≡ _ [ZMOD 2 ^ m]
    rw [hc]
    have h' := (h t h1 h2).neg
    have : -(e1 * t + -1 * (2 * ((t % 2 : ℕ) : ℤ))) = -e1 * t + 2 * ((t % 2 : ℕ) : ℤ) := by ring
    rw [this] at h'
    refine Int.ModEq.trans ?_ h'
    have : (2 : ℤ) ^ m - a t = -(a t : ℤ) + 1 * 2 ^ m := by ring
    rw [this]
    exact add_mul_modEq_self'

/-! ## 7. Assembly: rigidity implies the target -/

/-- The target `H3` (stated with `mersenne`) follows from rigidity: every good permutation of `1..2^m-1`
(`m ≥ 5`, `2^m - 1` composite) is `≡ ±t ± 2[t odd] (mod 2^m)`. -/
theorem H3_of_rigid
    (hrig : ∀ m : ℕ, 5 ≤ m → ¬ (2 ^ m - 1).Prime → ∀ a : ℕ → ℕ, IsGoodPerm (2 ^ m - 1) a →
      ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
        ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) :
    ∀ m : ℕ, 5 ≤ m → ¬ (mersenne m).Prime → ¬ ∃ a : ℕ → ℕ, IsGoodPerm (mersenne m) a := by
  rintro m hm hp ⟨a, ha⟩
  obtain ⟨e1, e2, he1, he2, h⟩ := hrig m hm hp a ha
  exact structured_not_good (by omega) hp ha e1 e2 he1 he2 h


/-! ## 8. One-layer lifting (rigidity Lemma 8 = divisor Theorem 1), case `t + 2[t odd]` -/

/-- A three-term block sum, with chosen names for the positions. -/
theorem sum_Icc_three' (f : ℕ → ℕ) {s e x y z : ℕ} (hx : x = s) (hy : y = s + 1) (hz : z = s + 2)
    (he : e = s + 2) : ∑ i ∈ Icc s e, f i = f x + f y + f z := by
  rw [he, hx, hy, hz, show s + 2 = s + 1 + 1 by rfl, sum_Icc_last f (by omega),
    sum_Icc_last f (by omega), Finset.Icc_self, Finset.sum_singleton]

/-- A four-term block sum, with chosen names for the positions. -/
theorem sum_Icc_four' (f : ℕ → ℕ) {s e w x y z : ℕ} (hw : w = s) (hx : x = s + 1) (hy : y = s + 2)
    (hz : z = s + 3) (he : e = s + 3) : ∑ i ∈ Icc s e, f i = f w + f x + f y + f z := by
  rw [he, hw, hx, hy, hz, show s + 3 = s + 1 + 1 + 1 by rfl, show s + 2 = s + 1 + 1 by rfl,
    sum_Icc_last f (by omega), sum_Icc_last f (by omega), sum_Icc_last f (by omega),
    Finset.Icc_self, Finset.sum_singleton]

/-- One-layer lifting, case `σ = t + 2[t odd]`: an isometry at level `m ≥ 4` whose interior blocks
(`2 ≤ s`, `e ≤ n - 1`) of lengths `3`, `q - 1`, `q + 1` are good and with `a ≡ t + 2[t odd] (mod q)` on `1..q-1`
is `≡ t + 2[t odd] (mod 2^m)` on `1..n` (`q = 2^(m-1)`, `n = 2^m - 1`). -/
theorem lift_sigma2 {m : ℕ} (hm : 4 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]))
    (hB : ∀ s L, 2 ≤ s → s + L ≤ 2 ^ m - 1 → (L = 3 ∨ L = 2 ^ (m - 1) - 1 ∨ L = 2 ^ (m - 1) + 1) →
      ¬ L ∣ ∑ i ∈ Icc s (s + L - 1), a i)
    (hσ : ∀ t, 1 ≤ t → t < 2 ^ (m - 1) → a t ≡ t + 2 * (t % 2) [MOD 2 ^ (m - 1)]) :
    ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → a t ≡ t + 2 * (t % 2) [MOD 2 ^ m] := by
  have hm1 : 2 ^ m = 2 * 2 ^ (m - 1) := by rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ m)]
  have hq8 : 8 ≤ 2 ^ (m - 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq3 : 2 ^ (m - 1) % 3 = 1 ∨ 2 ^ (m - 1) % 3 = 2 := by
    have : 2 ^ (m - 1) % 3 ≠ 0 := fun h => by
      have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three (Nat.dvd_of_mod_eq_zero h)
      omega
    omega
  have hhalf : a (2 ^ (m - 1)) = 2 ^ (m - 1) := a_half (by omega) ha
  have hqeven : 2 ^ (m - 1) % 2 = 0 := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; simp
  have htop0 : ∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      (a t = a t % 2 ^ (m - 1) ∧ a (t + 2 ^ (m - 1)) = a t % 2 ^ (m - 1) + 2 ^ (m - 1)) ∨
      (a t = a t % 2 ^ (m - 1) + 2 ^ (m - 1) ∧ a (t + 2 ^ (m - 1)) = a t % 2 ^ (m - 1)) := by
    intro t ht1 ht2
    obtain ⟨_, h2, h3, _⟩ := top_bit (by omega) ha ht1 ht2
    have d1 := Nat.mod_add_div (a t) (2 ^ (m - 1))
    have d2 := Nat.mod_add_div (a (t + 2 ^ (m - 1))) (2 ^ (m - 1))
    rw [h2] at d2
    generalize a t / 2 ^ (m - 1) = E at h3 d1
    generalize a (t + 2 ^ (m - 1)) / 2 ^ (m - 1) = E' at h3 d2
    rcases (by omega : E = 0 ∨ E = 1) with h | h
    · subst h
      rw [show E' = 1 by omega] at d2
      left; constructor <;> omega
    · subst h
      rw [show E' = 0 by omega] at d2
      right; constructor <;> omega
  have hbar : ∀ t, 1 ≤ t → t ≤ 2 ^ (m - 1) - 2 → a t % 2 ^ (m - 1) = t + 2 * (t % 2) := by
    intro t ht1 ht2
    have := hσ t ht1 (by omega)
    unfold Nat.ModEq at this
    rw [this, Nat.mod_eq_of_lt (by omega)]
  have hbarL : a (2 ^ (m - 1) - 1) % 2 ^ (m - 1) = 1 := by
    have := hσ (2 ^ (m - 1) - 1) (by omega) (by omega)
    unfold Nat.ModEq at this
    rw [this, show 2 ^ (m - 1) - 1 + 2 * ((2 ^ (m - 1) - 1) % 2) = 1 + 2 ^ (m - 1) by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have htop : ∀ t, 1 ≤ t → t ≤ 2 ^ (m - 1) - 2 →
      (a t = t + 2 * (t % 2) ∧ a (t + 2 ^ (m - 1)) = t + 2 * (t % 2) + 2 ^ (m - 1)) ∨
      (a t = t + 2 * (t % 2) + 2 ^ (m - 1) ∧ a (t + 2 ^ (m - 1)) = t + 2 * (t % 2)) := by
    intro t ht1 ht2
    rw [← hbar t ht1 ht2]
    exact htop0 t ht1 (by omega)
  have htopL : (a (2 ^ (m - 1) - 1) = 1 ∧ a (2 ^ (m - 1) - 1 + 2 ^ (m - 1)) = 1 + 2 ^ (m - 1)) ∨
      (a (2 ^ (m - 1) - 1) = 1 + 2 ^ (m - 1) ∧ a (2 ^ (m - 1) - 1 + 2 ^ (m - 1)) = 1) := by
    have := htop0 (2 ^ (m - 1) - 1) (by omega) (by omega)
    rw [hbarL] at this
    exact this
  rw [hm1] at hB ⊢
  clear hσ hbar hbarL htop0
  generalize 2 ^ (m - 1) = q at *
  -- (i) the top bits are constant on `2..q-2` (triples and their partners, mod 3)
  have hpair : ∀ s, 2 ≤ s → s ≤ q - 4 →
      (a s < q ↔ a (s + 1) < q) ∧ (a (s + 1) < q ↔ a (s + 2) < q) := by
    intro s hs1 hs2
    have b1 := hB s 3 (by omega) (by omega) (Or.inl rfl)
    have b2 := hB (s + q) 3 (by omega) (by omega) (Or.inl rfl)
    rw [sum_Icc_three' a (s := s) (x := s) (y := s + 1) (z := s + 2) rfl rfl rfl (by omega)] at b1
    rw [sum_Icc_three' a (s := s + q) (x := s + q) (y := s + 1 + q) (z := s + 2 + q) rfl (by omega)
      (by omega) (by omega)] at b2
    have e1 := htop s (by omega) (by omega)
    have e2 := htop (s + 1) (by omega) (by omega)
    have e3 := htop (s + 2) (by omega) (by omega)
    clear htopL hhalf hB htop hq8 hm1
    rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [show s % 2 = 0 by omega] at e1
      rw [show (s + 1) % 2 = 1 by omega] at e2
      rw [show (s + 2) % 2 = 0 by omega] at e3
      subst hk
      rcases hq3 with h3 | h3
      · obtain ⟨w, rfl⟩ : ∃ w, q = 3 * w + 1 := ⟨q / 3, by omega⟩
        clear h3
        rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3 <;>
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega
      · obtain ⟨w, rfl⟩ : ∃ w, q = 3 * w + 2 := ⟨q / 3, by omega⟩
        clear h3
        rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3 <;>
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega
    · rw [show s % 2 = 1 by omega] at e1
      rw [show (s + 1) % 2 = 0 by omega] at e2
      rw [show (s + 2) % 2 = 1 by omega] at e3
      subst hk
      rcases hq3 with h3 | h3
      · obtain ⟨w, rfl⟩ : ∃ w, q = 3 * w + 1 := ⟨q / 3, by omega⟩
        clear h3
        rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3 <;>
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega
      · obtain ⟨w, rfl⟩ : ∃ w, q = 3 * w + 2 := ⟨q / 3, by omega⟩
        clear h3
        rcases e1 with h1 | h1 <;> rcases e2 with h2 | h2 <;> rcases e3 with h3 | h3 <;>
        refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩ <;> omega
  have hstep : ∀ t, 2 ≤ t → t + 1 ≤ q - 2 → (a t < q ↔ a (t + 1) < q) := by
    intro t ht1 ht2
    by_cases h : t ≤ q - 4
    · exact (hpair t ht1 h).1
    · have := (hpair (t - 1) (by omega) (by omega)).2
      rwa [show t - 1 + 1 = t by omega, show t - 1 + 2 = t + 1 by omega] at this
  have hconst : ∀ t, 2 ≤ t → t ≤ q - 2 → (a t < q ↔ a 2 < q) := by
    intro t ht1 ht2
    induction t, ht1 using Nat.le_induction with
    | base => exact Iff.rfl
    | succ t ht ih => exact (hstep t ht (by omega)).symm.trans (ih (by omega))
  have hlow : ∀ t, 2 ≤ t → t ≤ q - 2 →
      (a 2 < q → a t = t + 2 * (t % 2) ∧ a (t + q) = t + 2 * (t % 2) + q) ∧
      (¬ a 2 < q → a t = t + 2 * (t % 2) + q ∧ a (t + q) = t + 2 * (t % 2)) := by
    intro t ht1 ht2
    have hc := hconst t ht1 ht2
    rcases htop t (by omega) ht2 with h | h
    · refine ⟨fun _ => h, fun hn => ?_⟩
      exfalso
      exact hn (hc.1 (by omega))
    · refine ⟨fun hp => ?_, fun _ => h⟩
      exfalso
      have := hc.2 hp
      omega
  -- closed form of `Σ_{t=1}^{q-2} (t + 2[t odd])`
  obtain ⟨r, hr⟩ : ∃ r, q = 2 * r + 2 := ⟨q / 2 - 1, by omega⟩
  have hS : ∑ t ∈ Icc 1 (q - 2), (t + 2 * (t % 2)) = r * (2 * r + 3) := by
    have := sum_sigma2 1 r (by norm_num)
    rw [show 1 + 2 * r - 1 = q - 2 by omega] at this
    rw [this]; ring
  have hS2 : ∑ t ∈ Icc 1 (q - 2), (t + 2 * (t % 2)) = 3 + ∑ t ∈ Icc 2 (q - 2), (t + 2 * (t % 2)) := by
    rw [sum_Icc_first _ (by omega : 1 ≤ q - 2)]
  have v1 := htop 1 le_rfl (by omega)
  have v2 := hlow 2 le_rfl (by omega)
  have v3 := hlow 3 (by omega) (by omega)
  have v4 := hlow (q - 3) (by omega) (by omega)
  have v5 := hlow (q - 2) (by omega) le_rfl
  -- the block `2..q+2` of length `q + 1` (used when `eps = 0` on `2..q-2` and `eps_1 = eps_{q-1}`)
  have blockA : a 2 < q → (a 1 < q ↔ a (q - 1) < q) → False := by
    intro hε hαβ
    apply hB 2 (q + 1) le_rfl (by omega) (Or.inr (Or.inr rfl))
    rw [show 2 + (q + 1) - 1 = q + 2 by omega, sum_Icc_split a (m := q - 2) (by omega) (by omega),
      sum_Icc_four' a (s := q - 2 + 1) (w := q - 1) (x := q) (y := 1 + q) (z := 2 + q) (by omega)
        (by omega) (by omega) (by omega) (by omega)]
    have hsum : ∑ i ∈ Icc 2 (q - 2), a i = ∑ t ∈ Icc 2 (q - 2), (t + 2 * (t % 2)) :=
      Finset.sum_congr rfl (fun t ht => by
        rw [Finset.mem_Icc] at ht
        exact ((hlow t ht.1 ht.2).1 hε).1)
    rw [hsum, hhalf]
    have key : (q + 1) * (r + 3) = r * (2 * r + 3) + 6 * r + 9 := by rw [hr]; ring
    refine ⟨r + 3, ?_⟩
    rw [key]
    have := (v2.1 hε).2
    rcases v1 with h1 | h1 <;> rcases htopL with h2 | h2 <;> omega
  -- the block `q..2q-2` of length `q - 1` (used when `eps = 1` on `1..q-2`)
  have blockB : ¬ a 2 < q → ¬ a 1 < q → False := by
    intro hε hα
    apply hB q (q - 1) (by omega) (by omega) (Or.inr (Or.inl rfl))
    rw [show q + (q - 1) - 1 = (q - 2) + q by omega, sum_Icc_first a (by omega),
      show q + 1 = 1 + q by omega, sum_Icc_shift a 1 (q - 2) q]
    have hsum : ∑ i ∈ Icc 1 (q - 2), a (i + q) = ∑ t ∈ Icc 1 (q - 2), (t + 2 * (t % 2)) :=
      Finset.sum_congr rfl (fun t ht => by
        rw [Finset.mem_Icc] at ht
        rcases Nat.lt_or_ge t 2 with h | h
        · obtain rfl : t = 1 := by omega
          rcases v1 with h1 | h1 <;> omega
        · exact ((hlow t h ht.2).2 hε).2)
    rw [hsum, hS, hhalf]
    have key : (q - 1) * (r + 2) = r * (2 * r + 3) + 2 * r + 2 := by
      rw [hr, show 2 * r + 2 - 1 = 2 * r + 1 by omega]; ring
    refine ⟨r + 2, ?_⟩
    rw [key]
    omega
  -- three-term blocks
  have b3 : ∀ s, 2 ≤ s → s + 3 ≤ 2 * q - 1 → ∀ x y z, x = s → y = s + 1 → z = s + 2 →
      3 ∣ a x + a y + a z → False := by
    intro s hs1 hs2 x y z hx hy hz hd
    apply hB s 3 hs1 hs2 (Or.inl rfl)
    rw [sum_Icc_three' a hx hy hz (by omega)]
    exact hd
  by_cases hε : a 2 < q
  · by_cases hα : a 1 < q
    · by_cases hβ : a (q - 1) < q
      · exact (blockA hε (iff_of_true hα hβ)).elim
      · -- the structured map
        intro t ht1 ht2
        have hval : a t = t + 2 * (t % 2) ∨ (t = 2 * q - 1 ∧ a t = 1) := by
          rcases Nat.lt_or_ge t (q - 1) with h | h
          · left
            rcases Nat.lt_or_ge t 2 with h' | h'
            · obtain rfl : t = 1 := by omega
              rcases v1 with h1 | h1 <;> omega
            · exact ((hlow t h' (by omega)).1 hε).1
          · rcases Nat.lt_or_ge t q with h' | h'
            · left
              obtain rfl : t = q - 1 := by omega
              rcases htopL with h2 | h2 <;> omega
            · rcases Nat.lt_or_ge t (2 * q - 1) with h'' | h''
              · left
                rcases eq_or_lt_of_le h' with h0 | h0
                · subst h0
                  rw [hhalf]
                  omega
                · obtain ⟨u, rfl⟩ : ∃ u, t = u + q := ⟨t - q, by omega⟩
                  rcases Nat.lt_or_ge u 2 with hu | hu
                  · obtain rfl : u = 1 := by omega
                    rcases v1 with h1 | h1 <;> omega
                  · have := ((hlow u hu (by omega)).1 hε).2
                    omega
              · right
                refine ⟨by omega, ?_⟩
                obtain rfl : t = q - 1 + q := by omega
                rcases htopL with h2 | h2 <;> omega
        rcases hval with h | ⟨h1, h2⟩
        · rw [h]
        · subst h1
          rw [h2]
          unfold Nat.ModEq
          rw [show 2 * q - 1 + 2 * ((2 * q - 1) % 2) = 1 + 2 * q by omega, Nat.add_mod_right]
    · by_cases hβ : a (q - 1) < q
      · exfalso
        rcases hq3 with h3 | h3
        · -- `q ≡ 1 (mod 3)`: the block `q+1..q+3`
          refine b3 (q + 1) (by omega) (by omega) (1 + q) (2 + q) (3 + q) (by omega) (by omega)
            (by omega) ?_
          have := (v2.1 hε).2
          have := (v3.1 hε).2
          rcases v1 with h1 | h1 <;> omega
        · -- `q ≡ 2 (mod 3)`: the block `q-1..q+1`
          refine b3 (q - 1) (by omega) (by omega) (q - 1) q (1 + q) rfl (by omega) (by omega) ?_
          rw [hhalf]
          rcases v1 with h1 | h1 <;> rcases htopL with h2 | h2 <;> omega
      · exact (blockA hε (iff_of_false hα hβ)).elim
  · by_cases hα : a 1 < q
    · exfalso
      rcases hq3 with h3 | h3
      · by_cases hβ : a (q - 1) < q
        · -- the block `q-1..q+1`
          refine b3 (q - 1) (by omega) (by omega) (q - 1) q (1 + q) rfl (by omega) (by omega) ?_
          rw [hhalf]
          rcases v1 with h1 | h1 <;> rcases htopL with h2 | h2 <;> omega
        · -- the block `q-3..q-1`
          refine b3 (q - 3) (by omega) (by omega) (q - 3) (q - 2) (q - 1) rfl (by omega) (by omega) ?_
          have := (v4.2 hε).1
          have := (v5.2 hε).1
          rcases htopL with h2 | h2 <;> omega
      · -- `q ≡ 2 (mod 3)`: the block `q..q+2`
        refine b3 q (by omega) (by omega) q (1 + q) (2 + q) rfl (by omega) (by omega) ?_
        rw [hhalf]
        have := (v2.2 hε).2
        rcases v1 with h1 | h1 <;> omega
    · exact (blockB hε hα).elim

/-! ## 9. Casts and congruences -/

theorem pow_succ_pred {m : ℕ} (hm : 1 ≤ m) : 2 ^ m = 2 * 2 ^ (m - 1) := by
  rw [← pow_succ', Nat.sub_add_cancel hm]

theorem cast_two_pow (k : ℕ) : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by norm_num

theorem zmod_of_mod {x y k : ℕ} (h : x ≡ y [MOD 2 ^ k]) : (x : ℤ) ≡ y [ZMOD 2 ^ k] := by
  have := Int.natCast_modEq_iff.2 h
  rwa [cast_two_pow] at this

theorem mod_of_zmod {x y k : ℕ} (h : (x : ℤ) ≡ y [ZMOD 2 ^ k]) : x ≡ y [MOD 2 ^ k] := by
  rw [← cast_two_pow] at h
  exact Int.natCast_modEq_iff.1 h

theorem sub_modEq_sub {M c x y : ℕ} (hx : x ≤ c) (hy : y ≤ c) (h : x ≡ y [MOD M]) :
    c - x ≡ c - y [MOD M] := by
  refine Nat.ModEq.add_right_cancel h ?_
  show (c - x + x) % M = (c - y + y) % M
  rw [Nat.sub_add_cancel hx, Nat.sub_add_cancel hy]

/-- Complement of a residue: `x ≡ y` gives `N - x ≡ -y` modulo a divisor of `N`. -/
theorem compl_cong {M : ℤ} {N x : ℕ} (hx : x ≤ N) (hM : M ∣ (N : ℤ)) {y : ℤ}
    (h : (x : ℤ) ≡ y [ZMOD M]) : ((N - x : ℕ) : ℤ) ≡ -y [ZMOD M] := by
  rw [Nat.cast_sub hx]
  have h0 : (N : ℤ) ≡ 0 [ZMOD M] := Int.modEq_zero_iff_dvd.2 hM
  have := h0.sub h
  rwa [zero_sub] at this

/-! ## 10. Symmetries of the weak hypothesis: complement and reversal -/

theorem iso_compl {m : ℕ} {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) :
    (Set.BijOn (fun t => 2 ^ m - 1 + 1 - a t) (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → 2 ^ m - 1 + 1 - a s ≡ 2 ^ m - 1 + 1 - a t [MOD 2 ^ j]) := by
  refine ⟨(reflect_bijOn (2 ^ m - 1)).comp ha.1, fun j hj hjm s t hs1 hs2 ht1 ht2 hst => ?_⟩
  have r1 := bmem ha.1 hs1 hs2
  have r2 := bmem ha.1 ht1 ht2
  exact sub_modEq_sub (by omega) (by omega) (ha.2 j hj hjm s t hs1 hs2 ht1 ht2 hst)

theorem iso_rev {m : ℕ} {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) :
    (Set.BijOn (fun t => a (2 ^ m - 1 + 1 - t)) (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a (2 ^ m - 1 + 1 - s) ≡ a (2 ^ m - 1 + 1 - t) [MOD 2 ^ j]) := by
  refine ⟨ha.1.comp (reflect_bijOn (2 ^ m - 1)), fun j hj hjm s t hs1 hs2 ht1 ht2 hst => ?_⟩
  exact ha.2 j hj hjm _ _ (by omega) (by omega) (by omega) (by omega)
    (sub_modEq_sub (by omega) (by omega) hst)

theorem irb_compl {m : ℕ} {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i))) :
    (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (2 ^ m - 1 + 1 - a i)) := by
  intro s e hs hse he hd
  apply hB s e hs hse he
  have hle : ∀ i ∈ Icc s e, a i ≤ 2 ^ m - 1 + 1 := fun i hi => by
    rw [Finset.mem_Icc] at hi
    have := bmem ha.1 (t := i) (by omega) (by omega)
    omega
  have hsum : ∑ i ∈ Icc s e, (2 ^ m - 1 + 1 - a i) + ∑ i ∈ Icc s e, a i =
      (e - s + 1) * (2 ^ m - 1 + 1) := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (fun i hi => Nat.sub_add_cancel (hle i hi)),
      Finset.sum_const, Nat.card_Icc, smul_eq_mul, show e + 1 - s = e - s + 1 by omega]
  exact (Nat.dvd_add_right hd).1 (by rw [hsum]; exact dvd_mul_right _ _)

theorem irb_rev {m : ℕ} {a : ℕ → ℕ} (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i))) : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a (2 ^ m - 1 + 1 - i))) := by
  intro s e hs hse he
  rw [sum_Icc_reflect a (n := 2 ^ m - 1) (by omega) hse.le (by omega)]
  have := hB (2 ^ m - 1 + 1 - e) (2 ^ m - 1 + 1 - s) (by omega) (by omega) (by omega)
  rwa [show 2 ^ m - 1 + 1 - s - (2 ^ m - 1 + 1 - e) + 1 = e - s + 1 by omega] at this

/-! ## 11. Transfer of the structured form through the symmetries -/

theorem low_rev {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) {e1 e2 f1 : ℤ}
    (hf : f1 = -e1) (h : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((a t : ℕ) : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)])) : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((a (2 ^ m - 1 + 1 - t) : ℕ) : ℤ) ≡ f1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)]) := by
  intro t h1 h2
  have hq : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_pred (by omega)
  have hqe : 2 ^ (m - 1) % 2 = 0 := by
    rw [show m - 1 = (m - 2) + 1 by omega, pow_succ]; simp
  have hiso : a (2 ^ m - 1 + 1 - t) ≡ a (2 ^ (m - 1) - t) [MOD 2 ^ (m - 1)] :=
    ha.2 (m - 1) (by omega) (by omega) _ _ (by omega) (by omega) (by omega) (by omega)
      (by
        unfold Nat.ModEq
        rw [show 2 ^ m - 1 + 1 - t = (2 ^ (m - 1) - t) + 2 ^ (m - 1) by omega, Nat.add_mod_right])
  have hl : ((a (2 ^ (m - 1) - t) : ℕ) : ℤ) ≡ e1 * ((2 ^ (m - 1) - t : ℕ) : ℤ) +
      e2 * (2 * (((2 ^ (m - 1) - t) % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)] := h _ (by omega) (by omega)
  refine (zmod_of_mod hiso).trans (hl.trans ?_)
  have hpar : (2 ^ (m - 1) - t) % 2 = t % 2 := by omega
  rw [hpar, Nat.cast_sub h2.le, cast_two_pow, hf]
  have : e1 * ((2 : ℤ) ^ (m - 1) - t) + e2 * (2 * ((t % 2 : ℕ) : ℤ)) =
      (-e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ))) + e1 * 2 ^ (m - 1) := by ring
  rw [this]
  exact add_mul_modEq_self'

theorem full_rev {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} {e1 e2 f1 : ℤ} (hf : f1 = -e1)
    (h : (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 →
      ((a (2 ^ m - 1 + 1 - t) : ℕ) : ℤ) ≡ f1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m])) : (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 →
      ((a t : ℕ) : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) := by
  intro t h1 h2
  have hq : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_pred (by omega)
  have h' : ((a (2 ^ m - 1 + 1 - (2 ^ m - 1 + 1 - t)) : ℕ) : ℤ) ≡ f1 * ((2 ^ m - 1 + 1 - t : ℕ) : ℤ) +
      e2 * (2 * (((2 ^ m - 1 + 1 - t) % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m] := h _ (by omega) (by omega)
  have ht : 2 ^ m - 1 + 1 - (2 ^ m - 1 + 1 - t) = t := by omega
  have hpar : (2 ^ m - 1 + 1 - t) % 2 = t % 2 := by omega
  have hc : ((2 ^ m - 1 + 1 - t : ℕ) : ℤ) = 2 ^ m - t := by
    rw [Nat.cast_sub (by omega), Nat.sub_add_cancel Nat.one_le_two_pow, cast_two_pow]
  rw [ht, hpar, hc, hf] at h'
  refine h'.trans ?_
  have : -e1 * ((2 : ℤ) ^ m - t) + e2 * (2 * ((t % 2 : ℕ) : ℤ)) =
      (e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ))) + (-e1) * 2 ^ m := by ring
  rw [this]
  exact add_mul_modEq_self'

/-! ## 12. One-layer lifting in all four sign cases -/

theorem lift11 {m : ℕ} (hm : 4 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)))
    (h : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((a t : ℕ) : ℤ) ≡ 1 * t + 1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)])) : (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 →
      ((a t : ℕ) : ℤ) ≡ 1 * t + 1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) := by
  have hq8 : 8 ≤ 2 ^ (m - 1) := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hq : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_pred (by omega)
  have ec : ∀ t : ℕ, ((t + 2 * (t % 2) : ℕ) : ℤ) = 1 * (t : ℤ) + 1 * (2 * ((t % 2 : ℕ) : ℤ)) :=
    fun t => by push_cast; ring
  have hL := lift_sigma2 hm ha (fun s L hs hsL hL => by
      have hL2 : 2 ≤ L := by rcases hL with h | h | h <;> omega
      have := hB s (s + L - 1) hs (by omega) (by omega)
      rwa [show s + L - 1 - s + 1 = L by omega] at this)
    (fun t h1 h2 => mod_of_zmod (by rw [ec]; exact h t h1 h2))
  intro t h1 h2
  have := zmod_of_mod (hL t h1 h2)
  rwa [ec] at this

theorem lift_mm {m : ℕ} (hm : 4 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)))
    (h : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((a t : ℕ) : ℤ) ≡ -1 * t + -1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)])) : (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 →
      ((a t : ℕ) : ℤ) ≡ -1 * t + -1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) := by
  have hq : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_pred (by omega)
  have hN : ((2 ^ m - 1 + 1 : ℕ) : ℤ) = 2 ^ m := by
    rw [Nat.sub_add_cancel Nat.one_le_two_pow, cast_two_pow]
  have hdq : (2 : ℤ) ^ (m - 1) ∣ ((2 ^ m - 1 + 1 : ℕ) : ℤ) := by
    rw [hN]; exact pow_dvd_pow 2 (Nat.sub_le m 1)
  have hdN : (2 : ℤ) ^ m ∣ ((2 ^ m - 1 + 1 : ℕ) : ℤ) := by rw [hN]
  have hle : ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → a t ≤ 2 ^ m - 1 + 1 := fun t h1 h2 => by
    have := bmem ha.1 h1 h2; omega
  have hl : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((2 ^ m - 1 + 1 - a t : ℕ) : ℤ) ≡ 1 * t + 1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)]) := by
    intro t h1 h2
    have := compl_cong (hle t h1 (by omega)) hdq (h t h1 h2)
    rw [show -(-1 * (t : ℤ) + -1 * (2 * ((t % 2 : ℕ) : ℤ))) = 1 * (t : ℤ) + 1 * (2 * ((t % 2 : ℕ) : ℤ))
      by ring] at this
    exact this
  have hf := lift11 hm (iso_compl ha) (irb_compl ha hB) hl
  intro t h1 h2
  have hft : ((2 ^ m - 1 + 1 - a t : ℕ) : ℤ) ≡ 1 * t + 1 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m] :=
    hf t h1 h2
  have := compl_cong (Nat.sub_le _ _) hdN hft
  rw [Nat.sub_sub_self (hle t h1 h2), show -(1 * (t : ℤ) + 1 * (2 * ((t % 2 : ℕ) : ℤ))) =
    -1 * (t : ℤ) + -1 * (2 * ((t % 2 : ℕ) : ℤ)) by ring] at this
  exact this

theorem lift_any {m : ℕ} (hm : 4 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)))
    {e1 e2 : ℤ} (he1 : e1 = 1 ∨ e1 = -1) (he2 : e2 = 1 ∨ e2 = -1) (h : (∀ t, 1 ≤ t → t < 2 ^ (m - 1) →
      ((a t : ℕ) : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)])) :
    (∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 →
      ((a t : ℕ) : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m]) := by
  rcases he1 with rfl | rfl <;> rcases he2 with rfl | rfl
  · exact lift11 hm ha hB h
  · exact full_rev (by omega) (f1 := -1) (by norm_num)
      (lift_mm hm (iso_rev ha) (irb_rev hB) (low_rev (by omega) ha (by norm_num) h))
  · exact full_rev (by omega) (f1 := 1) (by norm_num)
      (lift11 hm (iso_rev ha) (irb_rev hB) (low_rev (by omega) ha (by norm_num) h))
  · exact lift_mm hm ha hB h

/-! ## 13. Inheritance and the induction -/

/-- Inheritance: if the top bits are constant on `2..q-2`, the interior blocks of `a mod q` are good. -/
theorem irb_bar {m : ℕ} (hm : 2 ≤ m) {a : ℕ → ℕ} (ha : (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j])) (hB : (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)))
    (hE : ∀ t, 2 ≤ t → t ≤ 2 ^ (m - 1) - 2 → (2 ^ (m - 1) ≤ a t ↔ 2 ^ (m - 1) ≤ a 2)) :
    (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ (m - 1) - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i % 2 ^ (m - 1))) := by
  intro s e hs hse he hd
  have hq : 2 ^ m = 2 * 2 ^ (m - 1) := pow_succ_pred (by omega)
  have hpos : 0 < 2 ^ (m - 1) := by positivity
  obtain ⟨h1, -⟩ := paired_sums hm ha (s := s) (e := e) (by omega) (by omega)
  have hc : ∀ i ∈ Icc s e, a i / 2 ^ (m - 1) = a 2 / 2 ^ (m - 1) := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    have t1 := (top_bit hm ha (t := i) (by omega) (by omega)).2.2.2
    have t2 := (top_bit hm ha (t := 2) (by omega) (by omega)).2.2.2
    have hi' := hE i (by omega) (by omega)
    rw [← Nat.one_le_div_iff hpos, ← Nat.one_le_div_iff hpos] at hi'
    generalize a i / 2 ^ (m - 1) = x at t1 hi' ⊢
    generalize a 2 / 2 ^ (m - 1) = y at t2 hi' ⊢
    rcases Nat.lt_or_ge y 1 with h0 | h0
    · have : ¬ 1 ≤ x := fun h => absurd (hi'.1 h) (by omega)
      omega
    · have := hi'.2 h0
      omega
  rw [Finset.sum_congr rfl hc, Finset.sum_const, Nat.card_Icc, smul_eq_mul] at h1
  apply hB s e hs hse (by omega)
  rw [h1, show e + 1 - s = e - s + 1 by omega]
  exact dvd_add hd (Dvd.dvd.mul_left (dvd_mul_right _ _) _)

/-- The induction step (rigidity Theorem R'): `IR(m - 1)` and the top-bit lemma at `m` give `IR(m)`. -/
theorem ir_step (h1 : H1) {m : ℕ} (hm : 5 ≤ m) (hIR : ∀ a : ℕ → ℕ, (Set.BijOn a (Set.Icc 1 (2 ^ (m - 1) - 1)) (Set.Icc 1 (2 ^ (m - 1) - 1)) ∧
      ∀ j, 1 ≤ j → j < (m - 1) → ∀ s t, 1 ≤ s → s ≤ 2 ^ (m - 1) - 1 → 1 ≤ t → t ≤ 2 ^ (m - 1) - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
      (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ (m - 1) - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)) →
      ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
        ∀ t, 1 ≤ t → t ≤ 2 ^ (m - 1) - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)]) : ∀ a : ℕ → ℕ, (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
      (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)) →
      ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
        ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m] := by
  intro a ha hB
  have hE := h1 m hm a ha.1 ha.2 hB
  obtain ⟨e1, e2, he1, he2, hlow⟩ :=
    hIR (fun t => a t % 2 ^ (m - 1)) (isIso_bar (by omega) ha) (irb_bar (by omega) ha hB hE)
  refine ⟨e1, e2, he1, he2, lift_any (by omega) ha hB he1 he2 ?_⟩
  intro t ht1 ht2
  have h : ((a t % 2 ^ (m - 1) : ℕ) : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ (m - 1)] :=
    hlow t ht1 (by omega)
  exact (zmod_of_mod (Nat.mod_modEq (a t) (2 ^ (m - 1))).symm).trans h

theorem ir_four (h2 : H2) : ∀ a : ℕ → ℕ, (Set.BijOn a (Set.Icc 1 (2 ^ 4 - 1)) (Set.Icc 1 (2 ^ 4 - 1)) ∧
      ∀ j, 1 ≤ j → j < 4 → ∀ s t, 1 ≤ s → s ≤ 2 ^ 4 - 1 → 1 ≤ t → t ≤ 2 ^ 4 - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
      (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ 4 - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)) →
      ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
        ∀ t, 1 ≤ t → t ≤ 2 ^ 4 - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ 4] := by
  intro a ha hB
  have e15 : (2 : ℕ) ^ 4 - 1 = 15 := by norm_num
  have e14 : (2 : ℕ) ^ 4 - 2 = 14 := by norm_num
  have e16 : (2 : ℤ) ^ 4 = 16 := by norm_num
  rw [e15] at ha
  rw [e14] at hB
  rw [e15, e16]
  exact h2 a ha.1 ha.2 hB

theorem ir_all (h1 : H1) (h2 : H2) : ∀ m, 4 ≤ m → ∀ a : ℕ → ℕ, (Set.BijOn a (Set.Icc 1 (2 ^ m - 1)) (Set.Icc 1 (2 ^ m - 1)) ∧
      ∀ j, 1 ≤ j → j < m → ∀ s t, 1 ≤ s → s ≤ 2 ^ m - 1 → 1 ≤ t → t ≤ 2 ^ m - 1 →
        s ≡ t [MOD 2 ^ j] → a s ≡ a t [MOD 2 ^ j]) →
      (∀ s e, 2 ≤ s → s < e → e ≤ 2 ^ m - 2 → ¬ (e - s + 1) ∣ ∑ i ∈ Icc s e, (a i)) →
      ∃ e1 e2 : ℤ, (e1 = 1 ∨ e1 = -1) ∧ (e2 = 1 ∨ e2 = -1) ∧
        ∀ t, 1 ≤ t → t ≤ 2 ^ m - 1 → (a t : ℤ) ≡ e1 * t + e2 * (2 * ((t % 2 : ℕ) : ℤ)) [ZMOD 2 ^ m] := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact ir_four h2
  | succ n hn ih =>
    have h := ir_step h1 (m := n + 1) (by omega)
    rw [show n + 1 - 1 = n by omega] at h
    exact h ih

/-- The reduction: the top-bit lemma `H1` and rigidity for `n = 15` (`H2`) give the step `R1.H3`. -/
theorem main : H1 → H2 → OMA.R_good_permutations_composite_mersenne_R1.H3 := by
  intro h1 h2
  exact H3_of_rigid (fun m hm _ a ha => ir_all h1 h2 m (by omega) a (isIso_of_good ha)
    (fun s e hs hse he => ha.2 s e (by omega) hse.le (by omega) (by omega) (by omega)))

end OMA.R_good_permutations_composite_mersenne_R1_H3_R1
