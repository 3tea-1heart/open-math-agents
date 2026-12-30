import OMAReductions.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1
import Mathlib

-- Step minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2: hypothesis H2 of reduction minc-greenstein-permanent-spectrum-cubic-zero-one.R1
-- Credit: @minimumnz
/-!
# Cubic permanent spectrum at order thirteen

After a lexicographic row and column normalization we retain all possible
eight-row prefixes. Every rejection supplies a strictly improving permutation.
For each surviving prefix we reorder its columns and normalize again with
the first eight rows fixed. The remaining five-row completion problem depends
only on the two-bit column deficits and a set of adjacent ties. This gives
58 classes of completions for the 6055 normalized prefixes.

The digit computation clips the prefix product, with a checked bound on the
discarded contribution. The table of exponent digits, the permutation
certificates, the prefix coverage and each group of suffix products are
checked by the kernel. The cut and transposition hypotheses are unnecessary.

The target and candidate spectrum are due to @Omar3xf.
Source: https://yair-lavi.com/mincs-list/problem-3/
The digit identity and relabeling lemmas are from @Ethant35.
Source: https://github.com/lefttosolve2/open-math-agents/pull/371663
The smaller-order enumeration by @PythonProgrammer77 was a useful comparison.
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H1.lean
The initial digit and order lemmas and the allowed-values mask are adapted
from @bigdegenenergy. Exact source links appear beside those lemmas.
-/

namespace Cubic13
open Finset
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (three_terms read_permanent relabel)
open scoped Classical

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2.R1.lean#L14-L214 (via LTS Wiki)
def word (A : Fin 13 → Fin 13 → ℕ) : ℕ :=
  ∑ i, ∑ j, A i j * 2 ^ (13 * i.val + j.val)

def rowCode (A : Fin 13 → Fin 13 → ℕ) (i : Fin 13) : ℕ :=
  ∑ j, A i j * 2 ^ j.val

def colCode (A : Fin 13 → Fin 13 → ℕ) (j : Fin 13) : ℕ :=
  ∑ i, A i j * (2 ^ 13) ^ i.val

lemma word_rows (A : Fin 13 → Fin 13 → ℕ) :
    word A = ∑ i, rowCode A i * (2 ^ 13) ^ i.val := by
  unfold word rowCode
  simp only [Finset.sum_mul, ← pow_mul, pow_add]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  ac_rfl

lemma word_cols (A : Fin 13 → Fin 13 → ℕ) :
    word A = ∑ j, colCode A j * 2 ^ j.val := by
  unfold word colCode
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [Finset.sum_mul, ← pow_mul, pow_add, mul_assoc]

lemma improving_swap (v w : Fin 13 → ℕ) {a b : Fin 13}
    (hv : v a > v b) (hw : w a < w b) :
    (∑ i, v i * w i) < ∑ i, v (Equiv.swap a b i) * w i := by
  have hne : a ≠ b := by
    intro h
    subst b
    omega
  let s : Finset (Fin 13) := (univ.erase a).erase b
  have ha : a ∈ (univ : Finset (Fin 13)) := mem_univ a
  have hb : b ∈ (univ : Finset (Fin 13)).erase a := by simp [hne.symm]
  have hsplit (f : Fin 13 → ℕ) :
      ∑ i, f i = (∑ i ∈ s, f i) + f b + f a := by
    rw [sum_erase_add _ _ hb, sum_erase_add _ _ ha]
  rw [hsplit, hsplit (fun i => v (Equiv.swap a b i) * w i)]
  have hrest : ∑ i ∈ s, v (Equiv.swap a b i) * w i = ∑ i ∈ s, v i * w i := by
    refine sum_congr rfl fun i hi => ?_
    have hh := mem_erase.mp hi
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hh.2).1 hh.1]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hmul : 0 < ((v a : ℤ) - v b) * ((w b : ℤ) - w a) := by
    apply mul_pos <;> omega
  zify
  linarith only [hmul]
lemma digits_small (b : ℕ) (hb : 2 ≤ b) (x : ℕ → ℕ) (hx : ∀ i, x i ≤ 1) :
    ∀ k, ∑ i ∈ range k, x i * b ^ i < b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, pow_succ]
    have h1 := Nat.mul_le_mul_right (b ^ k) (hx k)
    have h2 := Nat.mul_le_mul_left (b ^ k) hb
    omega

def digitCode (b : ℕ) (x : Fin 13 → ℕ) : ℕ := ∑ i, x i * b ^ i.val

lemma digit_gt (b : ℕ) (hb : 2 ≤ b) (x y : Fin 13 → ℕ) (hx : ∀ i, x i ≤ 1)
    (k : Fin 13) (hkx : x k = 0) (hky : y k = 1)
    (hh : ∀ i : Fin 13, k < i → x i = y i) :
    digitCode b x < digitCode b y := by
  let ext (u : Fin 13 → ℕ) (i : ℕ) := if hi : i < 13 then u ⟨i, hi⟩ else 0
  have hc (u : Fin 13 → ℕ) : digitCode b u = ∑ i ∈ range 13, ext u i * b ^ i := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [digitCode, ext]
  have hsub : range (k.val + 1) ⊆ range 13 := range_mono (by omega)
  have hrest : ∑ i ∈ range 13 \ range (k.val + 1), ext x i * b ^ i =
      ∑ i ∈ range 13 \ range (k.val + 1), ext y i * b ^ i := by
    refine sum_congr rfl fun i hi => ?_
    have hmem := mem_sdiff.mp hi
    have ht := mem_range.mp hmem.1
    have hlt : k < (⟨i, ht⟩ : Fin 13) := by
      have hn : ¬ i < k.val + 1 := fun hh => hmem.2 (mem_range.mpr hh)
      change k.val < i
      omega
    simp [ext, ht, hh _ hlt]
  simp only [hc]
  conv_lhs => rw [← sum_sdiff hsub]
  conv_rhs => rw [← sum_sdiff hsub]
  rw [hrest]
  have hx0 : ext x k.val = 0 := by simpa [ext, k.isLt] using hkx
  have hy1 : ext y k.val = 1 := by simpa [ext, k.isLt] using hky
  simp only [sum_range_succ, hx0, hy1, zero_mul, one_mul]
  have hsf : ∀ i, ext x i ≤ 1 := by
    intro i
    by_cases hi : i < 13
    · simpa [ext, hi] using hx ⟨i, hi⟩
    · simp [ext, hi]
  have hlt := digits_small b hb (ext x) hsf k.val
  omega

abbrev Index := Fin 13
abbrev Row := Index × Index × Index

def entry (t : Row) (j : Index) : ℕ :=
  (if j = t.1 then 1 else 0) + (if j = t.2.1 then 1 else 0) + (if j = t.2.2 then 1 else 0)

def packRow (t : Row) : ℕ :=
  2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val
def past (r : ℕ) : Finset Index := univ.filter fun i => r ≤ i.val
def future (r : ℕ) : Finset Index := univ.filter fun i => i.val < r

lemma mem_past {i : Index} {r : ℕ} : i ∈ past r ↔ r ≤ i.val := by simp [past]
lemma mem_future {i : Index} {r : ℕ} : i ∈ future r ↔ i.val < r := by simp [future]

lemma past_step {r : ℕ} (hr : r < 13) : past r = insert ⟨r, hr⟩ (past (r + 1)) := by
  ext i
  simp only [mem_past, mem_insert, Fin.ext_iff]
  omega

lemma past_compl (r : ℕ) : (past r)ᶜ = future r := by
  ext i
  simp [mem_past, mem_future]

lemma card_future_le (r : ℕ) : (future r).card ≤ r := by
  rw [← card_image_of_injective (future r) Fin.val_injective]
  have hh : (future r).image Fin.val ⊆ range r := by
    intro v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hv
    exact mem_range.mpr (mem_future.mp hi)
  simpa using card_le_card hh

lemma row_sum (t : Row) (h : t.1 < t.2.1 ∧ t.2.1 < t.2.2) (w : Index → ℕ) :
    ∑ j, entry t j * w j = w t.1 + w t.2.1 + w t.2.2 := by
  simpa only [entry, Fin.ext_iff] using
    three_terms t.1.val t.2.1.val t.2.2.val h.1 h.2 t.2.2.isLt w

lemma row_from_sum (a : Index → ℕ) (hb : ∀ j, a j ≤ 1) (hs : ∑ j, a j = 3) :
    ∃ a₀ a₁ a₂ : Index, a₀ < a₁ ∧ a₁ < a₂ ∧ ∀ j, a j = entry (a₀, a₁, a₂) j := by
  classical
  let support := univ.filter fun j => a j = 1
  have hite (j) : a j = if a j = 1 then 1 else 0 := by
    split <;> have := hb j <;> omega
  have hcard : support.card = 3 := by
    have he : ∑ j ∈ support, 1 = ∑ j, a j := by
      rw [sum_filter]
      exact sum_congr rfl (fun j _ => (hite j).symm)
    simpa [hs] using he
  have hl := Finset.card_eq_three.mp hcard
  obtain ⟨x, y, z, hxy, hxz, hyz, hsupport⟩ := hl
  have hin (j) : a j = 1 ↔ j = x ∨ j = y ∨ j = z := by
    have h := congrArg (fun F : Finset Index => j ∈ F) hsupport
    simpa [support] using h
  have hentry (j) : a j = (if j = x then 1 else 0) + (if j = y then 1 else 0)
      + (if j = z then 1 else 0) := by
    by_cases hx : j = x
    · subst j
      simp [hxy, hxz, (hin x).mpr (Or.inl rfl)]
    by_cases hy : j = y
    · subst j
      simp [hx, hyz, (hin y).mpr (Or.inr (Or.inl rfl))]
    by_cases hz : j = z
    · subst j
      simp [hx, hy, (hin z).mpr (Or.inr (Or.inr rfl))]
    have ha := hb j
    have hn : a j ≠ 1 := fun hh => (hin j).mp hh |>.elim hx (fun h => h.elim hy hz)
    simp [hx, hy, hz]
    omega
  rcases lt_or_gt_of_ne hxy with h₁ | h₁ <;>
    rcases lt_or_gt_of_ne hxz with h₂ | h₂ <;>
    rcases lt_or_gt_of_ne hyz with h₃ | h₃
  · exact ⟨x, y, z, h₁, h₃, hentry⟩
  · exact ⟨x, z, y, h₂, h₃, fun j => by rw [hentry]; simp only [entry]; ac_rfl⟩
  · exact False.elim ((not_lt_of_ge h₂.le) (h₁.trans h₃))
  · exact ⟨z, x, y, h₂, h₁, fun j => by rw [hentry]; simp only [entry]; ac_rfl⟩
  · exact ⟨y, x, z, h₁, h₂, fun j => by rw [hentry]; simp only [entry]; ac_rfl⟩
  · exact False.elim ((not_lt_of_ge h₃.le) (h₁.trans h₂))
  · exact ⟨y, z, x, h₃, h₂, fun j => by rw [hentry]; simp only [entry]; ac_rfl⟩
  · exact ⟨z, y, x, h₃, h₁, fun j => by rw [hentry]; simp only [entry]; ac_rfl⟩
lemma sums_split (r : ℕ) (f : Index → ℕ) :
    (∑ i ∈ past r, f i) + ∑ i ∈ future r, f i = ∑ i, f i := by
  rw [← past_compl]
  exact sum_add_sum_compl (past r) f

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2.R1.lean#L582-L590 (via LTS Wiki)
lemma rowCode_bound {A : Index → Index → ℕ} (bit : ∀ i j, A i j ≤ 1) (i : Index) :
    rowCode A i < 8192 := by
  let ext (j : ℕ) := if hj : j < 13 then A i ⟨j, hj⟩ else 0
  have he : rowCode A i = ∑ j ∈ range 13, ext j * 2 ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [rowCode, ext]
  rw [he]
  exact digits_small 2 (by decide) ext (fun j => by
    by_cases hj : j < 13 <;> simp [ext, hj, bit]) 13

abbrev Mat := Index → Index → ℕ
def per (A : Mat) := ∑ σ : Equiv.Perm Index, ∏ i, A i (σ i)
def fac (A : Mat) (i : Index) := ∑ j, A i j * (2^21)^(2^j.val)
def permute (A : Mat) (ρ τ : Equiv.Perm Index) : Mat := fun i j => A (ρ i) (τ j)

structure Cubic (A : Mat) : Prop where
  bit : ∀ i j, A i j ≤ 1
  row : ∀ i, ∑ j, A i j = 3
  col : ∀ j, ∑ i, A i j = 3

/-- Maximality under all reorders which preserve the displayed top rows. -/
def Ordered (A : Mat) (k : ℕ) : Prop :=
  ∀ ρ τ : Equiv.Perm Index, (∀ i ∈ past k, ∀ j, A (ρ i) (τ j) = A i j) →
    word (fun i j => A (ρ i) (τ j)) ≤ word A

variable {A : Mat} {k : ℕ}

lemma Cubic.move (a : Cubic A) (ρ τ : Equiv.Perm Index) : Cubic (permute A ρ τ) := by
  refine ⟨fun _ _ => a.bit _ _, fun i => ?_, fun j => ?_⟩
  · exact (Equiv.sum_comp τ (A (ρ i))).trans (a.row _)
  · exact (Equiv.sum_comp ρ (fun i => A i (τ j))).trans (a.col _)

lemma normalize (a : Cubic A) (k : ℕ) :
    ∃ B : Mat, Cubic B ∧ per B = per A ∧
      (∀ i ∈ past k, ∀ j, B i j = A i j) ∧ Ordered B k := by
  classical
  let transf (g : Equiv.Perm Index × Equiv.Perm Index) := permute A g.1 g.2
  let S := {B ∈ Set.range transf | ∀ i ∈ past k, ∀ j, B i j = A i j}
  have hS : S.Finite := (Set.finite_range transf).subset (fun _ h => h.1)
  have ex : A ∈ S := ⟨⟨(Equiv.refl _, Equiv.refl _), rfl⟩, fun _ _ _ => rfl⟩
  obtain ⟨B, ⟨⟨⟨ρ,τ⟩,rfl⟩,hp⟩, hmax⟩ := Set.exists_max_image S word hS ⟨_, ex⟩
  refine ⟨_, a.move ρ τ, relabel A ρ τ, hp, ?_⟩
  intro u v huv
  apply hmax
  refine ⟨⟨(u.trans ρ, v.trans τ), rfl⟩, ?_⟩
  exact fun i hi j => (huv i hi j).trans (hp i hi j)

lemma Ordered.rows (hm : Ordered A k) {a b : Index} (hab : a < b) (hb : b.val < k) :
    rowCode A a ≤ rowCode A b := by
  by_contra! h
  have hl := improving_swap (rowCode A) (fun i => (2 ^ 13) ^ i.val) h
    (Nat.pow_lt_pow_right (by decide) hab)
  have hmax := hm (Equiv.swap a b) (Equiv.refl _) (by
    intro i hi j
    rw [mem_past] at hi
    have ab : a.val < b.val := hab
    rw [Equiv.swap_apply_of_ne_of_ne (show i ≠ a by intro e; subst a; omega) (show i ≠ b by intro e; subst b; omega)]
    rfl)
  simp only [Equiv.refl_apply, word_rows] at hmax
  exact (not_lt_of_ge hmax) hl

lemma Ordered.aligned (hm : Ordered A k) (g : Cubic A) {i a b : Index}
    (hi : i.val < k) (hab : a < b) (agree : ∀ j, i < j → A j a = A j b)
    (ha : A i a = 1) : A i b = 1 := by
  by_contra hb
  have hz : A i b = 0 := by have := g.bit i b; omega
  have hcol : colCode A b < colCode A a :=
    digit_gt (2 ^ 13) (by decide) (fun j => A j b) (fun j => A j a)
      (fun j => g.bit j b) i hz ha (fun j hj => (agree j hj).symm)
  have hl := improving_swap (colCode A) (fun i => 2 ^ i.val) hcol
    (Nat.pow_lt_pow_right (by decide) hab)
  have hmax := hm (Equiv.refl _) (Equiv.swap a b) (by
    intro j hj l
    rw [mem_past] at hj
    change A j (Equiv.swap a b l) = A j l
    have hij : i < j := (show i.val < j.val by omega)
    by_cases he : l = a
    · rw [he, Equiv.swap_apply_left, agree j hij]
    by_cases hf : l = b
    · rw [hf, Equiv.swap_apply_right, agree j hij]
    rw [Equiv.swap_apply_of_ne_of_ne he hf])
  simp only [Equiv.refl_apply, word_cols] at hmax
  exact (not_lt_of_ge hmax) hl

end Cubic13

namespace Cubic13
open Finset

/-- Highest one-bit in a nonempty set of columns. -/
def high (x : ℕ) : ℕ :=
  if x < 128 then
    if x < 16 then
      if x < 4 then (if x < 2 then 1 else 2)
      else (if x < 8 then 4 else 8)
    else if x < 32 then 16 else if x < 64 then 32 else 64
  else if x < 1024 then
    if x < 256 then 128 else if x < 512 then 256 else 512
  else if x < 2048 then 1024 else if x < 4096 then 2048 else 4096

lemma high_eq {x i : ℕ} (h : i < 13) (l : 2^i ≤ x) (u : x < 2^(i+1)) : high x = 2^i := by
  interval_cases i <;> norm_num at l u ⊢ <;> unfold high <;> split_ifs <;> omega

lemma bit_lt {x i j : ℕ} (hx : x < 2^j) (hi : x.testBit i = true) : i < j := by
  by_contra! h
  have := Nat.ge_two_pow_of_testBit hi
  exact not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans this) hx

lemma bit_false {x i j : ℕ} (hx : x < 2^j) (h : j ≤ i) : x.testBit i = false := by
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))

lemma high_log {x : ℕ} (h : 0 < x) (b : x < 8192) : high x = 2^x.log2 := by
  apply high_eq ((Nat.log2_lt h.ne').mpr b) (Nat.log2_self_le h.ne') Nat.lt_log2_self

lemma smaller {x : ℕ} (h : 0 < x) (b : x < 8192) : (x ^^^ high x) < 2^x.log2 := by
  rw [high_log h b]
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  rcases hj.eq_or_lt with rfl | hlt
  · simp [Nat.testBit_log2 h.ne']
  · simp [bit_false (Nat.lt_log2_self (n := x)) hlt, hlt.ne]

/-- Enumerate a chosen one-bit and the pool below it. -/
def picks (f : ℕ → ℕ → List ℕ) : ℕ → ℕ → List ℕ
  | 0,_ => []
  | n+1,s => match Nat.beq s 0 with
    | true => []
    | false =>
      let b := high s
      let rest := Nat.xor s b
      f b rest ++ picks f n rest

lemma bit_ne {m j : ℕ} (hj : m.testBit j = true) : m ≠ 0 := by
  intro h
  simp [h] at hj

lemma picks_mem (f : ℕ → ℕ → List ℕ) {j x : ℕ} :
    ∀ {n m : ℕ}, n ≤ 13 → m < 2^n → m.testBit j = true →
      (∀ y : ℕ, y < 2^j → (∀ i < j, y.testBit i = m.testBit i) → x ∈ f (2^j) y) →
      x ∈ picks f n m := by
  intro n
  induction n with
  | zero =>
    intro m _ hb hy _
    exact False.elim (Nat.not_lt_zero j (bit_lt hb hy))
  | succ n ih =>
    intro m hn hb hy he
    have h := bit_ne hy
    have hn' := (Nat.log2_lt h).mpr hb
    have hk : m < 8192 := lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hn)
    have ha : Nat.beq m 0 = false := by
      cases e : Nat.beq m 0
      · rfl
      · exact (h (Nat.eq_of_beq_eq_true e)).elim
    have htop := high_log (Nat.pos_of_ne_zero h) hk
    have ht := smaller (Nat.pos_of_ne_zero h) hk
    have heq (i) (hi : i < m.log2) : (m ^^^ high m).testBit i = m.testBit i := by
      simp [htop, hi.ne']
    simp only [picks, ha, List.mem_append]
    have hle := (Nat.le_log2 h).mpr (Nat.ge_two_pow_of_testBit hy)
    rcases hle.eq_or_lt with h1 | h1
    · left
      subst j
      rw [htop] at ht heq ⊢
      exact he _ ht heq
    · right
      apply ih (by omega) (lt_of_lt_of_le ht (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact (heq j h1).trans hy
      · intro y hb' hy'
        exact he y hb' fun i hi => (hy' i hi).trans (heq i (hi.trans h1))

def tri (a b c : ℕ) := (a ||| b) ||| c

lemma tri_code {a b c : Index} (ab : a < b) (bc : b < c) :
    tri (2^a.val) (2^b.val) (2^c.val) = packRow (a,b,c) := by
  have h1 : 2^a.val < (2:ℕ)^b.val := Nat.pow_lt_pow_right (by decide) ab
  have h2 : 2^a.val + 2^b.val < (2:ℕ)^c.val := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.val + 1 ≤ c.val from bc)
    rw [pow_succ] at h
    omega
  simp only [tri, Nat.or_two_pow_eq_add_of_lt h1, Nat.or_two_pow_eq_add_of_lt h2, packRow]

lemma row_bits {A : Mat} (g : Cubic A) (i j : Index) :
    (rowCode A i).testBit j.val = true ↔ A i j = 1 := by
  obtain ⟨a,b,c,ab,bc,h⟩ := row_from_sum (A i) (g.bit i) (g.row i)
  have h1 : rowCode A i = packRow (a,b,c) := by
    unfold rowCode
    simp only [h]
    exact row_sum _ ⟨ab,bc⟩ _
  rw [h1, ← tri_code ab bc, h j]
  simp only [entry, tri, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true,
    decide_eq_true_eq, Fin.ext_iff]
  have hab : a.val < b.val := ab
  have hbc : b.val < c.val := bc
  split_ifs <;> omega

end Cubic13

namespace Cubic13
open Finset

structure State where
  lo : ℕ
  hi : ℕ
  tie : ℕ
  cap : ℕ

def start : State := ⟨8191,8191,4095,8191⟩
def active (s : State) := s.lo ||| s.hi

/-- Subtract one in all selected two-bit counters. -/
def after (s : State) (x : ℕ) : State :=
  let u := s.lo ^^^ x
  let diff := x ^^^ (x >>> 1)
  ⟨u, s.hi ^^^ (x &&& u), s.tie ^^^ (s.tie &&& diff), x⟩

def degree (A : Mat) (r : ℕ) (j : Index) := ∑ i ∈ future r, A i j

structure Valid (A : Mat) (r : ℕ) (s : State) : Prop where
  large : ∀ i, 13 ≤ i → s.lo.testBit i = false ∧ s.hi.testBit i = false
  count : ∀ i : Index, degree A r i =
    (s.lo.testBit i.val).toNat + 2*(s.hi.testBit i.val).toNat
  endTie : ∀ i, 12 ≤ i → s.tie.testBit i = false
  tied : ∀ j l : Index, l.val = 1 + j.val → s.tie.testBit j.val = true →
    ∀ i ∈ past r, A i j = A i l

def Bounded (A : Mat) (r : ℕ) (s : State) :=
  ∀ i ∈ future r, rowCode A i ≤ s.cap

variable {A : Mat} {r k : ℕ} {s : State}

lemma initial (g : Cubic A) : Valid A 13 start ∧ Bounded A 13 start := by
  have empty : past 13 = ∅ := by ext i; simp [mem_past]
  have all : future 13 = univ := by ext i; simp [mem_future]
  refine ⟨⟨?_,?_,?_,?_⟩, ?_⟩
  · intro i hi
    exact ⟨bit_false (show 8191 < 2^13 by decide) hi, bit_false (show 8191 < 2^13 by decide) hi⟩
  · intro i
    have h : Nat.testBit 8191 i.val = true := by
      change Nat.testBit (2^13-1) _ = _
      rw [Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt]
    simp [degree,all,start,h,g.col]
  · exact fun _ hi => bit_false (show 4095 < 2^12 by decide) hi
  · simp [empty]
  · exact fun i _ => Nat.le_of_lt_succ (rowCode_bound g.bit i)

lemma advance_degree (A : Mat) (j : Index) (hr : r < 13) :
    degree A (r+1) j = A ⟨r,hr⟩ j + degree A r j := by
  have h : future (r+1) = insert (⟨r, hr⟩ : Index) (future r) := by
    ext i
    simp only [mem_future, mem_insert, Fin.ext_iff]
    omega
  simp [degree,h,sum_insert,mem_future]

lemma decrement (u v x : Bool) (a b : ℕ) (hx : x = true ↔ a = 1)
    (ha : a ≤ 1) (hq : a + b = u.toNat + 2*v.toNat) :
    b = (u ^^ x).toNat + 2*(v ^^ (x && (u ^^ x))).toNat := by
  cases u <;> cases v <;> cases x <;> simp at * <;> omega

lemma Valid.next (h : Valid A (r+1) s) (g : Cubic A) (hr : r < 13) :
    Valid A r (after s (rowCode A ⟨r,hr⟩)) := by
  let i : Index := ⟨r,hr⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    have b := bit_false (j := 13) (rowCode_bound g.bit i) hj
    simp [after,show (⟨r,hr⟩ : Index) = i from rfl,b,(h.large j hj).1,(h.large j hj).2]
  · intro j
    have q := h.count j
    rw [advance_degree A j hr] at q
    simp only [after,Nat.testBit_and,Nat.testBit_xor]
    exact decrement _ _ _ _ _ (row_bits g i j) (g.bit i j) q
  · intro j hj
    simp [after,h.endTie j hj]
  · intro j l hl ht a ha
    have h1 : s.tie.testBit j.val = true ∧
        (rowCode A i).testBit j.val = (rowCode A i).testBit l.val := by
      change (after s (rowCode A i)).tie.testBit j.val = true at ht
      simp only [after,Nat.testBit_xor,Nat.testBit_and,Nat.testBit_shiftRight,←hl] at ht
      cases es : s.tie.testBit j.val <;> cases ex : (rowCode A i).testBit j.val <;>
        cases ey : (rowCode A i).testBit l.val <;> simp_all only [
          Bool.and_true,Bool.false_and,Bool.false_xor,Bool.true_xor,Bool.xor_false,
          Bool.not_true,Bool.not_false,Bool.false_eq_true,true_and]
    rw [past_step hr] at ha
    rcases mem_insert.mp ha with hh | hh
    · subst a
      have he : A i j = 1 ↔ A i l = 1 := by rw [←row_bits g,←row_bits g,h1.2]
      change A i j = A i l
      have := g.bit i j
      have := g.bit i l
      omega
    · exact h.tied j l hl h1.1 a hh

lemma Valid.lt (h : Valid A r s) : active s < 8192 := by
  apply Nat.lt_pow_two_of_testBit (n := 13)
  intro i hi
  simp [active,(h.large i hi).1,(h.large i hi).2]

lemma Valid.available (h : Valid A r s) (j : Index) :
    (active s).testBit j.val = true ↔ 0 < degree A r j := by
  rw [h.count j,active,Nat.testBit_or]
  cases s.lo.testBit j.val <;> cases s.hi.testBit j.val <;> decide

lemma Bounded.next (hm : Ordered A k) (hr : r < 13) (hk : r < k) :
    Bounded A r (after s (rowCode A ⟨r,hr⟩)) :=
  fun _ hi => hm.rows (a := _) (b := ⟨r,hr⟩) (mem_future.mp hi) hk

end Cubic13

namespace Cubic13
open Finset

def required (s : State) : ℕ → ℕ
  | 0 => 0
  | 1 => s.hi
  | 2 => s.lo &&& s.hi
  | _ => 0

def emit (s : State) (r x : ℕ) : List ℕ :=
  match Nat.ble x s.cap with
  | false => []
  | true =>
  let req := required s r
  match Nat.beq (req &&& x) req with
  | false => []
  | true =>
  let m := x &&& s.tie
  match Nat.beq (m &&& (x >>> 1)) m with
  | false => []
  | true => [x]

def moves (s : State) (r : ℕ) : List ℕ :=
  let m := active s
  let c := high m
  picks (fun b rest =>
    picks (fun a _ => emit s r (tri a b c)) 13 rest
  ) 13 (m ^^^ c)

variable {A : Mat} {r k : ℕ} {s : State}

lemma degree_le (g : Cubic A) (r : ℕ) (j : Index) : degree A r j ≤ r := by
  have h := sum_le_sum (s := future r) (fun i _ => g.bit i j)
  exact le_trans h (by simpa using card_future_le r)

lemma all_used (g : Cubic A) (h : Valid A (r+1) s) (hr : r < 13) :
    (required s r &&& rowCode A ⟨r,hr⟩) = required s r := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and]
  cases he : (required s r).testBit i with
  | false => rfl
  | true =>
    have hi : i < 13 := by
      by_contra! h'
      have hl := (h.large i h').1
      have hu := (h.large i h').2
      unfold required at he
      split at he <;> simp_all
    let j : Index := ⟨i,hi⟩
    suffices A ⟨r,hr⟩ j = 1 by
      have e := (row_bits g ⟨r,hr⟩ j).2 this
      rw [Bool.and_eq_true]; exact ⟨rfl,e⟩
    have hq := h.count j
    rw [advance_degree A j hr] at hq
    have hn := degree_le g r j
    have hg := g.bit ⟨r,hr⟩ j
    change A ⟨r,hr⟩ j + degree A r j =
      (s.lo.testBit i).toNat + 2*(s.hi.testBit i).toNat at hq
    unfold required at he
    split at he <;> try simp only [Nat.testBit_and, Bool.and_eq_true, Nat.zero_testBit,
      Bool.false_eq_true] at he
    · rw [he] at hq
      simp only [Bool.toNat_true] at hq
      omega
    · rw [he.1,he.2] at hq
      simp only [Bool.toNat_true] at hq
      omega

lemma respects (g : Cubic A) (h : Valid A (r+1) s) (o : Ordered A k)
    (hr : r < 13) (hk : r < k) :
    let x := rowCode A ⟨r,hr⟩
    x &&& s.tie &&& (x >>> 1) = x &&& s.tie := by
  intro x
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  cases eh : (x &&& s.tie).testBit i with
  | false => rfl
  | true =>
    rw [Nat.testBit_and,Bool.and_eq_true] at eh
    have hi : i < 12 := by
      by_contra! h'
      rw [h.endTie i h'] at eh
      simp at eh
    let a : Index := ⟨i,by omega⟩
    let b : Index := ⟨1+i,by omega⟩
    let z : Index := ⟨r,hr⟩
    have hj : a < b := show i < 1+i by omega
    have hz := o.aligned g (i := z) hk hj (fun j h' =>
      h.tied a b rfl eh.2 j (mem_past.mpr h')) ((row_bits g z a).1 eh.1)
    rw [Bool.and_eq_true]; exact ⟨rfl,(row_bits g z b).2 hz⟩

lemma emit_mem (g : Cubic A) (h : Valid A (r+1) s) (o : Ordered A k)
    (cap : Bounded A (r+1) s) (hr : r < 13) (hk : r < k) :
    let x := rowCode A ⟨r,hr⟩
    x ∈ emit s r x := by
  intro x
  have hb : Nat.ble x s.cap = true := Nat.ble_eq.mpr (cap ⟨r,hr⟩ (mem_future.mpr (Nat.lt_succ_self r)))
  have he : Nat.beq (required s r &&& x) (required s r) = true := Nat.beq_eq.mpr (all_used g h hr)
  have hf : Nat.beq (x &&& s.tie &&& (x >>> 1)) (x &&& s.tie) = true :=
    Nat.beq_eq.mpr (respects g h o hr hk)
  simp only [emit,hb,he,hf,List.mem_singleton]

lemma available_iff (g : Cubic A) (h : Valid A r s) (j : Index) :
    (active s).testBit j.val = true ↔ ∃ i ∈ future r, (rowCode A i).testBit j.val = true := by
  simp only [h.available, row_bits g, degree]
  constructor
  · intro hp
    obtain ⟨i,hi,hi'⟩ := exists_ne_zero_of_sum_ne_zero hp.ne'
    exact ⟨i,hi, show A i j = 1 by have := g.bit i j; omega⟩
  · rintro ⟨i,hi,hij⟩
    have ht := single_le_sum (f := fun i => A i j) (fun _ _ => Nat.zero_le _) hi
    omega

lemma high_mono (g : Cubic A) (h : Valid A (r+1) s) (o : Ordered A k)
    (hr : r < 13) (hk : r < k) (c : Index)
    (hlo : (rowCode A ⟨r,hr⟩).testBit c.val = true)
    (hhi : rowCode A ⟨r,hr⟩ < 2^(c.val+1)) :
    high (active s) = 2^c.val ∧ active s < 2^(c.val+1) := by
  have hb : active s < 2^(c.val+1) := by
    apply Nat.lt_pow_two_of_testBit
    intro j hj
    by_cases h13 : j < 13
    · by_contra! ht
      have he : (active s).testBit j = true := by simpa using ht
      obtain ⟨i,hi,hi'⟩ := (available_iff g h ⟨j,h13⟩).mp he
      have hl : i.val ≤ r := Nat.le_of_lt_succ (mem_future.mp hi)
      have hu : rowCode A i ≤ rowCode A ⟨r,hr⟩ := by
        rcases hl.eq_or_lt with hl | hl
        · exact le_of_eq (congrArg _ (Fin.ext hl))
        · exact o.rows hl hk
      exact False.elim ((bit_lt (lt_of_le_of_lt hu hhi) hi').not_ge hj)
    · exact bit_false (j := 13) h.lt (by omega)
  have hm : (active s).testBit c.val = true :=
    (available_iff g h c).mpr ⟨_,mem_future.mpr (Nat.lt_succ_self r),hlo⟩
  exact ⟨high_eq c.isLt (Nat.ge_two_pow_of_testBit hm) hb,hb⟩


lemma moves_mem (g : Cubic A) (h : Valid A (r+1) s) (o : Ordered A k)
    (cap : Bounded A (r+1) s) (hr : r < 13) (hk : r < k) :
    rowCode A ⟨r,hr⟩ ∈ moves s r := by
  let z : Index := ⟨r,hr⟩
  obtain ⟨a,b,c,ab,bc,he⟩ := row_from_sum (A z) (g.bit z) (g.row z)
  have ha : a.val < b.val := ab
  have hb : b.val < c.val := bc
  have head : rowCode A z = tri (2^a.val) (2^b.val) (2^c.val) := by
    rw [tri_code ab bc]
    unfold rowCode
    simp only [he]
    exact row_sum _ ⟨ab,bc⟩ _
  have ht : rowCode A z < 2^(c.val+1) := by
    rw [head, tri_code ab bc]
    have hau : 2^a.val < (2:ℕ)^b.val := Nat.pow_lt_pow_right (by decide) ha
    have hbu := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.val+1 ≤ c.val from hb)
    rw [pow_succ] at hbu
    rw [pow_succ]
    simp only [packRow]
    omega
  have hbit (j : Index) (hj : j = a ∨ j = b ∨ j = c) :
      (rowCode A z).testBit j.val = true := by
    rw [head]
    rcases hj with rfl | rfl | rfl <;> simp [tri]
  obtain ⟨hc,_⟩ := high_mono g h o hr hk c (hbit c (by simp)) ht
  have chosen (j : Index) (hj : j = a ∨ j = b) :
      (active s ^^^ high (active s)).testBit j.val = true := by
    have h1 := (available_iff g h j).mpr
      ⟨z,mem_future.mpr (Nat.lt_succ_self r),hbit j (hj.imp id Or.inl)⟩
    have h2 : c.val ≠ j.val := by rcases hj with rfl | rfl <;> omega
    simp [hc,h1,h2]
  have hl : 0 < active s := lt_of_lt_of_le (by positivity)
    (Nat.ge_two_pow_of_testBit ((available_iff g h c).mpr
      ⟨z,mem_future.mpr (Nat.lt_succ_self r),hbit c (by simp)⟩))
  have hu : (active s ^^^ high (active s)) < 2^13 :=
    lt_of_lt_of_le (smaller hl h.lt) (Nat.pow_le_pow_right (by decide)
      ((Nat.log2_lt hl.ne').mpr h.lt).le)
  unfold moves
  apply picks_mem _ le_rfl hu (chosen b (Or.inr rfl))
  intro y hy hrest
  have hya := (hrest _ ha).trans (chosen a (Or.inl rfl))
  have ylt := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide) b.isLt.le)
  apply picks_mem _ le_rfl ylt hya
  intro _ _ _
  rw [hc,←head]
  exact emit_mem g h o cap hr hk

end Cubic13

namespace Cubic13
open Finset

/-- Multiply by a cubic row by three shifts, including the case of
an isolated digit at exponent 4096. -/
def mulRow (x p : ℕ) : ℕ :=
  let c := high x
  let y := x ^^^ c
  let b := high y
  let a := y ^^^ b
  Nat.add (Nat.add (p <<< (21*a)) (p <<< (21*b))) (p <<< (21*c))

lemma high_split {a n : ℕ} (hn : n < 13) (h : a < 2^n) :
    high (a+2^n) = 2^n ∧ ((a+2^n) ^^^ 2^n) = a := by
  constructor
  · exact high_eq hn (by omega) (by rw [pow_succ]; omega)
  · rw [←Nat.or_two_pow_eq_add_of_lt h]
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases e : n = j
    · subst j
      simp [Nat.testBit_lt_two_pow h]
    · simp [e]

variable {A : Mat} {k r : ℕ} {s : State}

lemma mulRow_ok (g : Cubic A) (i : Index) (p : ℕ) :
    mulRow (rowCode A i) p = p * fac A i := by
  obtain ⟨a,b,c,ab,bc,he⟩ := row_from_sum (A i) (g.bit i) (g.row i)
  have hr : rowCode A i = 2^a.val + 2^b.val + 2^c.val := by
    unfold rowCode
    simp only [he]
    exact row_sum _ ⟨ab,bc⟩ _
  have hf : fac A i = (2^21)^(2^a.val) + (2^21)^(2^b.val) + (2^21)^(2^c.val) := by
    unfold fac
    simp only [he]
    exact row_sum _ ⟨ab,bc⟩ _
  have h1 : 2^a.val < (2:ℕ)^b.val := Nat.pow_lt_pow_right (by decide) ab
  have h2 : 2^a.val + 2^b.val < (2:ℕ)^c.val := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show b.val+1 ≤ c.val from bc)
    rw [pow_succ] at h
    omega
  obtain ⟨hc,hy⟩ := high_split c.isLt h2
  obtain ⟨hb,hx⟩ := high_split b.isLt h1
  simp only [mulRow,hr,hc,hy,hb,hx,hf,Nat.shiftLeft_eq,pow_mul,mul_add]
  rfl

end Cubic13

namespace Cubic13
open Finset

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2.R1.lean#L544-L545 (via LTS Wiki)
def prefixPart (A : Index → Index → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ past r, rowCode A i * 8192 ^ (i.val - r)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2.R1.lean#L592-L631 (via LTS Wiki)
lemma lower_bound {A : Index → Index → ℕ} (bit : ∀ i j, A i j ≤ 1) :
    ∀ r ≤ 13, (∑ i ∈ future r, rowCode A i * 8192 ^ i.val) < 8192 ^ r := by
  intro r
  induction r with
  | zero =>
    intro _
    have h : future 0 = ∅ := by ext i; simp [mem_future]
    simp [h]
  | succ r ih =>
    intro hr
    let i : Index := ⟨r, by omega⟩
    have hn : i ∉ future r := by simp [mem_future, i]
    have h : future (r + 1) = insert i (future r) := by
      ext j
      simp only [mem_future, mem_insert, Fin.ext_iff, i]
      omega
    rw [h, sum_insert hn, pow_succ]
    have hs := ih (by omega)
    have hle := Nat.mul_le_mul_right (8192 ^ r) (show rowCode A i ≤ 8191 by
      have := rowCode_bound bit i
      omega)
    change rowCode A i * 8192 ^ r +
      (∑ i ∈ future r, rowCode A i * 8192 ^ i.val) < 8192 ^ r * 8192
    omega

lemma word_parts (A : Index → Index → ℕ) (r : ℕ) :
    word A = prefixPart A r * 8192 ^ r + ∑ i ∈ future r, rowCode A i * 8192 ^ i.val := by
  rw [word_rows, ← sums_split r]
  unfold prefixPart
  rw [sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (mem_past.mp hi)]
  rfl

lemma prefixPart_congr {A B : Index → Index → ℕ} {r : ℕ}
    (h : ∀ i ∈ past r, ∀ j, A i j = B i j) : prefixPart A r = prefixPart B r := by
  unfold prefixPart
  refine sum_congr rfl fun i hi => ?_
  simp only [rowCode, h i hi]

variable {A : Mat} {r d : ℕ}

lemma prefix13 (A : Mat) : prefixPart A 13 = 0 := by
  have h : past 13 = ∅ := by ext i; simp [mem_past]
  simp [prefixPart,h]

lemma prefix_step (A : Mat) (hr : r < 13) :
    prefixPart A r = prefixPart A (r+1)*8192 + rowCode A ⟨r,hr⟩ := by
  unfold prefixPart
  rw [past_step hr, sum_insert (by simp [mem_past]), sum_mul, add_comm]
  simp only [Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have h := mem_past.mp hi
  rw [show i.val-r = i.val-(r+1)+1 by omega,pow_succ,mul_assoc]

lemma prefix_prev (g : Cubic A) (hr : r < 13) :
    (prefixPart A r >>> 13) = prefixPart A (r+1) := by
  rw [Nat.shiftRight_eq_div_pow,prefix_step A hr]
  have := rowCode_bound g.bit ⟨r,hr⟩
  omega

lemma prefix_head (g : Cubic A) (hr : r < 13) :
    (prefixPart A r &&& 8191) = rowCode A ⟨r,hr⟩ := by
  rw [show (8191 : ℕ) = 2^13-1 by decide, Nat.and_two_pow_sub_one_eq_mod, prefix_step A hr]
  have := rowCode_bound g.bit ⟨r,hr⟩
  omega

def calcState : ℕ → ℕ → State
  | 0,_ => start
  | d+1,w => after (calcState d (w >>> 13)) (w &&& 8191)

def weight : ℕ → ℕ → ℕ
  | 0,_ => 1
  | d+1,w => mulRow (w &&& 8191) (weight d (w >>> 13))

lemma valid_calc (g : Cubic A) (hd : d+r=13) :
    Valid A r (calcState d (prefixPart A r)) := by
  induction d generalizing r with
  | zero =>
    have : r = 13 := by omega
    subst r
    exact (initial g).1
  | succ d ih =>
    have hr : r < 13 := by omega
    rw [calcState,prefix_prev g hr,prefix_head g hr]
    exact (ih (r:=r+1) (by omega)).next g hr

lemma bound_calc (g : Cubic A) (o : Ordered A 13) (hd : d+r=13) :
    Bounded A r (calcState d (prefixPart A r)) := by
  cases d with
  | zero =>
    have : r = 13 := by omega
    subst r
    exact (initial g).2
  | succ d =>
    have hr : r < 13 := by omega
    rw [calcState,prefix_head g hr]
    exact Bounded.next o hr hr

lemma weight_calc (g : Cubic A) (hd : d+r=13) :
    weight d (prefixPart A r) = ∏ i ∈ past r, fac A i := by
  induction d generalizing r with
  | zero =>
    have ht : r = 13 := by omega
    have he : past 13 = ∅ := by ext i; simp [mem_past]
    simp [ht,he,weight]
  | succ d ih =>
    have hr : r < 13 := by omega
    rw [weight,prefix_prev g hr,prefix_head g hr,ih (r:=r+1) (by omega),
      mulRow_ok g,past_step hr,prod_insert (by simp [mem_past]),mul_comm]

def children (d w : ℕ) : List ℕ :=
  (moves (calcState d w) (12-d)).map (Nat.add (w <<< 13))

lemma child_mem (g : Cubic A) (o : Ordered A 13) (hd : d+1+r=13) :
    prefixPart A r ∈ children d (prefixPart A (r+1)) := by
  have he : d+(r+1)=13 := by omega
  have hr : r < 13 := by omega
  rw [children,show 12-d = r by omega,List.mem_map]
  refine ⟨_, moves_mem g (valid_calc g he) o (bound_calc g o he) hr hr, ?_⟩
  rw [Nat.shiftLeft_eq,prefix_step A hr]
  rfl

def Reach (d : ℕ) (xs : List ℕ) : Prop :=
  ∀ A, Cubic A → Ordered A 13 → ∀ r, d+r=13 → prefixPart A r ∈ xs

lemma reach0 : Reach 0 [0] := by
  intro A _ _ r hr
  have h : r = 13 := by omega
  simp [h,prefix13]

end Cubic13

namespace Cubic13
open Finset

def ix (e i : ℕ) := ((e >>> (4*i)) &&& 15) % 13

def orderOK (e : ℕ) := (List.range 13).all fun j =>
  (List.range j).all fun i => !(ix e i == ix e j)

def stable (e r : ℕ) := (List.range 13).all fun i =>
  Nat.ble (i+1) r || Nat.ble r (ix e i)

lemma permutation {e : ℕ} (h : orderOK e = true) :
    ∃ σ : Equiv.Perm Index, ∀ i : Index, (σ i).val = ix e i.val := by
  let f : Index → Index := fun i => ⟨ix e i.val, Nat.mod_lt _ (by decide)⟩
  have hh : ∀ i j : Index, i < j → f i ≠ f j := by
    intro i j hij haf
    have ht := List.all_eq_true.mp (List.all_eq_true.mp h j.val (List.mem_range.mpr j.isLt))
      i.val (List.mem_range.mpr hij)
    have hne : ix e i.val ≠ ix e j.val := by simpa using ht
    exact hne (congrArg Fin.val haf)
  have hi : Function.Injective f := by
    intro i j he
    rcases lt_trichotomy i j with hlt|heq|hgt
    · exact False.elim (hh i j hlt he)
    · exact heq
    · exact False.elim (hh j i hgt he.symm)
  exact ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hi,rfl⟩),
    fun _ => rfl⟩

def rowAt (w i : ℕ) := (w >>> (13*i)) &&& 8191

def repack (x e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => repack x e i + (((x >>> ix e i) &&& 1) <<< i)

def change (w u v r : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => ((change w u v r d) <<< 13) + repack (rowAt w (ix u (12-d)-r)) v 13

variable {A : Mat} {r d u v : ℕ}

lemma rowAt_ok (g : Cubic A) (i : Index) (h : r ≤ i.val) :
    rowAt (prefixPart A r) (i.val-r) = rowCode A i := by
  induction h using Nat.decreasingInduction with
  | self =>
    simpa [rowAt] using prefix_head g i.isLt
  | of_succ r hr ih =>
    have hb : r < 13 := hr.trans i.isLt
    unfold rowAt at *
    rw [show i.val-r = i.val-(r+1)+1 by omega, mul_add,mul_one,add_comm,
      Nat.shiftRight_add, prefix_prev g hb]
    exact ih

lemma repack_sum (x e n : ℕ) :
    repack x e n = ∑ j ∈ range n, (((x >>> ix e j) &&& 1) * 2^j) := by
  induction n with
  | zero => simp [repack]
  | succ n ih => rw [repack,ih,sum_range_succ,Nat.shiftLeft_eq]

lemma repack_ok (g : Cubic A) (ρ τ : Equiv.Perm Index)
    (hτ : ∀ i : Index, (τ i).val = ix v i.val) (i : Index) :
    repack (rowCode A (ρ i)) v 13 = rowCode (permute A ρ τ) i := by
  rw [repack_sum, ← Fin.sum_univ_eq_sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [← hτ j]
  suffices (rowCode A (ρ i) >>> (τ j).val &&& 1) = A (ρ i) (τ j) by
    rw [this]; rfl
  have ht := row_bits g (ρ i) (τ j)
  rw [Nat.testBit,Nat.and_comm 1] at ht
  have hb := g.bit (ρ i) (τ j)
  rw [Nat.and_one_is_mod]
  simp [Nat.and_one_is_mod] at ht
  omega

lemma change_ok (g : Cubic A) (ρ τ : Equiv.Perm Index)
    (hρ : ∀ i : Index, (ρ i).val = ix u i.val)
    (hτ : ∀ i : Index, (τ i).val = ix v i.val)
    (h : stable u r = true) {l : ℕ} (hd : d+l=13) (hl : r ≤ l) :
    change (prefixPart A r) u v r d = prefixPart (permute A ρ τ) l := by
  induction d generalizing l with
  | zero =>
    have he : l = 13 := by omega
    rw [he,prefix13,change]
  | succ d ih =>
    have hb : l < 13 := by omega
    let i : Index := ⟨l,hb⟩
    have hrl : r ≤ (ρ i).val := by
      have ht := List.all_eq_true.mp h l (List.mem_range.mpr hb)
      rw [hρ i]
      change r ≤ ix u l
      simp only [Bool.or_eq_true,Nat.ble_eq] at ht
      omega
    rw [change,ih (l:=l+1) (by omega) (by omega),prefix_step _ hb,show 12-d=i.val by
      change 12-d=l; omega,← hρ i,rowAt_ok g _ hrl,repack_ok g ρ τ hτ,Nat.shiftLeft_eq]

end Cubic13

namespace Cubic13
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one

-- Credit: @bigdegenenergy
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dfb96faf21bb4ad37e4fece331f65cc4f24379a1/reductions/minc-greenstein-permanent-spectrum-cubic-zero-one.R1.H2.R1.lean#L662-L714 (via LTS Wiki)
def extras : List ℤ := [
  338, 339, 340, 342, 343, 344, 345, 346, 348, 349, 350, 351,
  352, 354, 355, 356, 357, 358, 360, 362, 363, 364, 366, 367,
  368, 369, 370, 371, 372, 374, 375, 376, 377, 378, 380, 381,
  382, 384, 386, 387, 388, 390, 391, 392, 396, 398, 399, 400,
  402, 403, 404, 405, 406, 408, 411, 414, 415, 416, 418, 420,
  423, 424, 425, 426, 429, 430, 432, 434, 438, 440, 441, 442,
  444, 447, 450, 452, 455, 456, 459, 460, 462, 464, 466, 468,
  472, 474, 477, 480, 481, 482, 486, 492, 494, 495, 498, 500,
  504, 507, 510, 513, 516, 520, 522, 523, 527, 528, 531, 533,
  534, 540, 544, 546, 552, 558, 564, 567, 572, 576, 582, 585,
  588, 594, 600, 606, 612, 620, 624, 630, 636, 637, 640, 648,
  660, 672, 676, 684, 702, 750, 756, 816, 864, 900, 918, 936,
  972, 1014, 1053, 1080, 1116, 1152, 1944]

def allowed : List ℤ := (List.range' 153 184).map Int.ofNat ++ extras

lemma allowed_sound (v : ℕ) (hv : (v : ℤ) ∈ allowed) :
    (v : ℤ) ∈ spectrum13 := by
  rw [spectrum13, Set.mem_union]
  rw [allowed,List.mem_append] at hv
  rcases hv with interval | extra
  · rw [List.mem_map] at interval
    obtain ⟨u, hu, he⟩ := interval
    rw [List.mem_range'] at hu
    left
    rw [Set.mem_Icc]
    obtain ⟨i, hi, hidx⟩ := hu
    change (u : ℤ) = (v : ℤ) at he
    omega
  · right
    simpa only [extras, List.mem_cons, List.not_mem_nil, Set.mem_insert_iff,
      Set.mem_singleton_iff, or_false] using extra

def valMask : ℕ :=
  1593351416465458475814111484716420452687365569411769295579188089364794741187817286665966818199483376215017056186356390575574624947162515513945828743667472695276915289138046083482047320770692079175813823805666988930618492065849183868910213669028945388941878442377654742170211611101755004680741700255608903788436877352000781207129929713685850148302189028107029859490604790933712484665806426257441478902534081040611572910216298536907686184824090180573734503134227195502834248356778171861003501542016632664222635733999096330339591987391823080327177431699568968145239262297771147523476422656

set_option maxHeartbeats 2000000 in
lemma valMask_table :
    (List.range 1945).all (fun u => !valMask.testBit u || allowed.contains (u : ℤ)) = true := by
  decide +kernel

lemma mem_values_of_testBit (v : ℕ) (h : valMask.testBit v = true) :
    (v : ℤ) ∈ spectrum13 := by
  have hv : v < 1945 := by
    by_contra! hl
    have bound : valMask < 2 ^ 1945 := by decide +kernel
    have hl' : 2 ^ 1945 ≤ (2 : ℕ) ^ v := Nat.pow_le_pow_right (by decide) hl
    rw [Nat.testBit_eq_false_of_lt (bound.trans_le hl')] at h
    cases h
  have ht := List.all_eq_true.mp valMask_table v (List.mem_range.mpr hv)
  simp [h] at ht
  exact allowed_sound v ht

end Cubic13

namespace Cubic13
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one

/-- Three guard bits suffice as long as we reject an all-one guard.
The discarded low part can increment the guarded quotient by at most one. -/
lemma trim_aux (P Q X Y : ℕ) (hx : 0 < X) (hy : Q < Y) :
    (P/X)*Q/Y ≤ P*Q/X/Y ∧ P*Q/X/Y ≤ (P/X)*Q/Y + 1 := by
  have lo : (P/X)*Q ≤ P*Q/X := by
    rw [Nat.le_div_iff_mul_le hx,mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
  have hi : P*Q/X < (P/X)*Q+Y := by
    rw [Nat.div_lt_iff_lt_mul hx, add_mul, mul_right_comm _ Q]
    have h1 : P < P/X*X + X := by
      rw [← Nat.succ_mul]
      exact (Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self _)
    have h2 := Nat.mul_le_mul_right Q h1.le
    rw [add_mul,mul_comm X Q] at h2
    exact lt_of_le_of_lt h2 (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hy hx) _)
  refine ⟨Nat.div_le_div_right lo, ?_⟩
  have h3 := Nat.div_le_div_right (c:=Y) hi.le
  rwa [Nat.add_div_right _ (by omega : 0 < Y)] at h3

lemma guard_digit (a b t : ℕ)
    (lo : a + 16777216*t ≤ b) (hi : b ≤ a + 16777216*t + 1)
    (h : a % 16777216 % 8 ≤ 6) :
    b/8 % 2097152 = a % 16777216 / 8 := by
  omega

lemma trim (P Q X Y : ℕ) (hx : 0 < X) (hy : Q < Y)
    (h : ((P/X % (16777216*Y)) * Q / Y) % 16777216 % 8 ≤ 6) :
    P*Q/(X*Y*8) % 2097152 = ((P/X % (16777216*Y)) * Q / Y) % 16777216 / 8 := by
  let t := P/X / (16777216*Y)
  have e : (P/X)*Q/Y = ((P/X % (16777216*Y)) * Q / Y) + 16777216 * (t*Q) := by
    have h1 : P/X = P/X % (16777216*Y) + (16777216*Y) * t :=
      (Nat.mod_add_div _ _).symm
    conv => lhs; rw [h1,add_mul, show 16777216*Y*t*Q = 16777216*(t*Q)*Y by ac_rfl]
    exact Nat.add_mul_div_right _ _ (by omega)
  have hb := trim_aux P Q X Y hx hy
  rw [e] at hb
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact guard_digit _ _ _ hb.1 hb.2 h

def clip (n z p : ℕ) := (p >>> (n-z)) &&& ((1 <<< (z+24))-1)
def digit (z w q : ℕ) := ((w*q) >>> z) &&& 16777215
def test (z w q : ℕ) :=
  let h := digit z w q
  Nat.ble (h &&& 7) 6 && Nat.beq ((valMask >>> (h >>> 3)) &&& 1) 1

lemma test_ok (P Q n z : ℕ) (hz : z ≤ n) (hq : Q < 2^z)
    (h : test z (clip n z P) Q = true) :
    ((((P*Q) >>> (n+3)) % (2^21) : ℕ) : ℤ) ∈ spectrum13 := by
  let a := digit z (clip n z P) Q
  have h1 : a &&& 7 ≤ 6 := Nat.ble_eq.mp (Bool.and_eq_true _ _ ▸ h).1
  have h2 : ((valMask >>> (a >>> 3)) &&& 1) = 1 :=
    Nat.eq_of_beq_eq_true (Bool.and_eq_true _ _ ▸ h).2
  have ha : a = (P/2^(n-z) % (16777216*2^z)) * Q / 2^z % 16777216 := by
    unfold a digit clip
    rw [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
      show (16777215:ℕ) = 2^24-1 by decide, Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, pow_add 2 z 24,
      mul_comm ((2:ℕ)^z) (2^24)]
    rfl
  have hm : ((P*Q) >>> (n+3)) % 2^21 = a >>> 3 := by
    rw [show (7:ℕ) = 2^3-1 by decide, Nat.and_two_pow_sub_one_eq_mod,ha] at h1
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,ha, pow_add 2 n 3,
      show (2:ℕ)^n = 2^(n-z)*2^z by rw [← pow_add,Nat.sub_add_cancel hz]]
    exact trim P Q _ _ (by positivity) hq h1
  rw [hm]
  apply mem_values_of_testBit
  rw [Nat.testBit, Nat.and_comm 1, h2]
  rfl

end Cubic13

namespace Cubic13
open Finset
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (relabel read_permanent)

/-- Low 104 bits contain eight rows. The next thirteen nibbles give a column
order chosen to group equal completion problems together. -/
def wordOf (a : ℕ) := a &&& 20282409603651670423947251286015
def moved (a : ℕ) := change (wordOf a) 3582863703552528 (a >>> 104) 5 8

def compatible (s t : State) :=
  Nat.beq s.lo t.lo && Nat.beq s.hi t.hi && Nat.beq (s.tie &&& t.tie) s.tie &&
  Nat.beq s.cap 8191

def fits (s : State) (a : ℕ) :=
  orderOK (a >>> 104) && compatible s (calcState 8 (moved a))

def short (z a : ℕ) := clip 172008 z (weight 8 (moved a))

def Handles (xs : List ℕ) : Prop :=
  ∀ A, Cubic A → prefixPart A 5 ∈ xs → (per A : ℤ) ∈ spectrum13

lemma Handles.append {xs ys : List ℕ} (x : Handles xs) (y : Handles ys) :
    Handles (xs ++ ys) := by
  intro A g h
  exact (List.mem_append.mp h).elim (x _ g) (y _ g)

lemma compatible_ok {s t : State} {A : Mat} (g : Cubic A) (h : Valid A 5 t)
    (c : compatible s t = true) : Valid A 5 s ∧ Bounded A 5 s := by
  simp only [compatible, Bool.and_eq_true] at c
  obtain ⟨⟨⟨hl,hh⟩,ht⟩,hc⟩ := c
  have el := Nat.eq_of_beq_eq_true hl
  have eh := Nat.eq_of_beq_eq_true hh
  have et := Nat.eq_of_beq_eq_true ht
  have ec := Nat.eq_of_beq_eq_true hc
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  · simpa only [el,eh] using h.large
  · simpa only [el,eh] using h.count
  · intro i hi
    rw [← et,Nat.testBit_and,h.endTie i hi,Bool.and_false]
  · intro j l hj he
    rw [← et,Nat.testBit_and,Bool.and_eq_true] at he
    exact h.tied j l hj he.2
  · intro i _
    rw [ec]
    exact Nat.le_of_lt_succ (rowCode_bound g.bit i)

end Cubic13

namespace Cubic13
open Finset
def pack (s : State) : ℕ := Nat.add s.lo (Nat.shiftLeft (Nat.add s.hi
  (Nat.shiftLeft (Nat.add s.tie (Nat.shiftLeft s.cap 13)) 13)) 13)

def unpack (w : ℕ) : State :=
  ⟨Nat.land w 8191, Nat.land (Nat.shiftRight w 13) 8191,
    Nat.land (Nat.shiftRight w 26) 8191, Nat.shiftRight w 39⟩

def foldState (s : State) : State :=
  let m := active s
  ⟨s.lo,s.hi, Nat.land s.tie m, if Nat.ble m s.cap then m else s.cap⟩

def compact (s : State) := pack (foldState s)

def finals : ℕ → ℕ → List ℕ
  | 0,_ => [1]
  | _+1,0 => []
  | r+1,w+1 =>
    let s := unpack (w+1)
    (moves s r).flatMap fun x =>
      (finals r (compact (after s x))).map (mulRow x)

variable {A : Mat} {s : State} {r k : ℕ}

lemma packed_lo {a : ℕ} (h : a < 2^13) (b : ℕ) :
    ((a+b*8192) &&& 8191) = a := by
  rw [show (8191:ℕ) = 2^13-1 by decide,Nat.and_two_pow_sub_one_eq_mod]
  omega

lemma packed_hi {a : ℕ} (h : a < 2^13) (b : ℕ) :
    ((a+b*8192) >>> 13) = b := by
  rw [Nat.shiftRight_eq_div_pow]
  omega

lemma Valid.pack_ok (h : Valid A r s) : unpack (pack s) = s := by
  have hl : s.lo < 2^13 := by apply Nat.lt_pow_two_of_testBit; exact (fun i hi => (h.large i hi).1)
  have hh : s.hi < 2^13 := by apply Nat.lt_pow_two_of_testBit; exact (fun i hi => (h.large i hi).2)
  have ht : s.tie < 2^13 := by apply Nat.lt_pow_two_of_testBit; exact (fun i hi => h.endTie i (by omega))
  have he : pack s = s.lo + (s.hi+(s.tie+s.cap*8192)*8192)*8192 := by
    change s.lo + ((s.hi + ((s.tie + (s.cap <<< 13)) <<< 13)) <<< 13) = _
    simp only [Nat.shiftLeft_eq]
  change State.mk (pack s &&& 8191) ((pack s >>> 13) &&& 8191)
    ((pack s >>> 26) &&& 8191) (pack s >>> 39) = State.mk s.lo s.hi s.tie s.cap
  rw [he,show (39:ℕ)=26+13 by decide,Nat.shiftRight_add _ 26 13,
    show (26:ℕ)=13+13 by decide,Nat.shiftRight_add _ 13 13,
    packed_lo hl, packed_hi hl, packed_lo hh, packed_hi hh, packed_lo ht, packed_hi ht]

lemma fold_valid (h : Valid A r s) : Valid A r (foldState s) := by
  refine ⟨h.large,h.count,?_,?_⟩
  · intro i hi
    change (s.tie &&& active s).testBit i = false
    rw [Nat.testBit_and,h.endTie _ hi,Bool.false_and]
  · intro j l hj e
    change (s.tie &&& active s).testBit j.val = true at e
    rw [Nat.testBit_and,Bool.and_eq_true] at e
    exact h.tied _ _ hj e.1

lemma fold_bound (g : Cubic A) (h : Valid A r s) (b : Bounded A r s) :
    Bounded A r (foldState s) := by
  intro i hi
  have e : (rowCode A i &&& active s) = rowCode A i := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hbit : (rowCode A i).testBit j with
    | false => rfl
    | true =>
      have hj := bit_lt (j:=13) (rowCode_bound g.bit i) hbit
      have hc := (available_iff g h ⟨j,hj⟩).mpr ⟨i,hi,hbit⟩
      change (active s).testBit j = true at hc
      rw [hc]
      rfl
  change rowCode A i ≤ if Nat.ble (active s) s.cap then active s else s.cap
  split
  · exact e ▸ (Nat.and_le_right (n:=rowCode A i) (m:=active s))
  · exact b i hi

lemma finals_mem (g : Cubic A) (o : Ordered A k) (hk : k ≤ 13) :
    ∀ {r s}, r ≤ k → Valid A r s → Bounded A r s →
      (∏ i ∈ future r,fac A i) ∈ finals r (pack s) := by
  intro r
  induction r with
  | zero =>
    have h : future 0 = ∅ := by ext i; simp [mem_future]
    simp [h, finals]
  | succ r ih =>
    intro s hr h c
    have hr' : r < 13 := hr.trans hk
    let i : Index := ⟨r,hr'⟩
    have hp : pack s ≠ 0 := by
      intro hz
      have eq := h.pack_ok
      rw [hz] at eq
      obtain ⟨a,b,c',ha,hb,he⟩ := row_from_sum (A i) (g.bit i) (g.row i)
      have he' : A i a = 1 := by
        rw [he]
        simp [entry,ha.ne,(ha.trans hb).ne]
      have hm := (available_iff g h a).mpr ⟨i,mem_future.mpr (Nat.lt_succ_self _),
        (row_bits g _ _).mpr he'⟩
      rw [← eq] at hm
      change (0:ℕ).testBit a.val = true at hm
      simp at hm
    have hn := h.next g hr'
    have hc := Bounded.next (s:=s) o hr' hr
    have hi := ih (Nat.le_of_succ_le hr) (fold_valid hn) (fold_bound g hn hc)
    have hx := moves_mem g h o c hr' hr
    have he := h.pack_ok
    obtain ⟨w,hw⟩ := Nat.exists_eq_succ_of_ne_zero hp
    rw [hw] at he ⊢
    rw [finals,he,List.mem_flatMap]
    refine ⟨rowCode A i, hx, List.mem_map.mpr ⟨_,hi,?_⟩⟩
    have step : future (r+1) = insert i (future r) := by
      ext j
      simp only [mem_future,mem_insert,Fin.ext_iff,i]
      omega
    rw [step,prod_insert (by simp [mem_future,i]),mulRow_ok g,mul_comm]

end Cubic13

namespace Cubic13
open Finset
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (relabel read_permanent)

def quick (s : State) (z : ℕ) (xs : List ℕ) : Bool :=
  let ws := xs.map (short z)
  Nat.ble z 172008 && xs.all (fits s) &&
    (finals 5 (pack s)).all fun q =>
      Nat.ble (Nat.add q 1) (Nat.shiftLeft 1 z) && ws.all fun w =>
        let h := Nat.land (Nat.shiftRight (Nat.mul w q) z) 16777215
        Nat.ble (Nat.land h 7) 6 && Nat.beq (Nat.land (Nat.shiftRight valMask (Nat.shiftRight h 3)) 1) 1

lemma fast_move {s : State} {A : Mat} {a : ℕ} (g : Cubic A)
    (hp : wordOf a = prefixPart A 5) (hf : fits s a = true) :
    ∃ B, Cubic B ∧ per B = per A ∧ prefixPart B 5 = moved a ∧
      (∏ i ∈ future 5, fac B i) ∈ finals 5 (pack s) := by
  obtain ⟨ho,hc⟩ := (Bool.and_eq_true _ _).mp hf
  obtain ⟨τ,hτ⟩ := permutation ho
  let ρ : Equiv.Perm Index := Equiv.refl _
  have hρ : ∀ i : Index, (ρ i).val = ix 3582863703552528 i.val := by decide +kernel
  have e : moved a = prefixPart (permute A ρ τ) 5 := by
    rw [moved,hp]
    exact change_ok g ρ τ hρ hτ (by decide +kernel) (by decide) le_rfl
  obtain ⟨B,b,p,hb,o⟩ := normalize (g.move ρ τ) 5
  have eq := (prefixPart_congr hb).trans e.symm
  rw [← eq] at hc
  obtain ⟨h,cap⟩ := compatible_ok b (valid_calc b (by decide : 8+5=13)) hc
  exact ⟨B,b,p.trans (relabel A ρ τ),eq,finals_mem b o (by decide) le_rfl h cap⟩

lemma quick_ok {s : State} {z : ℕ} {xs : List ℕ} (h : quick s z xs = true) :
    Handles (xs.map wordOf) := by
  intro A g hm
  obtain ⟨a,ha,hp⟩ := List.mem_map.mp hm
  unfold quick at h
  dsimp only at h
  rw [Bool.and_eq_true,Bool.and_eq_true] at h
  obtain ⟨⟨hz,hf⟩,hv⟩ := h
  obtain ⟨B,b,ep,eq,hq⟩ := fast_move g hp (List.all_eq_true.mp hf a ha)
  obtain ⟨hb,ht⟩ := (Bool.and_eq_true _ _).mp (List.all_eq_true.mp hv _ hq)
  change Nat.ble (_+1) (1 <<< z) = true at hb
  have hq' := Nat.ble_eq.mp hb
  rw [Nat.shiftLeft_eq,one_mul] at hq'
  have ha' := List.all_eq_true.mp ht (short z a) (List.mem_map.mpr ⟨a,ha,rfl⟩)
  rw [short,← eq,weight_calc b (by decide : 8+5=13)] at ha'
  have r := test_ok _ _ _ _ (Nat.ble_eq.mp hz) hq' ha'
  rw [← past_compl, prod_mul_prod_compl] at r
  rw [← ep]
  have hper : ((∏ i, fac B i) >>> (172008+3)) % 2^21 = per B := read_permanent B b.row
  rw [← hper]
  exact r

end Cubic13

namespace Cubic13
open Finset

def reject (d a : ℕ) : Bool :=
  let w := wordOf a
  let u := (a >>> 104) &&& 4503599627370495
  let v := a >>> 156
  let r := 13-d
  orderOK u && orderOK v && stable u r && Nat.ble (w+1) (change w u v r d)

def Skips (d : ℕ) (xs : List ℕ) : Prop :=
  ∀ A, Cubic A → Ordered A 13 → ∀ r, d+r=13 → prefixPart A r ∉ xs

lemma rejects {d : ℕ} {xs : List ℕ} (hv : xs.all (reject d) = true) :
    Skips d (xs.map wordOf) := by
  intro A g o r hr h
  obtain ⟨a,ha,hw⟩ := List.mem_map.mp h
  have ht := List.all_eq_true.mp hv a ha
  simp only [reject, Bool.and_eq_true,Nat.ble_eq] at ht
  obtain ⟨⟨⟨hu,hv⟩,hs⟩,he⟩ := ht
  obtain ⟨ρ,hρ⟩ := permutation hu
  obtain ⟨τ,hτ⟩ := permutation hv
  have heq : 13-d=r := by omega
  rw [heq] at hs
  rw [heq,hw,change_ok g ρ τ hρ hτ hs hr le_rfl] at he
  have hd : word (permute A ρ τ) ≤ word A := by
    apply o ρ τ
    intro i hi _
    have ht := mem_past.mp hi
    omega
  rw [word_parts _ r,word_parts A r] at hd
  have hb := lower_bound g.bit r (by omega)
  have hm := Nat.mul_le_mul_right (8192 ^ r) he
  rw [add_mul,one_mul] at hm
  omega

lemma Skips.append {d : ℕ} {xs ys : List ℕ} (x : Skips d xs) (y : Skips d ys) :
    Skips d (xs ++ ys) := by
  intro A g o r hr he
  exact (List.mem_append.mp he).elim (x _ g o r hr) (y _ g o r hr)

/-- Merge in descending order. Soundness needs only containment in
the input union, since exact coverage is checked separately. -/
def weave : ℕ → List ℕ → List ℕ → List ℕ
  | 0,_,_ => []
  | _+1,[],ys => ys
  | _+1,xs,[] => xs
  | t+1,x::xs,y::ys =>
    match Nat.ble y x with
    | true => x::weave t xs (y::ys)
    | false => y::weave t (x::xs) ys

lemma weave_mem {a : ℕ} : ∀ {n xs ys}, a ∈ weave n xs ys → a ∈ xs ∨ a ∈ ys := by
  intro n
  induction n with
  | zero => simp [weave]
  | succ t ih =>
    intro xs ys
    cases xs with
    | nil => simp [weave]
    | cons x xs =>
      cases ys with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split <;> intro h
        · rcases List.mem_cons.mp h with he|h
          · exact Or.inl (List.mem_cons.mpr (.inl he))
          · exact (ih h).imp_left (fun hh => List.mem_cons.mpr (.inr hh))
        · rcases List.mem_cons.mp h with he|h
          · exact Or.inr (List.mem_cons.mpr (.inl he))
          · exact (ih h).imp_right (fun hh => List.mem_cons.mpr (.inr hh))

lemma Handles.weave {xs ys : List ℕ} (x : Handles xs) (y : Handles ys) (n : ℕ) :
    Handles (Cubic13.weave n xs ys) := by
  intro A g h
  exact (weave_mem h).elim (x _ g) (y _ g)

def expand (d : ℕ) (xs : List ℕ) := xs.flatMap (children d)

lemma next_cover {xs bad ys : List ℕ} {d n : ℕ}
    (x : Reach d xs) (b : Skips (d+1) bad)
    (eq : expand d xs = weave n bad ys) : Reach (d+1) ys := by
  intro A g o r hr
  have h : prefixPart A r ∈ expand d xs :=
    List.mem_flatMap.mpr ⟨_,x A g o (r+1) (by omega),child_mem g o hr⟩
  rw [eq] at h
  exact (weave_mem h).resolve_left (b _ g o _ hr)

end Cubic13

namespace Cubic13
-- Prefix words are stored once, 32 records per limb, with the full
-- seven-row word in a 91-bit field. Coverage is verified at each level.
def limb (j : ℕ) : ℕ :=
  if Nat.ble 25 j then (if Nat.ble 37 j then (if Nat.ble 43 j then (if Nat.ble 46 j then (if Nat.ble 48 j then (if Nat.ble 49 j then (401879033188122750299498017028431391660987022273781510314292833621435686788088969615552667091705458950919790952953766366363273527575706683628525541212697665385864520105060873433937596239117891397143942461126464771816534774270022559732940533658923648159024921008981711868193390353933990001814142921346331686758171571995385252435921768494339988487925686860539275092636845774214851865436217741413166909836841992429139952659653061186919663414919666550318485229346051176610879380521528334459769557465770997821770224679488216972541876831084987241302120730742971097503976138858342451690054296637817676198118436) else (3478495156820032439999788491964154297131911492302319598409849229323786384060735042515625369756578598294040522543791310907538150915234409257528473054685156661657402527992553835956775315712326037876836882136790155256828054881676599272792325611485825045201164277645587484742496302570887273197976623857047751577213779282007993704039955702613784905949190715255044782611091146229993505382883005900776781845780155499365219231741234660241152446082722112368405791820322849481645699238847373432267154894007426706223364973205191625821517213364555194273454585039769471671979179291077531330400803323442287238008161575264190478641566924740542894289276213890849032845948891711367409370593987239492591295519325614111797935970191342401106601801810255693324833263736523026796111460576549935783745584909061902205298710276013438868642069715084015353202198308753593103313114776295169948837304862080)) else (if Nat.ble 47 j then (3478601304662122530305161655700059732557936587449600256222885470453686588669794915883045021034899761561524127971928111714641002278625492851409071902560092128986901314756982274586171000308378953673624237841054639584022471769158366710557132222681056867783731177531268476208088113277422442309914844501686914430948230661055537277796552714905741932121587841816330505502317258653961353619035263553230992283395014254470251870875387555992752831815596696957408393669039635802138255209957501573605428314723055272439621492256510534129939624371572710832296211284629182118058167919578045327316165882343889724738685978904009656502362925423180908200554654059733656209259432496580418694792492989848241788894766978947370906405463721046936881799268244202567814696849911582715664007762419028619217128489829556700468690682126828681950957982862887679295794800200472972631987709112161427904367493638) else (3478601304662122557026822325279864210136108358513061967959932235485403118671508506173344687382126279516018204685231830739874912417155003503050926029710127738477952701308396462038639840534687190401067661152973880842567932240299904195988844152609025228060477877088465708932990125713384446843537889485245385323926869129695062451402899116168547355065208840126694084248743628570779594807580478770758232108501923669723492227479354179419129023073186137397263561355544278117811400190381539191851322011976800935288947234455600914168273510400245815017738091284890098336935092481445224101893338822105136618192770365236848980373695410734231090213038768787632290023812252630712349025184052942583848151992199392603649280940604701758202812992992964196619590814059583412807229011761438921116583044515236999635202196081692166332747067765674394655567535366386486037651013573829461760258722693920))) else (if Nat.ble 44 j then (if Nat.ble 45 j then (3478601304662122562197957797671737905884810215124998948504911136015258115100015827261256396645461799770545796792697751617605308577914606621055852742262447945556398973159823674445571650939767150503427981260296649411654809838718887892786187679493334648143870687791650986591512049997634071836497284308762442423283260122345136164493056912276202011293044587080824505297174873908206914868357258308265712752442804268645796382811762573170366350453156866208414622104548485836573968579932354124241627210872183312904006754032426393101592392786699050241703921783321627435821056485471643547276934325146100296130851410493512986227258012035012815435619392422851503602107656262546679974991760515643239845361967719170859567679730429999726898457895675552878760762471597639273674082633176117879872337270063610662813132033947392945248816724877960635994029200501285443008578010033098557985582088752) else (3478601304662122569094382351636424663435184489034947851310024744956528741369511390830091068835846236324553893243505445469931924407489988279840555913175743219685682046497404526831014523924603237165193575584269090428866475669100264943664759877309821151034903600985600022650715170987978160519470850860934754453143585406311661629598387253671603165199952095174742274553504157294496526791849783933332002688618140474548847270655245464563173294599616897937811646316806099437248745151482347229612012746497225573845398430201081273015099084657258111963602826612748899897041722566643065487463451546301714061450558755191284969206012098800100161651617254442469852286766660804548249606074637092062888098032712874318682450244908257314075409261961318959662314785443798872119780020523299608047440621434337968552524543614344619062128217795090697192815981542625044235889384047427798045709771997832)) else (3478601304662122584612837992472192212385696679524247772823780221190138846529053964238688975378399182503587581792766903514463743515361052561891387072633834516763599706186062774335970182420337679845642007724397428875420166750521379117907957644626227718863767051036882287020305955980557520575993497366157080022503895057568325697847101403273783413352645159179472379980205347067071148906810005574374403463233251090972494063683888488648003050990893485012233450518741573370231940226412232244062391167293073770195707005939190978394836812650423786591468807163508885600456453012308081099133912564972323517269437098307465255180646098209920561946159587678536316084266222291838628469878840326621298253379562444968216613760259743161117527341576300203223250363151119478327404674683220460624436508493635912087594170100632982559575557180889172095260782101053038775265960487195470464796270396048))) else (if Nat.ble 40 j then (if Nat.ble 41 j then (if Nat.ble 42 j then (3478601304662122610469985831446012528049832613142720043736534059081397946400941950331002323737694650556607014363136541526825982763048330606695261192035018256922255140089666094710196218402280778734753833905410900205805014960878151968181072350189008953028067712097617314629009391176423392130139826027531252444102956678044290430013148296521935159281247029650082956218300921543724505989694461750929644050614947826597739879131677914167402395771033116674628556394792868798519831894112268009201609402963022689209288726627612713095071770387478210942551950926960533093411790144452215928339310611417885381910083892145939248370938328633349802351165827174199555486701614229900695566534884655420581454936839555383568449529312724520946476702320002937745696134902869411827624910868578897107901732220450668259969529498368782310231297529977142070005041675956440535271650774724458539151889138272) else (3478601304662320258137233993426606320451104406266696006569498636569773595072534020094252377825932853298590133753371763765068513213382569364768022408369702690319793680398344398231666934438141203114961152788413003228910990323279839984580976453854426909163794942926055142985782859691613190096144868671270211960304411697145048905913038596686500891151759515728391360317068264112447969540241385469962635654386030544683858356195436241800950725095753197366355783068017458116232550653388993007123784531594017859316844314411396536525868328377598586766290407479120500939773368318454653733651657480704809926764457007452574962847741993010803002619323502588774466530669955418001724990876155639504883073136213860066011603352900137565713192853065462142275607746633382957995180939691872561530824374290464411967455919563570483597774550802327280099890141864000631802960203496143859620195837608608)) else (3478601304662320271928295250073270466765704257310028818147504910100552674291937538046838435407159613046480137589743963665434845298084507554905050672181811331529444853465215230040128295472653961447999657095911674721924238328040794573634027889879136708699320128008958259973859161560814706983140653214585590686801152541238995546868977726183325377435281955429466384930781532484956005407347263011696079220878855119584897055100966620859093893196258801809371548850966576297236243603433211220711024046034195783688541070096476080601018479522763018101776014745851443878301728932334948071754187499370145389747510322787627158101030608572127594814341020422301315317551871015638736512458822590653994319934874481677685578813237954407511156667339630533963229234244389693498541128040690914848211324747722833415602320959108177863547309349923106624404559529944376539601842710897973662472179417640)) else (if Nat.ble 38 j then (if Nat.ble 39 j then (3478601304662320282272143298168559474450074743988991570165647864340630202223274644142390940913220611013383532322951616293993626757155810967985809651923576436398284934758071355870190145036037017677844646875323433365336963620609123036503710805172104318059145928123995489158032458358425493909910720122247976110379320012641771187268668740502672353964886176681394014492711659984725799798198546805256856092420017078205588908495641206458646161954291402632390125367664106505167033532894828885860876623061268093954961602127219076033565525936855693728402434392035004598563769805016265481274951362290660894387142926105079230886545504609150172872843080554767821077839218841482926802167799330876472046213464282881118831605725468038561315330118028214127229281812032050541506649231979521713223185440286331309077612325661518091244749489217807095727766604932315817647387980967004590143190860480) else (3478601304662320299514310429185216681192354443686383680767564323711721506029597164532683767702573533208576830554363680378757646009125712820773861832151568482884685606203687116863061634360610080993899014978723545842594199642702642532953587924949601379116528854729964675749762953370520833651605713559432165673896617344125663289162851750869957208351110326344886252414628992484033772229377624518798347339466262036814172694700298140937284826967343878349605590338015168627178615424518355407985324729044515048801032927179730768469308625245749577898495353391759460671857003355051174271989567697007953945727135780725169278002369912821385521997920615746258361021667952411756661781352508155526958373411778434123051619450772832428912573969200779933005639346114935604366710216544415632251348187227502523319868185580420919702216548900224136306816749732614351724658903248152007247348136935984)) else (3478601304662320309858053597797413887081952868268843252191694364329007242290547258701637432750683712790237793408819212725163259427938944368507066846214989808267552908101961322115285691379866462907974606203576949566224278154327961877467789505575514664558009899604153181657311836690019223336834260242119879689925122155065647035511777187839578622973374072821506627520993418819338164996461643057886520633612415264905023345990918813544362018010069696494872493809475580487882346294578337000894459640160030356010269752591481517318225623189977189599165032423386503376134053077704830308435369807014043776542785635785112388383714577763141503925628955669044850664546983179361787180552179184826976124025438438747257968715264501423714087235799491650831278225898560314765919447241377000643650292695801615044996133275063932866914526742746046236049522498966223808788857520365999597464416813640)))) else (if Nat.ble 31 j then (if Nat.ble 34 j then (if Nat.ble 35 j then (if Nat.ble 36 j then (3478601304662376764855935494792787215730826235079397572661871363490325387492900801975886971769254555769845673738516064577010422576506360572165132590361381084268050312213858899455341393801018643004959628286102962441906341010141823856801982284090297948623147373689361933962816074433990685183672882501784452264431534706440341926605427191483038558771292862873670529170743044506148723477435007219314655885758017809983931417802871246907558506848451885475152542407558762880993404618871589782853278457872201081347647994329476415700744940109549300052769405991216357754667521595730618335330508235796146068900162828009072371765678423566837227939985835833867813527671764846938757976328422775105682690520614093182127733913591700802509586390067952331427116063605773836010638177569241876820214138264509233856000223274861365195214328336405119502052223039358575389559583958442686397640289813088) else (3478601304662376813127648267173088624369098248655676847943113284985377785940948543868458515596991910416687320324805861444108869640437947814833902221505559463082816198199095674950077752535274947317612357172391058988506972938209464755481243790522212472313162998853012805204701992715852361489124136513002393941580681401731826989810094127949656127771683471449709176919790852318760850254378327394860640206862133927285862633723089221935830254390692900742566511321988427317044635649415551377707077550945714634579449229594890129611845575868525532750741463968535988616493003750850352213774423363182344438741400138888848294300030935215252580431820642960651193873295687022796856324313156015989190082693277940913297842580950388761085306486591825925179729170939375264986298717785094320282480546684962732833775573026615977516601692669337368883650662710031523517746765610862543968668508226060)) else (3478601311140872689769313367089590581541913661034095575462942028682605850212472375138823075442512212890649377504074349535547043903903951362386630882843548882933774689800153432279026247024433882670520085797355358219122502106622518029584958145487083572750562553521530278682952578745463531047254393483798184316626978999611620681220128981516608838288609988083594842782634396246022437227140377644105039699141674663995291163419879675967557162863668596136579255053037423076414838463221537314923490281899083947964551423201601135972060143072855179933126302079764414842839711650471344514471197443985950923947816072057199574408538219079446885151900354103970886702237868922104576291354421216345999871421869767217988971178831158707311841500712521519892674762221272245268610539319564351191760088230646635929816975715034396887479894613336013510894844377015287103151434320838772961041183277640)) else (if Nat.ble 32 j then (if Nat.ble 33 j then (3478601311140872701835505426156095214101132944140564424541293512213414178638367968562287513076968483295180016813127560287978693822072713610725266960033531092280757128219772383581556371708830200618485484607103755741823126966767451485794856790621434659343583132472966605072039454136264584068801464376397837564113668597160531185184179414168805908597078174807040313600713736377567334530454219708800179790404561929028982212312896735195476909224581069011318585584460525075726122344721612674761426152570543334001013426558806680469031218823687761364411126150914411074910038246824630485200324438532863337184128751528901680291760940921219554257874449842674529240007229702356881259612810462922919153126813729762537039961819000290406563609100305058378287268508494006609474190439043524548994899413921094579054231232540408262402325693127272511247132592378709664114991030170015824908776899216) else (3478601311140872701838451800446080847449751845681483048688044203158516535730541420957502220964404397009835933647285009397870898134250463465201739242371980520136092389778857178480182584463678838650055113484955507294913205641784321845586066445529189162056239601215541187237814029580369981626947375346262107662900295339085283720564623346417130916755032804058617437166873132521374516611777285686355705066202079060199855456466983645283298065704060583740581124271141254524386329870911704582449330370563875352314022337510537111875179376956514192636897450472166033490281720333467712136956331351137874483270064627349971742565889212601271459733495709968137964032425613365907778838576019602365810300689353327055479571836800002170026474801158644107962410098593596478605625735411170859679951689518492062987319584934776360949659367014767215053982924257522658761874557136708561361110494347800)) else (3478601311141042163378258701044283251513637541061825699092038957762628887130156881369024812295186573758337085486790051770945307562133080325627953766856848335036080849979703054555851761778282332042510596752730879549586242423624863233527676542310430925242485811807540636440617561500210695528293812814828655738178538265267880797143162104089751230511653804064863261600987532119727544895446558994226435059121624940833358754433831840267922614544063228954483112869646743706573068253176176725371671869620940912071146896151273743551623975155495723487326192948223169879790492342319866501285512088082277536048671007961126312467804821793137677637034428500939421123503342135892933712679897475560414056484657697545671716670719708471880431642475770117028140447891247353434304534902378140668851348429929451471617566414356293436827061368662210437426083203709195465396807908396803786021703909900))) else (if Nat.ble 28 j then (if Nat.ble 29 j then (if Nat.ble 30 j then (3478601311141042173721159937420006749516834485710039524252203235423584388890668937640199403998463920545212879538471278798414667747091037035883319860682388715142073607253444040838834349422618854326285018107684277898551014262644720404403255497048859267539602151310142250948577320668230148352908362397424014427161433328319548002084209735124404130685245559207513469842954479756318566440668355288279582791381775681033621397233538010732362203018180980433423356418759557676105275769133881239801195239004437443704692230868085840992498589271053098161889484345977685316261079059271051052965507744445429430706612353794727019822416300689225217594461589286420627137157931824499782944747544336795859108312079265264165514622551190075076503744960397860848027311641791057065004717331097927930928760450547680928537019308992076613043807066147040506898271081677460015556527155636443352772080042288) else (3478601311141042215096763147500962573492490482782588979636141345986081080555206147081952501413700379640622347760894083224212762482901929505802817860109174233343305295099446007108562709208997426489905909484231425967181646339911193696091805808690674728485973060932139713011012615485819036691956820441070398959694771736017362583638641852920676942485773168278601112133230026149934888951426735227307899388012492152471031203539479653799906434210993244193299288955936412235855890895273976457513112563300504537812461392166757823169916201731375211794530149793666261171552836962342184590241099325369503003842750698984595900843235076903657272320953777828938480149851099289976074213387930382950945686284224464848698037851433763299922034517701686331605280360818210855906492664862804956514645211591622743103832885845527168420359437196587825287737701679046264447981761443729781208041824846120)) else (3478601311141268121295969929781948064085300411377983431571708439249178216107333514344034036922388429508875019192808018273436715610019557526761966036278994258331638737833425092621251121827394622812710810409189584275070171384573003447695234829342124545676898674003364607685720067037940830371304144436418813609674023309054824067811803043462988286111768915043515597122483742826785343652315799148603024996593259688749982159283039427584646987643035840288091458882430179801014595546147880730867161045848488702629667783693971541415199140841286966907730895330786217757888928199373213092914704312130040764408907005712033610753471939001810761229912070547887351958407815002173695407010219735314956328595537382404517385856789413083951635675826962293784212625785175779629762875565748106319474154864631783983862134592103167848074417577897097860243607024050439001831608903166693874697635103168)) else (if Nat.ble 26 j then (if Nat.ble 27 j then (3478601311141268131642659145156506282547598726101757874897643075551609139667927866559635998611149552149591152367661140266875464309453608173194182486604510871765728559646218307090071736417006257519856521731890888761750530276228906789734093864005764217706119038364354436993999102120025507987292430399144648521980087854309832492836918967333723424622848478852805610236414822413960938062583444875391112232635493230263240384381901495188894506178875780692732762961487753506799435241444794070061115005832569004034231065209396651380612050723975673632293706266780862348913280848370735708793459767805014264747994661182909328927567548416257498293575806443898262920767143243090961947083470957268601171458380224476319456769063454043927991169039736764009856458594864275230380077374184719774405248544847323558651130961575471899897215641697178401335308444380005754923032979756903494724382359664) else (3478601311141268173009845055837465332451680876594362707814933696587649104232597998946636512686074906556141097944193358913049436887344810896599475817344249552290169576929207718841255839998889983343235269461319197144758167344620817145401369762896108959759737562349469098241849889893821493648844307129614020310742088247615510939085210971042687924240616674688198523355554729958233340843931994652481545685287338298023991340022680816275306509944888887973962263182624951926279766398197089735254577932012862261878980913715645258288227572105861097476022085463550233083817321948642752442832340392238430186632350231772410877067912067460549997934380455003256163597747529569455715061140225855444763278862460303071221588887930270571185515558434098896891977582346909476791236857708640855090503407466662876444092832904032124925084900122360353247519949098217573988530775712536244400701483778272)) else (3478601311141381158866388344088499948642375195628961687038516462380688545466277348095482660627984433980257824192521219121223958067265955171534627280384388668823418752601603644391044489913037151629758149669865098029457024902726702107219898047877298792828391788799126422656224476983660441327340536788554954163142841823148342394186882239530652248513615485964655293618113986390222667612265470891551575312106267281490066760828916038243681672406199276867915479807584086435190708036350609549197186108071915771846725292165461850156705010061585595314889968847880102751883821648521822094147736010470534673880352774824786065795175676321862383872023053254241202578996352963231698677113357979566114961986480469419013914536142211826328890630871897956233930468166841153826431045795058761537226908320542998201965287221714380114389434332439766350496515107588609233185685928931289521561543639376))))) else (if Nat.ble 12 j then (if Nat.ble 18 j then (if Nat.ble 21 j then (if Nat.ble 23 j then (if Nat.ble 24 j then (3478601311141720012997115262207724926208393934960091694838529613627126752998186071261634760610547119192065634505566368176732993129673836946555134925742777373156960622966142147598461506677323840059857421303568543426517339994204766124069328746448277330994359795563754068822876856746274426220918192684542135063041448081816114195677280278702951089752495324186441923109721139047020305853845192323206751416932456843796108052190325296558897061987215799199604343614152903511570398050704280051237386003556387329812791561697801678452656684826468929694959748370882933825530831131036798156494143701713876759074669981208526204893674863211237930897716869186350215698730053764860589996855223102876818569829965810116622184719806173770631935871979936053713110599329138136847296388078589966592621935573321575886854095113543280735406852046885287261224161462251912573247601571587557558491946549516) else (3478601312992880234883108480793035939837396168129134478624244087053789531701283174659133453283791268260454062361813622385504790035937667812785128997676276781143054992234318970943386732535452358433991092001189567058813043898323116934804601486877673719834377836386264810702500208690630157090128590557250913873918375138049431330028767099896743542084648461749158867711025777328452722562403512367714212242461888922282987647790659793938771321358954619145759918711138984047488718624188250890718515357967048185859264635668004647493787683219650031236968848578080814917966196099954981775355708944489736613449888580920048071314722508096259928158925555072874739616235304303244720863250725187115957073782181388901481387487772712553999868477322437632760131376578276082504260483633766078413871104951363078439093732203632296832294915960116263579563654004674951799042601854239696578015818023472)) else (if Nat.ble 22 j then (3478601318544157924636200250860648755053123223750963456421782044784399789151830685342194230082712258781422149765218427700497989026080591231402988879130881748367076032601377661512250184156625988523708123398440612497443102765505850483192873899528877463742043502949639462700978241254620277153416877979883676516413199054419563926133220988805988680389934399050716279341472785524999885511691788669787486107934973178702934100595511336040978650613638343770636222326091253361863017883148227300894329313444119232383598262899797229152594773594759452167451226873222395480346169730124858387781830051129090086745766007566101321475793073680227251275233624203740086959940947195277189596437611328726743696668574038519064851449278823521117795800118471335758299745431695938966024347721565339061103690865615370630105346033314921928869656113514949110733589821622938105530080416214293542015603179824) else (3478601318544553354439776533325863681819485081216889681884953082420924350110953579537679946850285133275943294653413156165786306032236753446277055396487681100386976717075237922377462668452554011885154947150441067046436758331482354350070260162188908768539506721728449783062171512871521779515282543267942031098258418395945180386223572087462592793112935371182697625146810668504224069080936209072124702848070743790516709910484056569253274395746112807905396881058723463626455199748182599423980579827992658565037554368954671666956199710059934359832348928884357382733456625517305355695238876367412776215533776156434049836262882419785543087855038262851429844786732479207657624194745756981219039248110935112798966967603492434070412440262449182913044490191947587220886919379745782602609294893618548647464040623424872845031007294779991283307776784238149870136258965436556067760730877198688))) else (if Nat.ble 19 j then (if Nat.ble 20 j then (3478601318544553368233047458303087036212635722151214152135783133807694410346056203367489755219575621546494071494285771763264686159381492723877642537131898458144707832103067892274712028424348002690362522973452206682940723342861895740685578010384845897839071218177263271563507018653760960086311505301089963943303360032262475525956253836218737366677348251467965332373884107276037964348674183647710319233100354093400780564506983142645298712046195282994763847074670509608144439828174581653107836422491153096538324500936646526522714004542581149016090795989375232949228061352491693474526643945210550770172109076457790844553446724241720277016107183855510613237291777502396793611814023774775042334629804323608382534460184199104611764259098088406714641432388477253445639826581801737874556827220772582475688726329262687616489817992765376872955104628114349822733692396332879062164440875216) else (3478601318544666381665820607599132978563503414131956701256469246331152941372254145139344714432877664420828737637148320265568149669761613864075370076789421927514415032410724307271513865296899416725886099657978246519745984888994146564992840606561149032892023989299693343341184809137090001349557397311682267862025492425655586487334681292309721380318677676643714064079009041381862770931966876843607658361330686366385135923687222457192389690114520905795959480121866276775297660624496589000639976811755473562614081165583823016301169075731576556391564771405201368910651313029062266256437003048597015721023691946439534875265369217266393022427829539696896486836013673106226319174534886796284957795724657712328189484617621176962902446541228770522666072003706240831909432364153694693440307877371365392890949693584810000946135245054999792045925273498079127566875738549725863681685162295944)) else (3478631634997145281417840826122690823777384372587329529227108867581399068272910453751845283564008383728678595476026693991586889707678785961860120112751962618199540242411205280503974983719276954952997524473046277299802742379803239287465304287836642499198139053889640271719907599180755430505142695139896523987788507587483882361752767113926104635780933254615719676471019209831006154884701969044393979492585621296508540131621241760503248233258050363118737116012055527401020934946800186012235510065435319415523367553584571734084102291793267906142677547255392594099231380610444213696662265898028068238166585669616670881441625732107340363861102972251181756073534918534116264897030699608349405626015740274201326259200807318147951993052137697494318756280813674399262986741317338309839074352253984304651614238161098962267139647815722255542456964172924584578742092593563108069060374561048))) else (if Nat.ble 15 j then (if Nat.ble 16 j then (if Nat.ble 17 j then (3478631634997540712944497234684401425955632764625521496738749504577194766204606224785719528161221117714173532417032315840811802311134550178008499841386315181217490148617389961137117109496395301133604730180633409309011510287267139874038935297291996867232497936981778719830032783891264686180743812378458776456154980622362525906391574512460381565283791943168154221847044927337890399741454889117488589171079577720895552581265405728668575070682892841846362875428885848486142431354176009359991864432862261404509440564744495379524191023977655396818769855520897172835164027897933686753851676833675632250996368184015499136964520714733122408872557295728813837770151793389031398776886096576255374438524491861207602927531107183566459463788055485472855548043562295470733829565122425166277447172804207092727160320696427966300701546815186063135944154084145970352122965997984057958672899768624) else (3478631634997540737078354520696072647702738486820706511167175765787418533140149781734643675556026656680420781962624584261057053490602379664796136062723135951545441137739748219454158119900393721690417378570414129039293887749793833718550056860920442255705711447337121621056378287643961834126312553993714798567224765566403055380389538249933028786858583972110913660168493995526786532654385659072922459515091905125503561491942806239320618671563509466388931894966284175921586680008090908552693691356087817881987695405080779713976573475969274725549935548583217768992567639905417676667421104185625203779403531415962530591385485844461639640872915645546409539400916289500570551043024467160217508339744573854156340376475669885105235970605870768067956993721802709667076587504052533276852729060929175356545552870883207201352900587503326189426897535057210007673934296490446704806368432619824)) else (3478631634997653702245517854705692119433769637558037658564227206724977818431317787474206410265149115195209901543701065469272938054660031152385206284255790687532833754367013013301364455069092786267333005686340299327211409069249885562779475902776084733972055636389458182534575286527194964892078080103494227520764628301536078563603462974967070711369123944450332052105633248879228233886544431513926869822685855815755328573170532040325550516615102135581338013839372150125763915680275124670106661678706576750724487830634329908030409663179410971431147486531375200647420680317489579118801875376939324732165411936256326649711030473707953363280630140748047998317018821975206513053938751308102181617578334832670855829793643612876403352682642872063903355668584893846472097136722200440237609011996585202489431171415402439205254093228178296651396810175512577257559562451966487260304704668000)) else (if Nat.ble 13 j then (if Nat.ble 14 j then (3478631647953741713513524960623881215890304007793188224240568305032864862034827143840620372469438498895404230393391345580440566367089867336742853818289704959329313265018960997268475283294384214738267778833391586795579592161158981386378126533116200463876526832028833840441045371025846955404583842125852754789299364175745526116885791475428872523570490874962808038218815157369523409644259970118130849709178980415845418632471171560666847476448726013773690242553173105596104855030128483966479242853564454749820605286580611574541625350862516245761220858939063034583633923320813869312835696058508164356548145809168202395719217337076908331269103548569483545538962830593352175962086636013299191625865321902475668382055155333609887094083972745029405875420769749023078156543596577953016625400185816251026559258306136654573289744485882624440380974744236926327457993092464775500627220890016) else (3478631647953741737649907574530922633519318329945128720295327515263670150032915164124470790505110983338483531288949192760464257557074565194113507087592099479665502072717436674528224020660728823123254062830502830967489282096602662212141553915735711992463817544719128307532781183165124853438685412343918357881322012816251051176002671210234852098360572400153607311159309254510413828809288041040716780972413329813696923231989893321162963671365529532287499263075455659805855413937116733457264283035343705811265861763625249595439250738278594968249405655096072560072051201532547585965912039183699046782012610738225735790071139580993739976406750080753558582160996035101451460497241142871491252082420271598404973145054742580655061210759560530812243086149521360824113278192876552247736277202848294567981870441318300600275192367285638549462214684695776015116365606280036424740541087023366)) else (3478631651655384324913135724815724141233157920313096657060119452223031062893916023519311182264517681384460549166667717946310435496242417095030436840345769406938729213128011350715483286063764536912141893979402598433857342433175362242659888538600126119138319702685427496203389883607475180983780861713807655657605706721757114032075643834462946094973394277831411583435838234564411727320090894594999025583206396149281816888964636897599236754109014233337599520547329422453992946209564082790725726640672012300844720428922267263064665175491514258023195531747854953883328295491513811739709062021691904174142661299813625678480061940435799657877870141353637980906128262328203616274985048972937303692895198901167570077693428755978565196625916385072888063315138890156265814324022124576783224700025796505539359306243869611240432505794769360398338721530934412918491345158611253178736363832592)))) else (if Nat.ble 6 j then (if Nat.ble 9 j then (if Nat.ble 10 j then (if Nat.ble 11 j then (424620990822747523940968532587219307755686185111462279303277830640373184303996537838919257292551301527796194478703284704420310934891606183615387818296411364720146019647346556389513895069209203035849902926745952343546313473823371429609169498524792330395278745505295228645273434323015212122111603269411227387355136643601217883644267354654379833352159499153907517488521692301608902759113576215504813613731369197523000813238471195262314856968021057399474047355524827407572126429005846062036495075809832609661989361990145904809125626126939243331781227093487737345032112517425782137397598037425392462492125965604650839184315571732067785281794946791658856690602308229408105901247351371193287756616253468699722740648598269903098863027270127981904053008120466534126093991244444198974789492672038736552151737080085552986647612278819012990803960744486822415268283644925851794172675336) else (424633948323013010816919631361875393182438429073729765599375563095404811750452144197778646387677388208605654718443965512636203242874608810083212068964098514998546539601086425902071974841401229850182493955661973810681110242583547260232095672313018638157737097887708801527867222315971549037166498161173566313777072429005746512205684879948146923740635778240611094335931136762250104200118424588218709177457952245350822037417483305356438305503598728736444593006688768117136345890732000916788891766518511114985766440574518576398069922573021349677286308344599730149303357384095637199919265857212186425372957068297618106565458875345357085460959728675320018923591711543196434027128524955258786517339663760748190473479782027486699431325636882533802545904806561635393029041513585644140223803615811801834631137541031067056975793157288762140468751606060414534655126612563776437802501504)) else (424633948323037147199083990683225290543215522224858377917229347931079365305650970686914514571158930032003565322692483583222160782327764947101423253622221471926755487197933262558994565962053479015899632578614916004944039911346491225446871061185100218219551745976705688480352585470574941542132536989089339620090648377583943620294981960774253533529976235257170804135987434673137992104626204526217880540930043206383634813226470814314441493798451409871600293142785693726131643418862671185025189099732406584296704056739526720529563984131984978808892888388894780077636509802554573999727907787388891191355728126895932022695297183622035752468115600252565234455852311415035662665031915231297517612387797649477012854812644872399162066981188680540142062466727228104901609068466802167786875391918896543284219013537380192600881420474680086259010620102336763573412078349559967523106193944)) else (if Nat.ble 7 j then (if Nat.ble 8 j then (424633949113876062235702300593712746963182961849407436367304872608820776539692651509079285244059141029347919726670959641003028144577013204792457718408955093783540539980883866879577236361694913229732014022524470944313737364867196514590618365016375791122180286157795543091420618492736694470578055608272486740475486001362702596694248237515000635900212958014296500239231343602449639992087606945289573560599085145324932304050721009365981797464217356645406873823736746049358827092703116197334687064228204225624407432343100754087587958053857406559160259374658490237824534122153123204661040564772864143302926880889697317804809746183941688580035661822795392826667710608330481365040742042487346654734737847598430714794911870380353454070385486776963161862864487743485884373377929916625546644721392129852941856093534131840801817776860661495665964045604968449827684661202884032857637568) else (424633949113896754772759536831383108784881333300029210118054109561432151167853680829179354956727696416781388828050375044331337324035336980689399977747516482888260693770501741706595081048170863815036109077580596041895997749478529926924234656194402039219726008069237738228500651597528729956915274858867515007555504287153061010211108867292931848537100441493693374841094579516501053248470426716424291220706513055042304919987208238244409623482350085689109737826024344707092324414069163497766889780393579911961794726730823192860982297540327947670254927508397398899148916214271664476463293021785081559162539980775179370062438754064569699317651931548252526779246743375068814333692266377825207221919795907470310755579390452464742991710828381234991556213341160767842217764033128387854297663783767391898722667964989938739775805703406413577423245265086525189527955335024300269962789216)) else (424633949113938129744432136415484293779250676794957117261657397905251439183151130017700312943468421745861350668443450716958239622054274380813947705447719109429156658772107117607396925562820299607064216855815586932321018890835284281544795444657768070330364936256520143512772973849735459593675439391970587265128023588654011288631634414771377015912614620865879934320399718578445158495208505423883162484164662307952337367490084305039074988264835004473288713145139692483260580221441226264195924057377279813425351621226423471483089303748568802456610257586989235779162520159531731987631124050262219118245680308220529096089688652431084133678693336773840260947976438496085682359500770359641121835296754881443942828851340742197429230848219097000985573917887887893429992334873798351181974665909002738621344912648264381919428648970539013803012893593488166788164688654038043223873815136))) else (if Nat.ble 3 j then (if Nat.ble 4 j then (if Nat.ble 5 j then (424633950017597402909769373709410683018532268474253134759755279220410467505874060897454793183733403909248621250766989731743925158413439626860322796009787600754416230356390871493396863596534236399760765876191029013025780523751111974145219359926129337493413769858887672370945723838533877349394991893668628249065130857517976981558012290094902998943795513554343751520539910120867096436153184557394963902917550044258943423526927390838912398166058439233223077661196522721722222376332641013579715655875873096398270268510536873213622001630662766585938531330861713993544085340010157988720921081824451458842438171228384431897856855490288452755307882312694789385541036958571736901312132671073403323053996139701380288331816874102808115379231123743417881581751839682973963793721025945978722338758449691698292528441308372223979374590991883612066317432592224975267647131091245992581530136) else (424637650756535731560299247015731203077947700182307758914099446789696661302793606402396614232579213821864167334914624369395387803547924056295830263008423975991479589940671558437411720936356749898623308961501166708399539817091137067330552145942677318683784842277265678123810733921358420867941105701908102284930652711603398531823310378052061109851703763645347032280629829081568365467670102719713052362123977056988523774252422387154676102124944036752015458710236961655951089717689747068031564544270638053841300208349694922568191062746471469552985374998558012614806179163936759955111966110624578308760440787792045374391979401746963000684362612654531911620242028192255496905352957772582328941382027782132959518638685383192292548794552418915113729031339357907240027445318607592348401946255905163864618949908301052997393704938249470727431148380934765787437078937703357717970158272)) else (424637652338103239459371276063698056196545886000005916422215331150252558273216333471192729036422674523485383760486158747457373484531829241736935555505976186834739405575734969555216931882653505838350401288100891250337189214602080354589140478130299370000246278233051604804229358291591617820332285596712653413513870942896558201141403659237542646685834274265698617076970078982586737365230662646075642206611912915176293142304320435228785117296167348397987063750175990255017999779826615147968005152178770186502284091150857674218577024067019115769319039380010605714741599478220950036098431425121620161995469117070163447273162559965045398808205563587426314870454741643517190212956070073830721631730207418703267953180211187045813919084514448516092444369921897132370257102373207163342752236609764527736092806818152855873412688191297954956931587739538682272252175777985831300709745824)) else (if Nat.ble 1 j then (if Nat.ble 2 j then (51835198769901994788214232013503688617239570324562150016746208243566578338757875991910860602649403361503188771026460467174286761804851280142595955234657886927405941777822801658282682062556822766430900318601906367899977960293246750320097658435505684233475968473802256520262730077215568630390627455789319094428134643731514838868047885622768582538037768018247764434987629304840616229049558340122190067757443376090784807134257311210076115349802857973726979577762403637693928915743005549672970664742774064641765682652941213206344242867541929511025510754958803776388963679237405773607788508758138308311663788261049620453974464830481014520439496819455665263453869228708494852107297825840475089135977165203603128883187562076830192333518557585356125313656230100467098554305466610816521450272319700764587647824135712568722751274830580607221125083262310817887787671735680235472256) else (51835198894037011785493934915501905677751014295465914520725696891732160000990954112549520390232923695465300144282482209578393130941215148482104192752302932032222944505751163355509629787270007962004608025713083317971906528598965193351482558934739862093790949750136788723934087127636158408711833584328571427075604494276249018821046342816322835552951023990833614546328527410783033307461925590477379554790249419416950151620627180200082081638854944487212197204105034507179171617089403710473476091156130907256922314031965444117415444341042868686308286862438373583479960696920882100921267399851825453227244020443173852293632588179589907967209387985058124652522016657441822008697339962260238601664205813611966591666254878455204889373670956991584751838379494716940173600831258012683989758016084830087138689178641664776680917580251162884778952333855193304089273100133693295429728)) else (6327538912341551859850183699000480478357067381061634606391439669879276182545989890285681753208772333196431418844179109758680907738095058483027034363424933131007075005963727999140370422636958325149801623946387632778753244238957268478179293954868844489998881411225569553027924577962476608624413566300896147441034469086162375211287634922429158749033420170004502713953259896744162548725262859135590863133895560413928382260852768319140174660663557368928673886225838641182458311721162808921706226596495158271638864554652440654304278689861762283051964516954263141870872402065450106682019940848256894754753639502958481495795274089395848850309986797302273660494827974493505690248547518382091022957336970297577486139413852014477561894039704110194149266322164533952991101845702779094887043786641985824595708039750702264600201981925686030087220103765003838805987356261874663424)))))

def lookup (i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (limb (Nat.shiftRight i 5))
    (Nat.mul 91 (Nat.land i 31))) 2475880078570760549798248447

def restore (x : ℕ) : ℕ :=
  Nat.add (Nat.land x 8191)
    (Nat.add (Nat.shiftLeft (lookup (Nat.land (Nat.shiftRight x 13) 2047)) 13)
      (Nat.shiftLeft (Nat.shiftRight x 24) 104))

def words (a n : ℕ) := (List.range' a n).map lookup
def entries (xs : List ℕ) := xs.map restore

def cell0x0 := entries [60110477938669128655114,60110478253060734755106,60110478253060734771522]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x0H : Handles (cell0x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x1 := entries [60110477938669128704266,60110477938669128712482,60110477921081237643556,60110478219044594671882]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x1H : Handles (cell0x1.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x2 := entries [60110477639674981294356,60110477938669129654538,60110478253060735729986,60110477921081238593828]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x2H : Handles (cell0x2.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x3 := entries [60110478219044597563658,60110477938669132505354,60110477657262875279626,60110477639674984210708]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x3H : Handles (cell0x3.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x4 := entries [60110477938669132783882,60110478253060738875682,60110478253060738900290,60110477956192599400722]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x4H : Handles (cell0x4.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x5 := entries [60110477938669132833034,60110477921081241755910,60110477938669132841250,60110477921081241772324]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x5H : Handles (cell0x5.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x6 := entries [60110477956192599458178,60110477938669132898690,60110477921081241829764,60110478219044599603722]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x6H : Handles (cell0x6.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x7 := entries [60110477938669134586378,60110478236568066286098,60110477956192601219602,60110477657262877434378]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x7H : Handles (cell0x7.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x8 := entries [60110477639674986357254,60110468651231853830666,60110468633643962753542,60110468651231853855250]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x8H : Handles (cell0x8.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x9 := entries [60110473154762762232130,60110473137174871163204,60110473154762762256720,60110472855704189436228]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x9H : Handles (cell0x9.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x10 := entries [60110478219044600660490,60110478236568067285522,60110473154762762674698]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x10H : Handles (cell0x10.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x11 := entries [60110473137174871597574,60110478253060741792290,60110478236568067375634,60110478201456709730822]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x11H : Handles (cell0x11.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x12 := entries [60110473154762762805770,60110478253060741898786,60110478236568067482130,60110478219044600914442]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x12H : Handles (cell0x12.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x13 := entries [60110478201456709837318,60110473154762762871306,60110473137174871794182,60110473154762762936842]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x13H : Handles (cell0x13.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x14 := entries [60110473137174871859718,60110473154762763018762,60110473154762763026962,60110472855704190206470]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x14H : Handles (cell0x14.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x15 := entries [60110478219044601389578,60110477639674988003860,60110477938669136364042,60110478253060742439458]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x15H : Handles (cell0x15.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x16 := entries [60110477956192602948114,60110477921081245303302,60110477921081245311524,60110396594737329226250]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x16H : Handles (cell0x16.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x17 := entries [60110396577149438157332,60110396295678756413964,60110477938669136437770,60110477657262879228426]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x17H : Handles (cell0x17.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x18 := entries [60110478236568068121106,60110478219044601553418,60110478201456710476294,60110478253060742545986]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x18H : Handles (cell0x18.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x19 := entries [60110477938669136478730,60110478236568068137538,60110477657262879253002,60110477639674988175878]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x19H : Handles (cell0x19.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def cell0x20 := entries [60110478201456710500932,60110477639674988184084,60110477358204306440716,60110391493016798265862]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell0x20H : Handles (cell0x20.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 0 8191)) (z:=26898) (by decide +kernel)
def appc0B0 := (cell0x0.map wordOf) ++ (cell0x1.map wordOf)
lemma appc0B0H : Handles appc0B0 := Handles.append cell0x0H cell0x1H
def appc0B1 := (cell0x2.map wordOf) ++ (cell0x3.map wordOf)
lemma appc0B1H : Handles appc0B1 := Handles.append cell0x2H cell0x3H
def appc0B2 := (cell0x4.map wordOf) ++ (cell0x5.map wordOf)
lemma appc0B2H : Handles appc0B2 := Handles.append cell0x4H cell0x5H
def appc0B3 := (cell0x6.map wordOf) ++ (cell0x7.map wordOf)
lemma appc0B3H : Handles appc0B3 := Handles.append cell0x6H cell0x7H
def appc0B4 := (cell0x8.map wordOf) ++ (cell0x9.map wordOf)
lemma appc0B4H : Handles appc0B4 := Handles.append cell0x8H cell0x9H
def appc0B5 := (cell0x10.map wordOf) ++ (cell0x11.map wordOf)
lemma appc0B5H : Handles appc0B5 := Handles.append cell0x10H cell0x11H
def appc0B6 := (cell0x12.map wordOf) ++ (cell0x13.map wordOf)
lemma appc0B6H : Handles appc0B6 := Handles.append cell0x12H cell0x13H
def appc0B7 := (cell0x14.map wordOf) ++ (cell0x15.map wordOf)
lemma appc0B7H : Handles appc0B7 := Handles.append cell0x14H cell0x15H
def appc0B8 := (cell0x16.map wordOf) ++ (cell0x17.map wordOf)
lemma appc0B8H : Handles appc0B8 := Handles.append cell0x16H cell0x17H
def appc0B9 := (cell0x18.map wordOf) ++ (cell0x19.map wordOf)
lemma appc0B9H : Handles appc0B9 := Handles.append cell0x18H cell0x19H
def appc0B10 := (appc0B0) ++ (appc0B1)
lemma appc0B10H : Handles appc0B10 := Handles.append appc0B0H appc0B1H
def appc0B11 := (appc0B2) ++ (appc0B3)
lemma appc0B11H : Handles appc0B11 := Handles.append appc0B2H appc0B3H
def appc0B12 := (appc0B4) ++ (appc0B5)
lemma appc0B12H : Handles appc0B12 := Handles.append appc0B4H appc0B5H
def appc0B13 := (appc0B6) ++ (appc0B7)
lemma appc0B13H : Handles appc0B13 := Handles.append appc0B6H appc0B7H
def appc0B14 := (appc0B8) ++ (appc0B9)
lemma appc0B14H : Handles appc0B14 := Handles.append appc0B8H appc0B9H
def appc0B15 := (appc0B10) ++ (appc0B11)
lemma appc0B15H : Handles appc0B15 := Handles.append appc0B10H appc0B11H
def appc0B16 := (appc0B12) ++ (appc0B13)
lemma appc0B16H : Handles appc0B16 := Handles.append appc0B12H appc0B13H
def appc0B17 := (appc0B14) ++ (cell0x20.map wordOf)
lemma appc0B17H : Handles appc0B17 := Handles.append appc0B14H cell0x20H
def appc0B18 := (appc0B15) ++ (appc0B16)
lemma appc0B18H : Handles appc0B18 := Handles.append appc0B15H appc0B16H
def appc0B19 := (appc0B18) ++ (appc0B17)
lemma appc0B19H : Handles appc0B19 := Handles.append appc0B18H appc0B17H
def cell1x0 := entries [60110477989177942311046,60110477989045066768546,60110473222795035918598,60110477989177942474886,60110477989045066932386,60110477989177942786182,60110477989045067243682,60110477423905217372298,60110478253060733526278,60110473503170501566726,60110478250733398180162,60110473222795036524806,60110473500843166212386,60110472659716770963718,60110477989177943154822,60110477989045067612322,60110477989177943253126,60110477989045067710626,60110477989177943490694,60110477989045067948194]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x0H : Handles (cell1x0.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x1 := entries [60110477423905218076810,60110478253060734312582,60110478252927858778306,60110477388725409554570,60110478253060734402822,60110473503170502451462,60110473222795037376774,60110478250733399081282,60110477652608200376594,60110473222795037425926,60110473500843167113506,60110472659716771864838,60110463930703085773066,60110463650327620690182,60110477989177943949574,60110477423905218535690,60110477423905218543754,60110477989177943974150,60110478215553590567234,60110477423905218568458]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x1H : Handles (cell1x1.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x2 := entries [60110477143529753485574,60110410435183533474054,60110410661559180091714,60110409869910808092938,60110410661559180108162,60110122765434563264778,60110477989045068701858,60110477989177944318086,60110477989045068775586,60110477989177944547462,60110477989045069004962,60110477423905219133578,60110477989177944711430,60110477423905219297546,60110478253060735451398,60110473503170503491846,60110478250733400105282,60110473222795038449926,60110473500843168137506,60110472659716772888838]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x2H : Handles (cell1x2.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x3 := entries [60110410699066325041414,60110410154808069300486,60110410698933449507138,60110410154675193757970,60110338922814388330818,60110410435050658947458,60110477989045069562018,60110477989177945219206,60110477989045069676706,60110477989177945407622,60110477989045069865122,60110477423905219993738,60110478250733400695106,60110473222795039031558,60110473500843168719138,60110472659716773470470,60110477989177945628806,60110477989045070086306,60110473503170504343814,60110473222795039285510,60110477989045070348450]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x3H : Handles (cell1x3.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x4 := entries [60110477423905220477066,60110477989177945997446,60110477989045070454946,60110477989177946226822,60110477989045070684322,60110477423905220812938,60110477989177946431750,60110477423905221017866,60110478253060737163526,60110473503170505212166,60110473222795040137478,60110478250733401833794,60110477652608203129106,60110473222795040178438,60110473500843169866018,60110472659716774617350,60110463930703088525578,60110463650327623442694,60110477989177946857606,60110477989045071315106]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x4H : Handles (cell1x4.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x5 := entries [60110477423905221443722,60110477989177947054342,60110477989045071511842,60110478253060737859718,60110478252927862325442,60110477388725413101706,60110478253060737958150,60110478252927862423874,60110477388725413200138,60110473503170506023174,60110473222795040948486,60110478252927862481282,60110473503037630488866,60110473222662165405970,60110477652608203932034,60110463930703089287434,60110473222795040973136,60110463650327624212756,60110478253060738351366,60110477989177947701510]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x5H : Handles (cell1x5.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x6 := entries [60110477708802482626822,60110410699066327892230,60110410435183537242374,60110410154808072167686,60110410698933452374338,60110410435050661708066,60110410154675196625170,60110338922947266740486,60110338922814391222594,60110266882945414897926,60110477989177947996422,60110477989045072453922,60110477423905222582538,60110477423905222590602,60110477989177948029190,60110478215553594622274,60110477423905222623498,60110477143529757540614,60110468381530722623754,60110468101155257540870,60110410435183537570054]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x6H : Handles (cell1x6.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x7 := entries [60110266882945415176454,60110410435050662076802,60110266882812539642146,60110410661559184212290,60110409869910812213514,60110410661559184228738,60110409869910812262786,60110122765434567393546,60110409589535347188100,60110265719547491156234,60110122167309368746250,60110477989177948512518,60110477989045072970018,60110477989177948652038,60110477423905223238154,60110477989177948815494,60110477989045073272994,60110477989177949004038,60110477989045073461538,60110477989177949134982]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x7H : Handles (cell1x7.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x8 := entries [60110477708802484060294,60110478252927864266946,60110477989045073600674,60110477708669608517778,60110478253060739916038,60110477989177949266182,60110477708802484191494,60110478252927864398146,60110477989045073731874,60110477708669608648978,60110468720294927139078,60110477989045073748354,60110468720162051596562,60110477708802484240784,60110468720294927171888,60110477989177949422086,60110477423905224008202,60110478253060740243974,60110477989177949594118,60110477708802484519430]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x8H : Handles (cell1x8.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x9 := entries [60110477989177949643270,60110468720294927507974,60110477708802484609542,60110478250733404963394,60110477986850614297122,60110477145724219048454,60110468720294927557126,60110468157216661996038,60110410699066329940486,60110410435183539282438,60110410699066330006022,60110410435183539380742,60110266882945416978950,60110410154808074363398,60110266880618081657378,60110478253060740907270,60110478252927865372994,60110477388725416149258,60110473503170508980486,60110473222795043905798]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x9H : Handles (cell1x9.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x10 := entries [60110478252927865438594,60110473503037633446178,60110473222662168363282,60110477652608206897538,60110463930703092252938,60110473222795043938640,60110463650327627178260,60110478253060741062918,60110478252927865528642,60110477388725416304906,60110478253060741111942,60110478253060741136646,60110473222795044069638,60110478252927865602434,60110473503037633610018,60110473222662168527122,60110473222795044102406,60110473222662168559938,60110463930703092433162,60110477652608207093906,60110477388725416427658]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x10H : Handles (cell1x10.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x11 := entries [60110477652608207110418,60110477388725416444170,60110477108349951361286,60110472941388786917638,60110477652608207143298,60110463930703092498698,60110463650327627415814,60110477388725416485250,60110463930703092506898,60110459147827511681286,60110478253060741267904,60110477108349951410564,60110473222795044192592,60110472941388786958664,60110463650327627432212,60110459147827511689484,60110121938606389076234,60110194562568100659536,60110193434349985218836,60110121377855458926858]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x11H : Handles (cell1x11.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x12 := entries [60110121938606389100824,60110121377855458935052,60110478253060741366278,60110478250733406044738,60110477652608207340050,60110478253060741562886,60110410699066331038214,60110338922947269837318,60110473222795044594182,60110478250733406274178,60110473500843174281762,60110472659716779033094,60110477652608207667730,60110477388725417001482,60110477108349951918598,60110194770256613491218,60110473222795044749830,60110194562568101216774,60110473222795044782598,60110472941388787556870]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x12H : Handles (cell1x12.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def cell1x13 := entries [60110463930703093187082,60110463650327628104198,60110194770256613638674,60110194562568101339654,60110193714725451006474,60110193434349985923590,60110121938606389797386,60110463930703093260810,60110463930703093269010,60110459147827512443398,60110193714725451104786,60110121938606389887498,60110478253060742267142,60110478253060742332934,60110477989177951674886,60110477989045076132386,60110477708669611049490,60110266882812543222306,60110410435050665730690,60110410154675200672386,60110194826318017020434]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell1x13H : Handles (cell1x13.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 2 8191)) (z:=13458) (by decide +kernel)
def appc1B0 := (cell1x0.map wordOf) ++ (cell1x1.map wordOf)
lemma appc1B0H : Handles appc1B0 := Handles.append cell1x0H cell1x1H
def appc1B1 := (cell1x2.map wordOf) ++ (cell1x3.map wordOf)
lemma appc1B1H : Handles appc1B1 := Handles.append cell1x2H cell1x3H
def appc1B2 := (cell1x4.map wordOf) ++ (cell1x5.map wordOf)
lemma appc1B2H : Handles appc1B2 := Handles.append cell1x4H cell1x5H
def appc1B3 := (cell1x6.map wordOf) ++ (cell1x7.map wordOf)
lemma appc1B3H : Handles appc1B3 := Handles.append cell1x6H cell1x7H
def appc1B4 := (cell1x8.map wordOf) ++ (cell1x9.map wordOf)
lemma appc1B4H : Handles appc1B4 := Handles.append cell1x8H cell1x9H
def appc1B5 := (cell1x10.map wordOf) ++ (cell1x11.map wordOf)
lemma appc1B5H : Handles appc1B5 := Handles.append cell1x10H cell1x11H
def appc1B6 := (cell1x12.map wordOf) ++ (cell1x13.map wordOf)
lemma appc1B6H : Handles appc1B6 := Handles.append cell1x12H cell1x13H
def appc1B7 := (appc1B0) ++ (appc1B1)
lemma appc1B7H : Handles appc1B7 := Handles.append appc1B0H appc1B1H
def appc1B8 := (appc1B2) ++ (appc1B3)
lemma appc1B8H : Handles appc1B8 := Handles.append appc1B2H appc1B3H
def appc1B9 := (appc1B4) ++ (appc1B5)
lemma appc1B9H : Handles appc1B9 := Handles.append appc1B4H appc1B5H
def appc1B10 := (appc1B7) ++ (appc1B8)
lemma appc1B10H : Handles appc1B10 := Handles.append appc1B7H appc1B8H
def appc1B11 := (appc1B9) ++ (appc1B6)
lemma appc1B11H : Handles appc1B11 := Handles.append appc1B9H appc1B6H
def appc1B12 := (appc1B10) ++ (appc1B11)
lemma appc1B12H : Handles appc1B12 := Handles.append appc1B10H appc1B11H
def cell2x0 := entries [60110478253060732977348,60110477956192593477780,60110477938669126918312,60110473453692477751588,60110477956192593641620,60110477938669127082152,60110478236568058978452,60110478253060733436068,60110478253060733452484,60110477956192593952916,60110477938669127385228,60110477938669127393448,60110478253060733526308,60110478219044592541964,60110473453692478316820,60110473436169011749132,60110478236568059158804,60110478236568059167056,60110473453692478357796,60110473137174863487252,60110477956192594321556,60110477938669127762088,60110477956192594419860,60110477938669127860392,60110478236568059723924,60110478253060734156996,60110477956192594657428,60110477938669128089740,60110477938669128097960,60110478236568059846804,60110478253060734312612,60110478236568059895956,60110478219044593328268,60110478236568059904196]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x0H : Handles (cell2x0.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x1 := entries [60110478219044593344712,60110478253060734402852,60110478236568059986196,60110478219044593418508,60110473453692479201556,60110473436169012633868,60110473154762755408140,60110478236568060051732,60110478236568060059972,60110478236568060068176,60110473453692479258916,60110473154762755457292,60110473137174864388372,60110478253060734599460,60110477956192595116308,60110477938669128548620,60110477938669128564904,60110478253060734640452,60110477938669128573196,60110477938669128581412,60110477921081237512484,60110410699066324140356,60110410402198184640788,60110410384674718073100,60110410699066324156804,60110338922947262939460,60110266882945411055908,60110410384674718105892,60110410384674718114088,60110122752432891937036,60110122752432891953448,60110477938669128851624,60110478253060734984388,60110477956192595484820,60110477938669128925352]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x1H : Handles (cell2x1.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x2 := entries [60110478236568060780692,60110478253060735213764,60110477956192595714196,60110477938669129146508,60110477938669129154728,60110478236568060903700,60110478253060735361316,60110477956192595878164,60110477938669129310476,60110478253060735451428,60110478219044594467084,60110473453692480241940,60110473436169013674252,60110478236568061083924,60110478236568061092176,60110473453692480282916,60110473137174865412372,60110410682573650600212,60110410699066325041444,60110410682573650624788,60110410665050184057100,60110410682573650633028,60110410103268461748492,60110410665050184073544,60110410103268461756696,60110338922947263865156,60110338906454589456708,60110338888931122897224,60110410699066325131652,60110410699066325156228,60110338922947263938884,60110410384674719097224,60110477938669129711784,60110477956192596385940,60110477938669129826472]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x2H : Handles (cell2x2.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x3 := entries [60110478253060736073924,60110477956192596574356,60110477938669130006668,60110477938669130014888,60110478236568061673748,60110478236568061682000,60110473453692480864548,60110473137174865994004,60110478236568061862036,60110478253060736295108,60110477956192596795540,60110477938669130236072,60110473453692481093908,60110473436169014526220,60110473453692481118500,60110477938669130498216,60110478236568062238868,60110477956192597164180,60110477938669130604712,60110478236568062460052,60110478253060736893124,60110477956192597393556,60110477938669130825868,60110477938669130834088,60110478236568062624020,60110478253060737081636,60110477956192597598484,60110477938669131030796,60110478253060737163556,60110478236568062746900,60110478219044596179212,60110473453692481962260,60110473436169015394572,60110473154762758168844,60110478236568062812436]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x3H : Handles (cell2x3.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x4 := entries [60110478236568062820688,60110473453692482011428,60110473154762758209804,60110473137174867140884,60110478236568063090836,60110478253060737523908,60110477956192598024340,60110477938669131456652,60110477938669131464872,60110478236568063295764,60110478253060737720644,60110477956192598221076,60110477938669131661608,60110478236568063393940,60110478253060737859748,60110478236568063443092,60110478219044596875404,60110478236568063451332,60110478219044596891848,60110478236568063508756,60110478253060737958180,60110478236568063541524,60110478219044596973836,60110478236568063549764,60110478219044596990280,60110478253060738015620,60110473453692482773268,60110478236568063607172,60110473453692482781476,60110473154762758979852,60110478219044597047688,60110473436169016221992,60110473154762758988056,60110478236568063623616]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x4H : Handles (cell2x4.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x5 := entries [60110473154762758996296,60110410682573653180692,60110478236568063869204,60110478253060738351396,60110478236568063934740,60110478219044597367052,60110478253060738367812,60110477956192598868244,60110477938669132300556,60110477657262875074828,60110410682573653426452,60110410402198188368148,60110410699066327892260,60110410682573653475604,60110410665050186907916,60110410699066327908676,60110410402198188409108,60110410384674721841420,60110410682573653500228,60110410402198188417316,60110410103268464615692,60110410665050186940744,60110410384674721857832,60110410103268464623896,60110338922947266740516,60110338906454592323860,60110338922947266756932,60110266882945414873380,60110338906454592348484,60110194826450888581396,60110338888931125789000,60110266882945414897988,60110266849960066064660,60110194809958214189332,60110194774911281070360]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x5H : Handles (cell2x5.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x6 := entries [60110478253060738646308,60110478253060738662724,60110477956192599163156,60110477938669132595468,60110477938669132603688,60110477938669132611752,60110478253060738695492,60110477956192599195924,60110477938669132628236,60110477938669132636452,60110477921081241567524,60110477938669132661124,60110477921081241592196,60110410699066328211844,60110410699066328236356,60110410402198188736788,60110410384674722169100,60110410699066328260996,60110338922947267043652,60110266882945415160100,60110266882945415176516,60110266849960066343188,60110266832436599775500,60110410402198188786052,60110266849960066351396,60110194809958214467860,60110410384674722226568,60110266832436599791912,60110410384674722234664,60110266849960066392356,60110410384674722267524,60110266832436599832868,60110122752432896065804,60110410699066328342976,60110410384674722275720]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x6H : Handles (cell2x6.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x7 := entries [60110410367086831198596,60110266832436599841064,60110266814848708763940,60110122752432896082216,60110266849960066433412,60110266832436599882120,60110122752432896139656,60110478236568064745748,60110478253060739178820,60110477956192599679252,60110477938669133119784,60110478236568064844308,60110478253060739301924,60110477956192599818772,60110477938669133251084,60110478253060739481796,60110477956192599982228,60110477938669133422760,60110478236568065237268,60110478253060739670340,60110477956192600170772,60110477938669133611304,60110477956192600252564,60110478253060739801284,60110477956192600301716,60110477938669133734028,60110478236568065392836,60110477956192600309924,60110477657262876508300,60110478219044598833352,60110477938669133750440,60110477657262876516504,60110478236568065442068,60110477956192600383764,60110478253060739916068]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x7H : Handles (cell2x7.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x8 := entries [60110478236568065499412,60110478253060739932484,60110477956192600432916,60110477938669133865228,60110478236568065524036,60110477956192600441124,60110477657262876639500,60110478219044598964552,60110477938669133881640,60110477657262876647704,60110477956192600457604,60110468651231853019404,60110477938669133898120,60110468651231853027608,60110477956192600482208,60110477657262876680584,60110468651231853044008,60110463848577947820300,60110478236568065622548,60110478253060740071972,60110477956192600588820,60110477938669134021132,60110478236568065720852,60110477956192600687124,60110478253060740244004,60110478236568065827348,60110478219044599259660,60110477956192600760852,60110477938669134193164,60110477657262876967436,60110478253060740309572,60110477956192600810004,60110477938669134242316,60110468651231853388300,60110478236568065925652]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x8H : Handles (cell2x8.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x9 := entries [60110477956192600850964,60110478236568065942084,60110477956192600859172,60110477657262877057548,60110477956192600867376,60110477639674985988628,60110468651231853437452,60110468633643962368532,60110463848577948238348,60110410682573655458324,60110410699066329899556,60110266882945416815140,60110410699066329940516,60110410665050188956172,60110410402198190449172,60110410384674723881484,60110410699066330006052,60110410682573655589396,60110410665050189021708,60110266882945416921636,60110410402198190547476,60110410384674723979788,60110266882945416970788,60110266849960068145684,60110266832436601577996,60110194809958216270356,60110410402198190604820,60110410402198190613028,60110410103268466811404,60110266849960068219428,60110194809958216335892,60110265989248622141976,60110265971660731064852,60110478236568066449684]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x9H : Handles (cell2x9.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x10 := entries [60110478253060740907300,60110478236568066490644,60110478219044599922956,60110478236568066498884,60110478219044599939400,60110478253060740972932,60110473453692485730580,60110478236568066564484,60110473453692485738788,60110473154762761937164,60110478219044600005000,60110473436169019179304,60110473154762761945368,60110478236568066589120,60110473154762761961800,60110478253060741062948,60110478236568066646292,60110478219044600078604,60110478236568066654532,60110478219044600095048,60110478253060741111972,60110478236568066695316,60110478219044600127628,60110478253060741136676,60110478236568066720020,60110478219044600152332,60110478236568066728324,60110473453692485902628,60110473154762762101004,60110478219044600168840,60110473436169019343144,60110473154762762109208,60110478236568066744516,60110478236568066752836,60110478236568066761092]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x10H : Handles (cell2x10.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x11 := entries [60110473453692485935396,60110473154762762133772,60110473154762762142024,60110478219044600209604,60110478236568066785488,60110478219044600217800,60110478219044600226116,60110478236568066802000,60110478219044600234312,60110478201456709157188,60110478219044600242564,60110473436169019416868,60110473154762762182932,60110478253060741235104,60110478236568066818448,60110478201456709173636,60110473453692485992752,60110473436169019425064,60110473418581128347940,60110473154762762191128,60110473137174871114004,60110472855704189370636,60110473154762762199364,60110478236568066834880,60110473154762762207560,60110473137174871130436,60110478219044600275392,60110473154762762215760,60110472855704189395268,60110122454533966799176,60110122419358184661320,60110478253060741366308,60110478236568066949652,60110478219044600381964,60110478236568067015188]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x11H : Handles (cell2x11.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x12 := entries [60110478236568067023428,60110478236568067031632,60110478253060741562916,60110478236568067146260,60110478219044600578572,60110410699066331038244,60110410682573656621588,60110410665050190053900,60110338922947269837348,60110338906454595420692,60110338888931128853004,60110194826450891678228,60110473453692486418964,60110478236568067252868,60110473453692486427172,60110473154762762625548,60110478236568067261072,60110473453692486435376,60110473137174871556628,60110194826450891735572,60110478236568067318340,60110478236568067342916,60110478219044600783428,60110478236568067359312,60110478219044600791624,60110478201456709714500,60110194826450891825684,60110473453692486582820,60110473154762762781196,60110194826450891874836,60110194494535819248140,60110473453692486615588,60110473154762762813964,60110473436169020056100,60110473154762762822164]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x12H : Handles (cell2x12.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def cell2x13 := entries [60110473436169020064296,60110473154762762830360,60110473137174871753236,60110472855704190009868,60110122768925573480972,60110194494535819313684,60110194494535819371020,60110194494535819379220,60110122454533967495692,60110478236568067809556,60110478236568067850516,60110478219044601282828,60110478236568067891732,60110478253060742332964,60110478236568067916308,60110478219044601348620,60110478253060742341188,60110477956192602841620,60110477938669136273932,60110477938669136282152,60110477657262879048216,60110266882945418732068,60110266882945418756644,60110266849960069931556,60110194809958218048020,60110266832436603372072,60110410699066331939460,60110338922947270722116,60110410384674725880456,60110410682573657547396,60110338906454596330052,60110194826450892562964,60110410103268468671112,60110194774911285019160,60110194774911285043736]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell2x13H : Handles (cell2x13.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 1 8191)) (z:=13458) (by decide +kernel)
def appc2B0 := (cell2x0.map wordOf) ++ (cell2x1.map wordOf)
lemma appc2B0H : Handles appc2B0 := Handles.append cell2x0H cell2x1H
def appc2B1 := (cell2x2.map wordOf) ++ (cell2x3.map wordOf)
lemma appc2B1H : Handles appc2B1 := Handles.append cell2x2H cell2x3H
def appc2B2 := (cell2x4.map wordOf) ++ (cell2x5.map wordOf)
lemma appc2B2H : Handles appc2B2 := Handles.append cell2x4H cell2x5H
def appc2B3 := (cell2x6.map wordOf) ++ (cell2x7.map wordOf)
lemma appc2B3H : Handles appc2B3 := Handles.append cell2x6H cell2x7H
def appc2B4 := (cell2x8.map wordOf) ++ (cell2x9.map wordOf)
lemma appc2B4H : Handles appc2B4 := Handles.append cell2x8H cell2x9H
def appc2B5 := (cell2x10.map wordOf) ++ (cell2x11.map wordOf)
lemma appc2B5H : Handles appc2B5 := Handles.append cell2x10H cell2x11H
def appc2B6 := (cell2x12.map wordOf) ++ (cell2x13.map wordOf)
lemma appc2B6H : Handles appc2B6 := Handles.append cell2x12H cell2x13H
def appc2B7 := (appc2B0) ++ (appc2B1)
lemma appc2B7H : Handles appc2B7 := Handles.append appc2B0H appc2B1H
def appc2B8 := (appc2B2) ++ (appc2B3)
lemma appc2B8H : Handles appc2B8 := Handles.append appc2B2H appc2B3H
def appc2B9 := (appc2B4) ++ (appc2B5)
lemma appc2B9H : Handles appc2B9 := Handles.append appc2B4H appc2B5H
def appc2B10 := (appc2B7) ++ (appc2B8)
lemma appc2B10H : Handles appc2B10 := Handles.append appc2B7H appc2B8H
def appc2B11 := (appc2B9) ++ (appc2B6)
lemma appc2B11H : Handles appc2B11 := Handles.append appc2B9H appc2B6H
def appc2B12 := (appc2B10) ++ (appc2B11)
lemma appc2B12H : Handles appc2B12 := Handles.append appc2B10H appc2B11H
def cell3x0 := entries [60110477989177944105219,60110477989169639399713,60110477143508614324485,60110477708802479915267]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x0H : Handles (cell3x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x1 := entries [60110477708794175201553,60110477989177945063683,60110477989169640349985,60110477708802482831619,60110477708794178117905]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x1H : Handles (cell3x1.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x2 := entries [60110477989177948233987,60110477989169643528481,60110477143508618453253,60110477989169643585921,60110468101125562106117]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x2H : Handles (cell3x2.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x3 := entries [60110477708802484986371,60110477145707358323205,60110468720294927950339,60110468438888670740995]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x3H : Handles (cell3x3.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x4 := entries [60110473222786739487041,60110463650302209966341,60110463930677675065617,60110459147802094240005,60110472941388786999624]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x4H : Handles (cell3x4.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x5 := entries [60110458866395837014282,60110473222795044643331,60110472659699917980165,60110478253060741792259,60110477108324534477317]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x5H : Handles (cell3x5.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x6 := entries [60110478253060741898755,60110473222795044839939,60110473222795044905475,60110463650302210687493]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x6H : Handles (cell3x6.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x7 := entries [60110477388699999797769,60110472941388787761667,60110463930677675860489,60110459147802095051269,60110458866395837817347]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x7H : Handles (cell3x7.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x8 := entries [60110477708794181911057,60110477989177951781379,60110477989169647067681,60110477143508621992453,60110396680293077762563]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x8H : Handles (cell3x8.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x9 := entries [60110396680284773048849,60110396398878515814921,60110396398886820545064,60110386828592724345354]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x9H : Handles (cell3x9.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x10 := entries [60110478253060742537731,60110477989177951879683,60110477708802486804995,60110478253052437840449,60110477708794182091281]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x10H : Handles (cell3x10.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def cell3x11 := entries [60110477427387924857353,60110400901386936377928,60110463615118124392965,60110463333711867167235,60110382325198970331654]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell3x11H : Handles (cell3x11.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 1 8191)) (z:=26898) (by decide +kernel)
def appc3B0 := (cell3x0.map wordOf) ++ (cell3x1.map wordOf)
lemma appc3B0H : Handles appc3B0 := Handles.append cell3x0H cell3x1H
def appc3B1 := (cell3x2.map wordOf) ++ (cell3x3.map wordOf)
lemma appc3B1H : Handles appc3B1 := Handles.append cell3x2H cell3x3H
def appc3B2 := (cell3x4.map wordOf) ++ (cell3x5.map wordOf)
lemma appc3B2H : Handles appc3B2 := Handles.append cell3x4H cell3x5H
def appc3B3 := (cell3x6.map wordOf) ++ (cell3x7.map wordOf)
lemma appc3B3H : Handles appc3B3 := Handles.append cell3x6H cell3x7H
def appc3B4 := (cell3x8.map wordOf) ++ (cell3x9.map wordOf)
lemma appc3B4H : Handles appc3B4 := Handles.append cell3x8H cell3x9H
def appc3B5 := (cell3x10.map wordOf) ++ (cell3x11.map wordOf)
lemma appc3B5H : Handles appc3B5 := Handles.append cell3x10H cell3x11H
def appc3B6 := (appc3B0) ++ (appc3B1)
lemma appc3B6H : Handles appc3B6 := Handles.append appc3B0H appc3B1H
def appc3B7 := (appc3B2) ++ (appc3B3)
lemma appc3B7H : Handles appc3B7 := Handles.append appc3B2H appc3B3H
def appc3B8 := (appc3B4) ++ (appc3B5)
lemma appc3B8H : Handles appc3B8 := Handles.append appc3B4H appc3B5H
def appc3B9 := (appc3B6) ++ (appc3B7)
lemma appc3B9H : Handles appc3B9 := Handles.append appc3B6H appc3B7H
def appc3B10 := (appc3B9) ++ (appc3B8)
lemma appc3B10H : Handles appc3B10 := Handles.append appc3B9H appc3B8H
def cell4x0 := entries [60110478253060734714118,60110478252927859171650,60110478215553590665482,60110477938669128696070,60110478215553590690114,60110477357934521024774,60110478199060916281668,60110477938669128720680]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x0H : Handles (cell4x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x1 := entries [60110477357934521032972,60110478253060735639814,60110478236568061231366,60110478252927860105506,60110478236435185688850,60110478253060735713542,60110478252927860171074,60110478199060917231940]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x1H : Handles (cell4x1.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x2 := entries [60110478253060738531590,60110478236568064123142,60110478252927862997282,60110478236435188580626,60110477956192599064838,60110478252927863021890,60110477956059723522322,60110478253060738818310,60110477956192599343366]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x2H : Handles (cell4x2.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x3 := entries [60110478252927863300418,60110477956059723800850,60110478215553594786058,60110477938669132824838,60110478215553594818882,60110477357934525153542,60110478199060920410436,60110477938669132849448]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x3H : Handles (cell4x3.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x4 := entries [60110477357934525161740,60110468645413513511178,60110468348545374019846,60110477938669132906888,60110468348545374028044,60110478253060740473350,60110478215553596391946,60110478253060740579846,60110478253060740628998]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x4H : Handles (cell4x4.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x5 := entries [60110477956192601145862,60110478236568066277894,60110477956192601211398,60110477920879916982790,60110468651231853822470,60110463848239720440070,60110473154762762240328,60110463848239720448268]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x5H : Handles (cell4x5.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x6 := entries [60110463848239720464660,60110459045779088769286,60110478253060741628422,60110478236568067219974,60110478236568067277318,60110478250733406298658,60110478201255383048710,60110478236568067326470,60110477652608207643146]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x6H : Handles (cell4x6.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x7 := entries [60110478236568067367430,60110477652608207700490,60110477636115533283846,60110478236568067416582,60110478236568067465734,60110478219044600906246,60110473154762762863110,60110477652608207847946]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x7H : Handles (cell4x7.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x8 := entries [60110477636115533431302,60110473154762762928646,60110463848239721161222,60110477652608207929866,60110477652608207938066,60110477355740068438534,60110463848239721251334,60110463830716254691850,60110459045779089580550]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x8H : Handles (cell4x8.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x9 := entries [60110478252927866683938,60110478253060742365702,60110478236435192406546,60110478253060742390278,60110478252927866847778,60110478215553598308874,60110478253060742414854,60110477956192602923526]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x9H : Handles (cell4x9.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def cell4x10 := entries [60110477956059727381010,60110478199060923933190,60110396594737329234456,60110478253060742496774,60110478252927866954306,60110478236568068104710,60110478236435192562242,60110478236568068145744,60110477657262879261208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell4x10H : Handles (cell4x10.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 2 8191)) (z:=26898) (by decide +kernel)
def appc4B0 := (cell4x0.map wordOf) ++ (cell4x1.map wordOf)
lemma appc4B0H : Handles appc4B0 := Handles.append cell4x0H cell4x1H
def appc4B1 := (cell4x2.map wordOf) ++ (cell4x3.map wordOf)
lemma appc4B1H : Handles appc4B1 := Handles.append cell4x2H cell4x3H
def appc4B2 := (cell4x4.map wordOf) ++ (cell4x5.map wordOf)
lemma appc4B2H : Handles appc4B2 := Handles.append cell4x4H cell4x5H
def appc4B3 := (cell4x6.map wordOf) ++ (cell4x7.map wordOf)
lemma appc4B3H : Handles appc4B3 := Handles.append cell4x6H cell4x7H
def appc4B4 := (cell4x8.map wordOf) ++ (cell4x9.map wordOf)
lemma appc4B4H : Handles appc4B4 := Handles.append cell4x8H cell4x9H
def appc4B5 := (appc4B0) ++ (appc4B1)
lemma appc4B5H : Handles appc4B5 := Handles.append appc4B0H appc4B1H
def appc4B6 := (appc4B2) ++ (appc4B3)
lemma appc4B6H : Handles appc4B6 := Handles.append appc4B2H appc4B3H
def appc4B7 := (appc4B4) ++ (cell4x10.map wordOf)
lemma appc4B7H : Handles appc4B7 := Handles.append appc4B4H cell4x10H
def appc4B8 := (appc4B5) ++ (appc4B6)
lemma appc4B8H : Handles appc4B8 := Handles.append appc4B5H appc4B6H
def appc4B9 := (appc4B8) ++ (appc4B7)
lemma appc4B9H : Handles appc4B9 := Handles.append appc4B8H appc4B7H
def cell5x0 := entries [60110478253060734714132,60110478252029942563084,60110478252029942571336,60110478252029942595876,60110478252029942604072,60110478252029942612292,60110478252029942620488,60110478250934725960004,60110477934417111081228,60110477934417111089444,60110478253060735623444,60110478253060735639828,60110478253060735648036,60110478252029943505192,60110478234506476937496]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x0H : Handles (cell5x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x1 := entries [60110478253060735713556,60110478252029943570760,60110478252029943578952,60110478250934726918468,60110478253060738507028,60110478253060738531604,60110478252029946380556,60110478253060738539812,60110478234506479821068,60110478252029946396968,60110478234506479829272,60110478253060738564420,60110477953100222611724,60110478252029946421576,60110477953100222619928]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x1H : Handles (cell5x1.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x2 := entries [60110477652946433147148,60110478253060738818324,60110478252029946667276,60110478253060738842948,60110477953100222890252,60110478252029946700104,60110477953100222898456,60110478252029946716452,60110478252029946724648,60110478252029946741060,60110477953100222939412,60110478252029946749256,60110478250934730088772,60110477953100222947608,60110477952005006287124]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x2H : Handles (cell5x2.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x3 := entries [60110477934417115209996,60110477934417115218212,60110477953100222996868,60110477953100223005064,60110477934417115275652,60110478253060740473364,60110478252029948322316,60110478253060740538900,60110478253060740579860,60110478252029948428812,60110478253060740629012,60110478252029948477964,60110477953100224692748,60110478253060740686356,60110478253060740694564]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x3H : Handles (cell5x3.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x4 := entries [60110478234506481975820,60110477953100224758284,60110477952005008106004,60110477652946435301900,60110468645820195037708,60110468645820195062292,60110473149415527948612,60110478253060741530132,60110478253060741628436,60110478252029949477388,60110478234506482917900,60110478253060741685780,60110478253060741693988,60110478234506482975244,60110478233411266322964]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x4H : Handles (cell5x4.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x5 := entries [60110473149415528391180,60110478253060741743140,60110478234506483024396,60110478253060741784100,60110478234506483065356,60110478234506483073560,60110478233411266413076,60110478253060741833252,60110478234506483114508,60110478253060741882404,60110478234506483163660,60110478252029949739556,60110478234506483171860,60110478234506483180056,60110478233411266519572]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x5H : Handles (cell5x5.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x6 := entries [60110478215823375442444,60110473149415528587788,60110473149415528653324,60110473149415528743444,60110478252029950083624,60110478253060742357524,60110478253060742365716,60110478234506483655192,60110478253060742390292,60110478252029950239244,60110478252029950247464,60110478253060742414868,60110478252029950263820,60110477953100226470412,60110477953100226478616]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x6H : Handles (cell5x6.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def cell5x7 := entries [60110478250934733627940,60110477952005009834516,60110396588294878282252,60110478253060742496788,60110478252029950345740,60110478252029950353992,60110478234506483802636,60110478234506483810888,60110478234506483819032,60110478233411267158548,60110478215823376081420,60110478253060742546000,60110478250934733734468,60110477934417118855692,60110478233411267174980,60110477652946437120524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell5x7H : Handles (cell5x7.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 1 8191)) (z:=26898) (by decide +kernel)
def appc5B0 := (cell5x0.map wordOf) ++ (cell5x1.map wordOf)
lemma appc5B0H : Handles appc5B0 := Handles.append cell5x0H cell5x1H
def appc5B1 := (cell5x2.map wordOf) ++ (cell5x3.map wordOf)
lemma appc5B1H : Handles appc5B1 := Handles.append cell5x2H cell5x3H
def appc5B2 := (cell5x4.map wordOf) ++ (cell5x5.map wordOf)
lemma appc5B2H : Handles appc5B2 := Handles.append cell5x4H cell5x5H
def appc5B3 := (cell5x6.map wordOf) ++ (cell5x7.map wordOf)
lemma appc5B3H : Handles appc5B3 := Handles.append cell5x6H cell5x7H
def appc5B4 := (appc5B0) ++ (appc5B1)
lemma appc5B4H : Handles appc5B4 := Handles.append appc5B0H appc5B1H
def appc5B5 := (appc5B2) ++ (appc5B3)
lemma appc5B5H : Handles appc5B5 := Handles.append appc5B2H appc5B3H
def appc5B6 := (appc5B4) ++ (appc5B5)
lemma appc5B6H : Handles appc5B6 := Handles.append appc5B4H appc5B5H
def cell6x0 := entries [60110473222795035926802,60110472941388779258122,60110473222795036533010,60110472941388780151050,60110473222795037434130,60110477989177943965858,60110477989177943990562,60110410435183533515042,60110472941388781183242,60110473222795038458130]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x0H : Handles (cell6x0.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x1 := entries [60110409873401812074762,60110410435183534506370,60110473222795039039762,60110472941388782035210,60110473222795039293714,60110472941388782911754,60110473222795040186642,60110472941388783722762,60110473222795040964930,60110477427396225401098]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x1H : Handles (cell6x1.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x2 := entries [60110409873401814941962,60110194826450888622354,60110477989177948012706,60110477989177948045602,60110477989177948070274,60110410435183537635618,60110410435183537676674,60110266882945415242018,60110266882945415283074,60110477427396226834570]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x2H : Handles (cell6x2.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x3 := entries [60110477427396226965770,60110468438888669913354,60110477708802484232578,60110468720294927163682,60110463935357762035978,60110463653887080300820,60110477427396227293706,60110468438888670282250,60110477708802484617746,60110468720294927565330]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x3H : Handles (cell6x3.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x4 := entries [60110463935357762454026,60110463653887080710662,60110409873401816973834,60110410154808074371602,60110194826450890777106,60110266058311696261650,60110265495434757284358,60110472941388786680074,60110473222795043930434,60110472941388786843914]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x4H : Handles (cell6x4.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x5 := entries [60110478253060741202114,60110478253060741218626,60110478253060741235074,60110473503170509242658,60110473222795044159762,60110472941388786925834,60110472659918105182470,60110473222795044176194,60110472941388786950466,60110472659918105215300]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x5H : Handles (cell6x5.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x6 := entries [60110122505042782224712,60110473222795044602386,60110194562568101093906,60110478253060741775938,60110473503170509881890,60110473222795044798994,60110472941388787565066,60110472659918105821702,60110194562568101290514,60110194562568101356050]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x6H : Handles (cell6x6.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def cell6x7 := entries [60110477427396229292298,60110477427396229366282,60110266882945418789410,60110261572304256647714,60110261009427317678628,60110410699066331980418,60110338922947270763074,60110410435183541322370,60110410154808076247682,60110194826450892595730,60110409591931137278596]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell6x7H : Handles (cell6x7.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 0 8191)) (z:=13458) (by decide +kernel)
def appc6B0 := (cell6x0.map wordOf) ++ (cell6x1.map wordOf)
lemma appc6B0H : Handles appc6B0 := Handles.append cell6x0H cell6x1H
def appc6B1 := (cell6x2.map wordOf) ++ (cell6x3.map wordOf)
lemma appc6B1H : Handles appc6B1 := Handles.append cell6x2H cell6x3H
def appc6B2 := (cell6x4.map wordOf) ++ (cell6x5.map wordOf)
lemma appc6B2H : Handles appc6B2 := Handles.append cell6x4H cell6x5H
def appc6B3 := (cell6x6.map wordOf) ++ (cell6x7.map wordOf)
lemma appc6B3H : Handles appc6B3 := Handles.append cell6x6H cell6x7H
def appc6B4 := (appc6B0) ++ (appc6B1)
lemma appc6B4H : Handles appc6B4 := Handles.append appc6B0H appc6B1H
def appc6B5 := (appc6B2) ++ (appc6B3)
lemma appc6B5H : Handles appc6B5 := Handles.append appc6B2H appc6B3H
def appc6B6 := (appc6B4) ++ (appc6B5)
lemma appc6B6H : Handles appc6B6 := Handles.append appc6B4H appc6B5H
def cell7x0 := entries [60110477989177944056067,60110478215823368298755,60110477424174996324611,60110478213624630288705,60110477421976258289929,60110459038288726417669,60110458774405935759626,60110478253060735656195]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x0H : Handles (cell7x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def cell7x1 := entries [60110477989177945055491,60110478213624631238977,60110478253060738547971,60110477989177947906307,60110477989177948184835,60110478215823372419331,60110477424175000453379,60110478213624634417473]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x1H : Handles (cell7x1.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def cell7x2 := entries [60110477421976262418697,60110468645820193227011,60110468381937402568963,60110468379738664534281,60110459038288730595589,60110458774405939937546,60110478253060740588035,60110477989177949987331,60110478250934731891203]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x2H : Handles (cell7x2.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def cell7x3 := entries [60110477987051941241347,60110463931041321197827,60110463928842583163145,60110473222795044233552,60110463931041321230616,60110478253060741644803,60110478250934732890627,60110477652946436375043]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x3H : Handles (cell7x3.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def cell7x4 := entries [60110473222795044774403,60110477652946436522499,60110463931041321918979,60110477389063645946371,60110473222795044987395,60110463931041322009091,60110463365892915765763,60110170807985881702917]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x4H : Handles (cell7x4.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def cell7x5 := entries [60110170544103091036675,60110170807985881727497,60110478253060742373891,60110477989177951764995,60110478215823375983107,60110477989177951838723,60110477708802486780419,60110401182793193611856,60110468045487703720453]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell7x5H : Handles (cell7x5.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 5 8191)) (z:=26898) (by decide +kernel)
def appc7B0 := (cell7x0.map wordOf) ++ (cell7x1.map wordOf)
lemma appc7B0H : Handles appc7B0 := Handles.append cell7x0H cell7x1H
def appc7B1 := (cell7x2.map wordOf) ++ (cell7x3.map wordOf)
lemma appc7B1H : Handles appc7B1 := Handles.append cell7x2H cell7x3H
def appc7B2 := (cell7x4.map wordOf) ++ (cell7x5.map wordOf)
lemma appc7B2H : Handles appc7B2 := Handles.append cell7x4H cell7x5H
def appc7B3 := (appc7B0) ++ (appc7B1)
lemma appc7B3H : Handles appc7B3 := Handles.append appc7B0H appc7B1H
def appc7B4 := (appc7B3) ++ (appc7B2)
lemma appc7B4H : Handles appc7B4 := Handles.append appc7B3H appc7B2H
def cell8x0 := entries [60110478253060732985568,60110478253060733386892,60110478250934724583588,60110478253060733427852,60110478215823366979724,60110478253060733460704,60110478215823367004360,60110478253060733518092,60110473453692478308620,60110478250934724763940,60110478201456701522244,60110473418581120721188,60110478253060734132364,60110478250934725329060,60110478253060734165216,60110478253060734255244,60110478250934725451940,60110478236568059887756,60110477652946428887180,60110478236568059912400,60110477652946428895384,60110478253060734386444,60110478236568059977996,60110473453692479193356,60110478250934725656868,60110477652946429042956,60110478201456702423364,60110477636453754634516,60110473418581121622308,60110463848577942364428,60110478253060734591244,60110478215823368143116,60110477358204298510476,60110478215823368192324,60110478199330693783876,60110477358204298535180,60110410402198184632588,60110410661828957716804,60110410661828957725000,60110409804209888059660,60110410661828957733252,60110122765704340865292,60110410645336283324804,60110122765704340898120,60110122699733643231500,60110478253060734992608,60110478253060735189132,60110478250934726385828]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x0H : Handles (cell8x0.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def cell8x1 := entries [60110478253060735221984,60110478253060735312140,60110478253060735353100,60110478215823368904972,60110478253060735443212,60110473453692480233740,60110478250934726689060,60110478201456703447364,60110473418581122646308,60110410699066325008652,60110410696940316205348,60110410699066325025036,60110410682573650616588,60110410699066325057888,60110410682573650641232,60110338920821255037252,60110338906454589464912,60110410699066325139872,60110410402198185664912,60110478253060736082144,60110478215823369625800,60110478250934727278884,60110478201456704037188,60110473418581123227940,60110478253060736270476,60110478250934727467172,60110478253060736303328,60110473453692481085708,60110478253060736647308,60110478250934727844004,60110478253060736868492,60110478250934728065188,60110478253060736901344,60110478253060737032460,60110478253060737073420,60110478215823370625292,60110478253060737155340,60110473453692481954060,60110478250934728417572,60110478201456705175876,60110477636453757387028,60110473418581124374820,60110463848577945116940,60110478253060737499276,60110478250934728695972,60110478253060737532128,60110478253060737704204,60110478250934728900900,60110478253060737728864]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x1H : Handles (cell8x1.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def cell8x2 := entries [60110478253060737802380,60110478250934728999076,60110478236568063434892,60110477652946432434316,60110478236568063459536,60110477652946432442520,60110478253060737917196,60110478250934729113892,60110478236568063533324,60110477652946432532748,60110478236568063557968,60110477652946432540952,60110473453692482765068,60110478253060738032032,60110478236568063615376,60110473453692482789680,60110477652946432606600,60110463848577945878796,60110410699066327589132,60110410696940318785828,60110478253060738277644,60110478250934729474340,60110478253060738334988,60110478236568063926540,60110477956192598860044,60110410699066327834892,60110410696940319031588,60110410699066327851276,60110410696940319056196,60110410699066327875852,60110410682573653467404,60110410402198188400908,60110410699066327925088,60110410682573653508432,60110410402198188425520,60110338922947266715916,60110266882945414840588,60110338920821257920836,60110266880819406037284,60110338906454592356688,60110478253060738638092,60110478215823372189964,60110478253060738670944,60110478215823372214600,60110477358204302557324,60110478215823372247364,60110478215823372255560,60110478199330697838916]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x2H : Handles (cell8x2.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def cell8x3 := entries [60110477358204302590220,60110468348952053506316,60110410699066328220064,60110410661828961763720,60110410402198188728588,60110266882945415143692,60110266849960066334988,60110410699066328293824,60110410402198188794256,60110266882945415192928,60110410661828961845576,60110409804209892180236,60110410661828961853828,60110122765704344985868,60110410661828961862024,60110410645336287445380,60110410661828961894848,60110409804209892229508,60110122765704345026888,60110122699733647360268,60110265983836961521932,60110265686968822038796,60110122167716048445708,60110122134730699628812,60110478253060739154188,60110478250934730350884,60110478253060739187040,60110478253060739252748,60110478253060739293708,60110478215823372845580,60110478253060739490016,60110478253060739645708,60110478250934730842404,60110478253060739678560,60110478250934730940612,60110477956192600293516,60110478253060739817696,60110478236568065401040,60110477956192600318128,60110478253060739850508,60110478250934731047204,60110478253060739875084,60110478250934731071812,60110478236568065491212,60110477956192600424716,60110478253060739948896,60110478236568065532240,60110477956192600449328,60110477956192600465808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x3H : Handles (cell8x3.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def cell8x4 := entries [60110478253060740030988,60110478253060740063756,60110478215823373615628,60110478253060740129292,60110478253060740170252,60110478253060740227596,60110478236568065819148,60110477956192600752652,60110478253060740284940,60110477956192600801804,60110478250934731530788,60110478250934731539012,60110478201456708305476,60110477921081243222564,60110410699066329866764,60110410699066329891340,60110410661828963443212,60110410699066329932300,60110410699066329965068,60110266882945416872460,60110410699066329989644,60110410682573655581196,60110410402198190539276,60110266882945416954380,60110478253060740858124,60110478250934732054820,60110478236568066482444,60110477652946435481868,60110478236568066507088,60110477652946435490072,60110473453692485722380,60110478253060740989344,60110478236568066572688,60110473453692485746992,60110477652946435572104,60110463848577948844300,60110478236568066638092,60110477652946435637516,60110478236568066662736,60110477652946435645720,60110478253060741095564,60110478236568066687116,60110478253060741120268,60110478236568066711820,60110478253060741153184,60110478236568066736528,60110473453692485910832,60110477652946435727500]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x4H : Handles (cell8x4.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def cell8x5 := entries [60110477652946435735820,60110478236568066769344,60110477652946435752328,60110477652946435760276,60110477652946435768472,60110477356078296268940,60110477652946435776788,60110477652946435784984,60110477636453761368340,60110477356078296285452,60110477652946435809668,60110477636453761401220,60110463848577949090060,60110477652946435826064,60110477356078296326532,60110463848577949098260,60110121856481245667596,60110121856481245683992,60110478253060741349900,60110478236568066941452,60110478250934732620324,60110477652946436006412,60110478201456709386820,60110477636453761597972,60110478253060741521932,60110478253060741546508,60110478236568067138060,60110410699066331021836,60110410682573656613388,60110338906454595412492,60110478201456709616260,60110473418581128790564,60110477652946436301324,60110477652946436325900,60110477652946436334100,60110477652946436342296,60110477636453761925652,60110477356078296842764,60110194770594842157588,60110463848577949778444,60110194770594842305044,60110122730592990421516,60110463848577949860372,60110478250934733414692,60110338922947270460000,60110478253060742258956,60110478253060742300172,60110478253060742324748,60110194826450892571216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell8x5H : Handles (cell8x5.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 5 8191)) (z:=13458) (by decide +kernel)
def appc8B0 := (cell8x0.map wordOf) ++ (cell8x1.map wordOf)
lemma appc8B0H : Handles appc8B0 := Handles.append cell8x0H cell8x1H
def appc8B1 := (cell8x2.map wordOf) ++ (cell8x3.map wordOf)
lemma appc8B1H : Handles appc8B1 := Handles.append cell8x2H cell8x3H
def appc8B2 := (cell8x4.map wordOf) ++ (cell8x5.map wordOf)
lemma appc8B2H : Handles appc8B2 := Handles.append cell8x4H cell8x5H
def appc8B3 := (appc8B0) ++ (appc8B1)
lemma appc8B3H : Handles appc8B3 := Handles.append appc8B0H appc8B1H
def appc8B4 := (appc8B3) ++ (appc8B2)
lemma appc8B4H : Handles appc8B4 := Handles.append appc8B3H appc8B2H
def cell9x0 := entries [60110474028810073530627,60110474030936082907395,60110474028810074136835,60110455941990681755909,60110474030936083800323,60110474028810075037955,60110464986572477112579,60110455941990682673413,60110478215823368175747,60110478215823368200451,60110454816164075626757,60110410661828957724931,60110121268316673630473,60110474030936084832515,60110474028810076061955,60110455941990683681029,60110410699066325057795,60110410659630220681601]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell9x0H : Handles (cell9x0.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 5 8191)) (z:=13458) (by decide +kernel)
def cell9x1 := entries [60110474028810076643587,60110455941990684262661,60110474030936085684483,60110474028810076897539,60110474030936086561027,60110474028810077790467,60110464986572479865091,60110455941990685425925,60110474030936087372035,60110464986572480626947,60110474026611340534081,60110464984373742592273,60110478253060738384131,60110410699066327924995,60110478215823372222595,60110478215823372255491,60110468645820193005827,60110454816164079706373]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell9x1H : Handles (cell9x1.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 5 8191)) (z:=13458) (by decide +kernel)
def cell9x2 := entries [60110410661828961845507,60110410659630223860097,60110265983836961538307,60110121268316677808393,60110478253060739817603,60110478253060739948803,60110469544928647979267,60110478248735993135489,60110469540603901149473,60110478253060740276739,60110469544928648348163,60110478250934731555331,60110469542802639585795,60110410699066329956867,60110410696940321309187,60110474030936090329347,60110464986572483592451,60110474026611343499585]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell9x2H : Handles (cell9x2.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 5 8191)) (z:=13458) (by decide +kernel)
def cell9x3 := entries [60110464984373745557777,60110474030936090493187,60110477652946435768451,60110477652946435784963,60110464986572483838211,60110460500565042520323,60110477650747697791361,60110464984373745811729,60110460498366304485641,60110194768396103598353,60110474028810082206211,60110477652946436342275,60110464986572484526595,60110194770594842345987,60110460500565043282435,60110194733212017533457,60110162099853789700611,60110478253060742275331,60110478253060742349315]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell9x3H : Handles (cell9x3.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 5 8191)) (z:=13458) (by decide +kernel)
def appc9B0 := (cell9x0.map wordOf) ++ (cell9x1.map wordOf)
lemma appc9B0H : Handles appc9B0 := Handles.append cell9x0H cell9x1H
def appc9B1 := (cell9x2.map wordOf) ++ (cell9x3.map wordOf)
lemma appc9B1H : Handles appc9B1 := Handles.append cell9x2H cell9x3H
def appc9B2 := (appc9B0) ++ (appc9B1)
lemma appc9B2H : Handles appc9B2 := Handles.append appc9B0H appc9B1H
def cell10x0 := entries [60110468157417988981253]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell10x0H : Handles (cell10x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 0 8191)) (z:=26898) (by decide +kernel)
def cell10x1 := entries [60110468438888670749193,60110472941388786991425]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell10x1H : Handles (cell10x1.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 0 8191)) (z:=26898) (by decide +kernel)
def cell10x2 := entries [60110472659918105870853,60110472941388787769865]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell10x2H : Handles (cell10x2.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 0 8191)) (z:=26898) (by decide +kernel)
def cell10x3 := entries [60110396117416138793477,60110477145925547835909]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell10x3H : Handles (cell10x3.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 0 8191)) (z:=26898) (by decide +kernel)
def cell10x4 := entries [60110386828815190319626,60110391613885231038981]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell10x4H : Handles (cell10x4.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 0 8191)) (z:=26898) (by decide +kernel)
def appc10B0 := (cell10x0.map wordOf) ++ (cell10x1.map wordOf)
lemma appc10B0H : Handles appc10B0 := Handles.append cell10x0H cell10x1H
def appc10B1 := (cell10x2.map wordOf) ++ (cell10x3.map wordOf)
lemma appc10B1H : Handles appc10B1 := Handles.append cell10x2H cell10x3H
def appc10B2 := (appc10B0) ++ (appc10B1)
lemma appc10B2H : Handles appc10B2 := Handles.append appc10B0H appc10B1H
def appc10B3 := (appc10B2) ++ (cell10x4.map wordOf)
lemma appc10B3H : Handles appc10B3 := Handles.append appc10B2H cell10x4H
def cell11x0 := entries [60110478183864783315138,60110478253060733395078,60110478219044592451718,60110478183864783790274,60110478253060733575430,60110477059137671577862,60110478253060734140550,60110478183864784494786,60110478253060734263430,60110477657262871019654,60110477622083062341778,60110478253060734468358,60110477657262871175430,60110477059137672478982,60110478219044593615110,60110477427396221665542,60110459045911957684486,60110409873401811190022,60110121275939905036556,60110478183864785322178,60110478253060735197318,60110478183864785551554,60110478253060735320326,60110478219044594376966,60110478253060735500550,60110477059137673502982,60110410699066325016838,60110410629870375469442]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell11x0H : Handles (cell11x0.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 10 8191)) (z:=13458) (by decide +kernel)
def cell11x1 := entries [60110478183864786411714,60110478253060736090374,60110477059137674092806,60110478253060736278662,60110478183864786632898,60110478253060736655494,60110478253060736876678,60110478183864787230914,60110478253060737040646,60110478219044596097286,60110478253060737229062,60110477059137675231494,60110478253060737507462,60110478183864787861698,60110478253060737712390,60110478183864788058434,60110478253060737810566,60110477657262874566790,60110477622083065888914,60110478253060737925382,60110477657262874665222,60110477622083065987346,60110478253060738048448,60110477657262874747280,60110410699066327597318,60110478253060738285830,60110410699066327843078,60110410435183537201414]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell11x1H : Handles (cell11x1.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 10 8191)) (z:=13458) (by decide +kernel)
def cell11x2 := entries [60110478219044597661958,60110478183864789000514,60110477427396225720582,60110468387349061124358,60110459045911961764102,60110410629870378549634,60110410665050187375040,60110409873401815376264,60110265989248620314886,60110121275939909214476,60110478253060739162374,60110478183864789516610,60110478253060739260934,60110478219044598317574,60110478183864789819586,60110478253060739653894,60110478183864790008130,60110477989177949085830,60110478253060739858694,60110477989177949217030,60110477989177949323680,60110478253060740039174,60110478219044599087622,60110478253060740137478,60110477989177949520390,60110478253060740342278,60110477989177949684230,60110410699066329874950]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell11x2H : Handles (cell11x2.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 10 8191)) (z:=13458) (by decide +kernel)
def cell11x3 := entries [60110410665050188915206,60110410435183539438086,60110478253060740866310,60110477657262877614342,60110477622083068936466,60110478253060741013952,60110477657262877712784,60110477657262877769990,60110477622083069092114,60110477657262877859974,60110477657262877868294,60110477622083069198722,60110477393380087226502,60110477393380087243014,60110463935357763297542,60110477657262877966736,60110463935357763322136,60110478253060741431814,60110477657262878138886,60110477059137679442438,60110473503170509668870,60110477657262878433798,60110477657262878458374,60110477393380087800326,60110463935357763985926,60110478253060742226182,60110338853751320789570,60110478253060742308358]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell11x3H : Handles (cell11x3.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 10 8191)) (z:=13458) (by decide +kernel)
def appc11B0 := (cell11x0.map wordOf) ++ (cell11x1.map wordOf)
lemma appc11B0H : Handles appc11B0 := Handles.append cell11x0H cell11x1H
def appc11B1 := (cell11x2.map wordOf) ++ (cell11x3.map wordOf)
lemma appc11B1H : Handles appc11B1 := Handles.append cell11x2H cell11x3H
def appc11B2 := (appc11B0) ++ (appc11B1)
lemma appc11B2H : Handles appc11B2 := Handles.append appc11B0H appc11B1H
def cell12x0 := entries [60110477059004797231366,60110477657262872371480,60110469544928643703046,60110469544795768160546,60110469544928646177030,60110469544795770634530,60110477657262875287832,60110469544928646783238,60110469544795771240738,60110460535406620049674,60110477956192599384326]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell12x0H : Handles (cell12x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 34 8191)) (z:=26898) (by decide +kernel)
def cell12x1 := entries [60110477059004801360134,60110477956059723882882,60110459937281421500682,60110468049615650226438,60110325728807734264326,60110321226307618546182,60110477657262877426182,60110172604102196994434,60110321226307620454848,60110168101602081259908,60110463549309996646662,60110463848239720456466]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell12x1H : Handles (cell12x1.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 34 8191)) (z:=26898) (by decide +kernel)
def cell12x2 := entries [60110172604102197019024,60110096045107554976132,60110325728807736320518,60110321226307620585990,60110321226307620635142,60110325726480400982562,60110312218980053754374,60110172604102197207562,60110168101602081464838,60110473154762762666502,60110477355740068446732,60110463848239721259532]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell12x2H : Handles (cell12x2.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 34 8191)) (z:=26898) (by decide +kernel)
def appc12B0 := (cell12x0.map wordOf) ++ (cell12x1.map wordOf)
lemma appc12B0H : Handles appc12B0 := Handles.append cell12x0H cell12x1H
def appc12B1 := (appc12B0) ++ (cell12x2.map wordOf)
lemma appc12B1H : Handles appc12B1 := Handles.append appc12B0H cell12x2H
def cell13x0 := entries [60110477708802477146260,60110477708802477211796,60110469544928640991396,60110477708802477375636,60110469544928641155236,60110477708802477506708,60110477708802477588628,60110477989177942753444,60110469544928641466532,60110478253060733526404,60110474030936082866500,60110473503170501550372,60110472941388779233548,60110469281045850906916,60110473222795036524868,60110477708802477981844,60110477708802478055572,60110469544928641835172,60110477708802478153876,60110469544928641933476,60110477708802478276756,60110477708802478358676,60110469544928642171044,60110478253060734288068,60110474030936083652804,60110478253060734402948,60110474030936083743044,60110473503170502435108,60110473222795037352212,60110472941388780118284,60110469281045851791652,60110464778545736057108,60110473222795037425988,60110464778545736106260,60110477989177943892132,60110477989177943916836,60110469544928642629924,60110477989177943974276,60110397768809581494564,60110477708802479161492,60110477708802479227028,60110469544928642998436,60110477708802479333524,60110477708802479415444,60110469544928643227812,60110477708802479513876]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell13x0H : Handles (cell13x0.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 1 8191)) (z:=6738) (by decide +kernel)
def cell13x1 := entries [60110477989177944678692,60110469544928643391780,60110478253060735451524,60110474030936084791620,60110473503170503475492,60110472941388781158668,60110469281045852832036,60110473222795038449988,60110402254817023721796,60110393266309466661140,60110477708802480021652,60110477708802480128148,60110469544928643899556,60110477708802480210068,60110477708802480283796,60110477989177945391268,60110469544928644087972,60110473222795039031620,60110477708802480439444,60110477708802480504980,60110469544928644309156,60110473503170504327460,60110472941388782010636,60110477708802480783508,60110477989177945890980,60110477708802480881812,60110469544928644677796,60110477708802481021076,60110477708802481094804,60110469544928644907172,60110477708802481234068,60110477989177946399012,60110469544928645112100,60110478253060737163652,60110474030936086503748,60110473503170505195812,60110473222795040112916,60110472941388782878988,60110469281045854552356,60110464778545738817812,60110473222795040178500,60110464778545738858772,60110477708802481651860,60110477708802481725588,60110469544928645537956,60110477708802481889428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell13x1H : Handles (cell13x1.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 1 8191)) (z:=6738) (by decide +kernel)
def cell13x2 := entries [60110477708802481938708,60110477989177947054468,60110469544928645734692,60110478253060737835204,60110474030936087199940,60110478253060737933636,60110478253060737958276,60110474030936087298372,60110474030936087339396,60110473503170506006820,60110473222795040923924,60110473503170506023236,60110473222795040948548,60110464778545739628820,60110472941388783722824,60110464778545739645264,60110477708802482471188,60110478253060738293956,60110477708802482544788,60110478253060738326852,60110477989177947660580,60110477708802482577684,60110477427396225343756,60110474030936087691588,60110465042428530647316,60110402254817026572612,60110397768809585262884,60110393266309469528340,60110477989177947947172,60110477989177947963684,60110477989177947996548,60110469544928646676772,60110477989177948029316,60110469544928646709540,60110397768809585590564,60110397768809585631620,60110477708802483331220,60110477708802483396756,60110469544928647192868,60110477708802483462676,60110477989177948619300,60110469544928647332388,60110477708802483716244,60110469544928647495844,60110477708802483822740,60110477708802483872020]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell13x2H : Handles (cell13x2.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 1 8191)) (z:=6738) (by decide +kernel)
def cell13x3 := entries [60110477989177949004164,60110469544928647684388,60110477708802483978388,60110478253060739784900,60110477989177949118628,60110477708802484035732,60110477427396226801804,60110469544928647815332,60110465042428532080788,60110478253060739899716,60110477989177949233444,60110477708802484150548,60110478253060739916164,60110477989177949266308,60110469544928647946532,60110477708802484191620,60110465042428532211988,60110477427396226965896,60110468720294927139108,60110464498170276479252,60110468438888669913384,60110463935357762027796,60110465042428532253072,60110464498170276503856,60110463935357762035992,60110477989177949389348,60110469544928648102436,60110478253060740219460,60110477989177949553188,60110477708802484470292,60110477427396227236364,60110474030936089584196,60110469544928648274468,60110465042428532539924,60110477989177949643396,60110469544928648323620,60110468720294927499796,60110468438888670265868,60110464498170276848148,60110477708802484609668,60110465042428532630036,60110468720294927557156,60110464498170276897300,60110402254817028620868,60110397768809587302948,60110402254817028686404]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell13x3H : Handles (cell13x3.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 1 8191)) (z:=6738) (by decide +kernel)
def cell13x4 := entries [60110397768809587401252,60110478253060740882756,60110474030936090247492,60110474030936090296708,60110473503170508964132,60110473222795043881236,60110473503170508980548,60110473222795043905860,60110464778545742586132,60110472941388786680136,60110464778545742610768,60110478253060741038276,60110474030936090403140,60110474030936090452164,60110478253060741136772,60110474030936090476868,60110473222795044069700,60110464778545742749972,60110472941388786843976,60110473222795044102468,60110478253060741218752,60110472941388786917700,60110460275014834938124,60110474030936090575296,60110473222795044159824,60110472941388786925896,60110464778545742856528,60110460275014834970952,60110474030936090706500,60110478253060741563012,60110474030936090903108,60110402254817029718596,60110473222795044577812,60110473222795044594244,60110464778545743274516,60110473222795044749892,60110464778545743430164,60110473222795044782660,60110472941388787556932,60110460275014835577356,60110477989177951584420,60110477427396229267596,60110474030936091607364,60110478253060742316612,60110477708802486567444,60110474030936091673156]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell13x4H : Handles (cell13x4.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 1 8191)) (z:=6738) (by decide +kernel)
def appc13B0 := (cell13x0.map wordOf) ++ (cell13x1.map wordOf)
lemma appc13B0H : Handles appc13B0 := Handles.append cell13x0H cell13x1H
def appc13B1 := (cell13x2.map wordOf) ++ (cell13x3.map wordOf)
lemma appc13B1H : Handles appc13B1 := Handles.append cell13x2H cell13x3H
def appc13B2 := (appc13B0) ++ (appc13B1)
lemma appc13B2H : Handles appc13B2 := Handles.append appc13B0H appc13B1H
def appc13B3 := (appc13B2) ++ (cell13x4.map wordOf)
lemma appc13B3H : Handles appc13B3 := Handles.append appc13B2H cell13x4H
def cell14x0 := entries [60110478253060732846184,60110478253060732862632,60110478253060732887208,60110478236568058470552,60110478253060732919976,60110478253060732928104,60110478253060732944552,60110478236568058527896,60110478253060732952776,60110477956192593453208,60110469511943292149928,60110469544928640991456,60110469511943292158128,60110478253060733026408,60110478253060733042856,60110478236568058626200,60110478253060733075624,60110478253060733091944,60110478253060733108392,60110478236568058691736,60110478253060733116616,60110477956192593617048,60110478236568058708176,60110477956192593625264,60110469511943292313768,60110469511943292321968,60110478253060733173864,60110478236568058773592,60110478253060733206696,60110478236568058790040,60110478253060733231272,60110478253060733247656,60110478236568058831000,60110478253060733288616,60110478253060733304936,60110478236568058888280,60110478253060733321384,60110478236568058904728,60110478253060733329608,60110477956192593830040,60110478253060733362344,60110478236568058945688,60110474030936082718888,60110474014443408302232,60110474030936082727112,60110469544928641401000,60110474014443408318672,60110478253060733403304,60110478253060733411528,60110477956192593911960,60110478253060733419744,60110477938669127352488]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x0H : Handles (cell14x0.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x1 := entries [60110474030936082768072,60110469544928641441960,60110474030936082776288,60110469511943292625064,60110469544928641466592,60110469511943292633264,60110469494419826065576,60110474030936082817352,60110473453692478251288,60110474030936082850088,60110478253060733518216,60110474030936082858312,60110469544928641532200,60110478219044592542088,60110474030936082866528,60110473996919941882184,60110473453692478292248,60110473453692478300464,60110473436169011732776,60110469231567827648808,60110469214044361089320,60110478236568059158928,60110474014443408499024,60110473453692478349648,60110473154762754556232,60110478253060733632680,60110478253060733657192,60110478253060733673640,60110478236568059256984,60110478253060733698152,60110478253060733714600,60110478236568059297944,60110477956192594223256,60110478253060733755560,60110478253060733771880,60110478253060733788328,60110478236568059371672,60110478253060733796552,60110477956192594296984,60110478236568059388112,60110477956192594305200,60110469511943292993704,60110469511943293001904,60110478253060733853864,60110478253060733870184,60110478253060733886632,60110478236568059469976,60110477956192594395288,60110469511943293092008,60110469511943293100208,60110478253060733952104,60110478253060733968552]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x1H : Handles (cell14x1.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x2 := entries [60110478253060733993064,60110478253060734009512,60110478236568059592856,60110477956192594518168,60110478253060734058664,60110478253060734074984,60110478236568059658328,60110478253060734091432,60110478236568059674776,60110478253060734099656,60110477956192594600088,60110478236568059691216,60110477956192594608304,60110478253060734124200,60110478236568059707544,60110474030936083472584,60110469544928642146472,60110474014443409064144,60110469511943293329576,60110469544928642171104,60110469511943293337776,60110469494419826770088,60110478236568059764824,60110478253060734197928,60110478236568059781272,60110478253060734230696,60110478236568059814040,60110474030936083587240,60110474014443409170584,60110474030936083595464,60110469544928642269352,60110474014443409187024,60110478253060734271656,60110478236568059855000,60110478236568059863240,60110478236568059871440,60110478219044593303752,60110474030936083636424,60110474014443409227976,60110465042428526575768,60110474030936083652832,60110474014443409236176,60110473996919942668488,60110465042428526592208,60110474030936083685704,60110473453692479119640,60110474030936083718440,60110474014443409301784,60110478253060734386568,60110474030936083726664,60110469544928642400552,60110478236568059978120,60110474014443409318216]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x2H : Handles (cell14x2.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x3 := entries [60110465042428526666008,60110478219044593418632,60110474030936083743072,60110474014443409326416,60110473996919942758728,60110473453692479168792,60110473453692479177000,60110473453692479185200,60110473436169012617512,60110473154762755383576,60110469231567828533544,60110464745560387207448,60110469214044361974056,60110464710513454088472,60110478236568060051856,60110474014443409391952,60110465042428526747984,60110473453692479250768,60110473154762755457352,60110464745560387273008,60110464710513454137624,60110478253060734541992,60110478253060734550216,60110477956192595050648,60110478253060734558432,60110477938669128491176,60110478253060734566696,60110478253060734574920,60110477956192595075352,60110478253060734583136,60110477938669128515880,60110474030936083931464,60110469544928642605352,60110469494419827228968,60110477956192595141008,60110477938669128573320,60110460522404944609576,60110397768809581478216,60110397735824232653096,60110397768809581494624,60110397718300766093608,60110478253060734828648,60110478253060734845096,60110478236568060428440,60110478253060734877864,60110478253060734885992,60110478253060734902440,60110478236568060485784,60110478236568060494032,60110478253060734935208,60110478253060734943336,60110478253060734959784]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x3H : Handles (cell14x3.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x4 := entries [60110478236568060543128,60110478253060734968008,60110477956192595468440,60110478236568060559568,60110477956192595476656,60110469544928642998496,60110469511943294165168,60110478253060735017064,60110478253060735033448,60110478253060735049896,60110478236568060641488,60110478253060735074472,60110478236568060657816,60110478253060735115432,60110478253060735131752,60110478236568060715096,60110478253060735148200,60110478236568060731544,60110478253060735156424,60110477956192595656856,60110478236568060747984,60110477956192595665072,60110478253060735180968,60110478236568060764312,60110474030936084529352,60110469544928643203240,60110474014443410120912,60110469511943294386344,60110469544928643227872,60110469511943294394544,60110469494419827826856,60110478253060735238440,60110478253060735254824,60110478236568060838168,60110478253060735287592,60110478236568060870936,60110474030936084644136,60110474014443410227480,60110469544928643326248,60110478253060735328552,60110478253060735336776,60110477956192595837208,60110478253060735344992,60110477938669129277736,60110474030936084693320,60110469544928643367208,60110469511943294550312,60110474030936084742472,60110473453692480176408,60110474030936084775208,60110478253060735443336,60110474030936084783432,60110469544928643457320]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x4H : Handles (cell14x4.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x5 := entries [60110474030936084791648,60110473996919943807304,60110473453692480217368,60110473453692480225584,60110473436169013657896,60110469231567829573928,60110478236568061084048,60110474014443410424144,60110473453692480274768,60110473154762756481352,60110402254817023680808,60110402254817023689032,60110397768809582362920,60110402238324349280592,60110402254817023705416,60110402238324349296968,60110393266309466644760,60110402254817023721824,60110402238324349305168,60110402220800882737480,60110393266309466661200,60110402254817023812032,60110397768809582485920,60110325728807730626912,60110478253060735762600,60110478236568061345944,60110478253060735795304,60110478253060735811752,60110478236568061395096,60110478253060735836328,60110478253060735844456,60110478253060735860904,60110478236568061444248,60110478253060735869128,60110477956192596369560,60110478236568061460688,60110477956192596377776,60110469511943295066288,60110478253060735909992,60110478253060735926440,60110478236568061509784,60110478253060735951016,60110478236568061534360,60110478253060735983784,60110478253060736000104,60110478236568061583448,60110478253060736016552,60110478236568061599896,60110478253060736024776,60110477956192596525208,60110478253060736041128,60110478253060736049352]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x5H : Handles (cell14x5.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x6 := entries [60110477956192596549784,60110478253060736057568,60110477938669129990312,60110469511943295246504,60110469544928644088032,60110469511943295254704,60110469494419828687016,60110474014443411013968,60110473154762757062984,60110478253060736139368,60110478253060736155816,60110478253060736180392,60110478236568061763736,60110478253060736213160,60110478253060736221288,60110478253060736237736,60110478236568061821080,60110478253060736245960,60110477956192596746392,60110474030936085602472,60110474030936085610696,60110469544928644284584,60110474014443411202256,60110469511943295467688,60110469544928644309216,60110469511943295475888,60110473453692481069336,60110473453692481077552,60110473436169014509864,60110478253060736385192,60110478253060736409704,60110478253060736426152,60110478236568062009496,60110478253060736450664,60110478253060736467112,60110478236568062050456,60110478253060736491688,60110478253060736508008,60110478236568062091352,60110478253060736524456,60110478236568062107800,60110478236568062116048,60110478253060736540840,60110478253060736549064,60110477956192597049496,60110478253060736557280,60110477938669130490024,60110478253060736589992,60110478253060736598120,60110478253060736614568,60110478236568062197912,60110477956192597123224,60110474030936085979304]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x6H : Handles (cell14x6.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x7 := entries [60110474030936085987528,60110469544928644661416,60110474014443411579088,60110469511943295844528,60110478253060736696424,60110478253060736712808,60110478253060736729256,60110478236568062320848,60110478253060736753832,60110478236568062337176,60110477956192597262488,60110478253060736802984,60110478253060736811112,60110478236568062394456,60110478253060736827560,60110478236568062410904,60110478253060736835784,60110477956192597336216,60110478253060736860328,60110478236568062443672,60110474030936086208712,60110469544928644882600,60110474014443411800272,60110469511943296065704,60110469544928644907232,60110469511943296073904,60110469494419829506216,60110478253060736934056,60110478253060736950376,60110478236568062533720,60110478253060736966824,60110478236568062550168,60110478253060736975048,60110477956192597475480,60110478253060737007912,60110478236568062591256,60110474030936086364456,60110474014443411947800,60110469544928645046568,60110478253060737048872,60110478253060737057096,60110477956192597557528,60110478253060737065312,60110477938669130998056,60110474030936086413640,60110469544928645087528,60110469511943296270632,60110474030936086462792,60110473453692481888536,60110474030936086487336,60110474014443412070680,60110478253060737155464]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x7H : Handles (cell14x7.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x8 := entries [60110474030936086495560,60110469544928645169448,60110474030936086503776,60110474014443412087120,60110473996919945519432,60110473453692481929496,60110473453692481937704,60110473453692481945904,60110473436169015378216,60110473154762758144280,60110469231567831294248,60110464745560389968152,60110478236568062812560,60110474014443412152656,60110473453692482003280,60110473154762758209864,60110464745560390025520,60110464710513456890136,60110478253060737310824,60110478253060737327208,60110478253060737343656,60110478236568062935248,60110478253060737368168,60110478253060737384616,60110478236568062967960,60110477956192597893272,60110478253060737425576,60110478253060737441896,60110478236568063025240,60110478253060737458344,60110478236568063041688,60110478253060737466568,60110477956192597967000,60110478236568063058128,60110477956192597975216,60110478253060737491112,60110478236568063074456,60110474030936086839496,60110469544928645513384,60110474014443412431056,60110469511943296696488,60110469544928645538016,60110469511943296704688,60110469494419830137000,60110478253060737548392,60110478253060737581224,60110478253060737605736,60110478236568063189080,60110478253060737622184,60110478236568063205528,60110478253060737630408,60110477956192598130840,60110478236568063221968]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x8H : Handles (cell14x8.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x9 := entries [60110477956192598139056,60110478253060737655080,60110478253060737671464,60110478236568063254808,60110478253060737679688,60110477956192598180120,60110478236568063271248,60110477956192598188336,60110474030936087036200,60110478253060737704328,60110474030936087044424,60110469544928645718312,60110478236568063295888,60110474014443412635984,60110478253060737720768,60110477956192598221200,60110469544928645734752,60110469511943296901424,60110478253060737745064,60110478236568063328408,60110478236568063336656,60110478253060737777832,60110478236568063361176,60110474030936087134376,60110474014443412717720,60110474030936087142600,60110469544928645816488,60110474014443412734160,60110478253060737818792,60110478236568063402136,60110478236568063410376,60110478236568063418576,60110478219044596850888,60110474030936087183560,60110474014443412775112,60110465042428530122904,60110474030936087199968,60110474014443412783312,60110473996919946215624,60110465042428530139344,60110478253060737892648,60110478236568063475992,60110474030936087249192,60110474014443412832536,60110478253060737917320,60110474030936087257416,60110469544928645931304,60110478236568063508880,60110474014443412848976,60110478236568063517008,60110474030936087281992,60110478236568063533448]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x9H : Handles (cell14x9.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x10 := entries [60110474014443412873544,60110465042428530221336,60110478253060737958304,60110478236568063541648,60110478219044596973960,60110474030936087298400,60110474014443412881744,60110473996919946314056,60110478236568063549888,60110465042428530237776,60110474030936087323016,60110473453692482740504,60110473453692482748752,60110474030936087339424,60110474014443412922768,60110473453692482756912,60110473154762758955288,60110473453692482765128,60110464745560390779160,60110474030936087355840,60110473453692482773328,60110473436169016205640,60110474014443412947392,60110465042428530295184,60110473453692482781536,60110473154762758979912,60110464745560390795568,60110464710513457660184,60110478253060738081064,60110478253060738089128,60110478253060738105640,60110478236568063688984,60110402254817026261288,60110402254817026269512,60110397768809584943400,60110402238324351861072,60110478253060738187368,60110478236568063770712,60110478253060738203944,60110478236568063787288,60110478253060738212168,60110477956192598712600,60110478253060738236584,60110478236568063819928,60110478253060738253096,60110478236568063836440,60110474030936087609640,60110474014443413192984,60110478253060738277768,60110474030936087617864,60110469544928646291752,60110478236568063869328,60110474014443413209424]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x10H : Handles (cell14x10.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x11 := entries [60110478253060738293984,60110478236568063877328,60110477657262874992792,60110478253060738302248,60110478236568063885592,60110478253060738310472,60110477956192598810904,60110478236568063902024,60110477956192598819112,60110478253060738326880,60110478236568063910224,60110478219044597342536,60110477956192598827312,60110477938669132259624,60110477657262875025688,60110474030936087675208,60110469544928646349096,60110474014443413266760,60110465042428530614552,60110474014443413274960,60110473996919946707272,60110465025935856214296,60110402254817026515272,60110397768809585189160,60110402238324352106832,60110402254817026531656,60110397768809585205544,60110397768809585213768,60110397735824236380440,60110397735824236388656,60110402254817026556232,60110397768809585230120,60110402238324352147784,60110393266309469495576,60110402254817026572640,60110402238324352155984,60110402220800885588296,60110397735824236421416,60110393249816795095320,60110397768809585262944,60110397735824236429616,60110397718300769861928,60110393266309469528400,60110393249816795111728,60110393214769861976344,60110325728807733403944,60110325728807733412168,60110321226307617710416,60110478253060738597032,60110478253060738605256,60110477956192599105688,60110478253060738613472]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x11H : Handles (cell14x11.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x12 := entries [60110477938669132546216,60110478253060738621768,60110477956192599122200,60110478253060738629984,60110477938669132562728,60110478253060738638216,60110474030936087978312,60110469544928646652200,60110478253060738646432,60110474030936087986528,60110469511943297835304,60110478253060738662848,60110477956192599163280,60110477938669132595592,60110469544928646676832,60110469511943297843504,60110469494419831275816,60110478253060738687392,60110478253060738695616,60110477956192599196048,60110477938669132628360,60110469494419831308584,60110397768809585566112,60110397735824236749096,60110397768809585590624,60110397718300770189608,60110397768809585598856,60110402254817026941376,60110397768809585615264,60110325728807733731680,60110397735824236790152,60110249169813091696920,60110397768809585631680,60110397735824236798352,60110397718300770230664,60110397735824236806560,60110393249816795480464,60110478253060739014760,60110478253060739031144,60110478253060739047592,60110478236568064639184,60110478253060739072168,60110478236568064655512,60110478253060739096744,60110478253060739113064,60110478253060739129512,60110478236568064712856,60110478253060739137736,60110477956192599638168,60110478236568064729296,60110477956192599646384,60110474030936088494408,60110469544928647168296]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x12H : Handles (cell14x12.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x13 := entries [60110474014443414085968,60110469511943298351400,60110469544928647192928,60110469511943298359600,60110478253060739203624,60110478236568064786968,60110478253060739236392,60110478236568064819736,60110474030936088584744,60110474014443414168088,60110469544928647266856,60110478253060739269160,60110478253060739277384,60110477956192599777816,60110474030936088633928,60110469544928647307816,60110478253060739416232,60110478253060739432552,60110478253060739449000,60110478236568065032344,60110478253060739457224,60110477956192599957656,60110478236568065048784,60110477956192599965872,60110469511943298654376,60110469544928647495904,60110469511943298662576,60110478253060739522728,60110478253060739539048,60110478236568065122392,60110478253060739555496,60110478236568065138840,60110478253060739563720,60110477956192600064152,60110478236568065155280,60110477956192600072368,60110478253060739588392,60110478253060739604776,60110478236568065188120,60110478253060739613000,60110477956192600113432,60110478236568065204560,60110477956192600121648,60110474030936088977704,60110478253060739645832,60110474030936088985928,60110469544928647659816,60110478236568065237392,60110474014443414577488,60110469511943298842920,60110477956192600170896,60110469544928647684448]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x13H : Handles (cell14x13.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x14 := entries [60110469511943298851120,60110478253060739694696,60110478236568065278040,60110478253060739711144,60110478236568065294488,60110477956192600219800,60110477956192600228016,60110478253060739743944,60110477956192600244376,60110469511943298932912,60110478253060739760296,60110478236568065343640,60110478253060739768520,60110477956192600268952,60110478236568065360072,60110477956192600277160,60110478253060739784928,60110478236568065368272,60110478219044598800584,60110477956192600285360,60110477938669133717672,60110477657262876483736,60110469511943298973864,60110465025935857647768,60110469544928647815392,60110469511943298982064,60110465042428532080848,60110465025935857664176,60110464990888924528792,60110478253060739842344,60110478236568065425688,60110478253060739850632,60110469544928647864616,60110478236568065442192,60110478253060739866952,60110477956192600367384,60110478253060739875208,60110474030936089215304,60110469544928647889192,60110477956192600383888,60110469511943299064112,60110478236568065474888,60110477956192600391976,60110478253060739899744,60110478236568065483088,60110477956192600400176,60110477657262876598552,60110478236568065491336,60110465042428532179224,60110478253060739916192,60110478219044598931848,60110477956192600424840,60110469511943299105064]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x14H : Handles (cell14x14.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x15 := entries [60110465025935857778968,60110477938669133865352,60110469544928647946592,60110469511943299113264,60110477956192600441248,60110477657262876639624,60110465042428532212048,60110465025935857795376,60110464990888924659992,60110469511943299137952,60110465025935857811856,60110468651231853019432,60110464429107202359576,60110464990888924692880,60110464429107202375984,60110478253060740006440,60110478236568065589784,60110474030936089362984,60110474014443414946328,60110469544928648045096,60110478253060740047432,60110477956192600547864,60110478253060740055648,60110477938669133988392,60110474030936089403976,60110469544928648077864,60110478253060740121128,60110478236568065704472,60110469544928648143400,60110478253060740153928,60110477956192600654360,60110474030936089510472,60110469544928648184360,60110469511943299359256,60110478253060740194856,60110478236568065778200,60110478253060740203080,60110477956192600703512,60110478236568065794632,60110477956192600711720,60110478253060740219488,60110478236568065802832,60110478219044599235144,60110477956192600719920,60110477938669134152232,60110477657262876918296,60110474030936089567816,60110469544928648241704,60110474014443415159368,60110465042428532507160,60110469511943299433000,60110465025935858106904]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x15H : Handles (cell14x15.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x16 := entries [60110478253060740285064,60110469544928648299048,60110469544928648307272,60110469511943299473944,60110477956192600801928,60110469511943299482152,60110465025935858156056,60110469494419832922664,60110468651231853380120,60110478236568065925776,60110477956192600851088,60110469511943299531312,60110465042428532630096,60110465025935858213424,60110468651231853437480,60110402254817028538920,60110402238324354122264,60110397768809587221032,60110402254817028563496,60110402254817028571720,60110397768809587245608,60110402254817028612680,60110397768809587286568,60110402254817028645448,60110397768809587319336,60110402254817028670024,60110402238324354261576,60110393266309471609368,60110397735824238559784,60110393249816797233688,60110478253060740833576,60110478236568066416920,60110474030936090190120,60110474014443415773464,60110474030936090198344,60110469544928648872232,60110474014443415789904,60110478236568066457928,60110478236568066466128,60110474030936090231112,60110474014443415822664,60110465042428533170456,60110474030936090247520,60110474014443415830864,60110473996919949263176,60110465042428533186896,60110474030936090272136,60110473453692485689624,60110473453692485697872,60110474014443415871880,60110473453692485706024,60110474030936090296736,60110474014443415880080]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x16H : Handles (cell14x16.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x17 := entries [60110473453692485714224,60110473154762761912600,60110473453692485722440,60110464745560393736472,60110474030936090313152,60110473453692485730640,60110473436169019162952,60110474014443415904704,60110465042428533252496,60110473453692485738848,60110473154762761937224,60110464745560393752880,60110464710513460617496,60110464710513460633936,60110478253060741021864,60110478236568066605208,60110478236568066613448,60110478236568066621648,60110474030936090386760,60110474014443415978312,60110465042428533326104,60110474030936090403168,60110474014443415986512,60110473996919949418824,60110465042428533342544,60110474030936090427560,60110474014443416010904,60110474030936090435784,60110474014443416027336,60110474030936090452192,60110474014443416035536,60110473996919949467848,60110478253060741120392,60110474030936090460488,60110469544928649134376,60110478236568066711944,60110474014443416052040,60110465042428533399832,60110478253060741136800,60110478236568066720144,60110474014443416060240,60110473996919949492552,60110465042428533416336,60110473154762762101064,60110464745560393916720,60110478236568066752960,60110474014443416101312,60110473453692485935456,60110473154762762133832,60110473996919949582784,60110473154762762182992,60110460242029486104872]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x17H : Handles (cell14x17.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def cell14x18 := entries [60110460224506019553608,60110474030936090665544,60110474030936090681896,60110474014443416265240,60110474030936090690120,60110474014443416281672,60110465042428533629464,60110474030936090706528,60110474014443416289872,60110473996919949722184,60110465042428533711440,60110478253060741522056,60110474030936090862152,60110469544928649536040,60110474030936090878504,60110474014443416461848,60110478253060741546632,60110474030936090886728,60110478236568067138184,60110474014443416478280,60110465042428533826072,60110478253060741563040,60110478236568067146384,60110478219044600578696,60110474014443416486480,60110473996919949918792,60110402238324355277336,60110402254817029702216,60110402238324355293768,60110402238324355301968,60110402220800888734280,60110321226307620774424,60110473154762762625608,60110464745560394441264,60110473154762762781256,60110473154762762814024,60110473154762762822224,60110474030936091541800,60110478253060742209704,60110478236568067793048,60110474030936091558184,60110478236568067809680,60110478253060742242472,60110477956192602751152,60110477938669136183464,60110474030936091599176,60110478253060742292008,60110478236568067875352,60110469544928650314280,60110478236568067899984,60110477657262879015448,60110474030936091664968,60110321226307621691984]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell14x18H : Handles (cell14x18.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 3 8191)) (z:=6738) (by decide +kernel)
def appc14B0 := (cell14x0.map wordOf) ++ (cell14x1.map wordOf)
lemma appc14B0H : Handles appc14B0 := Handles.append cell14x0H cell14x1H
def appc14B1 := (cell14x2.map wordOf) ++ (cell14x3.map wordOf)
lemma appc14B1H : Handles appc14B1 := Handles.append cell14x2H cell14x3H
def appc14B2 := (cell14x4.map wordOf) ++ (cell14x5.map wordOf)
lemma appc14B2H : Handles appc14B2 := Handles.append cell14x4H cell14x5H
def appc14B3 := (cell14x6.map wordOf) ++ (cell14x7.map wordOf)
lemma appc14B3H : Handles appc14B3 := Handles.append cell14x6H cell14x7H
def appc14B4 := (cell14x8.map wordOf) ++ (cell14x9.map wordOf)
lemma appc14B4H : Handles appc14B4 := Handles.append cell14x8H cell14x9H
def appc14B5 := (cell14x10.map wordOf) ++ (cell14x11.map wordOf)
lemma appc14B5H : Handles appc14B5 := Handles.append cell14x10H cell14x11H
def appc14B6 := (cell14x12.map wordOf) ++ (cell14x13.map wordOf)
lemma appc14B6H : Handles appc14B6 := Handles.append cell14x12H cell14x13H
def appc14B7 := (cell14x14.map wordOf) ++ (cell14x15.map wordOf)
lemma appc14B7H : Handles appc14B7 := Handles.append cell14x14H cell14x15H
def appc14B8 := (cell14x16.map wordOf) ++ (cell14x17.map wordOf)
lemma appc14B8H : Handles appc14B8 := Handles.append cell14x16H cell14x17H
def appc14B9 := (appc14B0) ++ (appc14B1)
lemma appc14B9H : Handles appc14B9 := Handles.append appc14B0H appc14B1H
def appc14B10 := (appc14B2) ++ (appc14B3)
lemma appc14B10H : Handles appc14B10 := Handles.append appc14B2H appc14B3H
def appc14B11 := (appc14B4) ++ (appc14B5)
lemma appc14B11H : Handles appc14B11 := Handles.append appc14B4H appc14B5H
def appc14B12 := (appc14B6) ++ (appc14B7)
lemma appc14B12H : Handles appc14B12 := Handles.append appc14B6H appc14B7H
def appc14B13 := (appc14B8) ++ (cell14x18.map wordOf)
lemma appc14B13H : Handles appc14B13 := Handles.append appc14B8H cell14x18H
def appc14B14 := (appc14B9) ++ (appc14B10)
lemma appc14B14H : Handles appc14B14 := Handles.append appc14B9H appc14B10H
def appc14B15 := (appc14B11) ++ (appc14B12)
lemma appc14B15H : Handles appc14B15 := Handles.append appc14B11H appc14B12H
def appc14B16 := (appc14B14) ++ (appc14B15)
lemma appc14B16H : Handles appc14B16 := Handles.append appc14B14H appc14B15H
def appc14B17 := (appc14B16) ++ (appc14B13)
lemma appc14B17H : Handles appc14B17 := Handles.append appc14B16H appc14B13H
def cell15x0 := entries [60110478253060732862604,60110478253060732887180,60110478253060732928076,60110478253060732944524,60110477989177942286476,60110478253060733042828,60110477652946427617428,60110478253060733091916,60110478253060733108364,60110477989177942450316,60110478250934724313284,60110477987051933647012,60110478253060733190220,60110478253060733206668,60110477652946427781268,60110478253060733247628,60110478253060733304908,60110478253060733321356,60110477989177942663308,60110478253060733362316,60110474030936082718860,60110474028810073923780,60110477989177942745228,60110478215823366963396,60110477424174994964620,60110473993698716319940,60110473503170501501196,60110474030936082850060,60110473503170501542156,60110478250934724764036,60110474028810074104132,60110473501044492788036,60110472659918097555780,60110478253060733632652,60110478253060733673612,60110477652946428248212,60110478253060733714572,60110477989177943056524,60110478253060733771852,60110478253060733788300,60110477989177943130252,60110478250934724993220,60110477987051934326948,60110478253060733870156,60110478253060733886604,60110477989177943228556,60110478253060733968524]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x0H : Handles (cell15x0.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x1 := entries [60110478253060734009484,60110477989177943351436,60110478253060734074956,60110478253060734091404,60110477989177943433356,60110478250934725296324,60110477987051934630052,60110478253060734124172,60110474028810074669252,60110478253060734181452,60110478253060734197900,60110477652946428772500,60110478253060734230668,60110474030936083587212,60110474028810074792132,60110478253060734271628,60110477652946428854420,60110477389063638188172,60110464986572476907668,60110473503170502369548,60110474030936083718412,60110473503170502418700,60110473222795037344012,60110478250934725656964,60110474028810074997060,60110477652946429043076,60110464986572477063444,60110473501044493689156,60110472659918098456900,60110463931041314439444,60110463650665849364756,60110477989177943883916,60110478215823368102084,60110477424174996103308,60110477989177943908620,60110478215823368126788,60110477424174996128012,60110473993698717483332,60110477424174996193668,60110460535676393554188,60110477143799531118980,60110397768809581478156,60110478253060734845068,60110477652946429419668,60110478253060734885964,60110478253060734902412,60110478250934726099140,60110478253060734943308]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x1H : Handles (cell15x1.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x2 := entries [60110478253060734959756,60110477989177944301708,60110478250934726164676,60110477987051935498404,60110478253060735049868,60110478250934726246596,60110478253060735074444,60110478253060735131724,60110478253060735148172,60110477989177944490124,60110478250934726353092,60110477987051935686820,60110478253060735180940,60110474028810075726020,60110478253060735254796,60110478253060735287564,60110474030936084644108,60110477989177944670476,60110478215823368888644,60110477424174996889868,60110473993698718245188,60110473503170503426316,60110474030936084775180,60110473503170503467276,60110478250934726689156,60110474028810076029252,60110473501044494713156,60110402254817023680780,60110402252691014885700,60110478253060735762572,60110478253060735811724,60110477652946430386324,60110478253060735844428,60110478253060735860876,60110477989177945202828,60110478250934727065796,60110477987051936399524,60110478253060735926412,60110477652946430501012,60110478253060735950988,60110478253060736000076,60110478253060736016524,60110477989177945358476,60110477989177945383052,60110478215823369601220,60110477424174997602444,60110474028810076619076]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x2H : Handles (cell15x2.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x3 := entries [60110478253060736155788,60110478253060736180364,60110478253060736221260,60110478253060736237708,60110477989177945579660,60110474030936085602444,60110474028810076807364,60110473503170504319244,60110478253060736385164,60110478253060736426124,60110477652946431000724,60110478253060736467084,60110477652946431041684,60110478253060736507980,60110478253060736524428,60110478250934727721156,60110477989177945882764,60110478215823370100932,60110477424174998102156,60110478253060736598092,60110478253060736614540,60110477989177945956492,60110474030936085979276,60110474028810077184196,60110478253060736729228,60110478250934727925956,60110478253060736753804,60110477989177946095756,60110478253060736811084,60110478253060736827532,60110477989177946169484,60110478253060736860300,60110474028810077405380,60110478253060736950348,60110478253060736966796,60110477989177946308748,60110478253060737007884,60110474030936086364428,60110477989177946390796,60110478215823370608964,60110477424174998610188,60110473993698719965508,60110473503170505138444,60110474030936086487308,60110473503170505179404,60110473222795040104716,60110478250934728417668,60110474028810077757764]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x3H : Handles (cell15x3.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x4 := entries [60110473501044496441668,60110463931041317191956,60110478253060737343628,60110478250934728540356,60110478253060737384588,60110477989177946726540,60110478253060737441868,60110478253060737458316,60110477989177946800268,60110478250934728663236,60110477987051937996964,60110478253060737491084,60110474028810078036164,60110478253060737605708,60110478253060737622156,60110477989177946964108,60110478250934728827076,60110477987051938160804,60110478253060737671436,60110477989177947013388,60110478250934728876356,60110477987051938210084,60110474030936087036172,60110478250934728900996,60110474028810078241092,60110477989177947062688,60110478253060737745036,60110478250934728941764,60110477652946432319636,60110478253060737777804,60110474030936087134348,60110474028810078339268,60110478253060737818764,60110477652946432401556,60110477389063641735308,60110464986572480454804,60110478253060737892620,60110474030936087249164,60110478250934729113988,60110474028810078454084,60110477652946432499988,60110477652946432532868,60110464986572480553236,60110478253060737974720,60110477389063641874824,60110473503170505990412,60110473501044497187140,60110474030936087372224]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x4H : Handles (cell15x4.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x5 := entries [60110473503170506039648,60110473222795040956752,60110464986572480627088,60110463931041317962008,60110478253060738089100,60110478253060738105612,60110402254817026261260,60110402252691017466180,60110478253060738187340,60110478253060738203916,60110477989177947545868,60110478253060738236556,60110478253060738253068,60110474030936087609612,60110478250934729474436,60110474028810078814532,60110478253060738302220,60110477989177947644172,60110477708802482569484,60110402252691017711940,60110397768809585213708,60110397766683576410404,60110477989177947938956,60110478215823372157124,60110477424175000158348,60110477989177947955468,60110478215823372173636,60110477424175000174860,60110478215823372190084,60110473993698721530180,60110477989177948004768,60110477424175000215944,60110478215823372231044,60110477424175000248708,60110478215823372255680,60110477424175000256904,60110477143799535174020,60110397768809585648032,60110402217579660542400,60110478253060739047564,60110478250934730244292,60110478253060739072140,60110478253060739113036,60110478253060739129484,60110477989177948471436,60110478250934730334404,60110477987051939668132]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x5H : Handles (cell15x5.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x6 := entries [60110474028810079691076,60110478253060739203596,60110478253060739236364,60110474030936088584716,60110477989177948611084,60110473993698722185796,60110478253060739432524,60110478253060739448972,60110477989177948790924,60110478250934730653892,60110477987051939987620,60110478253060739539020,60110478253060739555468,60110477989177948897420,60110478250934730760388,60110477987051940094116,60110478253060739604748,60110477989177948946700,60110478250934730809668,60110477987051940143396,60110474030936088977676,60110478250934730842500,60110474028810080182596,60110477989177949012384,60110478253060739694668,60110478253060739711116,60110477989177949053068,60110477987051940249764,60110477989177949077644,60110469542802638954660,60110478253060739760268,60110477989177949102220,60110477708802484027532,60110478253060739842316,60110478250934731047300,60110477989177949200652,60110477987051940405636,60110469542802639085860,60110477708802484142348,60110477989177949282720,60110469544928647979424,60110478253060740006412,60110474030936089362956,60110477989177949381132,60110478215823373599300,60110477424175001600524,60110473993698722955844,60110478253060740121100]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x6H : Handles (cell15x6.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def cell15x7 := entries [60110477989177949487628,60110469544928648192524,60110478253060740194828,60110477989177949536780,60110477708802484462092,60110469544928648307212,60110478250934731530884,60110477987051940872836,60110469542802639553060,60110402254817028538892,60110402217579662123588,60110478253060740833548,60110474030936090190092,60110474028810081395012,60110477652946435449108,60110464986572483502356,60110473503170508939532,60110473501044500136260,60110473222795043873036,60110474030936090329536,60110473503170508996960,60110473222795043914064,60110463931041320919316,60110464986572483592592,60110463931041320927512,60110478253060741021836,60110477652946435604628,60110464986572483658004,60110474030936090427532,60110473222795044077904,60110477652946435735940,60110477652946435785104,60110459708916670505228,60110464986572483838352,60110463931041321173272,60110474030936090681868,60110464986572484026900,60110474030936090878476,60110402254817029693964,60110472659918105625156,60110477652946436301444,60110477652946436326020,60110477389063645667972,60110478253060742209676,60110474030936091558156,60110478250934733414788,60110478253060742242444,60110478253060742291980]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell15x7H : Handles (cell15x7.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 5 8191)) (z:=6738) (by decide +kernel)
def appc15B0 := (cell15x0.map wordOf) ++ (cell15x1.map wordOf)
lemma appc15B0H : Handles appc15B0 := Handles.append cell15x0H cell15x1H
def appc15B1 := (cell15x2.map wordOf) ++ (cell15x3.map wordOf)
lemma appc15B1H : Handles appc15B1 := Handles.append cell15x2H cell15x3H
def appc15B2 := (cell15x4.map wordOf) ++ (cell15x5.map wordOf)
lemma appc15B2H : Handles appc15B2 := Handles.append cell15x4H cell15x5H
def appc15B3 := (cell15x6.map wordOf) ++ (cell15x7.map wordOf)
lemma appc15B3H : Handles appc15B3 := Handles.append cell15x6H cell15x7H
def appc15B4 := (appc15B0) ++ (appc15B1)
lemma appc15B4H : Handles appc15B4 := Handles.append appc15B0H appc15B1H
def appc15B5 := (appc15B2) ++ (appc15B3)
lemma appc15B5H : Handles appc15B5 := Handles.append appc15B2H appc15B3H
def appc15B6 := (appc15B4) ++ (appc15B5)
lemma appc15B6H : Handles appc15B6 := Handles.append appc15B4H appc15B5H
def cell16x0 := entries [60110478253060732977360,60110477953100217024664,60110473449569309147432,60110477953100217188504,60110478253060733386904,60110478253060733395120,60110478253060733427864,60110478252029941285032,60110478253060733452496,60110478252029941301448,60110477953100217499800,60110478253060733518104,60110478253060733526320,60110478252029941375272,60110473449569309712664,60110478253060733575472,60110473449569309753640,60110477953100217868440,60110477953100217966744,60110478253060734132376,60110478253060734140592,60110478253060734157008,60110477953100218204312,60110478253060734255256,60110478253060734263472,60110478253060734304424,60110478253060734312624,60110478252029942161576,60110478234506475593880,60110478234506475602120,60110478253060734386456,60110478253060734394664,60110478253060734402864,60110478252029942251816,60110478234506475684120,60110473449569310597400,60110478253060734468400,60110478234506475757896,60110473449569310654760,60110478253060734591256,60110478252029942448424,60110477953100218663192,60110478253060734640464,60110478252029942489416,60110410699066324132168,60110410699066324140368,60110410698035531989320,60110410399105808187672,60110410699066324148616,60110410698035532005768]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x0H : Handles (cell16x0.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x1 := entries [60110338922947262939472,60110338921916470788424,60110266881914618904872,60110122768925566337320,60110122768925566353736,60110478253060734984400,60110477953100219031704,60110478253060735189144,60110478253060735197360,60110478253060735213776,60110477953100219261080,60110478253060735312152,60110478253060735353112,60110478252029943210280,60110477953100219425048,60110478253060735443224,60110478253060735451440,60110478252029943300392,60110473449569311637784,60110478253060735500592,60110473449569311678760,60110410699066325008664,60110410699066325016880,60110410699066325025048,60110410699066325033256,60110410699066325041456,60110410698035532890408,60110410680512066322712,60110410699066325049696,60110410680512066330952,60110338922947263848784,60110338922947263856968,60110338922947263865168,60110338921916471714120,60110410699066325131664,60110410699066325148040,60110410699066325156240,60110338922947263938896,60110477953100219932824,60110478253060736073936,60110478252029943922888,60110477953100220121240,60110478253060736090416,60110473449569312260392,60110478253060736270488,60110478253060736278704,60110478253060736295120,60110477953100220342424,60110473449569312489752,60110473449569312514344,60110478253060736647320]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x1H : Handles (cell16x1.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x2 := entries [60110478253060736655536,60110477953100220711064,60110478253060736868504,60110478253060736876720,60110478253060736893136,60110477953100220940440,60110478253060737032472,60110478253060737073432,60110478252029944930600,60110477953100221145368,60110478253060737155352,60110478253060737163568,60110478252029945012520,60110478234506478444824,60110473449569313358104,60110478253060737229104,60110473449569313407272,60110478253060737499288,60110478253060737507504,60110478253060737523920,60110477953100221571224,60110478253060737704216,60110478253060737712432,60110478253060737720656,60110477953100221767960,60110478253060737802392,60110478253060737810608,60110478253060737851560,60110478253060737859760,60110478252029945708712,60110478234506479141016,60110478234506479149256,60110478253060737917208,60110478253060737925424,60110478253060737949992,60110478253060737958192,60110478252029945807144,60110478234506479239448,60110478234506479247688,60110478253060738007432,60110478253060738015632,60110473449569314169112,60110478253060738023840,60110478234506479305096,60110473449569314177320,60110410699066327589144,60110410699066327597360,60110478253060738277656,60110478253060738285872,60110478253060738335000,60110478253060738343208]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x2H : Handles (cell16x2.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x3 := entries [60110478252029946200360,60110478234506479632664,60110478253060738359624,60110478252029946216776,60110477953100222415128,60110410699066327834904,60110410699066327843120,60110410699066327851288,60110410699066327867728,60110410699066327875864,60110410699066327884072,60110410699066327892272,60110410698035535741224,60110410680512069173528,60110410699066327900488,60110410699066327908688,60110410698035535757640,60110410399105811955992,60110410699066327916896,60110410680512069198152,60110410399105811964200,60110338922947266715928,60110266882945414840600,60110338922947266732368,60110266882945414848816,60110338922947266740528,60110338904393008021784,60110338922947266748744,60110266882945414865192,60110194826450888565016,60110338922947266756944,60110338921916474605896,60110266882945414873392,60110266881914622722344,60110338904393008046408,60110194826450888581424,60110194824389304279320,60110266882945414898000,60110266846867689611544,60110194826450888606032,60110194806865837736216,60110478253060738638104,60110478252029946495272,60110478253060738662736,60110478252029946511688,60110477953100222710040,60110478253060738695504,60110478252029946544456,60110477953100222742808,60110410699066328211856,60110410698035536060808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x3H : Handles (cell16x3.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x4 := entries [60110410699066328228168,60110410699066328236368,60110410698035536085320,60110410399105812283672,60110266882945415143704,60110410699066328252808,60110266882945415151912,60110410699066328261008,60110410698035536109960,60110338922947267043664,60110338921916474892616,60110266881914623009064,60110266882945415168328,60110266882945415176528,60110266881914623025480,60110266846867689890072,60110410699066328285632,60110410399105812332936,60110266882945415184736,60110194826450888884560,60110266846867689898280,60110194806865838014744,60110122768925570457896,60110266846867689939240,60110410698035536183744,60110122768925570482504,60110122750371311763736,60110266846867689980296,60110122750371311821192,60110478253060739154200,60110478253060739162416,60110478253060739178832,60110477953100223226136,60110478253060739252760,60110478253060739293720,60110478252029947150888,60110477953100223365656,60110478253060739481808,60110477953100223529112,60110478253060739645720,60110478253060739653936,60110478253060739670352,60110477953100223717656,60110478253060739752144,60110478253060739793096,60110478253060739801296,60110478252029947650248,60110477953100223848600,60110478253060739809504,60110478234506481090760,60110477953100223856808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x4H : Handles (cell16x4.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x5 := entries [60110478253060739850520,60110478253060739858736,60110478253060739875096,60110478253060739883344,60110478253060739907880,60110478253060739916080,60110478234506481197336,60110478253060739924296,60110478253060739932496,60110478252029947781448,60110477953100223979800,60110478253060739940704,60110478234506481221960,60110477953100223988008,60110477953100224004488,60110478253060740031000,60110478253060740063768,60110478252029947920936,60110477953100224135704,60110478253060740129304,60110478253060740170264,60110478253060740227608,60110478253060740235816,60110478253060740244016,60110478252029948092968,60110478234506481525272,60110477953100224307736,60110478253060740284952,60110478253060740301384,60110478252029948158536,60110477953100224356888,60110478253060740342320,60110478253060740350544,60110478234506481640008,60110477953100224406056,60110410699066329866776,60110410699066329891352,60110410698035537748520,60110410699066329932312,60110410698035537789480,60110410399105813996056,60110410699066329965080,60110266882945416872472,60110410699066329989656,60110410699066329997864,60110410699066330006064,60110410698035537855016,60110410680512071287320,60110266882945416913448,60110410399105814094360,60110266882945416954392]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x5H : Handles (cell16x5.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x6 := entries [60110266882945416962600,60110194826450890662424,60110266846867691692568,60110410399105814159912,60110266846867691766312,60110478253060740858136,60110478253060740866352,60110478253060740899112,60110478253060740907312,60110478252029948756264,60110478234506482188568,60110478234506482196808,60110478253060740964744,60110478253060740972944,60110473449569317126424,60110478253060740981152,60110478234506482262408,60110473449569317134632,60110478253060741054760,60110478253060741062960,60110478252029948911912,60110478234506482344216,60110478234506482352456,60110478253060741095576,60110478253060741103784,60110478253060741111984,60110478252029948960936,60110478234506482393240,60110478253060741120280,60110478253060741128488,60110478253060741136688,60110478252029948985640,60110478234506482417944,60110478253060741144992,60110478234506482426248,60110473449569317298472,60110478234506482442440,60110478234506482450760,60110478253060741177760,60110478234506482459016,60110473449569317331240,60110478234506482475216,60110478234506482491728,60110478252029949075872,60110478234506482508176,60110473449569317380400,60110478234506482524608,60110478253060741349912,60110478253060741358120,60110478253060741366320,60110478252029949215272]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x6H : Handles (cell16x6.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def cell16x7 := entries [60110478234506482647576,60110478253060741431856,60110478234506482721352,60110478253060741521944,60110478253060741546520,60110478253060741554728,60110478253060741562928,60110478252029949411880,60110478234506482844184,60110410699066331021848,60110410699066331030056,60110410699066331038256,60110410698035538887208,60110410680512072319512,60110338922947269829160,60110338922947269837360,60110338921916477686312,60110338904393011118616,60110194826450891661848,60110478234506482950792,60110473449569317823016,60110194826450891735600,60110478234506483016264,60110478234506483040840,60110478234506483049040,60110194824389307523608,60110473449569317978664,60110194824389307572760,60110473449569318011432,60110473449569318019632,60110122767894781329944,60110478253060742226224,60110478253060742258968,60110478234506483548440,60110478253060742300184,60110478253060742324760,60110478252029950181928,60110478234506483614232,60110478252029950190152,60110477953100226388504,60110266882945418748456,60110194826450892448280,60110266881914626605608,60110410699066331931272,60110338922947270713928,60110410698035539788424,60110338922947270722128,60110410699066331955848,60110338922947270738504,60110410680512073245320,60110194824389308260888]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell16x7H : Handles (cell16x7.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 3 8191)) (z:=13458) (by decide +kernel)
def appc16B0 := (cell16x0.map wordOf) ++ (cell16x1.map wordOf)
lemma appc16B0H : Handles appc16B0 := Handles.append cell16x0H cell16x1H
def appc16B1 := (cell16x2.map wordOf) ++ (cell16x3.map wordOf)
lemma appc16B1H : Handles appc16B1 := Handles.append cell16x2H cell16x3H
def appc16B2 := (cell16x4.map wordOf) ++ (cell16x5.map wordOf)
lemma appc16B2H : Handles appc16B2 := Handles.append cell16x4H cell16x5H
def appc16B3 := (cell16x6.map wordOf) ++ (cell16x7.map wordOf)
lemma appc16B3H : Handles appc16B3 := Handles.append cell16x6H cell16x7H
def appc16B4 := (appc16B0) ++ (appc16B1)
lemma appc16B4H : Handles appc16B4 := Handles.append appc16B0H appc16B1H
def appc16B5 := (appc16B2) ++ (appc16B3)
lemma appc16B5H : Handles appc16B5 := Handles.append appc16B2H appc16B3H
def appc16B6 := (appc16B4) ++ (appc16B5)
lemma appc16B6H : Handles appc16B6 := Handles.append appc16B4H appc16B5H
def cell17x0 := entries [60110465042428532252931,60110465042420227539217,60110465042428532670979,60110456035084104688133,60110266882945417093635,60110474030936090575107,60110474030927785886017]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell17x0H : Handles (cell17x0.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 1 8191)) (z:=13458) (by decide +kernel)
def cell17x1 := entries [60110455997701280628997,60110122730229343617289,60110474030936091214339,60110460500201397133833,60110122730229344428553,60110262660812463432225,60110410699058027283073,60110388762778565730952]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell17x1H : Handles (cell17x1.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 1 8191)) (z:=13458) (by decide +kernel)
def appc17B0 := (cell17x0.map wordOf) ++ (cell17x1.map wordOf)
lemma appc17B0H : Handles appc17B0 := Handles.append cell17x0H cell17x1H
def cell18x0 := entries [60110469544928641155268,60110464745560386273556,60110472855704181702924,60110464745560386363668,60110469544928641835204,60110464745560387141908,60110472855704182595852,60110464745560387264788,60110473154762755465496,60110464745560388198676,60110464745560388288788,60110409804209888936204,60110266882945412030756,60110469544928643899588,60110464745560389124372,60110464745560389910804,60110464745560390017300,60110473154762758218008,60110464745560390762772,60110472855704186167564,60110464745560390812000,60110465042428530393364,60110266882945414504740,60110477358204302262540,60110409804209891803404,60110469544928646693088,60110469544928646701348]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell18x0H : Handles (cell18x0.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 33 8191)) (z:=13458) (by decide +kernel)
def cell18x1 := entries [60110477956192599220612,60110266882945415110948,60110410402198188827012,60110325728807734247972,60110316722776710611468,60110477358204303696012,60110477358204303827212,60110468352173280207116,60110477657262876672388,60110468651231853035812,60110477657262877065752,60110468651231853445656,60110410103268466819608,60110464745560393711892,60110472855704189124876,60110473154762761953604,60110464745560393777504,60110472855704189288716,60110478253060741202144,60110478253060741218656,60110464745560394023264,60110460242029486137696,60110325728807736304164,60110321226307620561428,60110316722776712667660,60110186118318799471124,60110186118318799520276,60110473154762762633752]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell18x1H : Handles (cell18x1.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 33 8191)) (z:=13458) (by decide +kernel)
def appc18B0 := (cell18x0.map wordOf) ++ (cell18x1.map wordOf)
lemma appc18B0H : Handles appc18B0 := Handles.append cell18x0H cell18x1H
def cell19x0 := entries [60110478253060732985475,60110478253060733149315,60110478253060733460611,60110477145925538857219,60110478253060733829251,60110478253060733927555,60110478253060734165123,60110477708802478579843,60110477145925539758339,60110478253060734624003,60110459150291742572803,60110478253060734918787,60110478253060734992515,60110478253060735221891,60110478253060735385859,60110477145925540782339,60110478253060735778947,60110478253060735893635,60110478253060736082051,60110477145925541372163,60110478253060736303235,60110478253060736565379]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell19x0H : Handles (cell19x0.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 21 8191)) (z:=13458) (by decide +kernel)
def cell19x1 := entries [60110478253060736671875,60110478253060736901251,60110478253060737106179,60110477145925542510851,60110478253060737532035,60110478253060737728771,60110477708802482126979,60110477708802482225411,60110476582975875113345,60110478253060738670851,60110459150291746652419,60110478253060739186947,60110478253060739326467,60110478253060739489923,60110478253060739678467,60110478253060740096515,60110477708802485174531,60110476582975878078849,60110477708802485330179,60110465042428533457155,60110477145925546721795,60110465042428534284803]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell19x1H : Handles (cell19x1.map wordOf) :=
  quick_ok (s:=(State.mk 128 127 21 8191)) (z:=13458) (by decide +kernel)
def appc19B0 := (cell19x0.map wordOf) ++ (cell19x1.map wordOf)
lemma appc19B0H : Handles appc19B0 := Handles.append cell19x0H cell19x1H
def cell20x0 := entries [60110338922947267584515,60110338920821258797571,60110468720294927966723,60110194768396103598465,60110459148165740388611,60110338922947269534144,60110122730592989782408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell20x0H : Handles (cell20x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 69 8191)) (z:=26898) (by decide +kernel)
def cell20x1 := entries [60110459148165740405004,60110338922947269648899,60110338920821260886531,60110194770594841846275,60110050618024226292229,60110459148165741199875,60110031477872409944581]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell20x1H : Handles (cell20x1.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 69 8191)) (z:=26898) (by decide +kernel)
def appc20B0 := (cell20x0.map wordOf) ++ (cell20x1.map wordOf)
lemma appc20B0H : Handles appc20B0 := Handles.append cell20x0H cell20x1H
def cell21x0 := entries [60110477934417111032076,60110478215823369199884,60110468720294922871060,60110468438888665645352,60110468720294925345044,60110468438888668119336,60110478215823372091660,60110477934417114882316,60110468720294925951252,60110468438888668717324,60110468438888668725544,60110477934417115160844,60110478253060738883908,60110477408841967182092,60110477408841967231368]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell21x0H : Handles (cell21x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 17 8191)) (z:=26898) (by decide +kernel)
def cell21x1 := entries [60110324623798548349460,60110324342392291115532,60110324623798548374052,60110478234506481984024,60110477953100224766488,60110319838861385146816,60110473149415527965008,60110324623798550405652,60110324342392293171724,60110319838861385286156,60110324623798550463012,60110319838861385335308,60110319557390703600148,60110478234506482983448,60110473149415528735244]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell21x1H : Handles (cell21x1.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 17 8191)) (z:=26898) (by decide +kernel)
def appc21B0 := (cell21x0.map wordOf) ++ (cell21x1.map wordOf)
lemma appc21B0H : Handles appc21B0 := Handles.append cell21x0H cell21x1H
def cell22x0 := entries [60110316722776710636042,60110321226307618554386,60110459943099761861130,60110472855704189428034]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell22x0H : Handles (cell22x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 32 8191)) (z:=26898) (by decide +kernel)
def cell22x1 := entries [60110316722776712577472,60110316722776712700426,60110321226307620643346,60110472855704190214668]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell22x1H : Handles (cell22x1.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 32 8191)) (z:=26898) (by decide +kernel)
def appc22B0 := (cell22x0.map wordOf) ++ (cell22x1.map wordOf)
lemma appc22B0H : Handles appc22B0 := Handles.append cell22x0H cell22x1H
def cell23x0 := entries [60110477956192593469580,60110477956192593486000,60110477956192593633420,60110469544928641163488,60110477956192593649840,60110477956192593944716,60110477956192593961136,60110477358204297339020,60110478253060733477132,60110478250934724772192,60110477956192594313356,60110469544928641843424,60110477956192594329776,60110477956192594411660,60110477956192594428080,60110477956192594649228,60110477956192594665648,60110477358204298043532,60110478253060734296204,60110478253060734329056,60110477356078289395852,60110478253060734345484,60110478250934725673312,60110477652946429051160,60110477956192595108108,60110477358204298502412,60110460535676393537736,60110469544928642932960,60110477956192595493040,60110477956192595705996,60110477956192595722416,60110477358204299100300,60110477956192595869964,60110478253060735402252,60110478250934726697312,60110469544928643907808,60110477956192596394160,60110477956192596566156,60110477956192596582576,60110477358204299960460,60110477956192596787340,60110477956192596803760,60110469544928644579552,60110460535676395471048,60110477358204300443788,60110477956192597172400,60110477956192597385356,60110477956192597401776]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell23x0H : Handles (cell23x0.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 37 8191)) (z:=13458) (by decide +kernel)
def cell23x1 := entries [60110477358204300779660,60110477956192597590284,60110478253060737122572,60110478250934728425824,60110477652946431803672,60110477956192598016140,60110477956192598032560,60110477358204301410444,60110477956192598229296,60110478253060737843340,60110478253060737876192,60110477356078292942988,60110478253060737941772,60110478253060737974624,60110477356078293041420,60110478250934729179524,60110469544928646127884,60110477956192599154956,60110477956192599171376,60110477358204302549260,60110460535676397584584,60110460535676397592844,60110459937688101003532,60110477956192599671052,60110477956192599687472,60110477956192599810572,60110477956192599974028,60110477956192599990448,60110477956192600162572,60110477956192600178992,60110477956192600580620,60110478253060740890892,60110478253060740923744,60110477356078295990540,60110478250934732128644,60110477652946435563908,60110478253060741046540,60110478253060741079392,60110477356078296146188,60110464745560393957728,60110463848577949024524,60110105050446015111560,60110096045445783642504,60110478253060741325324,60110325728807736287756,60110321226307620553228,60110477652946436014616,60110463848577949852172]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell23x1H : Handles (cell23x1.map wordOf) :=
  quick_ok (s:=(State.mk 227 31 37 8191)) (z:=13458) (by decide +kernel)
def appc23B0 := (cell23x0.map wordOf) ++ (cell23x1.map wordOf)
lemma appc23B0H : Handles appc23B0 := Handles.append cell23x0H cell23x1H
def cell24x0 := entries [60110478219044593762566,60110478219044593803592,60110459045911957823750,60110478253060735623430,60110478219044594753864,60110478253060738507014,60110478219044597883142,60110478219044597932360,60110468651231852011782]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell24x0H : Handles (cell24x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 10 8191)) (z:=26898) (by decide +kernel)
def cell24x1 := entries [60110459045911962001670,60110478253060740538886,60110478253060740686342,60110478253060741530118,60110478253060741685766,60110477657262878499334,60110477657262878646790,60110170816708607959558,60110170816708607984138,60110478253060742357510]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell24x1H : Handles (cell24x1.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 10 8191)) (z:=26898) (by decide +kernel)
def appc24B0 := (cell24x0.map wordOf) ++ (cell24x1.map wordOf)
lemma appc24B0H : Handles appc24B0 := Handles.append cell24x0H cell24x1H
def cell25x0 := entries [60110478253060734705932,60110478253060734722384,60110478215823368298764,60110478215823368323396,60110478253060735631628,60110478253060735656240,60110478253060735705356,60110478253060735721808,60110478253060738523404,60110478253060738548016,60110478253060738572624,60110478253060738810124,60110478253060738851152,60110478215823372419340,60110478215823372452164,60110468645820193227020,60110478253060740571660,60110478253060740620812,60110478253060741620236,60110478250934732890660,60110477652946436375052,60110477652946436522508,60110477652946436612628,60110478253060742406668,60110478253060742488588,60110478253060742505040,60110478253060742513164]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell25x0H : Handles (cell25x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 5 8191)) (z:=26898) (by decide +kernel)
def cell26x0 := entries [60110478253060732895366,60110478253060732960902,60110478253060733124742,60110478253060733255814,60110478253060733337734,60110478219044592435334,60110477059137671577986,60110478253060733730950,60110478253060733804678,60110478253060733902982,60110478253060734025862,60110478253060734107782,60110477657262870986886,60110477059137672479106,60110478219044593574022,60110478219044593598726,60110459045911957684490,60110478253060734910598,60110478253060734976134,60110478253060735082630,60110478253060735164550,60110478253060735262982,60110478219044594360582,60110477059137673503106,60110478253060735770758,60110478253060735877254,60110478253060735959174,60110478253060736032902,60110478219044595073158,60110478253060736188550,60110478253060736254086,60110478253060736532614]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell26x0H : Handles (cell26x0.map wordOf) :=
  quick_ok (s:=(State.mk 1 127 10 8191)) (z:=6738) (by decide +kernel)
def cell26x1 := entries [60110478219044595572870,60110478253060736630918,60110478253060736770182,60110478253060736843910,60110478253060736983174,60110478219044596080902,60110477059137675231618,60110478253060737400966,60110478253060737474694,60110478253060737638534,60110478253060737687814,60110478183864788058498,60110477657262874534022,60110477657262874632454,60110477622083065987458,60110478253060738220294,60110478219044597629062,60110478219044597645574,60110478183864789000578,60110478253060739080326,60110478253060739145862,60110478253060739211782,60110478219044598301190,60110478253060739465350,60110478253060739571846,60110478253060739621126,60110478183864790008194,60110478253060739727494,60110478219044599071238,60110477657262877581574,60110477657262877737094,60110474030936090993158]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell26x1H : Handles (cell26x1.map wordOf) :=
  quick_ok (s:=(State.mk 1 127 10 8191)) (z:=6738) (by decide +kernel)
def appc26B0 := (cell26x0.map wordOf) ++ (cell26x1.map wordOf)
lemma appc26B0H : Handles appc26B0 := Handles.append cell26x0H cell26x1H
def cell27x0 := entries [60110478183864783478978,60110473503170501509382,60110473503170501599494,60110454365217674313990,60110478183864784158914,60110473503170502377734,60110473503170502500614,60110463935357756571910,60110454365217675231494,60110454296021725700358,60110478183864785248450,60110473503170503434502,60110473503170503524614,60110478183864786223298,60110473503170504360198,60110478183864786895042,60110473503170505146630,60110473503170505253126,60110463935357759324422,60110473503170505998598,60110473503170506056032,60110463935357760102680,60110478253060738121990,60110478219044597702918,60110468651231851782406,60110454296021729779974,60110473503170508947718,60110463935357763051782,60110473503170509021536,60110463935357763068184,60110194774911283773840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell27x0H : Handles (cell27x0.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 74 8191)) (z:=13458) (by decide +kernel)
def cell28x0 := entries [60110474030936082882822,60110474028608747544898,60110474030936083767558,60110474028608748446018,60110464986234248438034,60110478215553590567298,60110474030936084807942,60110474028608749470018,60110474028608750051650,60110474030936085659910,60110474030936086528262,60110474028608751198530,60110464986234251190546,60110474030936087339270,60110474030803211821378,60110464986234251952402,60110478253060738293894,60110478253060738326790,60110478215553594622338,60110478253060739784838,60110478253060739899654,60110478252927864398210,60110469544795772428578,60110478253060740219398,60110469544928648331782,60110478250733404963458,60110469542601312993826,60110474030936090296582,60110474030803214778690,60110464986234254917906,60110474030803214942530,60110477652608207110530,60110464986234255163666,60110460500226813845770,60110474028608755614274,60110477652608207667842,60110478253060742250630,60110478253060742316550]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell28x0H : Handles (cell28x0.map wordOf) :=
  quick_ok (s:=(State.mk 1 127 2 8191)) (z:=6738) (by decide +kernel)
def cell29x0 := entries [60110478215553590542530,60110478215553594589378,60110338922947267559942,60110463935357762027782,60110463935357762044184,60110463935357762445830,60110473503170509275488,60110454362890346561798,60110122730254761099656,60110338922947269616134,60110194770256613171730,60110459147827512451596]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell29x0H : Handles (cell29x0.map wordOf) :=
  quick_ok (s:=(State.mk 193 63 66 8191)) (z:=13458) (by decide +kernel)
def cell30x0 := entries [60110478253060732969160,60110468720294920323280,60110478234506474676376,60110478253060733436080,60110478253060733444296,60110477708802477728024,60110478234506474856728,60110468720294921003216,60110478234506475421848,60110478253060734148808,60110478234506475544728,60110477708802478547096,60110477708802478571744,60110477708802478596376,60110478234506475749656,60110477708802478727520,60110478253060734599472,60110478234506476478616,60110478253060735205576,60110478253060735361328,60110477708802479653144,60110478234506476781848,60110410680512066298136,60110410699066325123464,60110266058311691198768,60110468720294923067600,60110478253060736065736,60110478234506477371672,60110478234506477559960,60110478253060736286920,60110478234506477936792,60110478234506478157976,60110478253060736884936,60110478253060737081648,60110477708802481373464,60110478234506478510360,60110478234506478788760,60110478253060737515720,60110478234506478993688,60110478234506479091864,60110477708802482094232,60110477708802482118880,60110478234506479206680,60110477708802482192664,60110477708802482217312,60110477708802482241936,60110468720294925295896,60110410680512068878616,60110266058311693672752,60110478234506479567128]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell30x0H : Handles (cell30x0.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 19 8191)) (z:=13458) (by decide +kernel)
def cell30x1 := entries [60110410680512069124376,60110410399105811915032,60110478253060738646320,60110478253060738654536,60110468438888668635432,60110477408841967018376,60110410699066328203656,60110266058311694270760,60110266058311694278960,60110265776905437045032,60110410699066328326592,60110409854847556624776,60110266058311694434752,60110478234506480443672,60110478253060739170632,60110478253060739301936,60110324623798548333104,60110324342392291099176,60110478253060739473608,60110478234506480935192,60110478253060739662152,60110477953100223799448,60110478234506481139992,60110477953100223930648,60110477953100224020896,60110478253060740071984,60110478234506481623576,60110477953100224397848,60110410699066329899568,60110410399105814151704,60110478234506482147608,60110477708802485141784,60110477708802485166432,60110477708802485191056,60110478234506482278848,60110477708802485297432,60110477708802485322080,60110477708802485412064,60110477708802485420384,60110477427396228210912,60110477427396228227424,60110463916803504578912,60110477708802485576216,60110324623798550372888,60110324623798550381096,60110324623798550389296,60110324342392293155368,60110319838861385261592,60110185293685078622744,60110478234506482713112,60110473449569317814808]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell30x1H : Handles (cell30x1.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 19 8191)) (z:=13458) (by decide +kernel)
def appc30B0 := (cell30x0.map wordOf) ++ (cell30x1.map wordOf)
lemma appc30B0H : Handles appc30B0 := Handles.append cell30x0H cell30x1H
def cell31x0 := entries [60110459150291742703875,60110459150291742720268,60110478253060735697155,60110478253060738171139,60110478253060738777347,60110468720294926115075,60110459150291746898188,60110194826450891350416]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell31x0H : Handles (cell31x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 85 8191)) (z:=26898) (by decide +kernel)
def cell32x0 := entries [60110478253060732829772,60110478253060732846156,60110478253060732919948,60110478253060733026380,60110478253060733075596,60110478253060733157452,60110478253060733173836,60110478253060733231244,60110478253060733288588,60110478253060733403276,60110477145925538857348,60110478253060733657164,60110478253060733698124,60110478253060733755532,60110478253060733853836,60110478253060733935692,60110478253060733952076,60110478253060733993036,60110478253060734058636,60110477708802478530700,60110477145925539758468,60110478253060734541964,60110478253060734566668,60110459150291742572812,60110478253060734828620,60110478253060734877836,60110478253060734935180,60110478253060735000652,60110478253060735017036,60110478253060735033420,60110478253060735115404,60110478253060735238412,60110478253060735328524,60110402254817023820224,60110478253060735795276,60110478253060735836300,60110478253060735909964,60110478253060735983756,60110478253060736041100]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell32x0H : Handles (cell32x0.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 21 8191)) (z:=6738) (by decide +kernel)
def cell32x1 := entries [60110478253060736139340,60110478253060736213132,60110478253060736409676,60110478253060736450636,60110478253060736491660,60110478253060736540812,60110478253060736589964,60110478253060736680012,60110478253060736696396,60110478253060736712780,60110478253060736802956,60110478253060736934028,60110478253060737048844,60110478253060737294412,60110478253060737310796,60110478253060737327180,60110478253060737368140,60110478253060737425548,60110478253060737548364,60110478253060737581196,60110478253060737655052,60110478253060737728960,60110477708802482077836,60110477708802482225552,60110478253060738081036,60110478253060738597004,60110478253060738671040,60110478253060738998348,60110478253060739014732,60110478253060739031116,60110478253060739096716,60110478253060739269132,60110478253060739416204,60110478253060739522700,60110478253060739588364,60110402254817028563468,60110477708802485125388,60110477708802485280908,60110474030936091541772]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell32x1H : Handles (cell32x1.map wordOf) :=
  quick_ok (s:=(State.mk 67 63 21 8191)) (z:=6738) (by decide +kernel)
def appc32B0 := (cell32x0.map wordOf) ++ (cell32x1.map wordOf)
lemma appc32B0H : Handles appc32B0 := Handles.append cell32x0H cell32x1H
def cell33x0 := entries [60110478253060740481539,60110477708802486002179,60110477708802486288899,60110170938680310448643,60110478253060742234627,60110478253060742398467]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell33x0H : Handles (cell33x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 21 8191)) (z:=26898) (by decide +kernel)
def cell34x0 := entries [60110478253060734714136,60110478253060735639832,60110478253060735648040,60110478253060735713560,60110478253060738531608,60110478253060738539816,60110478253060738564424,60110478253060738818328,60110478253060738842952,60110478253060740473368,60110478253060740579864,60110478253060740629016,60110478253060740694568,60110478253060741628440,60110478253060741693992,60110478253060741743144,60110478253060741784104,60110478253060741833256,60110478253060741882408,60110478253060741890608,60110478253060742365720,60110478253060742390296,60110478253060742414872,60110478253060742496792]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell34x0H : Handles (cell34x0.map wordOf) :=
  quick_ok (s:=(State.mk 511 7 3 8191)) (z:=26898) (by decide +kernel)
def cell35x0 := entries [60110478253060732879000,60110478253060732936344,60110478253060733083736,60110478253060733100184,60110478253060733124832,60110478253060733239448,60110478253060733313176,60110478253060733354136,60110474030936082710680,60110474030936082735328,60110478219044592435400,60110473996919941791944,60110474030936082809112,60110478253060733575584,60110474030936082915680,60110478253060733706392,60110478253060733763672,60110478253060733780120,60110478253060733804768,60110478253060733861976,60110478253060733878424,60110478253060734001304,60110478253060734066776,60110478253060734083224,60110478253060734107872,60110478253060734115992,60110474030936083480800,60110478253060734222488,60110474030936083579032,60110474030936083603680,60110477657262870986904,60110464990888919040152,60110474030936083677464,60110478253060734468512,60110474030936083808608,60110477657262871175560,60110464990888919195928,60110478219044593574088,60110478219044593598792,60110473996919942955336,60110460538897619026248,60110388762778557907336,60110478253060734894232,60110478253060734910688]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell35x0H : Handles (cell35x0.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 11 8191)) (z:=6738) (by decide +kernel)
def cell35x1 := entries [60110478253060734951576,60110478253060734976224,60110478253060735066264,60110478253060735123544,60110478253060735139992,60110478253060735164640,60110478253060735172760,60110474030936084537568,60110478253060735246616,60110478253060735279384,60110474030936084635928,60110478219044594360648,60110474030936084734232,60110478253060735500704,60110474030936084840800,60110402254817023672600,60110402254817023697248,60110325728807730536800,60110478253060735754392,60110478253060735852696,60110478253060735877344,60110478253060735942808,60110478253060736008344,60110478219044595073224,60110474030936085430624,60110478253060736172184,60110478253060736229528,60110474030936085618912,60110478253060736516248,60110478253060736532704,60110478219044595572936,60110478253060736606360,60110474030936085995744,60110478253060736745624,60110478253060736819352,60110478253060736852120,60110474030936086216928,60110478253060736958616,60110478253060736999704,60110474030936086356248,60110478219044596080968,60110474030936086454552,60110478253060737229216,60110474030936086569312,60110478253060737376408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell35x1H : Handles (cell35x1.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 11 8191)) (z:=6738) (by decide +kernel)
def cell35x2 := entries [60110478253060737433688,60110478253060737450136,60110478253060737474784,60110478253060737482904,60110474030936086847712,60110478253060737597528,60110478253060737613976,60110478253060737638624,60110478253060737663256,60110478253060737687904,60110478253060737712544,60110474030936087052640,60110478253060737769624,60110474030936087126168,60110474030936087150816,60110477657262874534040,60110464990888922587288,60110478253060737884440,60110474030936087240984,60110478253060737925536,60110474030936087265632,60110477657262874632472,60110477657262874665352,60110464990888922685720,60110474030936087331264,60110478253060738097432,60110402254817026253080,60110402254817026277728,60110478253060738195736,60110478253060738228376,60110478253060738244888,60110474030936087601432,60110478253060738285984,60110474030936087626080,60110402254817026523488,60110397768809585221984,60110325728807733420384,60110478219044597629128,60110478219044597645640,60110478219044597662088,60110473996919947002184,60110478219044597703048,60110478219044597719488,60110402220800886006208,60110478253060739063960]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell35x2H : Handles (cell35x2.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 11 8191)) (z:=6738) (by decide +kernel)
def cell35x3 := entries [60110478253060739104856,60110478253060739121304,60110478253060739145952,60110478253060739195416,60110478253060739228184,60110478253060739424344,60110478253060739440792,60110478253060739465440,60110478253060739547288,60110478253060739571936,60110478253060739596568,60110478253060739621216,60110474030936088969496,60110478253060739654048,60110478253060739686488,60110478253060739702936,60110478253060739735704,60110469544928647766240,60110478253060739834136,60110478253060739858848,60110469544928647897440,60110478253060739998232,60110474030936089354776,60110478219044599071304,60110478253060740112920,60110478253060740145688,60110469544928648176152,60110478253060740342432,60110469544928648364640,60110402220800887595592,60110478253060740825368,60110474030936090181912,60110474030936090206560,60110477657262877581592,60110464990888925634840,60110474030936090280384,60110464990888925716880,60110474030936090657304,60110474030936090845720,60110469544928649527832,60110477657262878433928,60110477657262878458504,60110477657262878466704,60110478253060742226336,60110478253060742283800]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell35x3H : Handles (cell35x3.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 11 8191)) (z:=6738) (by decide +kernel)
def appc35B0 := (cell35x0.map wordOf) ++ (cell35x1.map wordOf)
lemma appc35B0H : Handles appc35B0 := Handles.append cell35x0H cell35x1H
def appc35B1 := (cell35x2.map wordOf) ++ (cell35x3.map wordOf)
lemma appc35B1H : Handles appc35B1 := Handles.append cell35x2H cell35x3H
def appc35B2 := (appc35B0) ++ (appc35B1)
lemma appc35B2H : Handles appc35B2 := Handles.append appc35B0H appc35B1H
def cell36x0 := entries [60110478253060732870790,60110478253060733051014,60110478253060733214854,60110478253060733640838,60110478253060733681798,60110478253060733976710,60110478253060734206086,60110478253060734853254,60110478253060735058054,60110478253060735819910,60110478253060735934598,60110478253060736163974,60110478253060736393350,60110478253060736434310,60110478253060736475270,60110478253060736737414,60110478253060737351814,60110478253060737753222,60110478253060739055750]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell36x0H : Handles (cell36x0.map wordOf) :=
  quick_ok (s:=(State.mk 1 127 42 8191)) (z:=6738) (by decide +kernel)
def cell37x0 := entries [60110478253060739367430,60110478253060741333510,60110478253060741456390,60110477657262878179846,60110170816708607975942]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell37x0H : Handles (cell37x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 170 8191)) (z:=26898) (by decide +kernel)
def cell38x0 := entries [60110478253060732862664,60110478253060732887240,60110478253060732944584,60110478253060733042888,60110478253060733108424,60110477989177942450344,60110478253060733206728,60110478253060733247688,60110478253060733321416,60110478253060733362376,60110477989177942745256,60110473503170501501224,60110478253060733510024,60110473503170501542184,60110473222795036524880,60110478253060733632712,60110478253060733673672,60110478253060733714632,60110477989177943056552,60110478253060733788360,60110477989177943130280,60110478253060733886664,60110477989177943228584,60110478253060733968584,60110478253060734009544,60110477989177943351464,60110478253060734091464,60110477989177943433384,60110478253060734124232,60110478253060734197960,60110478253060734230728,60110478253060734271688,60110473503170502369576,60110478253060734378376,60110473503170502418728,60110473222795037344024,60110473222795037426000,60110477989177943883944,60110477989177943908648,60110477989177943974304,60110478253060734845128,60110478253060734902472,60110478253060734959816,60110477989177944301736,60110478253060735049928,60110478253060735074504,60110478253060735148232,60110477989177944490152,60110478253060735181000,60110478253060735254856,60110478253060735287624,60110477989177944670504]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell38x0H : Handles (cell38x0.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 3 8191)) (z:=3378) (by decide +kernel)
def cell38x1 := entries [60110473503170503426344,60110478253060735435144,60110473503170503467304,60110478253060735762632,60110478253060735811784,60110478253060735860936,60110477989177945202856,60110478253060735926472,60110478253060735951048,60110478253060736016584,60110477989177945383080,60110478253060736155848,60110478253060736180424,60110478253060736237768,60110473503170504319272,60110478253060736426184,60110478253060736467144,60110478253060736524488,60110477989177945882792,60110478253060736614600,60110477989177945956520,60110478253060736729288,60110478253060736753864,60110477989177946095784,60110478253060736827592,60110478253060736860360,60110478253060736966856,60110478253060737007944,60110477989177946390824,60110473503170505138472,60110478253060737147272,60110473503170505179432,60110473222795040104728,60110478253060737343688,60110478253060737384648,60110477989177946726568,60110478253060737458376,60110477989177946800296,60110478253060737491144,60110478253060737622216,60110477989177946964136,60110478253060737671496,60110477989177947013416,60110478253060737696136,60110477989177947054496,60110478253060737745096,60110478253060737777864,60110478253060737818824,60110478253060737892680,60110478253060737909128,60110478253060737958336,60110473503170505990440]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell38x1H : Handles (cell38x1.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 3 8191)) (z:=3378) (by decide +kernel)
def cell38x2 := entries [60110473503170506023264,60110473222795040948560,60110478253060738105672,60110478253060738203976,60110478253060738236616,60110478253060738253128,60110478253060738269576,60110478253060738302280,60110477989177947644200,60110477708802482569496,60110477989177947938984,60110477989177947955496,60110477989177947996576,60110477989177948029344,60110478253060739047624,60110478253060739072200,60110478253060739129544,60110477989177948471464,60110478253060739203656,60110478253060739236424,60110478253060739449032,60110477989177948790952,60110478253060739555528,60110477989177948897448,60110478253060739604808,60110477989177948946728,60110478253060739637640,60110477989177949004192,60110477989177949053096,60110477989177949077672,60110478253060739760328,60110477708802484027544,60110478253060739842376,60110477989177949200680,60110477708802484142360,60110477989177949266336,60110478253060740006472,60110477989177949381160,60110478253060740121160,60110477989177949487656,60110478253060740194888,60110477989177949536808,60110477989177949627016,60110478253060740833608,60110473503170508939560,60110473222795043873048,60110473503170508980576,60110473222795043905872,60110473222795044069712,60110478253060741538440,60110478253060741563072,60110478253060742218120,60110478253060742292040]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell38x2H : Handles (cell38x2.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 3 8191)) (z:=3378) (by decide +kernel)
def appc38B0 := (cell38x0.map wordOf) ++ (cell38x1.map wordOf)
lemma appc38B0H : Handles appc38B0 := Handles.append cell38x0H cell38x1H
def appc38B1 := (appc38B0) ++ (cell38x2.map wordOf)
lemma appc38B1H : Handles appc38B1 := Handles.append appc38B0H cell38x2H
def cell39x0 := entries [60110194826450889409044,60110468645820195054092,60110338885709903061440,60110194826450891375124,60110194826450891498004,60110338904393010979352]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell39x0H : Handles (cell39x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 81 8191)) (z:=26898) (by decide +kernel)
def cell40x0 := entries [60110478253060732862640,60110478253060732887216,60110478253060732928112,60110478253060732944560,60110478253060732952784,60110469544928640983264,60110478253060733042864,60110478253060733091952,60110478253060733108400,60110478253060733116624,60110478253060733206704,60110478253060733247664,60110478253060733304944,60110478253060733321392,60110478253060733329616,60110478253060733362352,60110474030936082718896,60110474030936082727120,60110469544928641401008,60110478253060733411536,60110474030936082768080,60110469544928641441968,60110469544928641458400,60110474030936082817360,60110474030936082850096,60110478253060733518224,60110474030936082858320,60110469544928641532208,60110478253060733632688,60110478253060733673648,60110478253060733714608,60110478253060733771888,60110478253060733788336,60110478253060733796560,60110478253060733870192,60110478253060733886640,60110478253060733968560,60110478253060734009520,60110478253060734074992,60110478253060734091440,60110478253060734099664,60110478253060734124208,60110474030936083472592,60110469544928642146480,60110469544928642162912,60110478253060734197936,60110478253060734230704,60110474030936083587248,60110474030936083595472,60110469544928642269360]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x0H : Handles (cell40x0.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x1 := entries [60110478253060734271664,60110474030936083636432,60110474030936083644640,60110465042428526575792,60110474030936083685712,60110474030936083718448,60110478253060734386576,60110474030936083726672,60110469544928642400560,60110474030936083734880,60110465042428526666032,60110478253060734550224,60110478253060734574928,60110474030936083931472,60110469544928642605360,60110397768809581478224,60110397768809581486432,60110393266309465760144,60110478253060734845104,60110478253060734886000,60110478253060734902448,60110478253060734943344,60110478253060734959792,60110478253060734968016,60110478253060735049904,60110478253060735074480,60110478253060735131760,60110478253060735148208,60110478253060735156432,60110478253060735180976,60110474030936084529360,60110469544928643203248,60110469544928643219680,60110478253060735254832,60110478253060735287600,60110474030936084644144,60110478253060735336784,60110474030936084693328,60110469544928643367216,60110474030936084742480,60110474030936084775216,60110478253060735443344,60110474030936084783440,60110469544928643457328,60110402254817023680816,60110402254817023689040,60110397768809582362928,60110402254817023705424,60110402254817023713632,60110393266309466644784,60110397768809582477728]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x1H : Handles (cell40x1.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x2 := entries [60110393266309466759568,60110478253060735762608,60110478253060735811760,60110478253060735844464,60110478253060735860912,60110478253060735869136,60110478253060735926448,60110478253060735951024,60110478253060736000112,60110478253060736016560,60110478253060736024784,60110478253060736049360,60110469544928644079840,60110478253060736155824,60110478253060736180400,60110478253060736221296,60110478253060736237744,60110478253060736245968,60110474030936085602480,60110474030936085610704,60110469544928644284592,60110469544928644301024,60110478253060736426160,60110478253060736467120,60110478253060736508016,60110478253060736524464,60110478253060736549072,60110478253060736598128,60110478253060736614576,60110474030936085979312,60110474030936085987536,60110469544928644661424,60110478253060736729264,60110478253060736753840,60110478253060736811120,60110478253060736827568,60110478253060736835792,60110478253060736860336,60110474030936086208720,60110469544928644882608,60110469544928644899040,60110478253060736950384,60110478253060736966832,60110478253060736975056,60110478253060737007920,60110474030936086364464,60110478253060737057104,60110474030936086413648,60110469544928645087536,60110474030936086462800,60110474030936086487344]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x2H : Handles (cell40x2.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x3 := entries [60110478253060737155472,60110474030936086495568,60110469544928645169456,60110478253060737343664,60110478253060737384624,60110478253060737441904,60110478253060737458352,60110478253060737466576,60110478253060737491120,60110474030936086839504,60110469544928645513392,60110469544928645529824,60110478253060737605744,60110478253060737622192,60110478253060737630416,60110478253060737671472,60110478253060737679696,60110474030936087036208,60110478253060737704336,60110474030936087044432,60110469544928645718320,60110478253060737745072,60110478253060737777840,60110474030936087134384,60110474030936087142608,60110469544928645816496,60110478253060737818800,60110474030936087183568,60110474030936087191776,60110465042428530122928,60110478253060737892656,60110474030936087249200,60110478253060737917328,60110474030936087257424,60110469544928645931312,60110474030936087282000,60110478253060737950112,60110474030936087290208,60110465042428530221360,60110474030936087323024,60110474030936087347648,60110465042428530278800,60110478253060738089136,60110478253060738105648,60110402254817026261296,60110402254817026269520,60110397768809584943408,60110478253060738187376,60110478253060738203952,60110478253060738212176,60110478253060738236592]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x3H : Handles (cell40x3.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x4 := entries [60110478253060738253104,60110474030936087609648,60110478253060738277776,60110474030936087617872,60110469544928646291760,60110478253060738302256,60110478253060738310480,60110478253060738318688,60110474030936087675216,60110469544928646349104,60110465042428530614576,60110465042428530630992,60110402254817026515280,60110397768809585189168,60110402254817026531664,60110397768809585205552,60110397768809585213776,60110402254817026556240,60110397768809585230128,60110402254817026564448,60110393266309469495600,60110397768809585254752,60110393266309469512016,60110325728807733403952,60110325728807733412176,60110321226307617694032,60110249169813091393840,60110478253060738605264,60110478253060738621776,60110478253060738638224,60110474030936087978320,60110469544928646652208,60110469544928646668640,60110397768809585557920,60110397768809585582432,60110397768809585598864,60110402254817026933184,60110397768809585607072,60110393266309469864336,60110397768809585623488,60110249169813091696976,60110478253060739047600,60110478253060739072176,60110478253060739113072,60110478253060739129520,60110478253060739137744,60110474030936088494416,60110469544928647168304,60110469544928647184736,60110478253060739203632,60110478253060739236400]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x4H : Handles (cell40x4.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x5 := entries [60110474030936088584752,60110478253060739277392,60110474030936088633936,60110478253060739432560,60110478253060739449008,60110478253060739457232,60110469544928647487712,60110478253060739539056,60110478253060739555504,60110478253060739563728,60110478253060739604784,60110478253060739613008,60110474030936088977712,60110478253060739645840,60110474030936088985936,60110469544928647659824,60110469544928647676256,60110478253060739694704,60110478253060739711152,60110478253060739743952,60110478253060739760304,60110478253060739768528,60110478253060739776736,60110469544928647807200,60110465042428532064464,60110478253060739842352,60110478253060739850640,60110478253060739866960,60110478253060739875216,60110469544928647889200,60110478253060739891552,60110478253060739908000,60110465042428532179248,60110469544928647938400,60110465042428532195664,60110478253060740006448,60110474030936089362992,60110478253060740047440,60110478253060740121136,60110478253060740153936,60110469544928648184368,60110478253060740194864,60110478253060740203088,60110478253060740211296,60110474030936089567824,60110469544928648241712,60110465042428532507184,60110478253060740285072,60110469544928648307280,60110465042428532572752,60110402254817028538928]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x5H : Handles (cell40x5.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def cell40x6 := entries [60110402254817028571728,60110402254817028612688,60110402254817028645456,60110397768809587319344,60110402254817028670032,60110402254817028678240,60110393266309471609392,60110478253060740833584,60110474030936090190128,60110474030936090198352,60110469544928648872240,60110474030936090231120,60110474030936090239328,60110465042428533170480,60110474030936090272144,60110474030936090288544,60110474030936090304960,60110465042428533236112,60110478253060741021872,60110474030936090386768,60110474030936090394976,60110465042428533326128,60110474030936090427568,60110474030936090435792,60110474030936090444000,60110478253060741120400,60110474030936090460496,60110469544928649134384,60110478253060741128608,60110465042428533399856,60110474030936090665552,60110474030936090681904,60110474030936090690128,60110474030936090698336,60110465042428533629488,60110478253060741522064,60110474030936090862160,60110469544928649536048,60110474030936090878512,60110478253060741546640,60110474030936090886736,60110478253060741554848,60110465042428533826096,60110402254817029702224,60110478253060742209712,60110474030936091558192,60110478253060742242480,60110474030936091599184,60110478253060742292016,60110474030936091664976,60110321226307621683792]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell40x6H : Handles (cell40x6.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 7 8191)) (z:=6738) (by decide +kernel)
def appc40B0 := (cell40x0.map wordOf) ++ (cell40x1.map wordOf)
lemma appc40B0H : Handles appc40B0 := Handles.append cell40x0H cell40x1H
def appc40B1 := (cell40x2.map wordOf) ++ (cell40x3.map wordOf)
lemma appc40B1H : Handles appc40B1 := Handles.append cell40x2H cell40x3H
def appc40B2 := (cell40x4.map wordOf) ++ (cell40x5.map wordOf)
lemma appc40B2H : Handles appc40B2 := Handles.append cell40x4H cell40x5H
def appc40B3 := (appc40B0) ++ (appc40B1)
lemma appc40B3H : Handles appc40B3 := Handles.append appc40B0H appc40B1H
def appc40B4 := (appc40B2) ++ (cell40x6.map wordOf)
lemma appc40B4H : Handles appc40B4 := Handles.append appc40B2H cell40x6H
def appc40B5 := (appc40B3) ++ (appc40B4)
lemma appc40B5H : Handles appc40B5 := Handles.append appc40B3H appc40B4H
def cell41x0 := entries [60110478253060732829800,60110477657262869659800,60110477657262869823640,60110469544928641155296,60110478253060733157480,60110478253060733190248,60110477657262869954712,60110477657262870036632,60110477956192593920176,60110478253060733477256,60110477657262870429848,60110477657262870503576,60110469544928641835232,60110477657262870601880,60110478253060733935720,60110477657262870724760,60110477657262870806680,60110478253060734181480,60110478253060734288096,60110478253060734345608,60110477956192595058864,60110477956192595083568,60110477657262871609496,60110477657262871675032,60110478253060735000680,60110477657262871863448,60110477956192595845424,60110478253060735402376,60110477657262872469656,60110477657262872576152,60110469544928643899616,60110477657262872731800,60110477956192596558000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell41x0H : Handles (cell41x0.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 35 8191)) (z:=6738) (by decide +kernel)
def cell41x1 := entries [60110477657262872952984,60110477657262873231512,60110477956192597057712,60110477657262873329816,60110478253060736680040,60110477657262873542808,60110477657262873682072,60110477956192597565744,60110478253060737122696,60110478253060737294440,60110477657262874173592,60110477657262874337432,60110477657262874386712,60110478253060737835232,60110478253060737933664,60110478253060737941896,60110469544928646127912,60110477657262874919192,60110477956192599113904,60110477956192599130416,60110477956192599155080,60110478253060738998376,60110477657262875779224,60110477657262875844760,60110477956192599786032,60110477657262876164248,60110477657262876270744,60110477657262876320024,60110477956192600162696,60110477657262876426392,60110477956192600556080,60110478253060740882784,60110478253060741038304,60110473154762762609176]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell41x1H : Handles (cell41x1.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 35 8191)) (z:=6738) (by decide +kernel)
def appc41B0 := (cell41x0.map wordOf) ++ (cell41x1.map wordOf)
lemma appc41B0H : Handles appc41B0 := Handles.append cell41x0H cell41x1H
def cell42x0 := entries [60110478253060735680780,60110478253060735697200,60110478253060738171184,60110478253060738760972,60110478253060738777392,60110478215823372321036,60110478253060738933184,60110468645820193202444,60110194770594841649552]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell42x0H : Handles (cell42x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 85 8191)) (z:=26898) (by decide +kernel)
def cell43x0 := entries [60110122730229343617409]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell43x0H : Handles (cell43x0.map wordOf) :=
  quick_ok (s:=(State.mk 448 63 65 8191)) (z:=26898) (by decide +kernel)
def cell44x0 := entries [60110324623798548341260,60110478253060740465164,60110170938680309588356,60110324623798550397452,60110324060921611493924,60110170938680309801484,60110477652946436604428]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell44x0H : Handles (cell44x0.map wordOf) :=
  quick_ok (s:=(State.mk 499 15 21 8191)) (z:=26898) (by decide +kernel)
def cell45x0 := entries [60110465042428532252946,60110465042428532670994,60110474030936090575170,60110474030936091214402]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell45x0H : Handles (cell45x0.map wordOf) :=
  quick_ok (s:=(State.mk 1 127 0 8191)) (z:=6738) (by decide +kernel)
def cell46x0 := entries [60110478253060732838000,60110478253060732854480,60110478253060732879056,60110478253060732911728,60110478253060732936400,60110477989177942270128,60110478253060733018224,60110478253060733034704,60110478236568058626256,60110478253060733067376,60110478253060733075680,60110477989177942417520,60110478253060733100240,60110477989177942433968,60110478253060733108448,60110477989177942450400,60110477956192593617072,60110468720294920315056,60110478253060733165680,60110478253060733182064,60110478253060733198544,60110478236568058790096,60110478253060733223088,60110478253060733239504,60110478236568058831056,60110478253060733272176,60110478253060733280432,60110478253060733296752,60110478253060733313232,60110477989177942646960,60110478236568058904784,60110478253060733345968,60110478253060733354192,60110477989177942687920,60110478253060733362400,60110478236568058945744,60110473503170501378224,60110473503170501394656,60110478253060733403360,60110477989177942745312,60110477956192593911984,60110473503170501435616,60110468720294920626352,60110478253060733469072,60110473503170501476656,60110473503170501484896,60110473453692478251312,60110478253060733510048,60110473503170501525856,60110473453692478292272,60110468703802246316336,60110478253060733649008]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x0H : Handles (cell46x0.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x1 := entries [60110478253060733665488,60110478236568059257040,60110478253060733689968,60110478253060733706448,60110477989177943040176,60110477956192594223280,60110478253060733747312,60110478253060733755616,60110477989177943097456,60110478253060733780176,60110477989177943113904,60110478253060733788384,60110477989177943130336,60110477956192594297008,60110468720294920994992,60110478253060733845616,60110477989177943195760,60110478253060733878480,60110477989177943212208,60110477956192594395312,60110478253060733943920,60110478253060733960400,60110478253060733984880,60110478253060734001360,60110477989177943335088,60110478236568059592912,60110477956192594518192,60110478253060734042224,60110478253060734050480,60110478253060734058720,60110477989177943400560,60110478253060734083280,60110477989177943417008,60110478253060734091488,60110477989177943433440,60110477956192594600112,60110478253060734116048,60110477989177943449776,60110478253060734124256,60110473503170502140128,60110468720294921330864,60110478253060734173296,60110478253060734189776,60110478236568059781328,60110478253060734214320,60110478253060734222544,60110477989177943556272,60110478253060734230752,60110478236568059814096,60110473503170502246576,60110473503170502263008,60110478253060734271712,60110478236568059855056]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x1H : Handles (cell46x1.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x2 := entries [60110477708802478530768,60110473503170502303968,60110473222795037229264,60110478253060734337424,60110473503170502345008,60110473503170502353248,60110473453692479119664,60110478253060734378400,60110478236568059961744,60110477989177943720352,60110473503170502394208,60110473222795037319504,60110473453692479168816,60110473189809688510768,60110478253060734542048,60110477989177943884000,60110478253060734566752,60110477989177943908704,60110477956192595075376,60110473503170502599008,60110478253060734820464,60110478253060734836944,60110478253060734869616,60110478253060734877920,60110478253060734894288,60110478253060734902496,60110478253060734926960,60110478253060734935264,60110478253060734951632,60110477989177944285360,60110478253060734959840,60110477989177944301792,60110477956192595468464,60110478253060735008880,60110478253060735025264,60110478253060735041744,60110478253060735049952,60110478253060735066320,60110478253060735098992,60110478253060735107248,60110478253060735115488,60110477989177944457328,60110478253060735140048,60110477989177944473776,60110478253060735148256,60110477989177944490208,60110477956192595656880,60110478253060735172816,60110477989177944506544,60110478253060735181024,60110473503170503196896,60110468720294922387632,60110478253060735230256]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x2H : Handles (cell46x2.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x3 := entries [60110478253060735246672,60110478253060735271216,60110478253060735279440,60110477989177944613168,60110478253060735287648,60110478236568060870992,60110473503170503303472,60110478253060735328608,60110477989177944670560,60110477956192595837232,60110478253060735394192,60110473503170503401776,60110473503170503410016,60110473453692480176432,60110478253060735435168,60110473503170503450976,60110473453692480217392,60110401463168651673904,60110401463168651690336,60110401463168651706720,60110478253060735754448,60110478253060735787120,60110478253060735803600,60110478253060735828080,60110478253060735852752,60110477989177945186480,60110478253060735860960,60110477989177945202912,60110477956192596369584,60110478253060735901808,60110478253060735918288,60110478236568061509840,60110478253060735942864,60110478253060735975536,60110478253060735991920,60110478253060736008400,60110477989177945342128,60110478236568061599952,60110478253060736041184,60110477989177945383136,60110477956192596549808,60110478253060736131184,60110478253060736147664,60110478253060736172240,60110478253060736196720,60110478253060736204976,60110478253060736229584,60110477989177945563312,60110478236568061821136,60110473503170504278240,60110473453692481069360,60110478253060736401520,60110478253060736418000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x3H : Handles (cell46x3.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x4 := entries [60110478253060736442480,60110478253060736458960,60110478253060736483440,60110478253060736499824,60110478253060736516304,60110478253060736524512,60110478236568062107856,60110477989177945882848,60110478253060736573552,60110478253060736581808,60110478253060736606416,60110477989177945940144,60110478236568062197968,60110473503170504655072,60110478253060736688240,60110478253060736704624,60110478253060736721104,60110478253060736729312,60110478253060736745680,60110477989177946079408,60110478253060736786544,60110478253060736794800,60110478253060736819408,60110477989177946153136,60110478253060736852176,60110477989177946185904,60110478253060736860384,60110473503170504876256,60110478253060736917616,60110478253060736925872,60110478253060736942192,60110478253060736958672,60110477989177946292400,60110478236568062550224,60110478253060736991536,60110478253060736999760,60110477989177946333488,60110478253060737007968,60110478236568062591312,60110473503170505023792,60110478253060737048928,60110477989177946390880,60110477956192597557552,60110478253060737114512,60110473503170505122096,60110473453692481888560,60110478253060737147296,60110473503170505163104,60110473453692481929520,60110473189809691271472,60110478253060737302640,60110478253060737319024,60110478253060737335504]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x4H : Handles (cell46x4.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x5 := entries [60110478253060737343712,60110478253060737359984,60110478253060737376464,60110477989177946710192,60110478253060737409136,60110478253060737417392,60110478253060737425632,60110477989177946767472,60110478253060737450192,60110477989177946783920,60110478253060737458400,60110477989177946800352,60110477956192597967024,60110478253060737482960,60110477989177946816688,60110478253060737491168,60110473503170505507040,60110478253060737540208,60110478253060737564784,60110478253060737573040,60110478253060737581280,60110478253060737589360,60110477989177946931312,60110478253060737614032,60110477989177946947760,60110478253060737622240,60110478236568063205584,60110477989177946964192,60110477956192598130864,60110478253060737646896,60110478253060737655136,60110478253060737663312,60110477989177946997040,60110478253060737671520,60110478236568063254864,60110477989177947013472,60110477956192598180144,60110478253060737696160,60110478253060737704384,60110477989177947038112,60110473503170505711968,60110478253060737736912,60110478253060737745120,60110478236568063328464,60110478253060737761456,60110478253060737769680,60110477989177947103408,60110478253060737777888,60110478236568063361232,60110473503170505793712,60110473503170505810144,60110478253060737818848,60110478236568063402192]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x5H : Handles (cell46x5.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x6 := entries [60110473222795040776400,60110478253060737884496,60110478253060737892704,60110478236568063476048,60110478253060737900944,60110473503170505908528,60110478253060737909152,60110478236568063492496,60110478253060737917376,60110477989177947251104,60110473503170505924960,60110478253060737941952,60110478236568063533504,60110473222795040874832,60110473503170505990560,60110473453692482765152,60110478253060738064496,60110478253060738072880,60110478253060738097488,60110477989177947431216,60110478236568063689040,60110401463168654254384,60110401463168654270816,60110478253060738179184,60110478253060738195792,60110477989177947529520,60110478236568063787344,60110478253060738228432,60110478253060738236640,60110478236568063819984,60110478253060738244944,60110477989177947578672,60110478253060738253152,60110478236568063836496,60110478253060738261392,60110473503170506268976,60110478253060738269600,60110478236568063852944,60110478253060738277824,60110477989177947611552,60110473503170506285408,60110478253060738302304,60110478236568063885648,60110477989177947644256,60110477956192598810928,60110473503170506342752,60110401463168654516576,60110401463168654532960,60110401463168654557536,60110478253060738597088,60110477989177947939040,60110477989177947955552,60110477956192599122224]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x6H : Handles (cell46x6.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x7 := entries [60110477989177947972000,60110473503170506645856,60110477956192599155104,60110401463168654926272,60110478253060739006576,60110478253060739022960,60110478253060739039440,60110478253060739047648,60110478253060739064016,60110478253060739088496,60110478253060739096800,60110477989177948438640,60110478253060739121360,60110477989177948455088,60110478253060739129568,60110477989177948471520,60110477956192599638192,60110478253060739195472,60110478253060739220016,60110478253060739228240,60110477989177948561968,60110478253060739407984,60110478253060739416288,60110477989177948758128,60110478253060739440848,60110477989177948774576,60110478253060739449056,60110477989177948791008,60110478253060739506288,60110478253060739514544,60110478253060739522784,60110478253060739530864,60110478253060739547344,60110477989177948881072,60110478253060739555552,60110478236568065138896,60110477989177948897504,60110477956192600064176,60110478253060739580208,60110478253060739588448,60110478253060739596624,60110477989177948930352,60110478253060739604832,60110477989177948946784,60110477956192600113456,60110478253060739629456,60110473503170507637040,60110478253060739637664,60110477989177948979616,60110477956192600162720,60110477989177949020272,60110477989177949036720,60110478253060739735760]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x7H : Handles (cell46x7.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def cell46x8 := entries [60110477989177949069488,60110477989177949077728,60110477956192600244400,60110478253060739760352,60110478236568065343696,60110477708802484027600,60110478253060739825968,60110478253060739834192,60110477989177949167920,60110478253060739842400,60110478236568065425744,60110477989177949184416,60110477989177949200736,60110477956192600367408,60110473503170507882848,60110477708802484142416,60110477956192600424864,60110478253060739998288,60110477989177949332016,60110478253060740006496,60110478236568065589840,60110477989177949381216,60110478253060740104752,60110478253060740112976,60110477989177949446704,60110478236568065704528,60110478253060740145744,60110477989177949479472,60110477989177949487712,60110477956192600654384,60110473503170508169808,60110478253060740194912,60110477989177949536864,60110477956192600703536,60110477989177949618848,60110401463168656573024,60110478253060740817200,60110478253060740825424,60110478253060740833632,60110478236568066416976,60110473503170508849456,60110473503170508865888,60110473222795043823952,60110473503170508939680,60110473222795043873168,60110473222795044053328,60110478253060741505680,60110477989177950847632,60110478236568067121808,60110478236568067138240,60110478253060742193328,60110478253060742218144,60110478253060742283856]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell46x8H : Handles (cell46x8.map wordOf) :=
  quick_ok (s:=(State.mk 47 31 7 8191)) (z:=3378) (by decide +kernel)
def appc46B0 := (cell46x0.map wordOf) ++ (cell46x1.map wordOf)
lemma appc46B0H : Handles appc46B0 := Handles.append cell46x0H cell46x1H
def appc46B1 := (cell46x2.map wordOf) ++ (cell46x3.map wordOf)
lemma appc46B1H : Handles appc46B1 := Handles.append cell46x2H cell46x3H
def appc46B2 := (cell46x4.map wordOf) ++ (cell46x5.map wordOf)
lemma appc46B2H : Handles appc46B2 := Handles.append cell46x4H cell46x5H
def appc46B3 := (cell46x6.map wordOf) ++ (cell46x7.map wordOf)
lemma appc46B3H : Handles appc46B3 := Handles.append cell46x6H cell46x7H
def appc46B4 := (appc46B0) ++ (appc46B1)
lemma appc46B4H : Handles appc46B4 := Handles.append appc46B0H appc46B1H
def appc46B5 := (appc46B2) ++ (appc46B3)
lemma appc46B5H : Handles appc46B5 := Handles.append appc46B2H appc46B3H
def appc46B6 := (appc46B4) ++ (appc46B5)
lemma appc46B6H : Handles appc46B6 := Handles.append appc46B4H appc46B5H
def appc46B7 := (appc46B6) ++ (cell46x8.map wordOf)
lemma appc46B7H : Handles appc46B7 := Handles.append appc46B6H cell46x8H
def cell47x0 := entries [60110478253060732837976,60110478253060732911704,60110478253060733018200,60110478253060733067352,60110478219044592091336,60110478253060733165656,60110478253060733182040,60110478253060733223064,60110478253060733272152,60110478253060733280408,60110478253060733296728,60110478253060733345944,60110478219044592419016,60110473503170501493016,60110473503170501599584,60110478253060733648984,60110478253060733689944,60110478253060733747288,60110478219044592771272,60110478253060733845592,60110478253060733943896,60110478253060733984856,60110478253060734042200,60110478253060734050456,60110478219044593074376,60110478253060734173272,60110478253060734214296,60110477657262870978712,60110473503170502361368,60110478253060734468544,60110478219044593557704,60110478219044593582408,60110477427396221665672,60110478253060734820440,60110478253060734869592,60110478219044593893576]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell47x0H : Handles (cell47x0.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 11 8191)) (z:=3378) (by decide +kernel)
def cell47x1 := entries [60110478253060734926936,60110478219044593950920,60110478253060735008856,60110478253060735025240,60110478253060735098968,60110478253060735107224,60110478219044594131144,60110478253060735230232,60110478253060735271192,60110478219044594344264,60110473503170503418136,60110478253060735787096,60110478253060735828056,60110478253060735901784,60110478253060735975512,60110478253060735991896,60110478219044595056840,60110478253060736131160,60110478253060736196696,60110478253060736204952,60110478253060736401496,60110478253060736442456,60110478253060736483416,60110478253060736499800,60110478253060736573528,60110478253060736581784,60110478253060736688216,60110478253060736704600,60110478253060736786520,60110478253060736794776,60110478253060736917592,60110478253060736925848,60110478253060736942168,60110478253060736991512,60110478219044596064584,60110478253060737302616]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell47x1H : Handles (cell47x1.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 11 8191)) (z:=3378) (by decide +kernel)
def cell47x2 := entries [60110478253060737319000,60110478253060737359960,60110478253060737409112,60110478253060737417368,60110478219044596441288,60110478253060737540184,60110478253060737564760,60110478253060737573016,60110478219044596596936,60110478253060737589336,60110478253060737646872,60110478219044596670792,60110478253060737712576,60110478253060737761432,60110478253060737925568,60110478253060738064472,60110478253060738072856,60110478253060738179160,60110478253060738286016,60110478219044597612744,60110478253060739006552,60110478253060739022936,60110478253060739088472,60110478219044598112456,60110478253060739219992,60110478253060739407960,60110478219044598431944,60110478253060739506264,60110478253060739514520,60110478219044598538440,60110478253060739530840,60110478253060739580184,60110478219044598604104,60110478253060739825944,60110478253060740104728,60110478253060740817176,60110478253060742193304]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell47x2H : Handles (cell47x2.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 11 8191)) (z:=3378) (by decide +kernel)
def appc47B0 := (cell47x0.map wordOf) ++ (cell47x1.map wordOf)
lemma appc47B0H : Handles appc47B0 := Handles.append cell47x0H cell47x1H
def appc47B1 := (appc47B0) ++ (cell47x2.map wordOf)
lemma appc47B1H : Handles appc47B1 := Handles.append appc47B0H cell47x2H
def cell48x0 := entries [60110478253060735623448,60110468651231848751384,60110468651231851225368,60110478253060738507032,60110468651231851831576,60110478219044597899592,60110324537212007662104,60110324537212007686696,60110478253060740686360,60110324537212009718296,60110324537212009775656,60110478253060741685784]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell48x0H : Handles (cell48x0.map wordOf) :=
  quick_ok (s:=(State.mk 511 7 11 8191)) (z:=26898) (by decide +kernel)
def cell49x0 := entries [60110477355740067684738]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell49x0H : Handles (cell49x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 162 8191)) (z:=26898) (by decide +kernel)
def cell50x0 := entries [60110478253060733133000,60110473449569309655320,60110473449569309745432,60110478253060733812936,60110473449569310523672,60110473449569310646552,60110473449569311670552,60110473449569312506136,60110473449569313399064,60110473449569314144536,60110478234506479403288,60110478253060738687280,60110478253060738720192,60110473449569317093656,60110473449569317151072]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell50x0H : Handles (cell50x0.map wordOf) :=
  quick_ok (s:=(State.mk 247 15 83 8191)) (z:=13458) (by decide +kernel)
def cell51x0 := entries [60110478253060732854424,60110478253060733034648,60110477657262869749912,60110478253060733198488,60110477657262869913752,60110478253060733624472,60110478253060733665432,60110477657262870380696,60110478253060733960344,60110478253060734189720,60110477657262870904984,60110478253060734836888,60110478253060735041688,60110478253060735058144,60110478253060735803544,60110478253060735918232,60110477657262872633496,60110478253060736147608,60110478253060736417944,60110478253060736458904,60110478253060736721048,60110478253060736737504,60110478253060737335448,60110478253060737351904,60110478253060737736856,60110478253060737753312,60110477657262874452120,60110478253060739039384,60110478253060739055840]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell51x0H : Handles (cell51x0.map wordOf) :=
  quick_ok (s:=(State.mk 103 31 43 8191)) (z:=6738) (by decide +kernel)
def cell52x0 := entries [60110172608756867809672]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell52x0H : Handles (cell52x0.map wordOf) :=
  quick_ok (s:=(State.mk 481 31 42 8191)) (z:=26898) (by decide +kernel)
def cell53x0 := entries [60110478253060732846192,60110478253060732919984,60110478253060733026416,60110478253060733075632,60110468720294920315104,60110478253060733173872,60110477708802477441136,60110478253060733231280,60110478253060733288624,60110478253060733403312,60110477708802477728144,60110478253060733657200,60110478253060733698160,60110478253060733755568,60110468720294920995040,60110478253060733853872,60110478253060733952112,60110478253060733993072,60110478253060734058672,60110477708802478432368,60110477708802478530784,60110477708802478596496,60110478253060734542000,60110478253060734566704,60110478253060734828656,60110478253060734877872,60110478253060734935216,60110478253060735017072,60110478253060735033456,60110478253060735115440,60110478253060735328560,60110402254817023803840,60110478253060735795312,60110478253060735836336,60110478253060735910000]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell53x0H : Handles (cell53x0.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 23 8191)) (z:=6738) (by decide +kernel)
def cell53x1 := entries [60110478253060735983792,60110478253060736041136,60110478253060736139376,60110478253060736213168,60110478253060736409712,60110478253060736450672,60110478253060736491696,60110478253060736540848,60110478253060736590000,60110478253060736696432,60110478253060736712816,60110478253060736802992,60110478253060736934064,60110478253060737048880,60110478253060737310832,60110478253060737327216,60110478253060737368176,60110478253060737425584,60110478253060737548400,60110478253060737581232,60110478253060737655088,60110477708802482077920,60110477708802482192784,60110478253060738081072,60110478253060738597040,60110478253060738654656,60110478253060739014768,60110478253060739031152,60110478253060739096752,60110478253060739269168,60110478253060739416240,60110478253060739522736,60110478253060739588400,60110402254817028563504,60110477708802485125472,60110477708802485280992]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell53x1H : Handles (cell53x1.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 23 8191)) (z:=6738) (by decide +kernel)
def appc53B0 := (cell53x0.map wordOf) ++ (cell53x1.map wordOf)
lemma appc53B0H : Handles appc53B0 := Handles.append cell53x0H cell53x1H
def cell54x0 := entries [60110478253060732903480,60110478253060733059128,60110478253060733263928,60110478253060733739064,60110478253060733837368,60110478253060734033976,60110478253060734861368,60110478253060735090744,60110478253060735967288,60110478253060736778296,60110478253060736909368,60110478253060737556536,60110478253060738056248,60110478253060739399736,60110478253060739498040,60110478253060742185016]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell54x0H : Handles (cell54x0.map wordOf) :=
  quick_ok (s:=(State.mk 7 63 27 8191)) (z:=3378) (by decide +kernel)
def cell55x0 := entries [60110478253060739367448,60110478253060741456408]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell55x0H : Handles (cell55x0.map wordOf) :=
  quick_ok (s:=(State.mk 511 7 171 8191)) (z:=26898) (by decide +kernel)
def cell56x0 := entries [60110478253060732854496,60110478253060732936416,60110478253060733034720,60110478253060733100256,60110478253060733198560,60110478253060733239520,60110478253060733313248,60110478253060733354208,60110478253060733469088,60110478253060733780192,60110478253060733878496,60110478253060733960416,60110478253060734001376,60110478253060734083296,60110478253060734116064,60110478253060734189792,60110478253060734222560,60110478253060734337440,60110478253060734894304,60110478253060734951648,60110478253060735041760,60110478253060735140064,60110478253060735172832,60110478253060735279456,60110478253060735394208,60110478253060735754464,60110478253060735852768,60110478253060736008416,60110478253060736229600,60110478253060736819424,60110478253060736852192,60110478253060736958688,60110478253060736999776,60110478253060737114528,60110478253060737450208,60110478253060737663328,60110478253060737884512,60110478253060737900960,60110478253060738097504,60110478253060738195808,60110478253060738244960,60110478253060738261408,60110478253060739064032,60110478253060739547360,60110478253060739629472,60110478253060739735776,60110478253060739834208,60110478253060740112992,60110478253060741505696,60110478253060741513920,60110478253060742283872]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell56x0H : Handles (cell56x0.map wordOf) :=
  quick_ok (s:=(State.mk 31 31 15 8191)) (z:=1698) (by decide +kernel)
def cell57x0 := entries [60110478253060732829808,60110478253060733157488,60110478253060733935728]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cell57x0H : Handles (cell57x0.map wordOf) :=
  quick_ok (s:=(State.mk 127 15 55 8191)) (z:=6738) (by decide +kernel)
def rowsB0 := weave 367 (appc0B19) (appc1B12)
lemma rowsB0H : Handles rowsB0 := Handles.weave appc0B19H appc1B12H 367
def rowsB1 := weave 544 (appc2B12) (appc3B10)
lemma rowsB1H : Handles rowsB1 := Handles.weave appc2B12H appc3B10H 544
def rowsB2 := weave 215 (appc4B9) (appc5B6)
lemma rowsB2H : Handles rowsB2 := Handles.weave appc4B9H appc5B6H 215
def rowsB3 := weave 132 (appc6B6) (appc7B4)
lemma rowsB3H : Handles rowsB3 := Handles.weave appc6B6H appc7B4H 132
def rowsB4 := weave 365 (appc8B4) (appc9B2)
lemma rowsB4H : Handles rowsB4 := Handles.weave appc8B4H appc9B2H 365
def rowsB5 := weave 122 (appc10B3) (appc11B2)
lemma rowsB5H : Handles rowsB5 := Handles.weave appc10B3H appc11B2H 122
def rowsB6 := weave 266 (appc12B1) (appc13B3)
lemma rowsB6H : Handles rowsB6 := Handles.weave appc12B1H appc13B3H 266
def rowsB7 := weave 1379 (appc14B17) (appc15B6)
lemma rowsB7H : Handles rowsB7 := Handles.weave appc14B17H appc15B6H 1379
def rowsB8 := weave 423 (appc16B6) (appc17B0)
lemma rowsB8H : Handles rowsB8 := Handles.weave appc16B6H appc17B0H 423
def rowsB9 := weave 100 (appc18B0) (appc19B0)
lemma rowsB9H : Handles rowsB9 := Handles.weave appc18B0H appc19B0H 100
def rowsB10 := weave 45 (appc20B0) (appc21B0)
lemma rowsB10H : Handles rowsB10 := Handles.weave appc20B0H appc21B0H 45
def rowsB11 := weave 105 (appc22B0) (appc23B0)
lemma rowsB11H : Handles rowsB11 := Handles.weave appc22B0H appc23B0H 105
def rowsB12 := weave 47 (appc24B0) (cell25x0.map wordOf)
lemma rowsB12H : Handles rowsB12 := Handles.weave appc24B0H cell25x0H 47
def rowsB13 := weave 96 (appc26B0) (cell27x0.map wordOf)
lemma rowsB13H : Handles rowsB13 := Handles.weave appc26B0H cell27x0H 96
def rowsB14 := weave 51 (cell28x0.map wordOf) (cell29x0.map wordOf)
lemma rowsB14H : Handles rowsB14 := Handles.weave cell28x0H cell29x0H 51
def rowsB15 := weave 110 (appc30B0) (cell31x0.map wordOf)
lemma rowsB15H : Handles rowsB15 := Handles.weave appc30B0H cell31x0H 110
def rowsB16 := weave 85 (appc32B0) (cell33x0.map wordOf)
lemma rowsB16H : Handles rowsB16 := Handles.weave appc32B0H cell33x0H 85
def rowsB17 := weave 204 (cell34x0.map wordOf) (appc35B2)
lemma rowsB17H : Handles rowsB17 := Handles.weave cell34x0H appc35B2H 204
def rowsB18 := weave 25 (cell36x0.map wordOf) (cell37x0.map wordOf)
lemma rowsB18H : Handles rowsB18 := Handles.weave cell36x0H cell37x0H 25
def rowsB19 := weave 164 (appc38B1) (cell39x0.map wordOf)
lemma rowsB19H : Handles rowsB19 := Handles.weave appc38B1H cell39x0H 164
def rowsB20 := weave 424 (appc40B5) (appc41B0)
lemma rowsB20H : Handles rowsB20 := Handles.weave appc40B5H appc41B0H 424
def rowsB21 := weave 11 (cell42x0.map wordOf) (cell43x0.map wordOf)
lemma rowsB21H : Handles rowsB21 := Handles.weave cell42x0H cell43x0H 11
def rowsB22 := weave 12 (cell44x0.map wordOf) (cell45x0.map wordOf)
lemma rowsB22H : Handles rowsB22 := Handles.weave cell44x0H cell45x0H 12
def rowsB23 := weave 586 (appc46B7) (appc47B1)
lemma rowsB23H : Handles rowsB23 := Handles.weave appc46B7H appc47B1H 586
def rowsB24 := weave 14 (cell48x0.map wordOf) (cell49x0.map wordOf)
lemma rowsB24H : Handles rowsB24 := Handles.weave cell48x0H cell49x0H 14
def rowsB25 := weave 45 (cell50x0.map wordOf) (cell51x0.map wordOf)
lemma rowsB25H : Handles rowsB25 := Handles.weave cell50x0H cell51x0H 45
def rowsB26 := weave 73 (cell52x0.map wordOf) (appc53B0)
lemma rowsB26H : Handles rowsB26 := Handles.weave cell52x0H appc53B0H 73
def rowsB27 := weave 19 (cell54x0.map wordOf) (cell55x0.map wordOf)
lemma rowsB27H : Handles rowsB27 := Handles.weave cell54x0H cell55x0H 19
def rowsB28 := weave 55 (cell56x0.map wordOf) (cell57x0.map wordOf)
lemma rowsB28H : Handles rowsB28 := Handles.weave cell56x0H cell57x0H 55
def rowsB29 := weave 910 (rowsB0) (rowsB1)
lemma rowsB29H : Handles rowsB29 := Handles.weave rowsB0H rowsB1H 910
def rowsB30 := weave 346 (rowsB2) (rowsB3)
lemma rowsB30H : Handles rowsB30 := Handles.weave rowsB2H rowsB3H 346
def rowsB31 := weave 486 (rowsB4) (rowsB5)
lemma rowsB31H : Handles rowsB31 := Handles.weave rowsB4H rowsB5H 486
def rowsB32 := weave 1644 (rowsB6) (rowsB7)
lemma rowsB32H : Handles rowsB32 := Handles.weave rowsB6H rowsB7H 1644
def rowsB33 := weave 522 (rowsB8) (rowsB9)
lemma rowsB33H : Handles rowsB33 := Handles.weave rowsB8H rowsB9H 522
def rowsB34 := weave 149 (rowsB10) (rowsB11)
lemma rowsB34H : Handles rowsB34 := Handles.weave rowsB10H rowsB11H 149
def rowsB35 := weave 142 (rowsB12) (rowsB13)
lemma rowsB35H : Handles rowsB35 := Handles.weave rowsB12H rowsB13H 142
def rowsB36 := weave 160 (rowsB14) (rowsB15)
lemma rowsB36H : Handles rowsB36 := Handles.weave rowsB14H rowsB15H 160
def rowsB37 := weave 288 (rowsB16) (rowsB17)
lemma rowsB37H : Handles rowsB37 := Handles.weave rowsB16H rowsB17H 288
def rowsB38 := weave 188 (rowsB18) (rowsB19)
lemma rowsB38H : Handles rowsB38 := Handles.weave rowsB18H rowsB19H 188
def rowsB39 := weave 434 (rowsB20) (rowsB21)
lemma rowsB39H : Handles rowsB39 := Handles.weave rowsB20H rowsB21H 434
def rowsB40 := weave 597 (rowsB22) (rowsB23)
lemma rowsB40H : Handles rowsB40 := Handles.weave rowsB22H rowsB23H 597
def rowsB41 := weave 58 (rowsB24) (rowsB25)
lemma rowsB41H : Handles rowsB41 := Handles.weave rowsB24H rowsB25H 58
def rowsB42 := weave 91 (rowsB26) (rowsB27)
lemma rowsB42H : Handles rowsB42 := Handles.weave rowsB26H rowsB27H 91
def rowsB43 := weave 1255 (rowsB29) (rowsB30)
lemma rowsB43H : Handles rowsB43 := Handles.weave rowsB29H rowsB30H 1255
def rowsB44 := weave 2129 (rowsB31) (rowsB32)
lemma rowsB44H : Handles rowsB44 := Handles.weave rowsB31H rowsB32H 2129
def rowsB45 := weave 670 (rowsB33) (rowsB34)
lemma rowsB45H : Handles rowsB45 := Handles.weave rowsB33H rowsB34H 670
def rowsB46 := weave 301 (rowsB35) (rowsB36)
lemma rowsB46H : Handles rowsB46 := Handles.weave rowsB35H rowsB36H 301
def rowsB47 := weave 475 (rowsB37) (rowsB38)
lemma rowsB47H : Handles rowsB47 := Handles.weave rowsB37H rowsB38H 475
def rowsB48 := weave 1030 (rowsB39) (rowsB40)
lemma rowsB48H : Handles rowsB48 := Handles.weave rowsB39H rowsB40H 1030
def rowsB49 := weave 148 (rowsB41) (rowsB42)
lemma rowsB49H : Handles rowsB49 := Handles.weave rowsB41H rowsB42H 148
def rowsB50 := weave 3383 (rowsB43) (rowsB44)
lemma rowsB50H : Handles rowsB50 := Handles.weave rowsB43H rowsB44H 3383
def rowsB51 := weave 970 (rowsB45) (rowsB46)
lemma rowsB51H : Handles rowsB51 := Handles.weave rowsB45H rowsB46H 970
def rowsB52 := weave 1504 (rowsB47) (rowsB48)
lemma rowsB52H : Handles rowsB52 := Handles.weave rowsB47H rowsB48H 1504
def rowsB53 := weave 202 (rowsB49) (rowsB28)
lemma rowsB53H : Handles rowsB53 := Handles.weave rowsB49H rowsB28H 202
def rowsB54 := weave 4352 (rowsB50) (rowsB51)
lemma rowsB54H : Handles rowsB54 := Handles.weave rowsB50H rowsB51H 4352
def rowsB55 := weave 1705 (rowsB52) (rowsB53)
lemma rowsB55H : Handles rowsB55 := Handles.weave rowsB52H rowsB53H 1705
def rowsB56 := weave 6056 (rowsB54) (rowsB55)
lemma rowsB56H : Handles rowsB56 := Handles.weave rowsB54H rowsB55H 6056
lemma noskip1 : Skips 1 [] := by intro _ _ _ _ _; simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover1 : expand 0 ([0]) = weave 2 ([]) (words 1 1) := by
  exact eq_of_beq (by decide +kernel)

lemma reach1 : Reach 1 (words 1 1) := next_cover reach0 noskip1 cover1

lemma noskip2 : Skips 2 [] := by intro _ _ _ _ _; simp

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover2 : expand 1 (words 1 1) = weave 4 ([]) (words 2 3) := by
  exact eq_of_beq (by decide +kernel)

lemma reach2 : Reach 2 (words 2 3) := next_cover reach1 noskip2 cover2

def drop3x0 := entries [270635643008668637910406615024948771328,270635643008668638463808937236235318016,267899951601328100603624609771490939648,267879567779676430674848542783948493440]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop3x0H : Skips 3 (drop3x0.map wordOf) := rejects (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover3 : expand 2 (words 2 3) = weave 13 (drop3x0.map wordOf) (words 5 8) := by
  exact eq_of_beq (by decide +kernel)

lemma reach3 : Reach 3 (words 5 8) := next_cover reach2 drop3x0H cover3

def drop4x0 := entries [248282805032676209932909905660132519424,248272765239922402356050051770745941120,270708659683241788627852563925514126720,270635643008668638463808937236235365120,250775107524772927194604543898158190080,229585668563645953775303387859885575424,250775107524772927194604543898158198272,250775107524772927194604543898158198016,250774480037725814221050803030071536704,250775107524772927194604543898158197504,250774480037725814221050803030071536192,248282805032676209379507583448846011904,248272765239922401802647729559459433600,248262381993084094889884407657048149024,203100086806813451505569031908078226176,270702536930842686279843334849032194240,270702536930842686279843334849032194208]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop4x0H : Skips 4 (drop4x0.map wordOf) := rejects (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover4 : expand 3 (words 5 8) = weave 41 (drop4x0.map wordOf) (words 13 23) := by
  exact eq_of_beq (by decide +kernel)

lemma reach4 : Reach 4 (words 13 23) := next_cover reach3 drop4x0H cover4

def drop5x0 := entries [269467376215498306673527289341884376832,248282500796532155155691818630225471104,250774803288628872419548184689388954816,269467376215498306673527289341884385024,269467376215498306673527289341884384896,269467336997557862112680180537628968480,248271814501972231181837201422204159168,248271734877668904346177919910534071456,225370172551622975892479279594163300096,270708659683241788627852563925514216832,225287116084296022302093215600147072640,222545606160700437422358340478976566464,269467376215498306396826128236241159936,269466748728451193423272387368154498624,250774803288628872419548184689389019840,269462508437193429995924380895932540672,250696918835750845577901649554158347904,269462508437193429995924380895932548864,269462508437193429995924380895932548480,269462489422434426572483358445384467776,269462508437193429995924380895932557056,269462508437193429995924380895932556928,269462469219252985435077272091677140512,269462508437193429995924380895932556672,269462469219252985435077272091677140256,180503251443289084175913716404659144064,250775088510013923771163521447610279488,250775088510013923771163521447610279232,250775088510013923771163521447610279008,250774420616603928522797607872108955200,250774420616603928522797607872108954720,250774420616603928522797607872108954704,250774803288628871812102666949656586880,250774765259110864965220622048560425536,250774745055929423827814535694853089824,270702536930842686279843334849032366464,270702536930842686278762470938463447232,270702536930842686279843334849032366240,270702536930842686279843334849032366176,250774155598400317701142839727862598176,250774075825544186151237925228297603600,270708659683241788903472861120588695936,250754684485180812097535850366628022560,250774151884580199845002015030489925904,270702536930842686278762470938463455424,250754665470421808674094827916079941792,250754604712324680547630935867063027760,250753083531604406672349139823216584752,250752963189905762691425891535726864424]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop5x0H : Skips 5 (drop5x0.map wordOf) := rejects (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover5 : expand 4 (words 13 23) = weave 124 (drop5x0.map wordOf) (words 36 74) := by
  exact eq_of_beq (by decide +kernel)

lemma reach5 : Reach 5 (words 36 74) := next_cover reach4 drop5x0H cover5

def drop6x0 := entries [270713508446787661880798478021528167232,270713508446787661880933586010349281888,270712840553377666632432564446026842720,270712835576858708705203859351547462224,269467357200739303250086266891336540512,250774803288628872419548184689389208256,269462489422434426849184519551027913536,250774803288628872419548184689389224640,250774803288628872419548184689389224592,269467333283737744256539355840256566048,250764116994068948445693567481367913152,269467333283737744256539355840256565808,269467333283737744256539355840256565800,270635643008668638463741383241825166208,270635603790728193902894274437569749792,270713508446787661880933586010349420896,270635643008668638463741383241825190784,270708640668482785203330677564397519680,270635643008668638463741383241825198976,270635643008668638463741383241825198912,270635641820246200749776319338665943840,270635643008668638463741383241825207168,270635643008668638463741383241825207104,270635640557547360678688438941559243536,270635643008668638463741383241825206976,270635640557547360678688438941559243408,270635643008668638461579655420687377280,270635623993909635038138632970139296576,270713526273124227590409544557738287904,270635583513270350406203643768777171728,270713526273124227590409544557738287776,270713526273124227590409544557738287664,270635643008668638461579655420687385472,270713484529786102887386674959269462816,270635563231170231764354564890250674952,270713484529786102887386674959269462576,270713484529786102887386674959269462568,180010331845643328351830959144217059776,180414718725369139598565565328970482560,270635643008668638463741383241825264512,269467357200739302973385105785693414208,269467357200739302973385105785693413984,270635643008668638463741383241825272704,270635643008668638463741383241825272640,270635640557547360678688438941559309072,269466689307329307725019192210192089696,269466689307329307725019192210192089680,202690280720771654748563962620140872576,250774803288628872419548184689389363904,202607205238685697734736876175576564544,199865673923486234003630850797539467872,250697223071894900352890454768517456768,250697183853954455792043345964262040352,250696918835750845577834095559748191104,269462489422434426572483358445384860480,250696918835750845577834095559748199296,250696918835750845577834095559748199104,250696917647328407863869031656588944032,250696918835750845577834095559748207488,250696918835750845577834095559748207424,250696916384629567792781151259482243856,250696918835750845577834095559748207296,250696916384629567792781151259482243728,269462489422434426572483358445384893248,157817845332326770215659648297611190976,269462507248770992281959316992773751584,269462465505432867578936447394304926496,225204040602210060270760748305840006720,180503251443289084157471475930577429888,180503194399012073899916113522528552128,221133301573635284318421339814773859424,225344616715522369770239725207800202880,250775088510013923771163521447610762816,225334233468684062857476403305388918304,250775088510013923771163521447610762336,225287116084296017284587834750404355712,225256350204228478157013509763609880128,225251157986598105843649316860824610336,160559355255922359541055341583156340096,225120963931701665542968597958116476448,225079812279398139360455190274697299472,250775088510013923771163521447610778944,250775088510013923771163521447610778720,250775088510013923771163521447610778704,160558385503213185222264357710847517888,160558061063887689309801912148370891936,250775088510013923771163521447610795104,250775088510013923771163521447610795088,222545606160700432404852959629233874112,250775088510013923771163521447610803296,222462529490192037677060809281510311072,219720996838017331517744087012419052592,225370172551622970874973898744420648704,225344616715522369770239725207800268416,225339425686314435170840596208174253632,225329041176777288186989393908656260624,180497775192696097634612447487361566080,224093274440266076538912413178592511296,224082889930728929555061210879074518288,225037887186916868458053631116445509136,224991543233422017310412861974550177288,250774420616603928522797607872109503584,250774420616603928522797607872109503568,250774420616603928522797607872109503560,180498383664984207461426327010543437184,180496805439986923315821463615052744000,180496156487059529133773755996152038672,223874832888834748049527365192811062592,223838852211110520042171769232636552480,223833659919203745371684759835903829264,250774420616603928522797607872109520064,250774420616603928522730053877698962528,250774420616603928522797607872109519952,250774420616603928522797607872109519920,223708679473541556236820248003416474896,223662314128442826236727464694085633288,270713223225402610530331559168286966976,250774420616603928522730053877698970720,218308692093114828422426482148320797720,269467376215498306672378871436905613056,248282500796532154545881911086124172928,270708640668482785480031838670041187712,270708640668482785480031838670041187648,270708640668482785480031838670041187616,269456385684794327646766733914471728320,270702536930842686279843334849032946848,270708640668482785480031838670041187424,269467376215498306672378871436905621248,248282499608109716831916847182964926080,267899951601328101156959377988367754816,250774802100206434098137603046497920544,265075385210405557982918700077245343104,248276681091854668982262816209608975648,269456385684794327646766733914471736512,250774802100206434098137603046497920160,250774802100206434098137603046497920144,250774802100206434098137603046497920048,269467376215498306672378871436905629440,248282437661590150991487891230788765312,267899951601328101156959377988367763008,267899951601328101156959377988367762976,267899951448133021295393568969601140232,270702536930842686279843334849032963456,269456385684794327646766733914471744704,270702536930842686279843334849032963232,270702536930842686279843334849032963208,270702536930842686279843334849032963168,270702536930842686279843334849032963144,248260779851085251415462158950881641520,269467376215498306672378871436905637632,269467376215498306672378871436905637504,269467357200739303248937848986357556800,248281829189302041441375172813250192928,248281772145025031171052105461605950992,267899951596685826009639201957496055304,269462508437193430271477124096596993408,269462489422434426848036101646048912704,269456385684794327646766733914471752896,270702536856566283921639654444516598944,270702536856566283921639654444516598928,270702536856566283921639654444516598920,270702536856566283921639654444516598880,270702536856566283921639654444516598864,270702536856566283921639654444516598856,248262301031805525567445116100371375152,250774131681398758707595928676783186984,270702536856566283921639654444516598808,269467376215498306672378871436905645824,269467376215498306672378871436905645696,248281767080302845444740055780563977760,248281767080302845444740055780563977744,267899951591753408665611514924694865412,269462508437193430271477124096597001600,269456385684794327646766733914471761088,250774069572399562710960811644096971936,248262295967083339841133066419329401904,250774069572399562710960811644096971812,250774069572399562710960811644096971800,250774069572399562710960811644096971796,269467376215498306672378871436905654016,269467376215498306672378871436905653888,269467376215498306672378871436905653792,269467376062303226810813062418139031048,269467375903867453521217835927021135362,269467376215498306672378871436905653440,269467376215498306672378871436905653408,269467376062303226810813062418139030664,269467375903867453521217835927021134978,248260651908821622761281865224318460976,248260651908821622761281865224318460968,248260651280282955256341937856956965922,270713527293844475607433249345657218060,270713527293844475607433249345657218058]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop6x0H : Skips 6 (drop6x0.map wordOf) := rejects (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover6 : expand 5 (words 36 74) = weave 478 (drop6x0.map wordOf) (words 110 284) := by
  exact eq_of_beq (by decide +kernel)

lemma reach6 : Reach 6 (words 110 284) := next_cover reach5 drop6x0H cover6

def drop7x0 := entries [270708051210953679354436784488969011648,270708048759832401569383840188703048080,270713526273124227591422854473897091248,270713508446787661880933586010349912416,270708659683241788904549502906507616704,270703486480370420014554556335209210272,270708659683241788904549502906507624896,270708659683241788904549502906507624864,270708659530046709042983693887741002120,270708659683241788904549502906507624800,270708659530046709042983693887741002056,270708051210953679354301676500147937728,270708048759832401569248732199881974160,270708046224860028935725108341995643268,270697020273886818329430109470963179872,270713524778311630154326172533204623640,270713524778311630154326172533204623636,270713526273124227591422854473897205936,270713222036980172816366495265127932320,270713527387270262948265101883109056912,270713527387270262948265101883109056848,270713527387270262948265101883109056792,270713524778311630154326172533204763024,270713524778311630154326172533204762904,270713524778311630154326172533204762900,270708659683241788904549502906507829696,270708659683241788904549502906507837888,270708659683241788904549502906507837856,270708659530046709042983693887741215112,269467357200739303250086266891337326944,269462508437193430272621319876926144960,269462505986072152487568375576660181392,269462489422434426849180297426378097088,269462489422434426849180297426378105280,269462489422434426849180297426378105184,269462489348158024492057480932430651728,269462489422434426849180297426378113472,269462489422434426849180297426378113440,269462489269239346987614488407611490696,269462489422434426849180297426378113376,269462489269239346987614488407611490632,202690280720771649695381628472322696064,202357975073965428636612281965821051656,250764116994068948445689345356718162624,269467333283737744256539355840257475120,269467333283737744256539355840257475112,269467333283737744256539355840257475108,269467333283737744256539355840257483360,269467333283737744256535133715606823472,269467333283737744256539355840257483304,269467333283737744256539355840257483288,270713508446787661882010227796268581472,269467333283737744256535133715606831664,270708659683241788627848341800864784832,270635641820246200749776319338666860960,270635641820246200749776319338666860848,270708659683241788627848341800864793024,270708659683241788627848341800864792992,270708659530046708766282532782098170248,270635600076908076046753449740198035760,270635600076908076046753449740198035752,180010331845643323334317134045173342656,270713508446787661880933586010350379360,179927255175134928606524983697449779616,177185722522960222447208261428358521136,270708659683241788626767477890295931328,270708657232120510841714533590029967760,270635641820246200749776319338666934448,270708640668482785203326455439747875264,270708640668482785203326455439747883456,270708640668482785203326455439747883360,270708640594206382846203638945800429904,270708640668482785203326455439747891648,270708640668482785203326455439747891616,270708640515287705341760646420981268872,270708640668482785203326455439747891552,270708640515287705341760646420981268808,270635641820246200749776319338666983728,270635642934392236106618566747878818192,270635642934392236106618566747878818128,270635642934392236106618566747878818072,270635640325433603312679637397974524304,270635640325433603312679637397974524184,270635640325433603312679637397974524180,270713526273124227590409544557739369008,270713526273124227590409544557739369000,270635621617064759609997398931288883808,270635621394235552538628949449446523472,270713526273124227590409544557739377200,270635620354365919538909518534182183504,270635620047975759815777900496648938056,270635578527466842184123480380022473240,270635643008668638461368549188155499200,270635643008668638461368549188155499168,270635642855473558599802740169388876424,270635641820246200747403485284996252320,270635641671693396033157852297101345424,270635641592774718528714859772282176136,270713484529786102887386674959270576736,270713484529786102887382452834619916848,270713484529786102887386674959270576680,270713484529786102887386674959270576664,270635639290206245457907548459911127688,270635638978593526194040732387647201924,270713508446787661882010227796268851808,270635563231170231764143458657718805064,270635639275699135622531998363437015620,270713484529786102887382452834619925040,270635563156893829407020642163771351592,270635562919557512500276642585454879244,270635556977445323930451323069658612236,270635556507360563602400841631035605514,270713526273124227591414410224596476320,179971757658777996578722570612325802384,270713526273124227591422854473897795888,270713484529786102888391540626127651120,270713484218753668017939746557722689832,157642263047689153125298052238858084800,179927255175134928606524983697450041760,177185722522960222447208261428358783280,180413748972659964984626957752286699968,180413100019732570802579250133385994640,270635641820246200749776319338667180208,269467357200739302973385105785694593376,270635337584102145974719960129897906592,269467357200739302973385105785694609760,269467357200739302973385105785694609736,270635640325433603312679637397974712720,269466689307329307725019192210193285472,270635640325433603312679637397974712600,270635640325433603312679637397974712596,269462508437193429997001022681852330432,269462505986072152211948078381586366864,270713526273124227591422854473897926832,140274030055890154707863542017616970176,269462508437193429997001022681852355008,250774802100206434705515566791820779936,269462508437193429997001022681852363200,269462508437193429997001022681852363168,269462508362917027639878206187904909712,140263645620629410081135156212046446944,269462508437193429997001022681852371392,269462508437193429997001022681852371360,269462508283998350135435213663085748616,269462508437193429997001022681852371296,269462508283998350135435213663085748552,269462508437193429996865914693031264704,269462507248770992282900850789872009632,270713527387270262948265101883109769616,269462504718731036993404913964786876808,270713527387270262948265101883109769552,270713527387270262948265101883109769496,269462508437193429996865914693031272896,270713524778311630154326172533205475728,269462503451099779578289346534878978436,270713524778311630154326172533205475608,270713524778311630154326172533205475604,157330379405247683795688938859772231904,157729255570129815367975763496327209408,250697221883472462638925390865359471008,250697221883472462638925390865359470896]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7x0H : Skips 7 (drop7x0.map wordOf) := rejects (by decide +kernel)

def drop7x1 := entries [250697180140134337935902521266890645808,250697180140134337935902521266890645800,180010331845643323334317134045173825984,179927255175134928606524983697450262944,178598027258578175247885514230713876832,177185722522960222447208261428359012656,269462508437193429995920158771283599808,269462505986072152210867214471017636240,269462489422434426572479136320735543744,250696917647328407863869031656590279072,269462489422434426572479136320735551936,269462489422434426572479136320735551840,269462489348158024215356319826788098384,269462489422434426572479136320735560128,269462489422434426572479136320735560096,269462489269239346710913327301968937352,269462489422434426572479136320735560032,269462489269239346710913327301968937288,250696917647328407863869031656590311840,135132379800242570557139718658649416032,250696918761474443220711279065802146192,250696916152515810426772349715897852304,269462508437193429995920158771283730880,269462505986072152210867214471017767312,137703196609109293650743361269261140416,269462489422434426572479136320735683008,269462489422434426572479136320735691200,269462489422434426572479136320735691104,269462489348158024215356319826788237648,269462489422434426572479136320735699392,269462489422434426572479136320735699360,269462489269239346710913327301969076616,269462489422434426572479136320735699296,269462489269239346710913327301969076552,199865673923486228986117025698496455264,198453369187868276185439772896141591088,161536181455446214108249156074768261824,161525796945909067124397953775250268816,201277978510551377072548645512956461760,201111825095258185259841528323561874064,135133653789095799927688222845371023968,199782597178701431901202058856825496144,197041064442965773090122168032043352600,202524128568177297989430900728810079008,157817845332326770197213185698879931072,198453369187868276185439772896141689392,269462507248770992281959316992775349024,202607205238685692717223051076533683008,137718095861210909774159528272528081600,202441051823392500904515933887139095312,137717130862191490738514931697559224928,137716797806803321399738218842767442512,116444635433737563728827711665270383200,199865673923486228986117025698496619104,199782597178701431901202058856825602640,198453369187868276185439772896141763120,197041064442965773090122168032043467288,202690280720771649731050137521098072960,161380412549690164852309771483420566208,202357975073965428672280791014596428552,157813586026310003051276533071733875392,161364835896799052339435770465357161120,161354451308343227851141575641019998856,201194901840042982344756495165233070752,201028748345831113027606385451019313800,270713508446787661882010227796269638240,112536777870655750402606545019798340144,198370292438441203953204630023599088168,195628759697482985601389541164086264332,270635643008668638463804715111587087040,270635640557547360678751770811321123472,180501977454435854768476509145124938176,270713526273124227591422854473898631584,180501328501508460586428801526224232848,270713526273124227591422854473898631472,141689926055562074396718277179346371264,141689277176911082571793386054393119328,270635338772524583688748355902817821376,270635643008668638463804715111587120000,270635643008668638463804715111587119936,270635643008668638463804715111587119904,270635642934392236106681898617639666448,141675947830849682739636648220188607072,141673375861865262647869912301718340176,270635643008668638463804715111587128192,270635643008668638463804715111587128128,270635643008668638463804715111587128096,270635642855473558602238906092820505352,270635643008668638463804715111587127904,270635642855473558602238906092820505160,270713222036980172816366495265129382448,141591921610813554553758439248220283488,270635643008668638463669607122766046080,270635643008668638463669607122766046016,270635641820246200749704543219606790944,270713527387270262948265101883110499088,270635639290206245460208606394521658120,141337499158828790985649345820421956192,270713527387270262948265101883110498896,270713527387270262948265101883110498840,270635643008668638463669607122766054272,270635643008668638463669607122766054208,270713524778311630154326172533206205200,270635638022574988045093038964613759748,270713524778311630154326172533206204952,270713524778311630154326172533206204948,250775088510013923771163521447612572256,270635643008668638463804715111587185344,270635643008668638463804715111587193536,270635643008668638463804715111587193504,270635642855473558602238906092820570760,250775088510013923771163521447612588640,250775088510013923771163521447612588616,161697387393854805067869763554454758048,270635643008668638463804715111587218240,270635643008668638463804715111587218208,270635643008668638463804715111587226432,270635643008668638463804715111587226400,270635642934392236106681898617639772944,270635643008668638463804715111587234688,270635643008668638463804715111587234624,270635643008668638463804715111587234592,270635642934392236106681898617639781136,270635643008668638463804715111587234496,270635643008668638463804715111587234464,270635642934392236106681898617639781008,270635643008668638463804715111587242880,270635643008668638463804715111587242816,270635643008668638463804715111587242784,270635642855473558602238906092820620040,270635643008668638463804715111587242688,270635643008668638463804715111587242656,270635642855473558602238906092820619912,270635643008668638463804715111587242592,270635642855473558602238906092820619848,180496805439986923050731145298725831360,120422278202231582944521701808404964000,250775088510013923771163521447612654176,250775088510013923771163521447612654160,120421304735702290492888732133080179248,250775088510013923771163521447612662368,250775088510013923771163521447612662352,250775088510013923771163521447612662344,270635643008668638463804715111587275648,250775088510013923771163521447612670784,270635643008668638463804715111587275552,270635643008668638463804715111587275536,250775088510013923771163521447612670560,250775088510013923771163521447612670544,270635643008668638463804715111587283840,270635643008668638463804715111587283776,270635643008668638463804715111587283744,270635643008668638463804715111587283728,270635643008668638463804715111587283648,120418684412779935914168458654817747616,120416761545275714718695063343143092832,120416112518071918179524539230294934064,270635643008668638463804715111587292032,270635643008668638463804715111587291968,270635643008668638463804715111587291936,270635643008668638463804715111587291920]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7x1H : Skips 7 (drop7x1.map wordOf) := rejects (by decide +kernel)

def drop7x2 := entries [270635643004026363316484539080715576072,270635643008668638463804715111587291840,270635643008668638463804715111587291808,250697204057135896929512764187731337824,270635643008668638463804715111587300224,250775088510013923771163521447612695360,270635643008668638463804715111587300128,270635643008668638463804715111587300112,270635643004026363316484539080715584264,270635643008668638463804715111587300032,270635643008668638463804715111587300000,270635643008668638463804715111587299984,270635643004026363316484539080715584136,250775088510013923771163521447612695136,250775088510013923771163521447612695120,250775088510013923771163521447612695112,120403107611336014259830246958567047728,120400211114822870456517720891057553960,270635643008668638463804715111587308416,250775088510013923771163521447612703552,270635643008668638463804715111587308320,270635643008668638463804715111587308304,270635642999093945972456852047914394372,270635643008668638463804715111587308224,270635643008668638463804715111587308192,270635643008668638463804715111587308176,270635642999093945972456852047914394244,250775088510013923771163521447612703328,250775088510013923771163521447612703312,250775088510013923771163521447612703300,270635643008668638463804715111587308080,270635642999093945972456852047914394148,180496805439986923345878769003102012096,180496805439986923345878769003102020288,250775088510013923771163521447612727904,250775088510013923771163521447612727888,120334658192743807728290249682849456800,250775088510013923771163521447612752480,250775088510013923771163521447612752464,250775088510013923771163521447612752456,120319081391299886073952037986598756912,250775088510013923771163521447612760672,250775088510013923771163521447612760656,250775088510013923771163521447612760644,270635643008668638463669607122766259008,270635643008668638463669607122766258976,270635642934392236106546790628818805520,222509625482976204397146927323056562784,270635643008668638463669607122766267264,250775088510013923771163521447612777280,270635643008668638463669607122766267168,270635642855473558602103798103999644424,250775088510013923771163521447612777056,250775088510013923771163521447612777032,270635643008668638463669607122766275392,270635643008668638463669607122766275360,270713527387270262948265101883110728464,270635642855473558602103798103999652616,270713527387270262948265101883110728272,222421356446284632641744951084652831280,270713527387270262948265101883110728216,270635643008668638463669607122766283648,250775088510013923771095967453202236224,270635643008668638463669607122766283552,270635642934392236106546790628818830096,270635643008668638463669607122766283456,120246389304605040687133906432340673184,250775088510013923771095967453202236000,250775088510013923771095967453202235984,270635643008668638463669607122766291840,250775088435737521413973150959254790976,270635643008668638463669607122766291744,250775088435737521413973150959254790928,270635642855473558602103798103999669000,270635643008668638463669607122766291648,250775088435737521413973150959254790752,250775088435737521413973150959254790736,250775088435737521413973150959254790728,250775088435737521413973150959254790680,270635643008668638463669607122766300032,270635643008668638463669607122766299968,270635643008668638463669607122766299936,270635642934392236106546790628818846480,270635642855473558602103798103999677192,270635643008668638463669607122766299840,120236004720791491346159887638875243168,120236004720791491346159887638875243056,270635643008668638463669607122766308224,270635643008668638463669607122766308160,270635643008668638463669607122766308128,270635642934392236106546790628818854672,270635642776264738900953294577251033860,270635643008668638463669607122766308032,270635643008668638463669607122766316416,250775088510013923771163521447612826432,270635643008668638463669607122766316320,270635642934392236106546790628818862864,270713527456904390158067742346186507016,270635642776264738900953294577251042052,270635643008668638463669607122766316224,270635643008668638463669607122766316192,270635642934392236106546790628818862736,270713527456904390158067742346186506888,270635642776264738900953294577251041924,250775088510013923771163521447612826208,250775088510013923771163521447612826192,270713527456904390158067742346186506824,250775088510013923771163521447612826180,119981582180603499978967449624514314800,270713527456904390158067742346186506792,270713527456904390158067742346186506764,270635643008668638463669607122766324608,250775088510013923771163521447612834624,270635643008668638463669607122766324512,270713527293844475608446559261817496328,270635642697037785312508571612881806082,270635643008668638463669607122766324416,270635643008668638463669607122766324384,270713527293844475608446559261817496200,270635642697037785312508571612881805954,250775088510013923771163521447612834400,270713527293844475608446559261817496136,250775088510013923771163521447612834370,270713527293844475608446559261817496076,270713527293844475608446559261817496074,270635643008668638463804715111587447680,270635643008668638463804715111587447616,270635641820246200749839651208428192544,270635643008668638463804715111587447568,270635643008668638463804715111587455872,270635643008668638463804715111587455808,270635643008668638463804715111587455760,270635643004026363316484539080715739912,270635643008668638463804715111587455680,270635643008668638463804715111587464064,270635643008668638463804715111587464000,270635643008668638463804715111587463952,270635643008668638463804715111587463872,270635643008668638463804715111587463824,135220969562439525091229517156826432096,270635643008668638463804715111587472256,270635643008668638463804715111587472192,270635641820246200749839651208428217120,270635643008668638463804715111587472144,270635643004026363316484539080715756296,270635643008668638463804715111587472064,270635641820246200749839651208428216992,270635643008668638463804715111587472016,270635643004026363316484539080715756168,270635643008668638463804715111587471968,270635643008668638463804715111587480448,270635643008668638463804715111587480384,270635643008668638463804715111587480336,270635642999093945972456852047914566404,270635643008668638463804715111587480256,270635643008668638463804715111587480208,270635642999093945972456852047914566276,270635643008668638463804715111587480160,270635643008668638463804715111587480144,270635642999093945972456852047914566212,180497775192696097597719522289897939840,270635643008668638463804715111587496832]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7x2H : Skips 7 (drop7x2.map wordOf) := rejects (by decide +kernel)

def drop7x3 := entries [250774420616603928522797607872111559360,250774420616603928522797607872111559264,250774420616603928522797607872111559248,250774420616603928522797607872111559240,250774420616603928522797607872111559216,250774420616603928522797607872111559208,270635643008668638463804715111587505024,270635643008668638463804715111587504960,99156227514380976704248195789554967312,270635338772524583688748355902818214592,99154630274624689135202309943516193424,250696536163725901681146850612230218336,99154305835299193222739864381039567440,99153332285208948119343726150023897624,270635643008668638463804715111587513216,270635643008668638463804715111587513152,270635643008668638463804715111587513104,270635338772524583688748355902818222784,270635338772524583688748355902818222736,250696536163725901681146850612230226528,250696536163725901681146850612230226512,270635643008668638463804715111587521408,270635643008668638463804715111587521344,270635643008668638463804715111587521296,270635643008668638463804715111587521288,270635643008378496267097204109658039044,250774420616603928522797607872111583840,250774420616603928522797607872111583824,250774420616603928522797607872111583816,250774420616603928522797607872111583812,99130267382537795485383493635202097688,99127046366910051675042996474608362004,270635643008668638463804715111587529600,270635643008668638463804715111587529536,270635643008668638463804715111587529488,270635643008668638463804715111587529480,270635643008070220183095473670107972354,250774420616603928522797607872111592032,250774420616603928522797607872111592016,250774420616603928522797607872111592008,250774420616603928522797607872111592002,270635643008668638463804715111587529240,270635643008070220183095473670107972114,180497775192696097892867145994274104192,250774420616603928522730053877701042784,250774420616603928522730053877701042768,180497775192696097892867145994274112384,180497775192696097892867145994274120576,270635643008668638463669607122766447488,270713222036980172816366495265129808576,270713222036980172816366495265129808544,270713222036980172816366495265129808528,250774420616603928522797607872111624800,250774420616603928522797607872111624784,270713222036980172816366495265129808432,270635643008668638463669607122766455680,250696536163725901681011742623409168992,270635643008668638463669607122766463872,250774420616603928522797607872111641280,250774420616603928522797607872111641184,250774420616603928522797607872111641168,250774420616603928522797607872111641156,250774420616603928522797607872111641136,250774420616603928522797607872111641124,270635643008668638463669607122766472064,270635643008668638463669607122766472000,99067010265136913918970857817960686352,270713223225402610530331559168289088192,270713223225402610530331559168289088144,270713223225402610530331559168289088136,250696536163725901681011742623409185376,218698480623729513756059997190801400400,218698480391615756390051195647215608344,270635643008668638463669607122766480256,270635643008668638463669607122766480192,270713223220760335383011383137417380544,270713223220760335383011383137417380496,270713223220760335383011383137417380488,270713223220760335383011383137417380484,250696536163725901681011742623409193568,270713223220760335383011383137417380424,270713223220760335383011383137417380364,270635643008668638463669607122766488448,270635643008668638463669607122766488384,270635641820246200749704543219607233312,99061818047506541605606664915175432976,250774420616603928522730053877701108416,270635337584102145974648184010837942944,218693286029254266014765676481697637008,250774420616603928522730053877701108320,250774420616603928522730053877701108304,250774420616603928522730053877701108296,250774420616603928522730053877701108272,250774420616603928522730053877701108264,270635643008668638463669607122766496640,270635643008668638463669607122766496576,270635641820246200749704543219607241504,250774420611961653375409877846829400768,270635337584102145974648184010837951136,250774420611961653375409877846829400672,250774420611961653375409877846829400656,250774420611961653375409877846829400648,250774420611961653375409877846829400644,250774420611961653375409877846829400624,250774420611961653375409877846829400616,250774420611961653375409877846829400612,250774420611961653375409877846829400588,270635643008668638463669607122766504832,270635643008668638463669607122766504768,99046241162501667299505284663233848080,270635338772524583688613247913997214400,218677709144249391708664296229756052112,250696536163725901681011742623409218144,99046241162501667299505284663233847832,270635643008668638463669607122766513024,270635643008668638463669607122766512960,270635338772524583688613247913997222592,250696536163725901681011742623409226336,270635643008668638463669607122766521216,270635643008668638463669607122766521152,270635643008668638463669607122766521104,270635643004026363316349431091894805256,270713527461256523108680407375128945412,270635642994143394740999837588671816450,250774420616603928522797607872111698528,250774420616603928522797607872111698512,250774420616603928522797607872111698504,270713527461256523108680407375128945220,250774420616603928522797607872111698498,98625665201507782382163020422818161176,270713527461256523108680407375128945172,270713527461256523108680407375128945158,270635643008668638463669607122766529408,270635643008668638463669607122766529344,270635643008668638463669607122766529296,270713527451065278449329083432355889924,270635642989191710141722042403398746881,250774420616603928522797607872111706720,250774420616603928522797607872111706704,270713527451065278449329083432355889732,250774420616603928522797607872111706689,270713527451065278449329083432355889670,270713527451065278449329083432355889669,270697650137778806454419701147609474208,270708640668482785480027616545392706944,270708640668482785480027616545392706880,229570113302358714745951696986496189728,269456385684794327645614093884843771072,250774803288628871812102666949659346080,250774803288628871812102666949659346064,229570074084418270185104588182240773216,229570033529502583196046782486931194928,229568512348782309320764986443084751920,229568392007083665339841738155595031592,265075385210405557982846923958186313088,248276681091854668981110176179981026592,229564921010451940075464687589763482896,269456385684794327645614093884843787456,250774802100206434098137603046500107424,250774802100206434098137603046500107408,250774802100206434098137603046500107400]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7x3H : Skips 7 (drop7x3.map wordOf) := rejects (by decide +kernel)

def drop7x4 := entries [229564881792511495514617578785508066384,250774802100206434098137603046500107312,250774802100206434098137603046500107304,229564820950853414736390518180800267288,269456385684794327645614093884843795648,269451498891730447822212857891084215392,269451498817454045465090041397136761936,269456385684794327645614093884843803840,250774802100206434098133380921849463968,229564578744789878453526283479898047632,229564558541608437316120197126190711888,229564538264150593821591294278535922736,229564497699950356537893136521482912792,229574029154290982260837257896241587296,229573929103977007216403440549021803600,250774802100206434098137603046500131888,229573704640689083991251995839817516112,229573584303632715157648923583199511624,229563889311223199639543586659635233840,229563848747022962355845428902582223896,229562995533989086086052362928184566808,229562854909319896873157502756379894804,269462489422434426847824995413518140736,269462489422434426847824995413518140704,269462489269239346986259186394751517960,269462489422434426847824995413518140608,269462489422434426847824995413518140576,269462489269239346986259186394751517832,269462489422434426847824995413518140512,269462489269239346986259186394751517768,248260779851085251414309518921253733424,229584412401129289173600579798652904736,229584313613514154200254642848539829520,229584293331414035558405563970013324552,269456385684794327645614093884843844800,270702536930842686279839112724384539808,270702536856566283922716296230437086352,270702536930842686279839112724384539784,229569750833515211986607206522923476064,248260779851085251414309518921253741616,229569689996499406355700321949087392808,229583763369283217487109879654933038344,229583624012245285689330586913036272900,269456385684794327645614093884843852992,270702536930842686279839112724384548000,270702536930842686279839112724384547976,270702536930552544083131601722455065732,270702536930842686279839112724384547936,229559366245059387498313011698586321992,248260779851085251414309518921253749808,229559345967601544003784108850931532840,229559285120720903684821850211493053452,229568187830538135903859548355789038632,229568047206159088887672199185913848868,229558352214329857762981884266208535576,229558311649549336085868704505296561164,229557478718615578457924717409425409036,229557317811501726744590609044302971914,269462508437193430271266017864066262304,269462508437193430271266017864066262288,269462508432551155123945841833194546440,269462508437193430271266017864066262208,269462508437193430271266017864066262176,270702536856566283921635432319868200080,270702536856566283921635432319868200072,269462489422434426847824995413518181472,248262301031805525566292476070743499824,250774131681398758707595928676785447976,250774131681398758707595928676785447960,269462508362917027914143201370118817040,269462508353632477619502849308375385352,269462508362917027914143201370118816960,270702536856566283921635432319868208288,269462508362917027914143201370118816912,270702536856566283921635432319868208264,269462489348158024490702178919570736208,248262301031805525566292476070743508016,248262300646496688338434983156796884008,250763464253045033165154675915205116952,269462508283998350409700208845299655944,269462508269491240574324658748825543940,269462508283998350409700208845299655872,269462508283998350409700208845299655840,270702536856566283921635432319868216464,269462508283998350409700208845299655816,270702536856276141724927921317938734212,269462489269239346986259186394751575136,270702536856566283921635432319868216400,269462489269239346986259186394751575112,248262301031805525566292476070743516208,229559345967601544003784108850931573800,229559325685501425361935029972405068824,229559285120720903684821850211493094412,229557478718615578457924717409425441804,229557317811501726744590609044303004682,269462508437193430271266017864066295072,269462508437193430271266017864066295056,269462508427618737779918154800393381124,269462508437193430271266017864066294976,269462508437193430271266017864066294944,269462508437193430271266017864066294928,269462508427618737779918154800393380996,269462508437193430271266017864066294832,269462508427618737779918154800393380900,250774069572399562710960811644099257368,250774069572399562710960811644099257364,269462508362917027914143201370118849808,269462508353632477619502849308375418120,269462508348700060275475162275574220036,269462508362917027914143201370118849728,269462508362917027914143201370118849696,269462508362917027914143201370118849680,269462508353632477619502849308375417992,269462508348700060275475162275574219908,269462508362917027914143201370118849584,248262276952324336416539403939153478696,248262295497052981173529720912346121252,269462508353632477619502849308375417880,269462508348700060275475162275574219796,248255260481880128367468015978166649868,269462508204789530708549705318551037188,269462508185313735754558029314034541826,269462508204789530708549705318551037120,269462508204789530708549705318551037088,269462508200147255561229529287679321232,269462508204789530708549705318551037060,269462508185313735754558029314034541698,269462508204789530708549705318551036976,269462508204789530708549705318551036964,269462508203882836343838733437521404962,248255260506252072890100958581268456472,269462508200147255561229529287679321108,269462508185313735754558029314034541574,269456385610517925289432811187993625744,269456385601233374994792459126250194056,269456385596300957650764772093448995972,270713508446787661882010227796270433376,269456385610517925289432811187993625680,269456385601233374994792459126250193992,269456385596300957650764772093448995908,269456385610517925289432811187993625648,248262276952324336416539403939153495080,250774069572399562710956589519448622116,269456385601233374994792459126250193944,269456385596300957650764772093448995860,250774069572399562710960811644099281932,229578746029276673338297426925205898246,269456385452390428083839315136425813124,269456385432914633129847639131909317762,270713508446787661882010227796270441568,270713508446787661882010227796270441552,269456385452390428083839315136425813060,269456385432914633129847639131909317698,269456385452390428083839315136425813040,269456385452390428083839315136425813028,269456385451483733719128343255396181026,250774069572399562710956589519448630296,269456385447748152936519139105554097172,269456385432914633129847639131909317638,229551961903205803055208633015425106950,229551780713680156512156049187672228869,269467375879438840599781369789849609219]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop7x4H : Skips 7 (drop7x4.map wordOf) := rejects (by decide +kernel)

def d7B0 := (drop7x0.map wordOf) ++ (drop7x1.map wordOf)

lemma d7B0H : Skips 7 d7B0 := Skips.append drop7x0H drop7x1H

def d7B1 := (drop7x2.map wordOf) ++ (drop7x3.map wordOf)

lemma d7B1H : Skips 7 d7B1 := Skips.append drop7x2H drop7x3H

def d7B2 := (d7B0) ++ (d7B1)

lemma d7B2H : Skips 7 d7B2 := Skips.append d7B0H d7B1H

def d7B3 := (d7B2) ++ (drop7x4.map wordOf)

lemma d7B3H : Skips 7 d7B3 := Skips.append d7B2H drop7x4H

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover7 : expand 6 (words 110 284) = weave 2004 (d7B3) (words 394 1196) := by
  exact eq_of_beq (by decide +kernel)

lemma reach7 : Reach 7 (words 394 1196) := next_cover reach6 d7B3H cover7

def drop8x0 := entries [270713223225402610530398849279909282016,270708051136677276997313440229442568400,270708659608965386547426686412562481304,270713223225402610530398849279909290208,270713223225402610530398849279909290192,270713223215827918039050986216236376260,270708048527718644203374510879538274456,270708048508279117023971273750262964372,270702457306539359717219882480654483680,270713526273124227591422854473899442352,270702437029081516222690979632999702736,270701767715135325894351200610753331352,270713223225402610530331295285498781920,270713223072207530668765486266732159176,270708659608965386547426686412562546776,270713222036980172816366231382339551456,270708640594206383122904800051445563600,270713222036980172816366231382339559648,270713222036980172816366231382339559600,270713222032337897669046055351467843752,270713222036980172816366231382339567840,270713222036980172816366231382339567824,270713222027405480325018368318666653892,270713222036980172816366231382339567792,270713222027405480325018368318666653860,270691503468378145388187517841204011184,270708659678599513757229326875638333640,270708659678599513757229326875638333608,270708659678599513757229326875638333580,270708659515539599207608143791269322952,270708659515539599207608143791269322892,270708659515539599207608143791269322890,270708659608965386547278384284208185680,270708659599680836252638032222464753992,270708659594748418908610345189663555908,270713524778311630154326172533207056688,270713524778311630154325908650416390424,270713524778311630154326172533207056660,270713524778311630154326172533207056652,270708659450837889341684888232640373060,270708659431362094387693212228123877698,270713526273124227591490144585519456560,270708654697148138485824632620003352868,270708659449931194976973916351610741026,270713524778311630154325908650416398616,270708654692505863338504456589131637012,270708654677672343531832956615486857478,270708654306290331746218874145749598470,270708654276910034225715719055835660549,270713527387270262948328433752871354456,270713508372511259524887411302323290320,270713527456904390158131074215947141320,270713527456904390158131074215947141288,270713527456904390158131074215947141260,270713527293844475608509891131578130632,270713527293844475608509891131578130572,270713527293844475608509891131578130570,270713223225402610530398849279909626080,270713223225402610530398849279909634272,270713223225402610530398849279909634256,270713223215827918039050986216236720324,270713526273124227591422854473899802800,270713223225402610530331295285499150560,270713223072207530668765486266732527816,270713222036980172816366231382339928288,270713222036980172816366231382339936480,270713222036980172816366231382339936432,270713222032337897669046055351468220584,270713222036980172816366231382339944672,270713222036980172816366231382339944656,270713222027405480325018368318667030724,270713222036980172816366231382339944624,270713222027405480325018368318667030692,270713527387270262948265101883111874960,270713527387270262948265101883111874840,179916144613764735670982888799285789088,270713527387270262948265101883111891280,270713527387270262948265101883111891224,270713527387270262948265101883111891220,270713527387270262948265101883111907608,270713527387270262948265101883111907604,270713527387270262948265101883111915800,179999201081091689261368952793302081984,270713524778311630154326172533207646488,270713524778311630154326172533207646484,270713524778311630154326172533207646482,270713524778311630154326172533207662896,270713524778311630154325908650416996632,270713524778311630154326172533207662868,270713524778311630154326172533207662860,270713526273124227591490144585520062768,270713524778311630154325908650417004824,157330379405247683667791547293614563552,157289187198028470496220333914885808336,270713527387270262948327905987290562768,270713527387270262948328433752871895192,270713524778311630154388976637386268824,270713524758872102974985739508110958740,134879233936785108842295727458006991072,157320339612493871128757519984172638432,157237262867709074043842553142501621968,270708659608965386547426686412563390552,270708640594206383123985663962015326416,270708659678599513757229326875639177416,270708659678599513757229326875639177384,270708659678599513757229326875639177356,270708659515539599207608143791270166728,270708659515539599207608143791270166668,270708659515539599207608143791270166666,250774803288628872419547920806602399968,250774803135433792557982111787835777224,270713527387270262948328433752872132696,250774803288628872419547920806602432736,269467357126462900892959228272742326480,250774803288628872419547920806602440928,250774803288628872419547920806602440912,250774803283986597272227744775730725064,250774803288628872419547920806602449120,250774803288628872419547920806602449104,250774803279054179928200057742929535172,250774803288628872419547920806602449072,250774803279054179928200057742929535140,250774803288628872419539476557301137632,250774803135433792557973667538534514888,112360242471223086712262906978951610544,250774803288628872419539476557301145824,250774803214352470062416660063353692368,270713527456904390158131074215947919560,250774803056224972856823164011785871556,270713527456904390158131074215947919528,270713527456904390158131074215947919500,250774803288628872419539476557301154016,270713527293844475608509891131578908872,250774802976998019268378441047416635586,270713527293844475608509891131578908812,270713527293844475608509891131578908810,250774803288628872419547920806602514656,269462508362917027915498503382981845200,269462508362917027915498503382981845144,250774803288628872419547920806602522848,250774803288628872419547920806602522832,250774803279054179928200057742929608900,269462505753958395121559574033077551256,269462505753958395121559574033077551252,269462489348158024492057480932433887440,269462489348158024492057480932433920208,269462489417792151701860121395509690568,269462489254732237152238938311140679880,250774803288628872419547920806602744032,250774803288628872419547920806602752224,250774803288628872419547920806602752208,250774803279054179928200057742929838276,179828942854698633432575294366758281616,175924239364766508536799459347488424240,179828939057317562924671301113694806416,134972693854131810501297926189666181472,270713526273124227591490144585520963888,89773750978759226538648362995627524376,269467333283737744256535133715610435760,270708659683241788904553461148371657152,270708659683241788904553461148371657120,270708659608965386547430644654424203664,270708659683241788904553461148371657096,270708659683241788904553461148371665344,270708659683241788904553461148371665312,270708659683241788904553461148371665288,270708659682951646707845950146442183044,270708659683241788904553461148371665248,270708659683241788904553461148371673536,270708659683241788904553461148371673504,270708659683241788904553461148371673480,270708659683241788904553461148371673440,270708659683241788904553461148371673416,229568512348782310537010796169832194352,229568512348782310537010796169832194344,270708659683241788904553461148371681728,270708659683241788904553461148371681696,270708659608965386547430644654424228240,270708659683241788904553461148371681672,270708659682951646707845950146442199428,270708659683241788904553461148371681632,270708659608965386547430644654424228176,270708659683241788904553461148371681608,270708659682951646707845950146442199364,270708659683241788904553461148371681584,270708659683241788904553461148371689920,270708659683241788904553461148371689888,270708659683241788904553461148371689864,270708659682643370623844219706892132738,270708659683241788904553461148371689824,270708659683241788904553461148371689800,270708659682643370623844219706892132674,270708659683241788904553461148371689776,270708659683241788904553461148371689768,270708659682643370623844219706892132642]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x0H : Skips 8 (drop8x0.map wordOf) := rejects (by decide +kernel)

def drop8x1 := entries [250764116994068948445684859349280538848,270713527461256523108743739244890865860,269467333283737744256539355840261177520,270713527461256523108743739244890865828,270713527461256523108743739244890865798,270708659683241788904553461148371706304,269467333283737744256539355840261185888,269462465505432867855637344617161875760,269467333283737744256539355840261185832,269467333283737744256539355840261185828,269467333283737744256539355840261185816,269467333283737744256539355840261185812,270708659683241788904553461148371714496,270708659683241788904553461148371714464,270708640668482785481112438697823633760,269462465505432867855637344617161883952,270708659683241788904553461148371722688,270708659683241788904553461148371722656,270708659683241788904553461148371722632,270708640668482785481112438697823641952,270708640668482785481112438697823641928,269462465505432867855637344617161892144,269462465505432867855637344617161892136,270708659683241788904553461148371730880,270708659683241788904553461148371730848,270708659683241788904553461148371730824,270708659683241788904553461148371730820,270708659683223655017259241710751138178,270708659683241788904553461148371730736,270708659683241788904553461148371730728,270708659683241788904553461148371730724,270708659683223655017259241710751138082,270708659683241788904553461148371739072,270708659683241788904553461148371739040,270708659683241788904553461148371739016,270708659683241788904553461148371739012,270708659683204387762009133558279266689,270708659683241788904553461148371738928,270708659683241788904553461148371738920,270708659683241788904553461148371738916,270708659683204387762009133558279266593,270708659683241788904553461148371738892,270708659683204387762009133558279266569,269467333283737744256539355840261226776,270713527387270262948328433752872952144,269462465505432867855628900367860605232,270713527387270262948328433752872952088,269462465505432867855628900367860613424,270708659683241788904545016899070452160,250764116994068948445693303598581932448,270713508372511259524887411302324887904,270713508372511259524887411302324887888,270713508372511259524887411302324887880,269462465505432867855628900367860621616,269467333283737744256539355840261251368,270713508372511259524887411302324887832,270708659683241788904545016899070460352,250764116994068948445693303598581940640,250764116994068948445693303598581940624,229568512348782310537015282177273626976,269462465505432867855628900367860629808,270708659683241788904545016899070468544,250764116994068948445693303598581948832,250764116994068948445693303598581948816,250764116994068948445693303598581948808,250764116993470530164984062157102391682,269467333283737744256539355840261267808,269462465505432867855628900367860638000,269467333283737744256539355840261267752,269467333283737744256539355840261267746,269467333283737744256539355840261267736,269467333283737744256539355840261267730,270708640668482785481103994448522396000,196023621682983233711836068684759974216,269462465505432867855628900367860646192,196023601405525390217307165837105185064,196023540558644749898344907197666705676,270708640668482785481103994448522404192,270713527461256523108743739244890972484,269462465505432867855628900367860654384,270713527461256523108743739244890972452,270713527461256523108743739244890972422,270708659683241788904545016899070493120,270708659683241788904545016899070493088,270708640668482785481103994448522412384,270713508446787661882010227796272382280,270713508446787661882010227796272382276,269462465505432867855628900367860662576,270708659683241788904545016899070501312,270708659683241788904545016899070501280,250764116994068948445693303598581981576,270708640668482785481103994448522420576,270713508446497519685302716794342908232,270713508446497519685302716794342908228,270713508446497519685302716794342908226,269462465505432867855628900367860670768,270713508446497519685302716794342908196,270713508446497519685302716794342908166,270708659683241788904545016899070509504,270708659683241788904545016899070509472,270708659608965386547422200405123056016,250764116994068948445693303598581989768,250764116994068948445693303598581989764,270708640668482785481103994448522428768,270708640594206383123981177954574975312,269462465505432867855628900367860678960,269467333283737744256535133715610648872,269467333283737744256535133715610648868,269467333283737744256535133715610648856,269467333283737744256535133715610648852,270708659683241788904545016899070517696,270708659683241788904545016899070517664,270708659608965386547422200405123064208,250764116994068948445693303598581997960,250764116994068948445693303598581997956,250764116994050814558399084160961405314,270708640668482785481103994448522436960,270708640594206383123981177954574983504,269462465505432867855628900367860687152,269467333283447602059827622713681174824,269467333283447602059827622713681174820,269467333283447602059827622713681174818,269467333283447602059827622713681174808,269467333283447602059827622713681174804,269467333283447602059827622713681174802,269467333283447602059827622713681174790,270708659683241788904545016899070525888,270708659683241788904545016899070525856,250764116994068948445693303598582006152,250764116994068948445693303598582006148,250764116994050814558399084160961413506,270708640668482785481103994448522445152,269462465505432867855628900367860695344,270708659683241788904545016899070534080,270708659683241788904545016899070534048,250764116994068948445693303598582014344,250764116994068948445693303598582014340,250764116994031547303148976008489542017,270708640668482785481103994448522453344,269462465505432867855628900367860703536,270708659683241788904545016899070542272,270708659683241788904545016899070542240,270708659683241788904545016899070542216,270708659682643370623835775457590985090,270708659683241788904545016899070542128,270708659683241788904545016899070542120,270708659682643370623835775457590984994,67254759503332369720560168450969780492,195608136532836574793927587666718572810,270708659683241788904545016899070550464,270708659683241788904545016899070550432,270708659683241788904545016899070550408,270708659682951646707837505897141068164,270708659682643370623835775457590993282,270708659682333961171878156303189631361,270708659683241788904545016899070550320,270708659683241788904545016899070550312,270708659682951646707837505897141068068,270708659682643370623835775457590993186,270708659682333961171878156303189631265,270713527461528531418157030809199927562,270713527461528531418157030809199927555,270708659683241788904545016899070558656,270708659683241788904545016899070558624,270708659683241788904545016899070558600,270708659682643370623835775457591001474,270708659683241788904545016899070558512,270708659683241788904545016899070558504,270708659682643370623835775457591001378,270713527460891578626947573062776619267,134957118389663136237344584804525400288,157247302660462881693259619153478680784,154505769924727222882179728328696537240,270708659608965386270725525306921230424,270635641820246200749776319338670768304,270708640594206382847284502856373166288,270635641820246200749776319338670784688,270635641820246200749776319338670784676,270708659515539598930906982685627982024,270635600076908076046753449740201959600,270708659515539598930906982685627981964,270708659515539598930906982685627981962,270713527387270262948328433752873205848,270713508372511259523806547391756222672,270713527456904390158131074215948984520,270713527456904390158131074215948984488,270713527456904390158131074215948984460,270713527293844475608509891131579973832,270713527293844475608509891131579973772,270713527293844475608509891131579973770,134650426742022832168177941327905972336,270708659608965386269644661396352475344,270708659608965386269644661396352475288,270708657000006753475705732046448181400,270708657000006753475705732046448181396,157330379405247678778174585995149926624]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x1H : Skips 8 (drop8x1.map wordOf) := rejects (by decide +kernel)

def drop8x2 := entries [270635641820246200749776319338670940336,157247302660462881693259619153478910160,154505769924727222882179728328696766616,270708640594206382846203638945804493008,270708640594206382846203638945804525776,270708640663840510056006279408880296136,270708640500780595506385096324511285448,177185722522960217429693908563736789296,178598027258578170230371161366091669856,270635641820246200749776319338671120688,178514950513793373145456194524420653392,175773417778057714334376303699638509848,177185722522960217429693908563736863024,175773417778057714334376303699638567192,178598027258578170230371161366091776352,178431873764366300913221051651878019400,112448511359361853753419250229461909808,177102645773533145197458765691194188072,174361113032574926845643676831681364236,179844178430350126504095663991157195152,175773417778057714334376303699638673688,270635642934392236106618566747883110800,270635642934392236106618566747883110680,179927255175134923589010630832828260768,179761101680923054271860521118614503816,270635642934392236106618566747883127120,270635642934392236106618566747883127064,270635642934392236106618566747883127060,270635642934392236106618566747883143448,270635642934392236106618566747883143444,177185722522960217429693908563737026864,270635642934392236106618566747883151640,177102645773533145197458765691194294568,174361113032574926845643676831681470732,180010331845643318316802781180551889344,179678024931205839842917867244142338436,270635640325433603312679637397978882328,270635640325433603312679637397978882324,270635640325433603312679637397978882322,135128462759887865014694479777058406752,178514950513793373145456194524420923728,270635640325433603312679637397978898736,270635640325433603312679373515188232472,270635640325433603312679637397978898708,270635640325433603312679637397978898700,178348797014649086484278397777405968708,270713526273124227591490144585521987888,270635640325433603312679373515188240664,172948808287055871582322611088483066118,270635623919633232680804710243664322840,270713526273124227590409544557743784240,270713526273124227590409544557743784232,270625847956660597050769040497371210064,270713526273124227590409544557743808816,270713526273124227590409544557743808808,270713526273124227590409544557743808804,270625847724546839684760238953785434392,270713526273124227590409544557743817008,270713526273124227590409544557743817000,270713526273124227590409544557743816994,270708659683241788627843855793428095424,270713526273124227590409544557743825312,270708659683241788627843855793428095376,270708659673667096136495992729755181444,270713526273124227590409544557743825200,270713526273124227590409544557743825188,270708659683241788627843855793428103616,270713526273124227590405322433093173664,270708659683241788627843855793428103568,270708659678599513480523679762556387720,270708659683241788627843855793428103520,270635582176295107977781840645195563344,270713526273124227590405322433093173552,270713526273124227590405322433093173544,270635582176295107977781840645195563288,270708659683241788627843855793428111808,270713526268481952443085146402221466016,270708659683241788627843855793428111760,270713526268481952443085146402221465992,270708659673667096136495992729755197828,270708659683241788627843855793428111712,270713526268481952443085146402221465904,270713526268481952443085146402221465896,270713526268481952443085146402221465892,270713526268481952443085146402221465868,270708659683241788627843855793428120000,270708659683241788627843855793428119968,270708659683241788627843855793428119952,270708659678599513480523679762556404104,270708659673667096136495992729755206020,270708659683241788627843855793428119904,270635582018457752968895855595557241168,270635582018457752968895855595557241160,270635582018457752968895855595557241136,270635582018457752968895855595557241112,270635582018457752968895855595557241108,270635582018457752968895855595557241100,270708659683241788627843855793428128192,270708659683241788627843855793428128160,270708659683241788627843855793428128144,270708659678599513480523679762556412296,270708659668716544905174086259333423490,270708659683241788627843855793428128096,270708659683241788627843855793428136384,270713526273124227590409544557743866272,270708659683241788627843855793428136336,270708659678599513480523679762556420488,270713527461256523108743739244891898244,270708659668716544905174086259333431682,270708659683241788627843855793428136288,270708659683241788627843855793428136272,270708659678599513480523679762556420424,270713527461256523108743739244891898180,270708659668716544905174086259333431618,270713526273124227590409544557743866160,270713526273124227590409544557743866152,270713527461256523108743739244891898148,270713526273124227590409544557743866146,270635578136645303219106160781014368536,270713527461256523108743739244891898132,270635578136645303219106160781014368530,270635578136645303219106160781014368524,270635578136645303219106160781014368522,270713527461256523108743739244891898118,270708659683241788627843855793428144576,270713526273124227590409544557743874464,270708659683241788627843855793428144528,270713527451065278449392415302118842756,270708659663764860305896291074060362113,270708659683241788627843855793428144480,270708659683241788627843855793428144464,270713527451065278449392415302118842692,270708659663764860305896291074060362049,270713526273124227590409544557743874352,270713527451065278449392415302118842660,270713526273124227590409544557743874337,270713527451065278449392415302118842630,270713527451065278449392415302118842629,270713484529786102887382452834624389424,270713484529786102887382452834624389416,270635643004026363314048373157288272264,270635643004026363314048373157288272168,270635643004026363314048373157288272140,270635642840966448764427190072919261576,270635642840966448764427190072919261452,270635642840966448764427190072919261450,270708659683241788627843855793428177344,270635641820246200747403485285000749472,270713508372511259524887411302325887328,270713508372511259524887411302325887312,270713508372511259524887411302325887304,270713484529786102887386674959275073840,270713484529786102887386674959275073832,270713508372511259524887411302325887256,270708659683241788627843855793428185536,270635641815603925600083309254129041824,270635641815603925600083309254129041800,270625883530415050964197101156760895816,270708616751481226209775058381231178032,270635641815603925600083309254129041704,270635641815603925600083309254129041700,270635641815603925600083309254129041676,270708659683241788627843855793428193728,270625906017015580190795636606062387616,270713484529786102887386674959275090272,270713484529786102887386674959275090224,270713484529786102887386674959275090216,270713484529786102887386674959275090210,270713484529786102887386674959275090200,270713484529786102887386674959275090194,270625821416193295426826786089344000268,270708659683241788627843855793428201920,270708659683241788627843855793428201888,270708659608965386270721039299480748432,270635639196780458118089005838622359944,270635639196780458118089005838622359940,270713484529495960690674941832694956384,270708640594206382847280016848932667728,270713484529495960690674941832694956336,270713484529495960690674941832694956328,270713484529495960690674941832694956324,270713484529495960690674941832694956322,270713484529495960690674941832694956312,270713484529495960690674941832694956308,270713484529495960690674941832694956306,270635639196780458118089005838622359820,270635639196780458118089005838622359818,270713484529495960690674941832694956294,270708659683241788627843855793428210112,270708659683241788627843855793428210080,270635638954167180008727149912713437576,270635638954167180008727149912713437572,270708640668482785204402833342880129376,270708616751481226209775058381231202608,270635638954167180008727149912713437480,270635638954167180008727149912713437452]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x2H : Skips 8 (drop8x2.map wordOf) := rejects (by decide +kernel)

def drop8x3 := entries [270635638954167180008727149912713437449,270635638954167180008727149912713437446,270635638954167180008727149912713437445,270708659683241788627843855793428218304,270708659683241788627843855793428218272,270708659683241788627843855793428218248,270713527460891578626947573062777553282,270713484529786102887386674959275114800,270713484529786102887386674959275114792,270713527460891578626947573062777553186,270635556473028581482619891355853111564,270635556473028581482619891355853111562,270713527460891578626947573062777553155,270713526273124227591422854473902317744,270713223225402610530398849279912181984,270712899900223149974774165119206031568,270713223225402610530398849279912190176,270713223225402610530398849279912190160,270713223215827918039050986216239276228,270713223225402610530398849279912190128,270713223215827918039050986216239276196,270713185195884603683508360129514717408,270713185042689523821942551110748094664,270713184884253750532347324619630198978,270712495762317924869453887190190670000,270713527293844475608509891131580760204,270713527293844475608509891131580760202,134957118389663136237344584804526366944,157247302660462881693259619153479647440,154505769924727222882179728328697503896,157640013364014560570985357076869357792,157639364332168488884494656933149483208,270713527387270262948328433752874106968,270713508372511259524887411302326042832,270713527456904390158131074215949885640,270713527456904390158131074215949885608,270713527456904390158131074215949885580,270713527293844475608509891131580874952,270713527293844475608509891131580874892,270713527293844475608509891131580874890,135043786472778302567559850499518783712,270713223225402610530398849279912345824,270713223225402610530398849279912354016,270713223225402610530398849279912354000,270713223215827918039050986216239440068,157330379405247678778174585995150803168,270635641820246200749776319338671816880,157247302660462881693259619153479786704,154505769924727222882179728328697643160,270635338772524583688684760150271156448,270635338619329503827118951131504533704,270635337584102145974719696247111934176,270635337584102145974719696247111942368,270635337584102145974719696247111942320,270635337579459870827399520216240226472,270635337584102145974719696247111950560,270635337584102145974719696247111950544,270635337574527453483371833183439036612,270635337584102145974719696247111950512,270635337574527453483371833183439036580,112446910554338253042478172673946067120,180394886331728568322390449035529093568,180392656851235416923930566708766638496,180392332337633518654345304652342559120,180391683300855029623826917475821486468,180374117228803179506217364878872748420,180370589600150237718301941827950027138,269466689307329307725018928327407378784,270635640325433603312679637397979472152,270635640325433603312679637397979472148,270635640325433603312679637397979472146,178514950513793373145456194524421505360,270635640325433603312679637397979480368,270635640325433603312679373515188814104,270635640325433603312679637397979480340,270635640325433603312679637397979480332,178348797014649086484278397777406550340,270713526273124227591490144585522569520,270635640325433603312679373515188822296,172948808287055871582322611088483647750,135043786472778302567559850499519013088,250774803288628872419547920806604701920,269462508362917027639878206187909677264,269462508362917027639878206187909677208,250774803288628872419547920806604710112,250774803288628872419547920806604710096,250774803279054179928200057742931796164,269462505753958394845939276838005383320,269462505753958394845939276838005383316,157330379405247678778174585995151032544,270713526273124227591422854473902735536,157247302660462881693259619153480016080,154505769924727222882179728328697872536,250774803288628872419480366812194201824,250774803135433792557914557793427579080,269462508362917027639878206187909742680,250774802100206434705515302909034971360,250774802100206434705515302909034979552,250774802100206434705515302909034979504,250774802095564159558195126878163263656,250774802100206434705515302909034987744,250774802100206434705515302909034987728,250774802090631742214167439845362073796,250774802100206434705515302909034987696,250774802090631742214167439845362073764,269462508362917027639878206187909783704,112446910554338253042478172673946288304,269462508432551154849680846650985554120,269462508432551154849680846650985554088,269462508432551154849680846650985554060,269462508269491240300059663566616543432,269462508269491240300059663566616543372,269462508269491240300059663566616543370,270713527387270262948265101883114684696,270713527387270262948265101883114684692,269462507100218187568642023662448714032,269462507086291362126681495569833566504,270713527387270262948265101883114692888,269462507021299510064199031137629552936,269462507002150125081503305010283725092,269462504407118317729524903752994578700,269462508437193429996852720553502900576,269462508437193429996852720553502900560,269462508427618737505504857489829986628,269462508362917027639729904059555455312,269462508353632477345089551997812023624,269462508348700060001061864965010825540,270713524778311630154326172533210423600,270713524778311630154325908650419757336,270713524778311630154326172533210423572,270713524778311630154326172533210423564,269462508204789530434136408007987642692,269462508185313735480144732003471147330,270713526273124227591490144585522823472,269462503451099779578276152395350622500,269462508203882836069425436126958010658,270713524778311630154325908650419765528,269462503446457504430955976364478906644,269462503431623984624284476390834127110,269462503060241972838670393921096868102,269462503030861675318167238831182930181,270713527387270262948327905987293315280,157286288166833096256091694991422226632,157289187198028470496220333914888569008,270713527387270262948328433752874647704,270713524778311630154388976637389021336,270713524758872102974985739508113711252,134957118389663136237344584804526981344,157247302660462881693259619153480261840,154505769924727222882179728328698118296,135040195060171530965136735152250593504,157247302660462881693259619153480302800,154505769924727222882179728328698159256,157728282252153327612141700327378854112,157727633220307255925651000183658979528,157319309250240369258836953365178056928,250697221883472462638925390865364517040,250697221883472462638925390865364533424,250697221883472462638925390865364533412,157723090034522955003629619837426852064,157722441002676883317138919693706977480,250697180140134337935902521266895716528,250697180140134337935902521266895732912,250696918835750845577901385671374446816,250696918682555765716335576652607824072,270713527387270262948328433752874860632,117588885397864137819910074583285948640,250696918835750845577901385671374471392,250696918835750845577901385671374479584,250696918835750845577901385671374479568,250696918831108570430581209640502763720,117578500814050588478936055789820518576,250696918835750845577901385671374487776,250696918835750845577901385671374487760,250696918826176153086553522607701573828,250696918835750845577901385671374487728,250696918826176153086553522607701573796,270713527387270262948328433752874901656,250696918835750845577892941422073200864,250696918761474443220770124928125747408,270713527456904390158131074215950663880,250696918603346946015176628876557926596,270713527456904390158131074215950663848,270713527456904390158131074215950663820,250696918835750845577892941422073209056,270713527293844475608509891131581653192,250696918524119992426731905912188690626,270713527293844475608509891131581653132,270713527293844475608509891131581653130,134650426742022832168177941327907651696,135043786472778302567559850499519586528,269462508362917027638797342277341331664,269462508362917027638797342277341331608,269462505753958394844858412927437037720,269462505753958394844858412927437037716,157330379405247678778174585995151605984]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x3H : Skips 8 (drop8x3.map wordOf) := rejects (by decide +kernel)

def drop8x4 := entries [157247302660462881693259619153480589520,155918074669629725977497333192796750000,154505769924727222882179728328698454168,250696918835750845577833831676964102368,250696918682555765716268022658197479624,250696917647328407863868767773804871904,269462489348158024215356319826793349328,250696917647328407863868767773804880096,250696917647328407863868767773804880048,250696917642686132716548591742933164200,250696917647328407863868767773804888288,250696917647328407863868767773804888272,250696917637753715372520904710131974340,250696917647328407863868767773804888240,250696917637753715372520904710131974308,269462489348158024215356319826793382096,112446910554338253042478172673946886320,269462489417792151425158960289869152456,269462489254732236875537777205500141768,250696918835750845577833831676964233440,250696918682555765716268022658197610696,250696917647328407863868767773805011168,250696917647328407863868767773805019360,250696917647328407863868767773805019312,250696917642686132716548591742933303464,250696917647328407863868767773805027552,250696917647328407863868767773805027536,250696917637753715372520904710132113604,250696917647328407863868767773805027504,250696917637753715372520904710132113572,177185722522960217429693908563738583344,175773417778057714334376303699640287512,178598027258578170230371161366093496672,178431873764366300913221051651879739720,112448511359361853753419250229463630128,177102645773533145197458765691195908392,174361113032574926845643676831683084556,179844178430350126504095663991158915472,135132379800242570538692992177131405664,175773417778057714334376303699640385816,250696918761474443220711279065807659408,179927255175134923589010630832829972896,179761101680923054271860521118616215944,177185722522960217429693908563738747184,177102645773533145197458765691196014888,175773417778057714334376303699640459544,174361113032574926845643676831683199244,180010331845643318316802781180553617856,179678024931205839842917867244144066948,135128462759887865014694479777060135264,178514950513793373145456194524422652240,178348797014649086484278397777407697220,270713526273124227591490144585523716400,89851635431637253933697220342147514648,175690341028340499905433649825168302356,172948808287055871582322611088484811014,134650426742022832168177941327908266096,135043786472778302567559850499520200928,269462508362917027638797342277341946064,269462508362917027638797342277341946008,269462505753958394844858412927437652120,269462505753958394844858412927437652116,157330379405247678778174585995152236768,157247302660462881693259619153481220304,155918074669629725977497333192797380784,154505769924727222882179728328699084952,269462489348158024215356319826793980112,135039487948821090909275371047457669344,269462489348158024215356319826794012880,112446910554338253042478172673947517104,269462489417792151425158960289869783240,269462489254732236875537777205500772552,115100459539759238527098162791572979936,270713527387270262948328433752875958672,270713527387270262948328433752875958552,270713527456904390158131074215951720840,270713527456904390158131074215951720776,270713527456904390158131074215951720744,270713527456904390158131074215951720716,270713527293844475608509891131582710152,270713527293844475608509891131582710088,270713527293844475608509891131582710028,270713527293844475608509891131582710026,135132055360917074331082659027488612576,114950165696173738078557846731157709024,95156867514260166901545483762352881872,95141290629255292595444103510411280536,135132055360917074331082659027488719072,270713526273124227591486186343664345392,270713527456904390158131074215951933768,270713527456904390158131074215951933708,135132379800242570243545104589965443424,95166603070869924407336271233316512144,95165629520779679303940133002300858768,135053117742930026150546134541432512816,135132379800242570538692992177132274016,270713527456904390158131074215951999368,270713527456904390158131074215951999272,270713527456904390158131074215951999244,270713526273124227591486186343664468384,93837030363253429283353734706368627024,270713526273124227591486186343664468272,270713526273124227591486186343664468264,270713526268481952444166010312792760736,270713526268481952444166010312792760712,270713526268481952444166010312792760624,270713526268481952444166010312792760616,270713526268481952444166010312792760612,270713526268481952444166010312792760588,270713527461256523108743739244894273924,270713527461256523108743739244894273860,270713527461256523108743739244894273812,270713527461256523108743739244894273798,270713527451065278449392415302121218436,270713527451065278449392415302121218372,270713527451065278449392415302121218310,270713527451065278449392415302121218309,269462508437193429995924117013150130528,269462508283998350134358307994383507784,157816548763447224242881740870615400672,270713527387270262948328433752876351696,157815899731601152556391040726895526088,270713527387270262948328433752876351640,269462489422434426572483094562602074464,269462508437193429995924117013150163392,269462508437193429995924117013150163360,269462508437193429995924117013150163344,269462508432551154848603940982278447496,118990805401115736565367675604281975088,269462508437193429995924117013150171584,269462508437193429995924117013150171552,269462508437193429995924117013150171536,269462508427618737504576253949477257604,269462508437193429995924117013150171440,269462508427618737504576253949477257508,270713508372511259524887411302328320280,269462508437193429995915672763848892864,269462508437193429995915672763848892832,269462508362917027638792856269901439376,270713527456904390158131074215952163208,269462508204789530433199360218333618564,270713527456904390158131074215952163112,270713527456904390158131074215952163084,269462508437193429995915672763848901056,269462508437193429995915672763848901024,270713527293844475608509891131583152520,269462508125562576844754637253964382594,270713527293844475608509891131583152396,270713527293844475608509891131583152394,269462507248770992281959053109990998368,269462507248770992281959053109991006560,269462507248770992281959053109991006512,269462507244128717134638877079119290664,269462507248770992281959053109991014752,269462507248770992281959053109991014736,269462507239196299790611190046318100804,269462507248770992281959053109991014704,269462507239196299790611190046318100772,157324841356687928080529450431743762656,269462507248770992281955094868131029168,270713527456904390158131074215952294088,269462507248770992281959316992781754544,270713527456904390158131074215952294056,269462507248770992281959316992781754532,270713527456904390158131074215952294028,97736809030603667785754334044308701520,97736484517001769516164585980443296048,269462507248770992281959053109991129536,269462507248770992281959053109991129504,269462507248770992281959053109991129488,269462507248770992281959053109991129480,269462507248770992281959053109991137728,269462507248770992281959053109991137696,269462507248770992281959053109991137680,269462507248770992281959053109991137672,269462507248770992281959053109991137632,97733542057322392097022302532858634576,269462507248770992281959053109991145920,269462507248770992281959053109991145888,269462507248770992281959053109991145872,269462507248770992281959053109991145864,269462507248480850085251542108061663620,269462507248770992281959053109991145824,269462507248770992281959053109991145776,269462507248770992281959053109991154112,269462507248770992281959053109991154080,269462507248770992281959053109991154064,269462507248770992281959053109991154056,269462507248770992281959053109991154016,269462507248770992281959053109991153968,269462507248770992281959053109991153960,269462507248770992281959053109991162304,269462507248770992281959053109991162272,269462507248770992281959053109991162256,269462507248770992281959053109991162248,269462507248480850085251542108061680004]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x4H : Skips 8 (drop8x4.map wordOf) := rejects (by decide +kernel)

def drop8x5 := entries [269462507248770992281959053109991162208,269462507248770992281959053109991162192,269462507248770992281959053109991162160,269462507248770992281959053109991162152,269462507248480850085251542108061679908,269462507248770992281959053109991170496,269462507248770992281959053109991170464,269462507248770992281959053109991170448,269462507248770992281959053109991170440,269462507248480850085251542108061688196,269462507248770992281959053109991170400,269462507248770992281959053109991170384,269462507248770992281959053109991170376,269462507248480850085251542108061688132,269462507248770992281959053109991170352,269462507248770992281959053109991170344,269462507248480850085251542108061688100,97717965172317517790920922280917066008,269462507248770992281959053109991178688,269462507248770992281959053109991178656,269462507248770992281959053109991178640,269462507248770992281959053109991178632,269462507248172574001249811668511621506,269462507248770992281959053109991178592,269462507248770992281959053109991178576,269462507248770992281959053109991178568,269462507248172574001249811668511621442,269462507248770992281959053109991178544,269462507248770992281959053109991178536,269462507248172574001249811668511621410,269462507248770992281959053109991178520,269462507248172574001249811668511621394,97571285553478862304376214587865227600,97488227823453068642830230194890416432,269462507248770992281950608860689965472,269462507248770992281950608860689965456,269462507244128717134630432829818249608,269462507248770992281950608860689973696,269462507248770992281950608860689973648,269462507244128717134630432829818257800,269462507248770992281950608860689981888,269462507248770992281950608860689981856,269462507248770992281950608860689981840,269462507239196299790602745797017067908,269462507248770992281950608860689990048,269462507248770992281950608860689990032,270713527456904390158131074215952515464,269462507239196299790602745797017076100,270713527456904390158131074215952515368,270713527456904390158131074215952515340,269462507248770992281950608860689998272,269462507248770992281950608860689998240,269462507248770992281950608860689998224,269462507244128717134630432829818282376,269462507248770992281950608860689998176,269462507248770992281950608860690006464,269462507248770992281950608860690006432,269462507248770992281950608860690006416,269462507244128717134630432829818290568,269462507239196299790602745797017092484,269462507248770992281950608860690006368,269462507248770992281950608860690014656,269462507248770992281950608860690014624,269462507248770992281950608860690014608,269462507244128717134630432829818298760,269462507239196299790602745797017100676,269462507248770992281950608860690014560,269462507248770992281950608860690022848,269462507248770992281950608860690022816,269462507248770992281950608860690022800,269462507244128717134630432829818306952,269462507234245748559280839326595318146,269462507248770992281950608860690022752,269462507248770992281950608860690031040,269462507248770992281950608860690030992,270713527456904390158131074215952556424,269462507239196299790602745797017117060,270713527456904390158131074215952556360,270713527456904390158131074215952556300,269462507248770992281950608860690039232,269462507248770992281950608860690039200,269462507248770992281950608860690039184,269462507244128717134630432829818323336,269462507239196299790602745797017125252,269462507248770992281950608860690039136,269462507248770992281950608860690039088,269462507244128717134630432829818323240,269462507239196299790602745797017125156,269462507248770992281950608860690047424,269462507248770992281950608860690047392,269462507248770992281950608860690047376,269462507244128717134630432829818331528,269462507234245748559280839326595342722,269462507248770992281950608860690047328,269462507248770992281950608860690047280,269462507244128717134630432829818331432,269462507234245748559280839326595342626,269462507248770992281950608860690055616,269462507248770992281950608860690055584,269462507248770992281950608860690055568,269462507244128717134630432829818339720,270713527461256523108743739244894814596,269462507234245748559280839326595350914,269462507248770992281950608860690055520,269462507248770992281950608860690055504,269462507244128717134630432829818339656,270713527461256523108743739244894814532,269462507234245748559280839326595350850,269462507248770992281950608860690055472,269462507244128717134630432829818339624,270713527461256523108743739244894814500,269462507234245748559280839326595350818,270713527461256523108743739244894814484,270713527461256523108743739244894814470,269462507248770992281950608860690063808,269462507248770992281950608860690063776,269462507248770992281950608860690063760,270713527451065278449392415302121759108,269462507229294063960003044141322281345,269462507248770992281950608860690063712,269462507248770992281950608860690063696,270713527451065278449392415302121759044,269462507229294063960003044141322281281,269462507248770992281950608860690063664,270713527451065278449392415302121759012,269462507229294063960003044141322281249,270713527451065278449392415302121758982,270713527451065278449392415302121758981,269462465505432867578932225269662572720,157573670869851602638507225837180936640,157573630310293640502129244110999650752,112535503881802520718463426764393292080,270713527461256523108743739244894912708,269462465505432867578936447394313306288,270713527461256523108743739244894912676,270713527461256523108743739244894912646,157812331052215776790574437266876965312,269462465431156465221813367017575203168,269462465505432867578936183511522656560,269462465505432867578936183511522664864,76471086342703595453746927539883532680,269462465431156465221813367017575211360,76469161098354498829127432522500333896,269462465505432867578936183511522664752,76468836584752600559542170466076254504,76467863029439795915410834200329904396,269462465505432867578936183511522673056,269462465431156465221813367017575219552,269462465505432867578936183511522672944,269462465505432867578936183511522672936,269462465505432867578936183511522681248,269462465505432867578936183511522681136,269462465505432867578936183511522681128,269462465505432867578936183511522681124,269462465505432867578936183511522689472,269462465505432867578936183511522689440,269462446490673864155495161060974608784,76459101028142847757738675785458991496,269462465505432867578936183511522689328,269462465505432867578936183511522689320,269462465505432867578936183511522689316,269462446490673864155495161060974608664,269462446490673864155495161060974608660,76457478440983971427116639375992766732,269462465505432867578936183511522697664,269462465505432867578936183511522697632,269462446490673864155495161060974616976,269462465505432867578936183511522697608,269462465505432867578936183511522697520,269462465505432867578936183511522697512,269462465505432867578936183511522697508,269462465505414733691641964073902104866,269462446490673864155495161060974616856,269462446490673864155495161060974616852,269462446490655730268200941623354024210,269462465505432867578936183511522705856,269462465505432867578936183511522705824,269462465505432867578936183511522705800,269462465505432867578936183511522705796,269462465505414733691641964073902113154,269462465505432867578936183511522705712,269462465505432867578936183511522705704,269462465505432867578936183511522705700,269462465505414733691641964073902113058,76445124942939014623059146953693298956,76441577031877678108076942685303963914,269462465505432867578936183511522714048,269462465505432867578936183511522714016,269462465505432867578936183511522713992,269462465505432867578936183511522713988,269462465505395466436391855921430241665,269462465505432867578936183511522713904,269462465505432867578936183511522713896,269462465505432867578936183511522713892,269462465505395466436391855921430241569,269462465505432867578936183511522713868]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x5H : Skips 8 (drop8x5.map wordOf) := rejects (by decide +kernel)

def drop8x6 := entries [269462465505395466436391855921430241545,157812331052215777085722324854043820480,112535503881802520718463426764393398576,157812331052215777085722324854043828672,157812331052215777085722324854043836864,270713527387270262948328433752877048144,269462465505432867578927739262221426992,270713527387270262948328433752877048088,269462465505432867578927739262221435184,270713508446787661882010227796276437328,270713508446787661882010227796276437320,270713508372511259524887411302328992096,270713508372511259524887411302328992080,270713508372511259524887411302328992072,269462465505432867578927739262221451568,270713508372511259524887411302328992024,269462465505432867578927739262221459760,112457215365295666730376502332908945808,269462465505432867578927739262221484336,269462465505432867578927739262221492528,269462465431156465221804922768274047328,270713527461256523108743739244895093060,269462465505432867578927739262221500720,270713527461256523108743739244895093028,270713527461256523108743739244895092998,269462465505432867578927739262221509024,76381522074107720189383181827335610760,270713508446787661882010227796276502880,270713508446787661882010227796276502856,270713508446787661882010227796276502852,269462465505432867578927739262221508912,269462465505432867578927739262221517216,270713508446497519685302716794347028832,270713508446497519685302716794347028808,270713508446497519685302716794347028804,270713508446497519685302716794347028802,269462465505432867578927739262221517104,270713508446497519685302716794347028772,270713508446497519685302716794347028742,269462465505432867578927739262221525408,269462465431156465221804922768274071904,269462465505432867578927739262221525296,269462465505432867578927739262221533600,269462446490673864155486716811673452944,76376329485095336090404906454813098376,269462465431156465221804922768274080096,269462446416397461798363900317725999440,269462465505432867578927739262221533488,71240793430776027939982087422187782440,269462465505432867578927739262221541792,269462446490673864155486716811673461136,269462465431156465221804922768274088288,269462446416397461798363900317726007632,269462465505432867578927739262221541680,269462465505432867578927739262221549984,76360752594867902243568328168140833160,269462465431156465221804922768274096480,269462465505432867578927739262221549872,269462465505432867578927739262221558176,269462465431156465221804922768274104672,269462465505432867578927739262221558064,269462446490673864155486716811673485712,269462446490673864155486716811673485592,269462446490383721958779205809744003348,269462465505432867578927739262221574560,269462465505432867578927739262221574448,269462465505432867578927739262221574440,269462465504834449298218497820742017314,269462465505432867578927739262221582784,269462446490673864155486716811673502096,270713527461256523108743739244895175044,269462446490673864155486716811673501976,270713527461256523108743739244895174932,269462446490075445874777475370193944850,270713527461256523108743739244895174918,269462465505432867578927739262221590976,269462465505432867578927739262221590944,270713527387270262948328433752877212048,269462465505432867578927739262221590832,269462465505432867578927739262221590824,269462465505142725382220228260292108580,270713527387270262948328433752877211928,270713527387270262948328433752877211924,269462465505432867578927739262221599168,269462465505432867578927739262221599136,270713527386980120751620922750947738000,270713527386980120751620922750947737988,269462465505432867578927739262221599024,269462465505432867578927739262221599016,269462465505142725382220228260292116772,269462465504834449298218497820742041890,270713527386980120751620922750947737880,270713527386980120751620922750947737876,270713527386980120751620922750947737874,270713527386980120751620922750947737862,269462465505432867578927739262221607360,269462465505432867578927739262221607328,269462446490673864155486716811673526672,269462465505432867578927739262221607216,269462465505432867578927739262221607208,269462465505142725382220228260292124964,269462465504834449298218497820742050082,269462446490673864155486716811673526552,269462446490383721958779205809744044308,269462446490075445874777475370193969426,269462465505432867578927739262221615552,269462465505432867578927739262221615520,269462446490673864155486716811673534864,269462465505432867578927739262221615408,269462465505432867578927739262221615400,269462465505142725382220228260292133156,269462465504525039846260878666340696353,269462446490673864155486716811673534744,269462446490383721958779205809744052500,269462446489766036422819856215792615697,269462465505432867578927739262221623744,269462465505432867578927739262221623712,269462465505432867578927739262221623688,269462465505142725382220228260292141444,270713527461528531418157030809204105602,269462465504525039846260878666340704641,269462465505432867578927739262221623600,269462465505432867578927739262221623592,269462465505142725382220228260292141348,270713527461528531418157030809204105506,269462465504525039846260878666340704545,270713527461528531418157030809204105482,270713527461528531418157030809204105475,269462465505432867578927739262221631936,269462465505432867578927739262221631904,269462465505432867578927739262221631880,270713527460891578626947573062780797314,269462465505432867578927739262221631792,269462465505432867578927739262221631784,270713527460891578626947573062780797218,270713527460891578626947573062780797187,134650426742022832168177941327909970032,135132055360917069608716193750030745824,270635642934392236106681898617646620880,270635642934392236106681898617646620824,270635640325433603312742969267742326936,270635640325433603312742969267742326932,270713526273124227591422854473905627312,270713223225402610530398849279915491552,180501857349493243292897672952120639696,270713223225402610530398849279915499744,270713223225402610530398849279915499728,270713223215827918039050986216242585796,270713223225402610530398849279915499696,270713223215827918039050986216242585764,270635338698248181331625539408877396056,140428198156622598512183765283294494944,140423005864715823841696755886561779920,180501977454435854750029782663608517056,180501653015110358837567337101131891104,180501328501508460567982075044707811728,180501003983264287151076636957412016520,141674673841996453350641417551950758240,180501977454435854750029782663608525248,180501653015110358837567337101131899296,180501328501508460567982075044707819920,180500679464729971537463687868186747268,141674673841996453350641417551950766432,180501977454435854750029782663608533440,180501653015110358837567337101131907488,180501003983264287151076636957412032904,112535503881802515996096961486934638896,180501977454435854750029782663608541632,180501653015110358837567337101131915680,180501328501508460567982075044707836304,270635643004026363316484539080722489736,180500679464729971537463687868186763652,270635643004026363316484539080722489672,270635643004026363316484539080722489640,270635643004026363316484539080722489612,180501977454435854750029782663608549824,180501653015110358837567337101131923872,270635642840966448766863355996353479048,180500354946177522036556519341340901762,270635642840966448766863355996353478984,270635642840966448766863355996353478924,270635642840966448766863355996353478922,199865673923486223968602672833877926496,270713222036980172816366495265136468528,199782597178701426883687705992206910032,197041064442965768072607815167424766488,141591921610813554535311712766703886944,141591921610813554535311712766703895136,270635336321403305903547109474204582480,198453369187868271167925420031523111472,197041064442965768072607815167424815640,270635338772524583688600053774470578784,270635338619329503827034244755703956040,270635337584102145974634989871311331936,270635337435549341260389356883416425008,270635337356630663755946364358597255720]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x6H : Skips 8 (drop8x6.map wordOf) := rejects (by decide +kernel)

def drop8x7 := entries [270635335054062190685139053046226207328,270635335054062190685139053046226207304,270635335039555080849763502949752095300,270635334979785788328016236552278753832,270635334742449471421272236973962281484,199865673923486223968602672833878024800,112534854928875121537348092762390782512,199699520429274354651452563119664267848,112536777870655745366645465673656181296,112533881374142601563332939606146687528,198370292438441198935690277158980436520,195628759697482980583875188299467612684,270713527387270262948265101883117699608,270713527387270262948265101883117699604,270635641671693396035445716092185780784,270635641657766570593485187999570633256,270713527387270262948265101883117707800,270635641592774718531002723567366619688,270635641573625333548306997440020791844,270635638978593526196328596182731645452,270635643008668638463656412983239967328,270635643008668638463656412983239967312,270635642999093945972308549919567053380,270635642934392236106533596489292522064,270635642925107685811893244427549090376,270635642920175268467865557394747892292,270713524778311630154326172533213438512,270713524778311630154325908650422772248,270713524778311630154326172533213438484,270713524778311630154326172533213438476,270635642776264738900940100437724709444,270635642756788943946948424433208214082,270713526273124227591490144585525838384,270635638022574988045079844825087689252,270635642775358044536229128556695077410,270713524778311630154325908650422780440,270635638017932712897759668794215973396,270635638003099193091088168820571193862,270635637631717181305474086350833934854,270635637602336883784970931260919996933,270635642934392236106681898617647005784,116507935566459959481929708623516541152,250697203982859494572389947693791068368,116497550982646410140955689830051111088,112535179442477020083634515924458315952,270635643004026363316484539080722792648,270635643004026363316484539080722792616,270635643004026363316484539080722792588,270635642840966448766863355996353781960,270635642840966448766863355996353781900,270635642840966448766863355996353781898,139182694600802798437961313675101372768,139177502308896023767474304278368657744,270635642934392236106681898617647210896,270635642934392236106681898617647210776,180477638562911471638716401539492692416,139183017851705856654905421815942300000,180477638562911471638716401539492700608,139183017851705856654905421815942308192,180477638562911471638716401539492708800,112535503881802515996096961486935130416,180477638562911471638716401539492716992,270635643004026363316484539080722981256,270635643004026363316484539080722981192,270635643004026363316484539080722981160,270635643004026363316484539080722981132,180477638562911471638716401539492725184,270635642840966448766863355996353970568,270635642840966448766863355996353970504,270635642840966448766863355996353970444,270635642840966448766863355996353970442,180496800686297172193717985773675487456,180496799423598332122630105376568778960,180496800686297172193717985773675495648,180496799423598332122630105376568787152,180496798156257216904222048948590362824,180496800686297172193717985773675503840,180496799423598332122630105376568795344,180496798156257216904222048948590371016,119155357937108930032377364021673353392,180496800686297172193717985773675512032,180496799423598332122630105376568803536,180496796888625959489106481518682472644,119170610299227355774253130155447492832,119169961272023559235082606042599334064,119169636753779385818177167955303538856,154966952859011172274024266122590372016,119155357937108930032377364021673427120,119150165640559880214570178594068996264,180477638562911471638716401539492897216,250775088510013923771163521447620272480,250775088510013923771163521447620272464,250775088510013923771163521447620272456,119155682376434425944839809584150110512,180477638562911471638716401539492905408,250775088510013923771163521447620280672,250775088510013923771163521447620280656,250775088510013923771163521447620280644,180477638562911471638716401539492921792,160533722172363306419850040450918171040,139177502308896023767474304278368928080,180477638562911471638716401539492929984,160533722172363306419850040450918179232,155070792457928872700656413605443207472,270635643004026363316484539080723210568,270635643004026363316484539080723210536,270635643004026363316484539080723210508,180477638562911471638716401539492954560,160528529880456531749363031054185480592,250697204057135896929512764187738980704,250697204057135896929512764187738980688,250697204057135896929512764187738980680,180477638562911471638716401539492962752,160528529880456531749363031054185488784,250697204052493621782192588156867273056,250697204052493621782192588156867273040,250697204052493621782192588156867273032,250697204052493621782192588156867273028,250697204052493621782192588156867273000,250697204052493621782192588156867272972,180477638562911471638716401539492970944,160528529880456531749363031054185496976,119155682376434425944839809584150184240,180477638562911471638716401539492979136,160528529880456531749363031054185505168,119150490079885376127032624156545753384,180477638562911471638716401539492987328,160528529880456531749363031054185513360,180477638562911471638716401539492995520,160528529880456531749363031054185521552,180477638562911471638716401539493003712,250775088510013923771163521447620378976,250775088510013923771163521447620378960,250775088510013923771163521447620378952,250775088510013923771163521447620378948,120401833622482784870835016290329821488,180477638562911471638716401539493011904,250775088510013923771163521447620387168,250775088510013923771163521447620387152,250775088510013923771163521447620387144,250775088510013923771163521447620387138,120401833622482784870835016290329829680,180477638562911471638716401539493020096,250775088510013923771163521447620395360,250775088510013923771163521447620395344,250775088510013923771163521447620395332,89938627954077916176374931599619146008,180477638562911471638716401539493028288,270635643008378496267097204109665526148,250775088510013923771163521447620403552,250775088510013923771163521447620403536,250775088510013923771163521447620403528,250775088510013923771163521447620403524,250775088510013923771163521447620403522,270635643008378496267097204109665526052,270635643008378496267097204109665526036,270635643008378496267097204109665526022,180477638562911471638716401539493036480,270635642998187251607745880166892470660,250775088510013923771163521447620411744,250775088510013923771163521447620411728,250775088510013923771163521447620411716,250775088510013923771163521447620411713,270635642998187251607745880166892470564,270635642998187251607745880166892470534,270635642998187251607745880166892470533,115193635424143331238457926740183261792,115192661883337636706403301676554314288,198453369187868271167925420031523889712,197041064442965768072607815167425593880,112535179442477019806933354818815615536,199865673923486223968602672833878794848,199824176365976920644178184313153495632,112534854928875121537348092762391552560,199699520429274354651452563119665037896,112536777870655745366645465673656951344,112533881374142601563332939606147457576,198370292438441198935690277158981206568,195628759697482980583875188299468382732,250775088510013923771163257564829876832,198453369187868271167925420031523988016,197041064442965768072607815167425692184,199995522147453289484495127393228350048,199782597178701426883687705992207876688,197041064442965768072607815167425741336,199990329855546514814008117996495675984,95254890973767695152016719885197501008,95254566460165796882431457828773421616,95253917423677450048620581654181831192,199865673923486223968602672833878958688,199782597178701426883687705992207942224,199699520429274354651452563119665209928,198453369187868271167925420031524110896,198370292438441198935690277158981378600,197041064442965768072607815167425823256,195628759697482980583875188299468562956]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x7H : Skips 8 (drop8x7.map wordOf) := rejects (by decide +kernel)

def drop8x8 := entries [201277978510551372055034292648338981568,250775088510013923771163521447620706912,250775088510013923771163521447620706896,250775088510013923771163521447620706888,120319081391299886055505311505083204144,201153708592954131136149469512236999312,201111825095258180242327175458944402064,250775088510013923771163257564830057056,120319081391299886055505311505083220528,201028748345831108010092032586401669768,250775088510013923771163257564830065248,250775088510013923771163257564830065232,120319081391299886055505311505083228720,197041064442965768072607815167425880600,195628759697482980583875188299468620300,201277978510551372055034292648339038912,250775088510013923771163521447620764256,250775088510013923771163521447620764240,250775088510013923771163521447620764228,201194901840042977327242142300615475872,201111825095258180242327175458944459408,201065439546978009086107141212089885320,250775088510013923771163257564830114400,89938303514752419987211324931499631128,200945671596113893581149378711929504388,250775088510013923771163257564830122592,250775088510013923771163257564830122576,198453369187868271167925420031524233776,89937654482906348300720624787779772952,198287215688723984506747623284509278756,89939901942931145546923435786340966936,89936680927303401736582938625747231252,196957987693248553643665161292953731604,194216454951963925320554122556270240262,198453369187868271167925420031524282928,197041064442965768072607815167425987096,112535179442477019806933354818816016944,250775088510013923771163257564830212704,112536777870655745366645465673657336368,112533881374142601563332939606147842600,198370292438441198935690277158981591592,195628759697482980583875188299468767756,250697204057135896929364462059385135712,222421356446284632641672911082809074224,250697203903940817067798653040618521160,222421356446284632641672911082809082416,270713527387270262948265101883118862872,270713527387270262948265101883118862868,198370292438441198935690277158981624360,195628759697482980583875188299468800524,250775088510013923771095703570419720800,197041064442965768072607815167426093592,270635643008668638463656412983241146976,116521889874170797144532052914697863728,116521565355926623727626614827402068520,250775088435737521413972887076472300112,250775088435737521413972887076472308320,250775088435737521413972887076472308304,270635642855473558602090603964474540616,198453369187868271167925420031524430384,250775088435737521413973150959262982680,198370292438441198935690277158981698088,195628759697482980583875188299468874252,270635642934392236106533596489293742688,270635642934392236106533596489293742672,270635642925107685811893244427550310984,120236004720791491327713161157359944240,270635642855473558602090603964474581600,270635642850831283454770427933602865744,270635642855473558602090603964474581576,270635642840966448766715053868000469572,120236004720791491327713161157359952432,270635642855473558602090603964474581544,250697204057135896929364462059385258576,250697204052493621782044286028513542728,250697203982859494572241645565437813328,250697203973574944277601293503694381640,120236004720791491327713161157359968816,250697203903940817067798653040618652232,250697203889433707232423102944144540228,120236004720791491327713161157359977008,250697203903940817067798653040618652200,197041064442965768072607815167426200088,195628759697482980583875188299468939788,270635643008668638463656412983241261664,270635643008668638463656412983241261648,270635642999093945972308549919568347716,270635643008668638463656412983241261616,270635642999093945972308549919568347684,270635642934392236106533596489293816416,270635642934392236106533596489293816400,270635642925107685811893244427550384712,270635642920175268467865557394749186628,270635642934392236106533596489293816368,270635642925107685811893244427550384664,270635642920175268467865557394749186580,270635642776264738900940100437726003808,270635642771622463753619924406854287952,270635642776264738900940100437726003780,270635642756788943946948424433209508418,270635642776264738900940100437726003760,270635642776264738900940100437726003748,270635642775358044536229128556696371746,270635642771622463753619924406854287892,270635642756788943946948424433209508358,250697204057135896929364462059385332320,250697204057135896929364462059385332304,250697204047561204438016598995712418372,250697204057135896929364462059385332272,250697204047561204438016598995712418340,250697203982859494572241645565437887056,250697203973574944277601293503694455368,250697203968642526933573606470893257284,250697203982859494572241645565437887024,250697203973574944277601293503694455320,250697203968642526933573606470893257236,250697203824731997366648149513870074436,250697203805256202412656473509353579074,250697203824731997366648149513870074416,250697203824731997366648149513870074404,250697203823825303001937177632840442402,250697203820089722219327973482998358548,250697203805256202412656473509353579014,198453369187868271167925420031524569648,89937654482906348300720624787780108824,198287215688723984506747623284509614628,89939901942931145546923435786341302808,89936680927303401736582938625747567124,196957987693248553643665161292954067476,194216454951963925320554122556270576134,270713527456904390158067742346194854412,270713527456904390158067742346194854410,270635642925107685811893244427550474776,270635642924237259221770711421762028052,270713527456904390158067742346194862604,270635642920175268467865557394749284884,270635642918978431906447074511790170642,270635642756788943946948424433209606662,270635643008668638463656412983241384496,270635643008668638463656412983241384488,270635643008070220182947171541761827362,270635643004026363316336236952369676840,270635643003446078922921214948510712356,270635643003137802838919484508960637474,270713527293844475608446559261825876504,270713527293844475608446295379035210252,270713527293844475608446559261825876490,270713527293844475608446559261825876486,270635642994143394740986643449146696226,270635642992926157556362163698864415265,270713527387270262948332391994739057176,270635642697037785312495377473356882450,270635642994086726343192207706582344209,270713527293844475608446295379035218444,270635642696747643115787866471427400202,270635642695820548127870897723074601475,270635642672609172391270017568716030467,135209897030587343500039713029595283808,270635641820246200749839651208436597040,180472098137506849109463264757176566176,180466905845600074438976255360443842960,180472098137506849109463264757176574368,180466905845600074438976255360443851152,180461713549051024621169069932839412104,160538914389993678733214233353704423872,180472098137506849109463264757176582560,180466905845600074438976255360443859344,180461713549051024621169069932839420296,160538914389993678733214233353704432064,180472098137506849109463264757176590752,180466905845600074438976255360443867536,180456521252211832606654373503305507204,155070793720627712772027440236935774544,155070789923246642264123446983872217368,270635643004026363316484539080724193608,270635643004026363316484539080724193548,180477287904015943637774513359695921600,160528529880456531749363031054186463632,180461711019011069331673133107754320264,135215455282328531979738392429201211744,180477287904015943637774513359695929792,180472095612109168967287503962963206560,160528529880456531749363031054186471824,180461711019011069331673133107754328456,180477287904015943637774513359695937984,180472095612109168967287503962963214752,160528529880456531749363031054186480016,180461711019011069331673133107754336648,180456518722171877317158436678220415364,180477287904015943637774513359695946176,160528529880456531749363031054186488208,180461711019011069331673133107754344840,180456518722171877317158436678220423556,180477287904015943637774513359695954368,160528529880456531749363031054186496400]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x8H : Skips 8 (drop8x8.map wordOf) := rejects (by decide +kernel)

def drop8x9 := entries [180461711019011069331673133107754353032,180451326425314551415349520811065917826,135219286533438515037337307189416354096,135220646311536466874285409015994057056,133802154574431363140275474044547834160,270635643004026363316484539080724267400,270635643004026363316484539080724267304,270635643004026363316484539080724267276,270635641820246200749839651208436736416,135208923489781648691283926860323184992,133796963545223428246881361370175856976,270635641820246200749839651208436736304,270635641820246200749839651208436736296,270635641815603925602519475177565028768,270635641815603925602519475177565028744,270635641815603925602519475177565028656,270635641815603925602519475177565028648,270635641815603925602519475177565028644,270635641815603925602519475177565028620,89938627954077916176374931599620170008,270635643008378496267097204109666550148,270635643008378496267097204109666550084,270635643008378496267097204109666550036,270635643008378496267097204109666550022,270635642998187251607745880166893494660,270635642998187251607745880166893494596,270635642998187251607745880166893494534,270635642998187251607745880166893494533,180496760279934289863565897504482279648,180496759017235449792478017107375571152,180496757749894334574069960679397146824,180496112515429333395483253788740837584,180496108718048262887579260535677280408,180495787997185159978577815701445050568,180495785467145204689081878876359917720,180495782931882689858850744016544104588,180496805439986922983780650830430904768,180496156487059528801732943211530199440,180495831968815355384827505124234404232,250696536163725901681146850612238786912,180496805439986922983780650830430912960,180496481000661427071318205267954287008,180496156487059528801732943211530207632,180495831968815355384827505124234412424,97898419032641081476494436512727744848,180496805439986922983780650830430921152,180496481000661427071318205267954295200,180496156487059528801732943211530215824,180495831968815355384827505124234420616,180495507450281039771214556035009143172,180496805439986922983780650830430929344,180496156487059528801732943211530224016,180495831968815355384827505124234428808,180495507450281039771214556035009151364,97882842147636207170393056260786159896,180496805439986922983780650830430937536,180496156487059528801732943211530232208,180495831968815355384827505124234437000,180495182931728590270307387508163289474,135205029252282467099137965689286910176,270635641820246200749839651208436867248,270635641820246200749839651208436867240,197602174763778870615957835612188278992,197602175877924905972800083021400080560,197602175720087550963914097971761741976,180477334326767416826771339257909854656,270635337584102145974783291999667601824,250774420616603928522797607872120209760,180477334326767416826771339257909862848,160528206629553473532418922913345823120,135210910754926713519079592124090409312,180477334326767416826771339257909871040,160523014333004423714611737485741392264,135210910754926713519079592124090417504,180477334326767416826771339257909879232,250774420616603928522797607872120234336,97882842147636207170393056260786233624,180477334326767416826771339257909887424,250774420616603928522797607872120242528,218786747125738855073205060536219230416,218786742149219897145976355441739849880,218786746809193718465310557431154106516,180466949817230269842920136958391910800,160523014333004423714611737485741425032,99154305835299193204293137899524751696,99153332285208948100896999668509081880,99153007766674632487284050579283804436,180466949817230269842920136958391918992,99154305835299193204293137899524759888,99153981321697294934707875843100680496,99153332285208948100896999668509090072,99153007766674632487284050579283812628,180466949817230269842920136958391927184,99154305835299193204293137899524768080,99153332285208948100896999668509098264,99152683248122182986376882052437950738,175008889139157277448679108053845467336,175008886609117322159183171228760334488,175008884073854807328952036368944521356,270635643008378496267097204109666746564,270635643008378496267097204109666746516,270635643008378496267097204109666746502,180475042895112424433726177373099991488,180464658306656599945431982548762829200,180461757520681220025112951530787512712,180454273712978215916402589689694986628,174993316051533473356486737380221460808,174982931463077648868192542555884298520,174972546869399264839163149696816455948,180461757520681220025112951530787520904,270635338772234441492040844900897472900,180461757520681220025112951530787529096,250696536163725901681146850612238967136,75301867623160650074610218329604972872,174984452272415910957577109895608623384,180461757520681220025112951530787537288,250696536163435759484439339610309493088,250696536163435759484439339610309493060,197576215820358127111058197360994787728,180461757520681220025112951530787545480,197576215746081724753935380867047334224,97882842147636207170393056260786331928,197576215429536588146040877761982210324,180461757520681220025112951530787553672,97877649850797015155878359831252418836,180461757520681220025112951530787561864,174984451955870774349682606790543532312,75281098441026441557286630646200000780,180461757520681220025112951530787570056,218760786983740696969577473314334581136,250774420616603928522797607872120365408,218760786904822019465134480789515411792,99128993393684566096388262966965969176,218760779481824058900173007425641783572,218760786508705385410205085405289783570,250774420616603928522797607872120373600,99128993393684566096388262966965977368,250774420616603928522797607872120381792,67341752025773031963237879708445204748,270635643008650504576510495673975734658,250774420616603928522797607872120389984,270635643008650504576510495673975734594,270635643008650504576510495673975734546,270635643008650504576510495673975734538,270635643008650504576510495673975734531,270635643008013551785301037927552426370,250774420616603928522797607872120398176,270635643008013551785301037927552426306,270635643008013551785301037927552426258,270635643008013551785301037927552426243,180497672988366454483882862717957227168,180497671725667614412794982320850518672,250774420616603928522730053877709849136,270713223225402610530398849279917744832,180497639638261796135738256935550640784,180497629898768537058008944166690808456,250774420616603928522729789994919191136,197041064442965768072607815167426888216,180497672988366454483882862717957251744,180497671725667614412794982320850543248,180497670458326499194386925892872118920,270713223225402610530398849279917769408,180497659915719639630267159783205454496,180497651448209770918266079473195762320,180497650180868655699858023045217337992,250696231927581846905874635280704815712,198744176084100476041335738312066023984,198738983787551426223528552884461584936,270713223225402610530398849279917777600,270713223225402610530398849279917777568,180497639638261796135738256935550673552,180497629898768537058008944166690841224,93926311935861933341600980437772231248,270713223225402610530398849279917785792,270713223225402610530398849279917785760,270713223225402610530398849279917785744,180497619356161677493889178057024176776,180497608348747018804336786856326955652,250696231927581846905942189275115397680,250696231922939571758622013244243681832,93925338469332641166669171868090745392,93924689432844294332858295693499154968,198453369187868271167925420031525257776,198406676794485412441908157425162388008,198370292438441198935690277158982525480,198318407747929005998450807121156252196,197041064442965768072607815167426970136,195628759697482980583875188299469709836,180497680118901080767673246136912872128,180497672988366454483882862717957341856,180497671725667614412794982320850633360,180497669190695241779271358462964302468,250696536163725901680930994489474187872,200073402812234791686010143875643245136,200063018218846549853688262018504884804,270713223225402610530398849279917859520]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x9H : Skips 8 (drop8x9.map wordOf) := rejects (by decide +kernel)

def drop8x10 := entries [180497639638261796135738256935550755472,180497629898768537058008944166690923144,180497628631137279642893376736783016580,250696536163725901680930994489474196064,89938627954077915899673770493977338392,270713223225402610530398849279917867712,270713223225402610530398849279917867664,180497599073771416655332588176568271492,180497586798689232776076190670721958530,250696536154151209189583131425801290336,250696536163725901680998548483884769888,250696536163725901680998548483884769872,250696536154151209189650685420211855940,199782597178701426883687705992209171024,199735903522619728086582562988739592776,199730711225780536072067866559205671492,197253991407895944018929202022147490352,89937979001150521717626062875076657688,199616443679557140222509909245194216004,199559365429470647425079423505486127682,270713526273124227591490144585527927344,89939901942931145546923435786342056472,89936680927303401736582938625748320788,196957987693248553643665161292954821140,194216454951963925320554122556271329798,250774420616603928522797607872120594992,250774115192037436033708630765781500496,270713222036980172816366231382348128960,270713222036980172816366231382348128928,250774420616603928522797343989329945184,197041064442965768072607815167427084824,270635643008668638463656412983242138272,270635641820246200749691349080082891456,270635641820246200749691349080082891424,250696536163725901680939702621566288480,250696231927581846905942189275115569712,250696231922939571758622013244243853864,95255539852418686700240449904508822160,250696536163725901680939702621566296672,197425641741191077652002434408416436816,250696536163725901680939702621566304864,250696534975303463967033484580725629488,250696534970661188819713308549853913640,250696536163725901680939702621566321248,250696230739159409191977125371956347440,250696230734517134044656949341084631592,250696536163725901680939702621566329440,95254890973767695152016719885198877264,95254566460165796882431457828774797872,95253917423677450048620581654183207448,250696536163725901680939702621566337632,197253991723570654036701172121424306736,198453369187868271167925420031525478960,198406676794485412441908157425162609192,198370292438441198935690277158982746664,198318407747929005998450807121156473380,197041064442965768072607815167427191320,195628759697482980583875188299469931020,270635643008668638463656412983242252960,270635643008668638463656412983242252944,270635642999093945972308549919569339012,250774420616603928522797607872120742448,250774420616603928522797607872120742436,270635641820246200749691349080083006144,270635641820246200749691349080083006112,270635641820246200749691349080083006096,270635641810671508258343486016410092164,250774420616603928522797343989330084448,270635641820246200749691349080083006032,270635641810671508258343486016410092100,270635641820246200749691349080083006000,270635641810671508258343486016410092068,250774420616603928522797343989330092736,270635337584102145974567435876903166624,197430833726707692599501641888529130128,250774420616603928522797343989330092640,197425641434800917928870816370883306064,89938627954077915899673770493977567768,250774420616603928522797343989330100928,270635337574527453483219572813230260896,250774420616603928522797343989330100832,250774420616603928522797343989330100816,270635337584102145974634989871313740448,270635337584102145974634989871313740432,270635337574527453483287126807640826500,250774420616603928522797343989330109024,250774420616603928522797343989330109008,250774420616603928522797343989330108996,250774420616603928522797607872120775216,250774420616603928522797607872120775204,201111825095258180242327175458945794704,201065439546978009086453619316235993736,201060247250138817071938922886702072452,250774420616603928522797343989330117216,250774420616603928522797343989330117200,250774420611961653375477167958458401352,250774420616603928522797343989330117188,89938303514752419987211324931500966424,200945671596113893581149378711930839684,200888901453828928424950479832982528642,250774420616603928522797343989330125408,250774420616603928522797343989330125392,250774420616603928522797343989330125380,250774420616585794635503124551709532738,250774420616603928522797343989330125360,89939901942931145546923435786342285848,89936680927303401736582938625748550164,196957987693248553643665161292955050516,194216454951963925320554122556271559174,270713223225402610530331295285507596992,270713223225402610530331295285507596944,250696536163725901680939702621566476896,218698480623729513754907093278389772880,218698480391615756388898291734803980824,218698480312406936687747788208055329300,250696536159083626533678372453013340744,250696536158503342140263350449154376260,270713526273124227591490144585528197680,218698480391615756388898291734803989016,218698480312406936687747788208055337492,195628759697482980583875188299470037516,270713223220760335383011119254635905728,270635643008668638463656412983242359440,250696536163725901680939702621566501472,96584118890324453233022654629394612816,96583145340234208129626516398378943000,96582820821699892516013567309153665556,270713223220760335383011119254635913920,270713223220760335383011119254635913864,250696536163725901680939702621566509664,196096410180448333647168596828296421960,196086025591992509158874402003959259672,196075640998314125129845009144891417100,270713223220760335383011119254635922112,270713223220760335383011119254635922064,270713223220760335383011119254635922056,270635642999093945972308549919569461892,250696536163725901680939702621566517856,250696536163725901680998548483885097552,250696536163725901680998548483885097544,250696536163435759484291037481955615300,250696536163725901680998548483885097520,250696536154151209189650685420212191812,250696536153244514824939713539182559810,270713526273124227591490144585528246832,270713526273124227591490144585528246824,250696536154151209189650685420212191780,270713223220760335383011383137426604556,270713223220760335383011383137426604554,197041064442965768072607815167427355160,270713223220760335383011383137426612748,196957987693248553643665161292955140628,194216454951963925320554122556271649286,250774420616603928522729789994919690944,270635337584102145974576144008995308192,270635643004026363316336236952370709136,270635643004026363316336236952370709128,270635643003446078922921214948511744644,250774420616603928522729789994919690848,250774420616603928522729789994919690832,218537210361956481840234383867073167920,218693288099708981718389380066446049816,270635338767882308541279877743601427080,270635338767302024147864855739742462596,250774420616603928522729789994919699040,250774420616603928522729789994919699024,250774420616603928522729789994919699016,250774420616313786326022278992990216772,250774420616603928522729789994919698992,195628759697482980583875188299470135820,250774420611961653375409613964048007872,270635337584102145974576144008995340960,270635643008668638463656412983242457744,270635643008668638463656412983242457736,270635643008378496266948901981312975492,250774420611961653375409613964048007776,270635643008668638463656412983242457680,270635641820246200749691349080083202608,96583145340234208129626516398379041304,96582820821699892516013567309153763860,250774420611961653375409613964048016064,270635337584102145974576144008995349152,270635643004026363316336236952370750096,270635643004026363316336236952370750088,270635643003446078922921214948511785604,250774420611961653375409613964048015968,250774420611961653375409613964048015944,270635641815603925602371173049211494952,196086029082983419943502961098576568856,250774420611961653375409613964048024256,270635337584102145974576144008995357344,270635642999093945972308549919569560208,270635642998803803775601038917640077960,270635642999093945972308549919569560196,270635642998187251607597578038539928194,250774420611961653375409613964048024160]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x10H : Skips 8 (drop8x10.map wordOf) := rejects (by decide +kernel)

def drop8x11 := entries [250774420611961653375409613964048024144,250774420611961653375409613964048024136,270635642999093945972308549919569560132,270635641810671508258343486016410305072,270635641810671508258343486016410305060,270635338772524583688600053774473192080,270635338772524583688600053774473192072,270635338772234441491892542772543709828,250774420611961653375409613964048032352,250774420611961653375409613964048032336,250774420611961653375409613964048032328,250774420611961653375409613964048032324,270635337584102145974634989871313936944,197326985808832933191475496035766985240,197321793511993741176960799606233063956,270635338767882308541279877743601484424,270635338767302024147864855739742519940,250774420611961653375409613964048040544,250774420611961653375409613964048040528,250774420611961653375409613964048040520,250774420611961653375409613964048040516,250774420611961653375409613964048040488,270635338762949891197252190710800294532,270635338762043196832541218829770662530,250774420611961653375409613964048048736,250774420611961653375409613964048048720,250774420611961653375409613964048048712,250774420611961653375409613964048048708,250774420611943519488115394526427456066,250774420611961653375409613964048048688,250774420611961653375409613964048048680,270635337574527453483287126807641039396,197041064442965768072607815167427461656,250774420611961653375409877846838723084,196957987693248553643665161292955247124,194216454951963925320554122556271755782,270635338772524583688541207912154669760,270635643004026363316336236952370815632,270635643004026363316336236952370815624,270635643003446078922921214948511851140,270635643004026363316336236952370815584,270635643004026363316336236952370815568,270635643004026363316336236952370815560,270635643003446078922921214948511851076,99046241162501667281058558181719679512,218677711130272728170136304400033653268,196075644331177538709006735927460766220,270635338772524583688541207912154677952,270635642999093945972308549919569625744,270635642998803803775601038917640143496,270635642999093945972308549919569625732,270635642998187251607597578038539993730,270635642999093945972308549919569625696,270635642999093945972308549919569625680,270635642998803803775601038917640143432,270635642999093945972308549919569625668,270635642998187251607597578038539993666,99046241162501667281058558181719687704,270635642999093945972308549919569625620,218677711049830804133244872968076280338,270635338767882308541279877743601541768,270635338767302024147864855739742577284,270635338767882308541279877743601541728,270635338767882308541279877743601541712,270635338767882308541279877743601541704,270635338767302024147864855739742577220,99046241162501667281058558181719695896,270635338762949891197252190710800351876,270635338762043196832541218829770719874,270635338762949891197252190710800351840,270635338762949891197252190710800351824,270635338762659749000544679708870869576,270635338762949891197252190710800351812,270635338762043196832541218829770719810,99046241162501667281058558181719704088,270635338762949891197252190710800351764,250696536163725901680998548483885277768,250696536163435759484291037481955795524,250696536163725901680998548483885277736,250696536163435759484291037481955795492,250696536159083626533678372453013570120,250696536158503342140263350449154605636,270713526273124227591490144585528427056,250696536159083626533678372453013570088,250696536158503342140263350449154605604,99046241162501667281058558181719720472,250696536154151209189650685420212380228,250696536153244514824939713539182748226,270713526273124227591490144585528435248,270713526273124227591490144585528435240,250696536154151209189650685420212380196,250696536153244514824939713539182748194,99046241162501667281058558181719728664,250696536154151209189650685420212380180,98656617663898038174606310394453361164,195628759697482980583875188299470283276,194216454951963925320554122556271837702,270635338772524583688541207912154751680,270635643008668638463656412983242613392,270635643008668638463656412983242613384,270635643008070220182947171541763056258,270635643008668638463656412983242613344,270635643008668638463656412983242613328,270635643008668638463656412983242613320,270635643008070220182947171541763056194,270635643008668638463656412983242613272,270635643008070220182947171541763056146,270635338772524583688541207912154759872,270635643004026363316336236952370905744,270635643004026363316336236952370905736,270635643003446078922921214948511941252,270635643003137802838919484508961866370,270635643004026363316336236952370905696,270635643004026363316336236952370905680,270635643004026363316336236952370905672,270635643003446078922921214948511941188,270635643003137802838919484508961866306,270635643004026363316336236952370905624,270635643003446078922921214948511941132,270635643003137802838919484508961866250,270635338772524583688541207912154768064,270635642994143394740986643449147925136,270635642993853252544279132447218442888,270635642994143394740986643449147925122,270635642992926157556362163698865644161,270635642994143394740986643449147925088,270635642994143394740986643449147925072,270635642993853252544279132447218442824,270635642994143394740986643449147925058,270635642992926157556362163698865644097,270635642994143394740986643449147925016,270635642994143394740986643449147925010,270635642994086726343192207706583573009,270635642993853252544279132447218442762,270635642992926157556362163698865644035,270635338772524583688600053774473347728,270635338772524583688600053774473347720,270635338771926165407890812332993790594,270635338772524583688600053774473347680,270635338772524583688600053774473347664,270635338772524583688600053774473347656,270635338771926165407890812332993790530,270635338772524583688600053774473347608,270635338771926165407890812332993790482,270635338767882308541279877743601640072,270635338767302024147864855739742675588,270635338766993748063863125300192600706,270635338767882308541279877743601640032,270635338767882308541279877743601640016,270635338767882308541279877743601640008,270635338767302024147864855739742675524,270635338766993748063863125300192600642,270635338767882308541279877743601639960,270635338767302024147864855739742675468,270635338766993748063863125300192600586,270635338757999339965930284240378659458,270635338756782102781305804490096378497,270635338757999339965930284240378659424,270635338757999339965930284240378659408,270635338757709197769222773238449177160,270635338757999339965930284240378659394,270635338756782102781305804490096378433,270635338757999339965930284240378659352,270635338757999339965930284240378659346,270635338757942671568135848497814307345,270635338757709197769222773238449177098,270635338756782102781305804490096378371,250696536163725901680998548483885376080,250696536163725901680998548483885376072,250696536163127483400289307042405818946,250696536163725901680998548483885376048,250696536163725901680998548483885376040,250696536163127483400289307042405818914,250696536163725901680998548483885376024,250696536163127483400289307042405818898,250696536159083626533678372453013668424,250696536158503342140263350449154703940,250696536158195066056261620009604629058,270713526273124227591490144585528525360,250696536159083626533678372453013668392,250696536158503342140263350449154703908,250696536158195066056261620009604629026,250696536159083626533678372453013668376,250696536158503342140263350449154703884,250696536158195066056261620009604629002,250696536149200657958328778949790687810,250696536147983420773704299199508406849,270713526273124227591490144585528533552,270713526273124227591490144585528533544,250696536149200657958328778949790687778,250696536147983420773704299199508406817,250696536149200657958328778949790687768,250696536149200657958328778949790687762,250696536149143989560534343207226335761,250696536148910515761621267947861205514,250696536147983420773704299199508406787]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x11H : Skips 8 (drop8x11.map wordOf) := rejects (by decide +kernel)

def drop8x12 := entries [197041064442965768072607815167427641880,196989488895192318429639653826628583956,67340454036067148473970623807380947468,196874910943513205327428287980862611986,67343026014626261333786383895167418892,67339480480409800247950279332486627850,195545682947747632267638314987377582602,192804150206442603321321279383370924547,218257135010788668302397019266207392268,218257135010788668302397019266207392266,218257134971505001583338273805747298825,270713527461256523108680407375138464262,270713527461256523108680407375138464261,270635643003446078922921214948512055820,270635643003391677261038556635650277898,270713527461256523108680407375138472454,270635643003137802838919484508961989130,270635643003063000553830829328777044489,270635642992926157556362163698865766915,270635643008668638463656412983242760728,270635643008668638463656412983242760724,270635643008631237321112085393150288401,270635643008378496266948901981313286676,270635643008342228492360463106072101394,270635643008322961237110354953600221713,270713527451065278449329083432365441548,270713527451065278449328819549574775302,270713527451065278449329083432365441541,270713527451065278449329083432365441539,270635643007760810730989552387361858065,270713527456904390158135032457816171020,270635642989191710141708848263874994697,270713527451065278449328819549574783494,270635642989173576254414628826254402053,267899951601328101156959114105588826528,267899951448133021295393305086822203784,112531586841447805877629375375566979376,157875570575393854568559359327477981408,270708640594206383122904800051454828752,157865185986938030080265164503140819144,270697650063502404097292662529020952976,250759534362872720154052575524749869336,266631819293871784470420512061310149056,266626951515566908072693802458297704800,266626951441290505715570985964350251344,266626951283163008509977489912782430532,89934710913723206057907345488250708248,203079702985161780396278204463965062016,270708640668482785480031838670052967232,203069319738323473483514882561553777440,270713527293844475608509891131587216136,203048550556171131078897075440528179970,270702536930842686279843334849044726464,250774803288628871812102666949668946592,270713527293844475608509891131587216008,250774803288628871812102666949668946562,270713527293844475608509891131587215944,112536777870655745199394969652652196400,270713527293844475608509891131587215884,270713527293844475608509891131587215882,157875570575393854568559359327478014176,269462489348158024489617092884360650960,157865185986938030080265164503140851912,267899951527051698799836561494432080024,157875570575393854568559359327478022368,267899951527051698799836561494432088272,157865185986938030080265164503140860104,157859993690098838065750468073606938820,267899951527051698799836561494432088216,267899951527051698799836561494432088212,267899951527051698799836297611641430464,250774802100206434098137603046509715872,267899951527051698799836297611641430416,267899951527051698799836297611641430408,186869276292236360633469491534006133088,186869235737320673644411685838696554800,186869215455220555002562606960170049832,267899951527051698799836297611641438656,267899951527051698799836297611641438624,267899951527051698799836297611641438608,267899951527051698799836297611641438600,267899951526761556603128786609711956356,267899951527051698799836297611641438560,267899951527051698799836297611641438544,144157159811562582548922699753285828936,208083776631453443828956764003146744112,186869215455220555002562606960170058024,186869195172830294164006017079714070820,267899951527051698799836297611641446848,250774802100206434098137603046509732256,267899951527051698799836297611641446800,267899951527051698799836297611641446792,267899951526453280519127056170161889666,267899951527051698799836297611641446752,267899951527051698799836297611641446736,267899951527051698799836297611641446728,267899951526453280519127056170161889602,267899951527051698799836297611641446704,267899951527051698799836297611641446696,267899951526453280519127056170161889570,267899951527051698799836297611641446680,267899951526453280519127056170161889554,67337834985418321844770293597075497228,250774802100206434098133380921859080752,266648913562215862699539743380170973792,269451498817454045465090041397146395216,266648913562215862699539743380170982080,266648913562215862699539743380170982048,266648913562215862699539743380170982032,266648913557573587552219567349299266184,266648913562215862699539743380170981984,266648913562215862699539743380170981968,266648913557573587552219567349299266120,121648574326060249333206143789168706096,266648913562215862699539743380170990272,266648913562215862699539743380170990240,266648913562215862699539743380170990224,266648913552641170208191880316498076292,266648913562215862699539743380170990176,266648913562215862699539743380170990160,266648913552641170208191880316498076228,266648913562215862699539743380170990128,266648913552641170208191880316498076196,89939901942931140657306474487876805144,208064225968207013707758656605586063968,165382975195085543334742329131708580424,250774802095564158950813204890987397680,250774802095564158950813204890987397672,250774802095564158950813204890987397668,250774802095564158950813204890987397644,267877970539920143101267831180323070656,267877970539920143105591286822598746784,267877970465643740748468470328651293328,267877970386725063244025477803832124040,208064225968207013707758656605586072160,183130781999175597780635063726603641392,245059079483778545567393128246262506024,267877970539920143101267831180323078848,267877970539920143105591286822598754976,267877970465643740748468470328651301520,267877970386725063244025477803832132232,267877970307516243542874974277083480708,208064225968207013707758656605586080352,208064224705508173636670776208479371856,144157180014744023686328786106993230408,183130781999175597780635063726603649584,267877970539920143101267831180323087040,267877970539920143105591286822598763168,267877970465643740748468470328651309712,267877970386725063244025477803832140424,267877970307516243542874974277083488900,208064225968207013707758656605586088544,208064224705508173636670776208479380048,183130781999175597780635063726603657776,245059079469851720125432600153647374888,245059079468691151338602556145929445924,267877970539920143101267831180323095232,267877970539920143105591286822598771360,267877970465643740748468470328651317904,267877970386725063244025477803832148616,267877970228289289954430251312714252930,208064225968207013707758656605586096736,208064224705508173636670776208479388240,208064223438167058418262719780500963912,208064220902886409700737365483064558146,183130781999175597780635063726603665968,67343026014626256444169422596701585932,203079702985161780396278204463965184896,203074511955953845796879075464339170112,203069319738323473483514882561553900320,203064127446416698813027873164821177104,203053742853028456980705991307682816772,250774802100206434098137603046509814464,250774802100206434098137603046509814432,250774802100206434098137603046509814416,250774802100206434098137603046509814404,267877970539920143105591286822598779488,267877970465643740748468470328651326032,267877970307516243542874974277083505220,250774802100206434098137603046509814320,250774802100206434098137603046509814308,89939901942931140657306474487876854296,203079702985161780396278204463965193088,203074511955953845796879075464339178304,203069319738323473483514882561553908512,203064127446416698813027873164821185296,203058935149867648995220687737216746248,203053742853028456980705991307682824964,250774802095564158950813204890987446976,250774802095564158950813204890987446944,250774802095564158950813204890987446928,250774802095564158950813204890987446920,250774802095564158950813204890987446916,267877970539920143105591286822598787680,267877970465643740748468470328651334224,267877970386725063244025477803832164936]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x12H : Skips 8 (drop8x12.map wordOf) := rejects (by decide +kernel)

def drop8x13 := entries [267877970307516243542874974277083513412,250774802095564158950813204890987446832,250774802095564158950813204890987446824,250774802095564158950813204890987446820,250774802095564158950813204890987446796,203079702985161780396278204463965201280,203074511955953845796879075464339186496,203069319738323473483514882561553916704,203064127446416698813027873164821193488,203058935149867648995220687737216754440,203048550556171131078897075440528319234,267877970539920143101267831180323119808,267877970539920143105591286822598795936,267877970465643740748468470328651342480,267877970386725063244025477803832173192,267877970228289289954430251312714277506,267877970539920143105591286822598795872,267877970465643740748468470328651342416,267877970386725063244025477803832173128,267877970228289289954430251312714277442,206657416497941041424802900821082825264,206657415230599926206394844393104400936,206657412695319277488869490095667995170,67343026014626256444169422596701610508,203079702985161780396278204463965209472,203074511955953845796879075464339194688,203069319738323473483514882561553924896,203064127446416698813027873164821201680,270713527451065278449392415302125552388,203043358259312671809132270858522526465,250774802100206434098137603046509839040,250774802100206434098137603046509839008,250774802100206434098137603046509838992,270713527451065278449392415302125552260,250774802100206434098137603046509838977,267877970539920143105591286822598804064,267877970465643740748468470328651350608,270713527451065278449392415302125552196,267877970149061202998029639633493754433,250774802100206434098137603046509838896,270713527451065278449392415302125552164,250774802100206434098137603046509838881,89939901942931145379672939765336048152,270713527451065278449392415302125552134,270713527451065278449392415302125552133,203079702985161780396278204463965217664,269462489417792151700504819382656115520,203069319738323473483514882561553933088,203064127446416698813027873164821209872,269462489417792151700504819382656115464,203053742853028456980705991307682849540,270702536930842686279843334849044882112,267899951601328101156815561867466580640,267899951527051698799692745373519127184,267899951448133021295249752848699957896,267899951368924201594099249321951306372,267899951601328101156815561867466580576,267899951527051698799692745373519127120,269451498887088172674892681860222231112,267899951368924201594099249321951306308,246516232756798146857910628186281157168,121311075115363863238221555427084280360,203079702985161780396278204463965225856,269462489254732237150883636298287104832,203069319738323473483514882561553941280,269462489254732237150883636298287104776,203048550556171131078897075440528343810,270702536930842686279843334849044890304,267899951601328101156815561867466588832,267899951448133021295249752848699966088,267899951289697248005654526357582070402,267899951601328101156815561867466588768,269451498724028258125271498775853220424,267899951289697248005654526357582070338,246516232756798146857910628186281165360,67343026014626256444169422596701635084,203079702985161780396278204463965234048,203074511955953845796879075464339219264,203069319738323473483514882561553949472,203064127446416698813027873164821226256,203058935149867648995220687737216787208,270702536856566283922716296230446785216,267899951601328101156815561867466597024,270702536856566283922716296230446785168,267899951448133021295249752848699974280,267899951601328101156815561867466596960,228317736728199598300258935460633731664,267899951448133021295249752848699974216,228323555393007450864162821546535248432,203079702985161780396278204463965242240,203074511955953845796879075464339227456,203069319738323473483514882561553957664,203064127446416698813027873164821234448,203058935149867648995220687737216795400,203053742853028456980705991307682874116,267899951601328101156815561867466605248,267899951601328101156815561867466605216,267899951527051698799692745373519151760,267899951448133021295249752848699982472,267899951368924201594099249321951330948,267899951601328101156815561867466605152,267899951527051698799692745373519151696,267899951448133021295249752848699982408,267899951368924201594099249321951330884,246516232756798146857910628186281181744,203079702985161780396278204463965250432,203074511955953845796879075464339235648,203069319738323473483514882561553965856,203064127446416698813027873164821242640,203058935149867648995220687737216803592,203053742853028456980705991307682882308,267899951601328101156815561867466613440,267899951601328101156815561867466613408,267899951527051698799692745373519159952,267899951448133021295249752848699990664,267899951368924201594099249321951339140,267899951601328101156815561867466613344,267899951527051698799692745373519159888,267899951448133021295249752848699990600,267899951368924201594099249321951339076,228323551590984105208938652262599991856,228323551590984105208938652262599991848,100126503932541766513817130403866321432,203079702985161780396278204463965258624,203074511955953845796879075464339243840,203069319738323473483514882561553974048,203064127446416698813027873164821250832,203058935149867648995220687737216811784,203048550556171131078897075440528376578,267899951601328101156815561867466621632,267899951601328101156815561867466621600,267899951527051698799692745373519168144,267899951448133021295249752848699998856,267899951289697248005654526357582103170,267899951601328101156815561867466621536,267899951527051698799692745373519168080,267899951448133021295249752848699998792,267899951289697248005654526357582103106,246516232756798146857910628186281198128,67343026014626256444169422596701667852,203079702985161780396278204463965266816,203074511955953845796879075464339252032,203069319738323473483514882561553982240,203058935149867648995220687737216819976,203053742853028456980705991307682898692,203048550556171131078897075440528384770,270702536930552544083131601722464789184,267899951601328101156815561867466629792,267899951448133021295249752848700007048,270702536930552544083131601722464789124,267899951289697248005654526357582111362,267899951601328101156815561867466629728,267899951448133021295249752848700006984,267899951368924201594099249321951355460,267899951289697248005654526357582111298,246516232756798146857910628186281206320,267899951448133021295245530724049347112,267899951433625911459869980627575235084,267899951428675360228548074157153444362,203079702985161780396278204463965275008,203074511955953845796879075464339260224,203069319738323473483514882561553990432,203064127446416698813027873164821267216,203058935149867648995220687737216828168,203053742853028456980705991307682906884,203048550556171131078897075440528392962,267899951601328101156815561867466638016,267899951601328101156815561867466637984,267899951527051698799692745373519184528,267899951448133021295249752848700015240,267899951368924201594099249321951363716,267899951289697248005654526357582119554,267899951601328101156815561867466637920,267899951527051698799692745373519184464,267899951448133021295249752848700015176,267899951368924201594099249321951363652,267899951289697248005654526357582119490,246516232756798146857910628186281214512,267899951448133021295245530724049355304,121305882818524671223706858997550416420,267899951443490746147925354693177639448,267899951433625911459869980627575243276,267899951428675360228548074157153452554,203079702985161780396278204463965283200,203074511955953845796879075464339268416,203069319738323473483514882561553998624,203058935149867648995220687737216836360,203053742853028456980705991307682915076,203043358259312671809132270858522600193,267899951601328101156815561867466646208,267899951601328101156815561867466646176,267899951448133021295249752848700023432,267899951368924201594099249321951371908,267899951210469161049253914678361596545,267899951601328101156815561867466646112,267899951448133021295249752848700023368]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x13H : Skips 8 (drop8x13.map wordOf) := rejects (by decide +kernel)

def drop8x14 := entries [267899951368924201594099249321951371844,267899951210469161049253914678361596481,246516232756798146857910628186281222704,267899951448133021295245530724049363496,267899951433625911459869980627575251468,267899951423723675629270278971880382985,44746150086285104456443931830285246982,203079702985161780396278204463965291392,203074511955953845796879075464339276608,203069319738323473483514882561554006816,270713527386980120751620922750951244560,203058935149867648995220687737216844552,270713527386980120751620922750951244548,203048550556171131078897075440528409346,270702536930842686279843334849044955840,267899951601328101156815561867466654368,270713527386980120751620922750951244432,267899951448133021295249752848700031624,270713527386980120751620922750951244420,267899951289697248005654526357582135938,267899951601328101156815561867466654304,270713527386980120751620922750951244368,267899951448133021295249752848700031560,270713527386980120751620922750951244356,267899951289697248005654526357582135874,228321927731261554119173361390424703536,228321927731261554119173361390424703528,228321927731261554119173361390424703524,270713527386980120751620922750951244312,270713527386980120751620922750951244308,270713527386980120751620922750951244306,270713527386980120751620922750951244294,203079702985161780396278204463965299584,203074511955953845796879075464339284800,203069319738323473483514882561554015008,203064127446416698813027873164821291792,203058935149867648995220687737216852744,203053742853028456980705991307682931460,203043358259312671809132270858522616577,270702536930842686279843334849044964032,267899951601328101156815561867466662560,267899951527051698799692745373519209104,267899951448133021295249752848700039816,267899951368924201594099249321951388292,267899951210469161049253914678361612929,267899951601328101156815561867466662496,267899951527051698799692745373519209040,267899951448133021295249752848700039752,267899951368924201594099249321951388228,267899951210469161049253914678361612865,246516232756798146857910628186281239088,121311075115363863533369443014251143720,44746150086285104456443931830285263366,203079702985161780396278204463965307776,203074511955953845796879075464339292992,203069319738323473483514882561554023200,203058935149867648995220687737216860936,270713527460891578626947573062784287490,270702536930842686279843334849044972224,267899951601328101156815561867466670752,267899951448133021295249752848700048008,270713527460891578626947573062784287362,267899951601328101156815561867466670688,267899951448133021295249752848700047944,270713527460891578626947573062784287298,246516232756798146857910628186281247280,270713527460891578626947573062784287266,67343026014626261166535887874160886284,270713527460891578626947573062784287235,203079702985161780396278204463965315968,269462489422434426847824995413527929664,203069319738323473483514882561554031392,203064127446416698813027873164821308176,203058935149867648995220687737216869128,270702536856566283921635432319877948096,250774131681398758707595928676795196064,270702536856566283921635432319877948048,250774131681398758707595928676795196000,269451498817454045464004955361927012944,250774131681398758707595928676795195952,250774131681398758707595928676795195944,250774131681398758707595928676795195928,203079702985161780396278204463965324160,269462489417792151700504819382656222016,203069319738323473483514882561554039584,203064127446416698813027873164821316368,269462489417792151700504819382656221960,203053742853028456980705991307682956036,267899951601328101156815561867466687168,267899951601328101156815561867466687136,265075385136129155624503649557417345680,267899932586569097733374539416918606432,263824366032857243086006046631225770568,208053806920142770663959512441640239664,208053786638042652022110433563113734696,208053766355652391183553843682657747492,203079702985161780396278204463965332352,203074511955953845796879075464339317568,203069319738323473483514882561554047776,203064127446416698813027873164821324560,203058935149867648995220687737216885512,203048550556171131078897075440528450306,267899951601328101156815561867466695360,250774131681398758707595928676795212448,250774131681398758707595928676795212432,250774131681398758707595928676795212384,250774131681398758707595928676795212336,250774131681398758707595928676795212328,250774131681398758707595928676795212322,250774131681398758707595928676795212312,250774131681398758707595928676795212306,67343026014626256444169422596701741580,203079702985161780396278204463965340544,269462489348158024490702178919580500800,203069319738323473483514882561554055968,269462489348158024490702178919580500752,203058935149867648995220687737216893704,270702536856566283921635432319877972672,250774131681398758707591706552144560800,270702536856566283921635432319877972624,250774131681398758707591706552144560736,250774131681398758707591706552144560688,250774131681398758707591706552144560680,250774131681398758707591706552144560664,203079702985161780396278204463965348736,203074511955953845796879075464339333952,203069319738323473483514882561554064160,203064127446416698813027873164821340944,203058935149867648995220687737216901896,203053742853028456980705991307682980612,269451498733893092812241786806236160704,267899951601328101156815561867466711712,265075385136129155624503649557417370256,267899932586569097733374539416918631008,269451498733893092812241786806236160584,208053806920142770663959512441640264240,208053786638042652022110433563113759272,208053766355652391183553843682657772068,203079702985161780396278204463965356928,203074511955953845796879075464339342144,203069319738323473483514882561554072352,203064127446416698813027873164821349136,203058935149867648995220687737216910088,203048550556171131078897075440528474882,267899951601328101156815561867466719936,250763464253045033165154675915214897824,250763464253045033165154675915214897808,267899932586569097733374539416918639200,208053806920142770663959512441640272432,208053786638042652022110433563113767464,208053746073243996457703034364581200418,67343026014626256444169422596701766156,203079702985161780396278204463965365120,269462489254732237150883636298287244096,203069319738323473483514882561554080544,203064127446416698813027873164821357328,269462489254732237150883636298287244040,269462489254732237150883636298287244036,203048550556171131078897075440528483074,270702536856276141724927921317948515008,267899951601328101156815561867466728096,270702536856276141724927921317948514960,267899951596685826009491163711944352392,270702536856276141724927921317948514948,267899932586569097733374539416918647392,263824365949006148237531144948954784336,269451498649461713570356085244756845128,269451498649461713570356085244756845124,208053806920142770663959512441640280624,208053786638042652022110433563113775656,208053766355652391183553843682657788452,208053746073243996457703034364581208610,203079702985161780396278204463965373312,203074511955953845796879075464339358528,203069319738323473483514882561554088736,203064127446416698813027873164821365520,203058935149867648995220687737216926472,203053742853028456980705991307683005188,203048550556171131078897075440528491266,267899951601328101156815561867466736320,250774131681108616510884195550215111328,250774131681108616510884195550215111312,267899951596685826009491163711944360584,250774131681108616510884195550215111300,250774131681108616510884195550215111264,267899932581926822586050141261396279880,250774131681108616510884195550215111216,250774131681108616510884195550215111208,250774131681108616510884195550215111204,250774131681108616510884195550215111202,250774131681108616510884195550215111192,250774131681108616510884195550215111188,250774131681108616510884195550215111186,250774131681108616510884195550215111174,203079702985161780396278204463965381504,203074511955953845796879075464339366720]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x14H : Skips 8 (drop8x14.map wordOf) := rejects (by decide +kernel)

def drop8x15 := entries [203069319738323473483514882561554096928,203064127446416698813027873164821373712,203058935149867648995220687737216934664,203053742853028456980705991307683013380,203048550556171131078897075440528499458,267899951601328101156815561867466744512,250763464252754890968442942788634780320,250763464252754890968442942788634780304,267899951596685826009491163711944368776,250763464252754890968442942788634780292,267899932586569097733374539416918663776,239898582751311486129431390197685527120,267899932581926822586050141261396288072,208053806920142770663959512441640297008,208053786638042652022110433563113792040,208053766355652391183553843682657804836,208053746073243996457703034364581224994,239898582760596036424075964384079618580,203079702985161780396278204463965389696,203074511955953845796879075464339374912,203069319738323473483514882561554105120,203064127446416698813027873164821381904,203058935149867648995220687737216942856,203053742853028456980705991307683021572,203043358259312671809132270858522706689,267899951601328101156815561867466752704,267899951601328101156815561867466752672,265075385136129155624503649557417411216,267899951596685826009491163711944376968,267899932586569097733374539416918671968,267899932581926822586050141261396296264,208053806920142770663959512441640305200,208053786638042652022110433563113800232,208053766355652391183553843682657813028,208053725790834468363896336331653366305,44746150086285104456443931830285353478,203079702985161780396278204463965397888,203074511955953845796879075464339383104,203069319738323473483514882561554113312,203064127446416698813027873164821390096,203058935149867648995220687737216951048,270713527460891578626947573062784377602,270702536856566283921639654444528689856,250774131681398758707595928676795277984,270702536856566283921639654444528689808,270713527460891578626947573062784377474,250774131681398758707595928676795277920,270713527460891578626947573062784377410,250774131681398758707595928676795277872,250774131681398758707595928676795277864,270713527460891578626947573062784377378,250774131681398758707595928676795277848,270713527460891578626947573062784377362,67343026014626261166535887874160976396,270713527460891578626947573062784377347,203079702985161780396278204463965406080,203069319738323473483514882561554121504,203064127446416698813027873164821398288,269462508426712043415207182919373554436,203043358259312671809132270858522723073,267899951601328101156815561867466769088,250774069572399562710960811644109062816,267899951601328101156815561867466769040,267899951591753408665467698803793855108,267899951581851172834867997148098986625,250774069572399562710960811644109062704,250774069572399562710960811644109062692,250774069572399562710960811644109062689,250774069572399562710960811644109062680,250774069572399562710960811644109062676,250774069572399562710960811644109062673,44746150086285104456443931830285369862,203079702985161780396278204463965414272,203069319738323473483514882561554129696,203064127446416698813027873164821406480,203058935149867648995220687737216967432,203053742853028456980705991307683046148,203043358259312671809132270858522731265,267899951601328101156815561867466777280,267899951601328101156815561867466777248,267899951601328101156815561867466777232,267899951596685826009495385836595061384,267899951591753408665467698803793863300,267899951581851172834867997148098994817,267899951601328101156815561867466777136,267899951596685826009495385836595061288,267899951591753408665467698803793863204,267899951581851172834867997148098994721,228318315728332981535053385927416488472,228318315728332981535053385927416488468,246388201285431731862453621033227657745,246388182280574964269612300238374445580,246388182270672728439012598582679577097,44746150086285104456443931830285378054,203079702985161780396278204463965422464,203069319738323473483514882561554137888,203064127446416698813027873164821414672,203058935149867648995220687737216975624,269462508198950418999811046404730012420,269462508198950418999811046404730012418,203043358259312671809132270858522739457,267899951601328101156815561867466785472,267899951601328101156815561867466785440,267899951601328101156815561867466785424,267899951596685826009495385836595069576,267899951591753408665467698803793871492,267899951586802857434145792333372080770,267899951581851172834867997148099003009,267899951601328101156815561867466785328,267899951596685826009495385836595069480,267899951591753408665467698803793871396,267899951586802857434145792333372080674,267899951581851172834867997148099002913,246388201319705912216484246850999042584,267899951591753408665463476679143211540,246388201290383416461731416218500743698,246388201285431731862453621033227665937,267899951591463266468755965677213729292,246388182275624413038290393767952663050,246388182270672728439012598582679585289,267899951590846714300752504798113579526,267899951590537304848794885643712217605,203079702985161780396278204463965430656,203069319738323473483514882561554146080,203064127446416698813027873164821422864,269462508183787089117975930409360712452,269462508183787089117975930409360712450,267899951601328101156815561867466793664,267899951601328101156815561867466793632,267899951601328101156815561867466793616,267899951591753408665467698803793879684,267899951586802857434145792333372088962,267899951601328101156815561867466793520,267899951591753408665467698803793879588,267899951586802857434145792333372088866,246388201319705912216484246850999050776,267899951591753408665463476679143219732,246388201290383416461731416218500751890,267899951590846714300752504798113587718,22149274157941685732806663634166374915,203079702985161780396278204463965438848,203074511955953845796879075464339424064,203069319738323473483514882561554154272,203064127446416698813027873164821431056,203058935149867648995220687737216992008,203053742853028456980705991307683070724,203048550556171131078897075440528556802,203043358259312671809132270858522755841,269456385446551316375100656222604788416,250774069572381428823662370081837843104,267899951601328101156815561867466801808,267899951596685826009495385836595085960,269456385446551316375100656222604788356,269456385446551316375100656222604788354,267899951581851172834867997148099019393,250774069572381428823662370081837843040,250774069572381428823662370081837843024,267899932581926822586054363386047005256,267899932576994405242026676353245807172,267899932572043854010704769882824016450,267899932567092169411426974697550938689,250774069572381428823662370081837842992,250774069572381428823662370081837842984,250774069572381428823662370081837842980,250774069572381428823662370081837842978,250774069572381428823662370081837842977,250774069572381428823662370081837842968,250774069572381428823662370081837842964,250774069572381428823662370081837842962,250774069572381428823662370081837842961,250774069572381428823662370081837842956,250774069572381428823662370081837842954,250774069572381428823662370081837842953,250774069572381428823662370081837842947,203079702985161780396278204463965447040,203074511955953845796879075464339432256,203069319738323473483514882561554162464,203064127446416698813027873164821439248,203053742853028456980705991307683078916,203048550556171131078897075440528564994,269456385431387986493265540227235488448,267899951601328101156815561867466810016,267899951601328101156815561867466810000,269456385431387986493265540227235488388,269456385431387986493265540227235488386,267899932586569097733374539416918729312,267899932586569097733374539416918729296,267899932576994405242026676353245815364,267899932572043854010704769882824024642,267899951601328101156815561867466809904,267899951591753408665467698803793895972,267899951586802857434145792333372105250,246388201319705912216484246850999067160,246388201295333967693053322688922558996,246388201290383416461731416218500768274,22149274157941685732806663634166391299]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma drop8x15H : Skips 8 (drop8x15.map wordOf) := rejects (by decide +kernel)

def d8B0 := (drop8x0.map wordOf) ++ (drop8x1.map wordOf)

lemma d8B0H : Skips 8 d8B0 := Skips.append drop8x0H drop8x1H

def d8B1 := (drop8x2.map wordOf) ++ (drop8x3.map wordOf)

lemma d8B1H : Skips 8 d8B1 := Skips.append drop8x2H drop8x3H

def d8B2 := (drop8x4.map wordOf) ++ (drop8x5.map wordOf)

lemma d8B2H : Skips 8 d8B2 := Skips.append drop8x4H drop8x5H

def d8B3 := (drop8x6.map wordOf) ++ (drop8x7.map wordOf)

lemma d8B3H : Skips 8 d8B3 := Skips.append drop8x6H drop8x7H

def d8B4 := (drop8x8.map wordOf) ++ (drop8x9.map wordOf)

lemma d8B4H : Skips 8 d8B4 := Skips.append drop8x8H drop8x9H

def d8B5 := (drop8x10.map wordOf) ++ (drop8x11.map wordOf)

lemma d8B5H : Skips 8 d8B5 := Skips.append drop8x10H drop8x11H

def d8B6 := (drop8x12.map wordOf) ++ (drop8x13.map wordOf)

lemma d8B6H : Skips 8 d8B6 := Skips.append drop8x12H drop8x13H

def d8B7 := (drop8x14.map wordOf) ++ (drop8x15.map wordOf)

lemma d8B7H : Skips 8 d8B7 := Skips.append drop8x14H drop8x15H

def d8B8 := (d8B0) ++ (d8B1)

lemma d8B8H : Skips 8 d8B8 := Skips.append d8B0H d8B1H

def d8B9 := (d8B2) ++ (d8B3)

lemma d8B9H : Skips 8 d8B9 := Skips.append d8B2H d8B3H

def d8B10 := (d8B4) ++ (d8B5)

lemma d8B10H : Skips 8 d8B10 := Skips.append d8B4H d8B5H

def d8B11 := (d8B6) ++ (d8B7)

lemma d8B11H : Skips 8 d8B11 := Skips.append d8B6H d8B7H

def d8B12 := (d8B8) ++ (d8B9)

lemma d8B12H : Skips 8 d8B12 := Skips.append d8B8H d8B9H

def d8B13 := (d8B10) ++ (d8B11)

lemma d8B13H : Skips 8 d8B13 := Skips.append d8B10H d8B11H

def d8B14 := (d8B12) ++ (d8B13)

lemma d8B14H : Skips 8 d8B14 := Skips.append d8B12H d8B13H

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma cover8 : expand 7 (words 394 1196) = weave 9190 (d8B14) (rowsB56) := by
  exact eq_of_beq (by decide +kernel)

lemma reach8 : Reach 8 (rowsB56) := next_cover reach7 d8B14H cover8

lemma conclusion (A : Mat) (g : Cubic A) (o : Ordered A 13) :
    (per A : ℤ) ∈ OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one.spectrum13 := by
  exact rowsB56H A g (reach8 A g o 5 (by decide))

end Cubic13

open Cubic13
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (read_permanent)

theorem OMA.solution : OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1.H2 := by
  intro A bits row col _ h
  have g : Cubic A := ⟨bits,row,col⟩
  have o : Ordered A 13 := fun u v _ => (h u v).1
  rw [read_permanent A row]
  exact conclusion A g o
