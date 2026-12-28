import OMAReductions.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! A prefix search reduces the permanent exclusion to checks of three-row completions. -/
-- We generate rows in decreasing word order. The columns with the same previous
-- entries form blocks. Each new row uses the highest positions of each block.

namespace OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1_H2_R1
open Finset
open OMA.S_minc_greenstein_permanent_spectrum_cubic_zero_one
open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (three_terms)

private def word (A : Fin 13 → Fin 13 → ℕ) : ℕ :=
  ∑ i, ∑ j, A i j * 2 ^ (13 * i.val + j.val)

private def rowCode (A : Fin 13 → Fin 13 → ℕ) (i : Fin 13) : ℕ :=
  ∑ j, A i j * 2 ^ j.val

private def colCode (A : Fin 13 → Fin 13 → ℕ) (j : Fin 13) : ℕ :=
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

private def Maximal (A : Fin 13 → Fin 13 → ℕ) : Prop :=
  ∀ ρ τ : Equiv.Perm (Fin 13), word (fun i j => A (ρ i) (τ j)) ≤ word A

lemma row_mono {A : Fin 13 → Fin 13 → ℕ} (hm : Maximal A)
    {a b : Fin 13} (hab : a < b) : rowCode A a ≤ rowCode A b := by
  by_contra! h
  have hl := improving_swap (rowCode A) (fun i => (2 ^ 13) ^ i.val) h
    (Nat.pow_lt_pow_right (by decide) hab)
  have hmax := hm (Equiv.swap a b) (Equiv.refl _)
  simp only [Equiv.refl_apply, word_rows] at hmax
  exact (not_lt_of_ge hmax) hl

lemma col_mono {A : Fin 13 → Fin 13 → ℕ} (hm : Maximal A)
    {a b : Fin 13} (hab : a < b) : colCode A a ≤ colCode A b := by
  by_contra! h
  have hl := improving_swap (colCode A) (fun i => 2 ^ i.val) h
    (Nat.pow_lt_pow_right (by decide) hab)
  have hmax := hm (Equiv.refl _) (Equiv.swap a b)
  simp only [Equiv.refl_apply, word_cols] at hmax
  exact (not_lt_of_ge hmax) hl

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

private def digitCode (b : ℕ) (x : Fin 13 → ℕ) : ℕ := ∑ i, x i * b ^ i.val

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

private abbrev Index := Fin 13
private abbrev Row := Index × Index × Index

private def entry (t : Row) (j : Index) : ℕ :=
  (if j = t.1 then 1 else 0) + (if j = t.2.1 then 1 else 0) + (if j = t.2.2 then 1 else 0)

private def packRow (t : Row) : ℕ :=
  2 ^ t.1.val + 2 ^ t.2.1.val + 2 ^ t.2.2.val

private def stepPack (p : ℕ) (t : Row) : ℕ :=
  (p <<< (21 * 2 ^ t.1.val)) + (p <<< (21 * 2 ^ t.2.1.val)) + (p <<< (21 * 2 ^ t.2.2.val))

private def past (r : ℕ) : Finset Index := univ.filter fun i => r ≤ i.val
private def future (r : ℕ) : Finset Index := univ.filter fun i => i.val < r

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

private def cols := (List.finRange 13).reverse

private def degree (p : List Row) (j : Index) : ℕ :=
  (p.map fun t => entry t j).sum

private def pivot (p : List Row) : Option Index :=
  cols.find? fun j => decide (degree p j < 3)

private def aligned (p : List Row) (t : Row) (j : Index) : Bool :=
  cols.all fun l => !(decide (j < l) && (entry t l == 0) &&
    p.all (fun s => entry s j == entry s l))

private def children (p : List Row) (r : ℕ) : List Row :=
  match pivot p with
  | none => []
  | some c =>
    let degrees := List.ofFn (degree p)
    let get (j : Index) := degrees[j.val]?.getD 3
    let available := cols.filter fun j => decide (j < c ∧ get j < 3)
    let required := cols.filter fun j => decide (get j + r < 3)
    available.flatMap fun a =>
      available.filterMap fun b =>
        let t := (a, b, c)
        if decide (a < b) &&
            (p.head?.all fun s => decide (packRow t ≤ packRow s)) &&
            required.all (fun j => entry t j != 0) &&
            aligned p t a && aligned p t b && aligned p t c
        then some t else none

lemma get_degree (p : List Row) (j : Index) :
    ((List.ofFn (degree p))[j.val]?).getD 3 = degree p j := by
  have hj : j.val < (List.ofFn (degree p)).length := by simp
  simp only [List.getElem?_eq_getElem hj, Option.getD_some, List.getElem_ofFn]

private def Fits (A : Index → Index → ℕ) (r : ℕ) (p : List Row) (w : ℕ) : Prop :=
  (∀ i ∈ past r, ∃ t ∈ p, ∀ j, A i j = entry t j) ∧
  (∀ j, degree p j = ∑ i ∈ past r, A i j) ∧
  (∀ h : 0 < p.length, ∀ i : Index, i.val = r → ∀ j, A i j = entry (p[0]'h) j) ∧
  (w = ∏ i ∈ past r, ∑ j, A i j * (2 ^ 21) ^ (2 ^ j.val)) ∧
  ∀ i ∈ past r, ∃ hi : i.val - r < p.length, ∀ j, A i j = entry (p[i.val - r]'hi) j

lemma fits_empty (A : Index → Index → ℕ) : Fits A 13 [] 1 := by
  have he : past 13 = ∅ := by ext i; simp [mem_past, Nat.not_le_of_gt i.isLt]
  simp [Fits, he, degree]

lemma fits_step {A : Index → Index → ℕ} {r : ℕ} {p : List Row} {w : ℕ}
    {t : Row} (hr : r < 13) (hf : Fits A (r + 1) p w)
    (ht : t.1 < t.2.1 ∧ t.2.1 < t.2.2) (he : ∀ j, A ⟨r, hr⟩ j = entry t j) :
    Fits A r (t :: p) (stepPack w t) := by
  have hne : (⟨r, hr⟩ : Index) ∉ past (r + 1) := by simp [mem_past]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [past_step hr, mem_insert] at hi
    rcases hi with rfl | hi
    · exact ⟨t, by simp, he⟩
    · obtain ⟨s, hs, hp⟩ := hf.1 i hi
      exact ⟨s, by simp [hs], hp⟩
  · intro j
    rw [past_step hr, sum_insert hne, he]
    change entry t j + degree p j = entry t j + ∑ i ∈ past (r + 1), A i j
    rw [hf.2.1]
  · intro h i hi
    have hh : i = ⟨r, hr⟩ := Fin.ext hi
    subst i
    exact he
  · rw [past_step hr, prod_insert hne]
    simp_rw [he]
    rw [row_sum t ht, ← hf.2.2.2.1]
    simp only [stepPack, Nat.shiftLeft_eq, ← pow_mul, add_mul]
    ac_rfl
  · intro i hi
    rcases eq_or_ne i (⟨r, hr⟩ : Index) with rfl | hn
    · have hh : r - r = 0 := Nat.sub_self _
      refine ⟨by simp, fun j => ?_⟩
      simpa [hh] using he j
    · have hiv := mem_past.mp hi
      have hin : i.val ≠ r := fun eq => hn (Fin.ext eq)
      obtain ⟨hk, hh⟩ := hf.2.2.2.2 i (mem_past.mpr (by omega))
      have hidx : i.val - r = (i.val - (r + 1)) + 1 := by omega
      refine ⟨by simp only [List.length_cons]; omega, fun j => ?_⟩
      convert hh j using 1
      simp only [hidx, List.getElem_cons_succ]

lemma sums_split (r : ℕ) (f : Index → ℕ) :
    (∑ i ∈ past r, f i) + ∑ i ∈ future r, f i = ∑ i, f i := by
  rw [← past_compl]
  exact sum_add_sum_compl (past r) f

lemma future_total_le {A : Index → Index → ℕ} (bit : ∀ i j, A i j ≤ 1)
    (r : ℕ) (j : Index) : ∑ i ∈ future r, A i j ≤ r := by
  refine (sum_le_sum (fun i _ => bit i j)).trans ?_
  simpa using card_future_le r

lemma early_equal {A : Index → Index → ℕ} {r : ℕ} {p : List Row} {w : ℕ}
    (hf : Fits A (r + 1) p w) {j l : Index}
    (hs : p.all (fun s => entry s j == entry s l) = true) :
    ∀ i : Index, r < i.val → A i j = A i l := by
  intro i hi
  obtain ⟨s, hm, he⟩ := hf.1 i (mem_past.mpr (by omega))
  exact (he j).trans ((beq_iff_eq.mp (List.all_eq_true.mp hs s hm)).trans (he l).symm)

lemma mem_cols (j : Index) : j ∈ cols := by simp [cols, List.mem_finRange]

lemma cols_get (k : ℕ) (hk : k < cols.length) : cols[k].val = 12 - k := by
  simp [cols, List.getElem_reverse]

lemma pivot_data {p : List Row} {j : Index} (hp : pivot p = some j) :
    degree p j < 3 ∧ ∀ l : Index, j < l → 3 ≤ degree p l := by
  obtain ⟨hdeg, k, hk, hej, hh⟩ := List.find?_eq_some_iff_getElem.mp hp
  refine ⟨of_decide_eq_true hdeg, ?_⟩
  intro l hl
  have hpos : 12 - l.val < k := by
    have hs := cols_get k hk
    rw [hej] at hs
    have hlt : j.val < l.val := hl
    omega
  have hneq := hh (12 - l.val) hpos
  have hget : cols[12 - l.val]'(hpos.trans hk) = l := by
    apply Fin.ext
    rw [cols_get]
    omega
  rw [hget] at hneq
  simpa using hneq

lemma pivots {p : List Row} {A : Index → Index → ℕ} {r w : ℕ}
    (hr : r < 13) (fit : Fits A (r + 1) p w)
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3)
    (hm : Maximal A) :
    ∃ c : Index, pivot p = some c ∧ A ⟨r, hr⟩ c = 1 ∧
      ∀ j : Index, c < j → A ⟨r, hr⟩ j = 0 := by
  have hsplit (j : Index) : degree p j + ∑ i ∈ future (r + 1), A i j = 3 := by
    rw [fit.2.1, sums_split, col]
  have hi : (⟨r, hr⟩ : Index) ∈ future (r + 1) := by simp [mem_future]
  have hsum (i : Index) (hi : i ∈ future (r + 1)) (j : Index) :
      A i j ≤ ∑ v ∈ future (r + 1), A v j :=
    single_le_sum (f := fun v => A v j) (fun _ _ => Nat.zero_le _) hi
  cases hp : pivot p with
  | none =>
    have sz : ∀ j, A ⟨r, hr⟩ j = 0 := by
      intro j
      have hdeg := List.find?_eq_none.mp hp j (mem_cols j)
      have hge : 3 ≤ degree p j := by simpa using hdeg
      have hs := hsplit j
      have hv := hsum ⟨r, hr⟩ hi j
      omega
    have hs := row ⟨r, hr⟩
    simp [sz] at hs
  | some c =>
    obtain ⟨hc, htop⟩ := pivot_data hp
    have zer (i : Index) (hi : i ∈ future (r + 1)) (j : Index) (hj : c < j) :
        A i j = 0 := by
      have hge := htop j hj
      have hs := hsplit j
      have hv := hsum i hi j
      omega
    refine ⟨c, rfl, ?_, fun j hj => zer _ hi j hj⟩
    by_contra h
    have hz : A ⟨r, hr⟩ c = 0 := by have := bit ⟨r, hr⟩ c; omega
    have hpos : ∑ i ∈ future (r + 1), A i c ≠ 0 := by have := hsplit c; omega
    obtain ⟨i, him, hi0⟩ := exists_ne_zero_of_sum_ne_zero hpos
    have hiv := mem_future.mp him
    have hin : i ≠ ⟨r, hr⟩ := fun he => hi0 (he.symm ▸ hz)
    have hlt : i < (⟨r, hr⟩ : Index) := by
      change i.val < r
      have hne : i.val ≠ r := fun h => hin (Fin.ext h)
      omega
    have hv : A i c = 1 := by have := bit i c; omega
    have hh := digit_gt 2 (by decide) (A ⟨r, hr⟩) (A i) (bit _) c hz hv
      (fun j hj => (zer _ hi j hj).trans (zer _ him j hj).symm)
    exact (not_lt_of_ge (row_mono hm hlt)) hh

lemma row_word (t : Row) : (∑ j, entry t j * 2 ^ j.val) = packRow t := by
  open OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1 (one_term) in
  simp only [entry, packRow, Fin.ext_iff, add_mul, sum_add_distrib,
    one_term t.1.val t.1.isLt, one_term t.2.1.val t.2.1.isLt, one_term t.2.2.val t.2.2.isLt]

lemma children_cover {A : Index → Index → ℕ} {r : ℕ} {p : List Row} {w : ℕ}
    (hr : r < 13) (fit : Fits A (r + 1) p w)
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3) (col : ∀ j, ∑ i, A i j = 3)
    (hm : Maximal A) :
    ∃ t ∈ children p r, (t.1 < t.2.1 ∧ t.2.1 < t.2.2) ∧
      ∀ j, A ⟨r, hr⟩ j = entry t j := by
  obtain ⟨a, b, c, hab, hbc, ht⟩ := row_from_sum (A ⟨r, hr⟩) (bit _) (row _)
  obtain ⟨c', hp, hcp, htz⟩ := pivots hr fit bit row col hm
  let t : Row := (a, b, c)
  have hic : A ⟨r, hr⟩ c = 1 := by
    rw [ht]
    simp [entry, ne_of_gt (hab.trans hbc), ne_of_gt hbc]
  have heq : c' = c := by
    apply le_antisymm
    · rw [ht] at hcp
      by_contra! hlt
      have hca : c' ≠ a := ne_of_gt (hab.trans (hbc.trans hlt))
      have hcb : c' ≠ b := ne_of_gt (hbc.trans hlt)
      simp [entry, hca, hcb, ne_of_gt hlt] at hcp
    · by_contra! hlt
      have hz := htz c hlt
      omega
  subst c'
  have htot (j : Index) : degree p j + entry t j = ∑ i ∈ past r, A i j := by
    rw [past_step hr, sum_insert (show (⟨r, hr⟩ : Index) ∉ past (r + 1) by simp [mem_past])]
    rw [fit.2.1, ht]
    ac_rfl
  have hfeas (j : Index) : degree p j + entry t j ≤ 3 ∧
      3 ≤ degree p j + entry t j + r := by
    rw [htot]
    have hsz := sums_split r (fun i => A i j)
    rw [col] at hsz
    have hle := future_total_le bit r j
    omega
  have hreq : ((cols.filter fun j => decide (degree p j + r < 3)).all
      fun j => entry t j != 0) = true := by
    refine List.all_eq_true.mpr fun j hj => ?_
    have hl : degree p j + r < 3 := of_decide_eq_true (List.mem_filter.mp hj).2
    have hfe := (hfeas j).2
    simpa using (show entry t j ≠ 0 by omega)
  have halign (j : Index) (hj : entry t j = 1) : aligned p t j = true := by
    rw [aligned, List.all_eq_true]
    intro l _
    by_contra nh
    have nh' : (decide (j < l) && entry t l == 0 &&
        p.all (fun s => entry s j == entry s l)) = true := by
      cases hd : (decide (j < l) && entry t l == 0 &&
          p.all fun s => entry s j == entry s l) <;> simp_all
    obtain ⟨⟨hjl, hz⟩, hs⟩ := by
      simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using nh' 
    have hg := digit_gt (2 ^ 13) (by decide) (fun i => A i l) (fun i => A i j)
      (fun i => bit i l) ⟨r, hr⟩ ((ht l).trans hz) ((ht j).trans hj)
      (fun i hi => (early_equal fit hs i hi).symm)
    exact (not_lt_of_ge (col_mono hm hjl)) hg
  have hhead : (p.head?.all fun s => decide (packRow t ≤ packRow s)) = true := by
    cases p with
    | nil => rfl
    | cons s ps =>
      have he := fit.2.2.1 (by simp)
      cases Nat.eq_or_lt_of_le (show r + 1 ≤ 13 by omega) with
      | inl eq =>
        have hmem : ∀ j, degree (s :: ps) j = 0 := by
          intro j
          rw [fit.2.1, eq]
          have hempty : past 13 = ∅ := by
            ext i
            simp [mem_past, Nat.not_le_of_gt i.isLt]
          simp [hempty]
        have h := hmem s.1
        have hs : entry s s.1 ≥ 1 := by simp only [entry, ite_true]; omega
        simp [degree] at h
        omega
      | inr hs =>
        have hl := row_mono hm (a := ⟨r, hr⟩) (b := ⟨r + 1, hs⟩) (by exact Nat.lt_succ_self r)
        simp only [rowCode, he ⟨r + 1, hs⟩ rfl, ht, row_word] at hl
        simpa using hl
  refine ⟨t, ?_, ⟨hab, hbc⟩, ht⟩
  simp only [children, hp, List.mem_flatMap, List.mem_filterMap]
  have h1 : entry t a = 1 := by simp [t, entry, ne_of_lt hab, ne_of_lt (hab.trans hbc)]
  have h2 : entry t b = 1 := by simp [t, entry, ne_of_gt hab, ne_of_lt hbc]
  have h3 : entry t c = 1 := by simpa [ht] using hic
  have havel (j : Index) (hl : j < c) (hj : entry t j = 1) :
      j ∈ cols.filter (fun v => decide (v < c ∧ degree p v < 3)) := by
    have hh := (hfeas j).1
    simp [List.mem_filter, mem_cols, hl, show degree p j < 3 by omega]
  simp only [get_degree]
  exact ⟨a, havel a (hab.trans hbc) h1, b, havel b hbc h2, by
    simp [t, hab, hhead, hreq, halign a h1, halign b h2, halign c h3]⟩

private def countBits (v : ℕ) : ℕ :=
  let pairs := (v &&& 21845) + ((v >>> 1) &&& 21845)
  let nibbles := (pairs &&& 13107) + ((pairs >>> 2) &&& 13107)
  let bytes := (nibbles &&& 3855) + ((nibbles >>> 4) &&& 3855)
  (bytes &&& 255) + (bytes >>> 8)

/-- Compare the next row after placing its ones first within each column block.
The checker below validates any full row and column orders returned by this search. -/
private def placeRow (mask : ℕ) (blocks : List ℕ) : ℕ × List ℕ :=
  let (w, rev) := blocks.foldl (fun (w, rev) block =>
    let ones := block &&& mask
    let zeros := block - ones
    let nOnes := countBits ones
    let nZeros := countBits zeros
    let w' := (w <<< (nOnes + nZeros)) + (((1 <<< nOnes) - 1) <<< nZeros)
    let rev' := if ones = 0 then rev else ones :: rev
    (w', if zeros = 0 then rev' else zeros :: rev')) (0, [])
  (w, rev.reverse)

private def getRow (p : List Row) (r : ℕ) (i : Index) : Row :=
  p[i.val - r]?.getD (0, 0, 0)

private def findUpgrade (p : List Row) (r : ℕ) :
    List Index → List Index → List Index → List ℕ →
      Option (List Index × List Index)
  | [], _, _, _ => none
  | pos :: rest, pool, picked, blocks =>
      (pool.eraseDupsBy (fun i j => packRow (getRow p r i) == packRow (getRow p r j))).findSome? fun i =>
        let t := getRow p r i
        let (w, next) := placeRow (packRow t) blocks
        let target := packRow (getRow p r pos)
        if w > target then
          let perm := next.flatMap fun block => cols.filter fun j => block.testBit j.val
          some (picked.reverse ++ i :: (pool.erase i) ++ (cols.filter fun j => decide (j.val < r)), perm)
        else if w = target then
          findUpgrade p r rest (pool.erase i) (i :: picked) next
        else none

private def fromOrder (l : List Index) (i : Index) : Index :=
  l[12 - i.val]?.getD 0

private def orderOK (l : List Index) : Bool :=
  decide (l.length = 13 ∧ l.Nodup)

lemma fromOrder_inj {l : List Index} (h : orderOK l = true) :
    Function.Injective (fromOrder l) := by
  obtain ⟨hlen, hnodup⟩ := of_decide_eq_true h
  intro i j he
  have hi : 12 - i.val < l.length := by omega
  have hj : 12 - j.val < l.length := by omega
  simp only [fromOrder, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] at he
  have hi' := hnodup.getElem_inj_iff.mp he
  exact Fin.ext (by omega)

private noncomputable def orderPerm (l : List Index) (h : orderOK l = true) : Equiv.Perm Index :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (fromOrder_inj h))

lemma fromCols (i : Index) : fromOrder cols i = i := by
  have hi : 12 - i.val < cols.length := by simp [cols]; omega
  simp only [fromOrder, List.getElem?_eq_getElem hi, Option.getD_some]
  exact Fin.ext (by rw [cols_get]; omega)

private def prefixPart (A : Index → Index → ℕ) (r : ℕ) : ℕ :=
  ∑ i ∈ past r, rowCode A i * 8192 ^ (i.val - r)

private def fastPrefix (A : Index → Index → ℕ) (r : ℕ) : ℕ :=
  (cols.map fun i => if r ≤ i.val then
    ((cols.map fun j => A i j * 2 ^ j.val).sum * 8192 ^ (i.val - r))
    else 0).sum

lemma cols_sum (f : Index → ℕ) : (cols.map f).sum = ∑ j, f j := by
  have hn : cols.Nodup := (List.nodup_reverse.mpr (List.nodup_finRange _))
  have hu : cols.toFinset = univ := by ext j; simp [mem_cols]
  rw [← List.sum_toFinset f hn, hu]

lemma fastPrefix_eq (A : Index → Index → ℕ) (r : ℕ) : fastPrefix A r = prefixPart A r := by
  unfold fastPrefix prefixPart past rowCode
  rw [sum_filter, cols_sum]
  simp only [cols_sum]


private def known (p : List Row) (r : ℕ) (i j : Index) : ℕ :=
  entry (getRow p r i) j

lemma known_eq {A : Index → Index → ℕ} {r : ℕ} {p : List Row} {w : ℕ}
    (hf : Fits A r p w) (i : Index) (hi : i ∈ past r) (j : Index) :
    known p r i j = A i j := by
  obtain ⟨h, he⟩ := hf.2.2.2.2 i hi
  simpa [known, getRow, List.getElem?_eq_getElem h] using (he j).symm

private def canPrune (p : List Row) (r : ℕ) : Bool :=
  let remaining := cols.filter fun j => decide (r ≤ j.val)
  match findUpgrade p r remaining remaining [] [8191] with
  | none => false
  | some (rp, cp) =>
    orderOK rp && orderOK cp &&
    cols.all (fun i => decide (r ≤ i.val → r ≤ (fromOrder rp i).val)) &&
    decide (fastPrefix (known p r) r <
      fastPrefix (fun i j => known p r (fromOrder rp i) (fromOrder cp j)) r)

lemma rowCode_bound {A : Index → Index → ℕ} (bit : ∀ i j, A i j ≤ 1) (i : Index) :
    rowCode A i < 8192 := by
  let ext (j : ℕ) := if hj : j < 13 then A i ⟨j, hj⟩ else 0
  have he : rowCode A i = ∑ j ∈ range 13, ext j * 2 ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [rowCode, ext]
  rw [he]
  exact digits_small 2 (by decide) ext (fun j => by
    by_cases hj : j < 13 <;> simp [ext, hj, bit]) 13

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

lemma canPrune_false {A : Index → Index → ℕ} {r : ℕ} {p : List Row} {w : ℕ}
    (hr : r ≤ 13) (fit : Fits A r p w) (bit : ∀ i j, A i j ≤ 1) (hm : Maximal A) :
    canPrune p r = false := by
  unfold canPrune
  dsimp only []
  split
  · rfl
  · next rp cp _ =>
    by_contra hc
    simp only [Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨hrp, hcp⟩, hmap⟩, he⟩ := hc
    let ρ := orderPerm rp hrp
    let τ := orderPerm cp hcp
    let B := fun i j => A (ρ i) (τ j)
    have hp := prefixPart_congr (known_eq fit)
    have hq : prefixPart (fun i j => known p r (fromOrder rp i) (fromOrder cp j)) r =
        prefixPart B r := by
      refine prefixPart_congr fun i hi j => ?_
      have hfi := of_decide_eq_true (List.all_eq_true.mp hmap i (mem_cols i))
      exact known_eq fit _ (mem_past.mpr (hfi (mem_past.mp hi))) _
    rw [fastPrefix_eq, fastPrefix_eq, hp, hq] at he
    have hle := hm ρ τ
    change word B ≤ word A at hle
    rw [word_parts B r, word_parts A r] at hle
    have hb := lower_bound bit r hr
    have hmul := Nat.mul_le_mul_right (8192 ^ r) (show prefixPart A r + 1 ≤ prefixPart B r by omega)
    rw [add_mul, one_mul] at hmul
    omega

private def extras : List ℤ := [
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

private def allowed : List ℤ := (List.range' 153 184).map Int.ofNat ++ extras

private lemma allowed_sound (v : ℕ) (hv : (v : ℤ) ∈ allowed) :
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

private def valMask : ℕ :=
  1593351416465458475814111484716420452687365569411769295579188089364794741187817286665966818199483376215017056186356390575574624947162515513945828743667472695276915289138046083482047320770692079175813823805666988930618492065849183868910213669028945388941878442377654742170211611101755004680741700255608903788436877352000781207129929713685850148302189028107029859490604790933712484665806426257441478902534081040611572910216298536907686184824090180573734503134227195502834248356778171861003501542016632664222635733999096330339591987391823080327177431699568968145239262297771147523476422656

set_option maxHeartbeats 2000000 in
private lemma valMask_table :
    (List.range 1945).all (fun u => !valMask.testBit u || allowed.contains (u : ℤ)) = true := by
  decide +kernel

private lemma mem_values_of_testBit (v : ℕ) (h : valMask.testBit v = true) :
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

private structure State where
  rows : List Row
  weight : ℕ

private def start : State := ⟨[], 1⟩

private def advance (r : ℕ) (s : State) : List State :=
  (children s.rows r).filterMap fun t =>
    let rows := t :: s.rows
    if 3 ≤ r && canPrune rows r then none else some ⟨rows, stepPack s.weight t⟩

private def walk : ℕ → State → Bool
  | 0, s => valMask.testBit ((s.weight >>> (21 * 8191)) % (2 ^ 21))
  | r + 1, s => (advance r s).all (walk r)

lemma walk_sound {A : Index → Index → ℕ}
    (bit : ∀ i j, A i j ≤ 1) (row : ∀ i, ∑ j, A i j = 3)
    (col : ∀ j, ∑ i, A i j = 3) (hm : Maximal A) :
    ∀ r ≤ 13, ∀ s : State, Fits A r s.rows s.weight → walk r s = true →
      ((((∏ i, ∑ j, A i j * (2 ^ 21) ^ (2 ^ j.val)) >>> (21 * 8191)) % (2 ^ 21) : ℕ) : ℤ)
        ∈ spectrum13 := by
  intro r
  induction r with
  | zero =>
    intro _ s fit check
    have he : past 0 = univ := by ext i; simp [mem_past]
    obtain ⟨_, _, _, hp, _⟩ := fit
    rw [he] at hp
    have h := mem_values_of_testBit _ check
    rw [hp] at h
    exact h
  | succ r ih =>
    intro hr s fit check
    have hr' : r < 13 := by omega
    obtain ⟨t, ht, htord, he⟩ := children_cover hr' fit bit row col hm
    let s' : State := ⟨t :: s.rows, stepPack s.weight t⟩
    have hfit : Fits A r s'.rows s'.weight := fits_step hr' fit htord he
    have hprune := canPrune_false (by omega) hfit bit hm
    have hm' : s' ∈ advance r s := by
      apply List.mem_filterMap.mpr
      refine ⟨t, ht, ?_⟩
      simp [s', hprune]
    exact ih (by omega) s' hfit (List.all_eq_true.mp check s' hm')


private def seed (rows : List Row) : State :=
  ⟨rows, rows.foldr (fun t w => stepPack w t) 1⟩

private def sample0 : State := seed [(3, 5, 7), (3, 7, 8), (4, 5, 9), (6, 8, 9), (7, 8, 10), (9, 11, 12), (10, 11, 12), (10, 11, 12)]

private def examined : List State := [sample0]

private def Examined (r : ℕ) (s : State) : Prop := r = 5 ∧ s ∈ examined

/-- Follow search edges except below a checked prefix. -/
private inductive Reached : ℕ → State → Prop
  | root : Reached 13 start
  | next {r : ℕ} {s t : State} :
      Reached (r + 1) s → ¬ Examined (r + 1) s → t ∈ advance r s → Reached r t

private theorem checked_prefixes (h1 : examined.all (walk 5) = true)
    (h2 : ∀ s : State, Reached 3 s → walk 3 s = true) :
    ∀ n r, r = n + 3 → ∀ s, Reached r s → walk r s = true := by
  intro n
  induction n with
  | zero =>
    intro r hr s hs
    have he : r = 3 := by omega
    subst r
    exact h2 s hs
  | succ n ih =>
    intro r hr s hs
    by_cases hstop : Examined r s
    · obtain ⟨he, hmem⟩ := hstop
      rw [he]
      exact List.all_eq_true.mp h1 s hmem
    · cases r with
      | zero => omega
      | succ r =>
        simp only [walk]
        refine List.all_eq_true.mpr fun t ht => ?_
        exact ih r (by omega) t (.next hs hstop ht)

def H1 : Prop := examined.all (walk 5) = true

/-- The remaining goals fill only the last three rows of a reachable prefix.
Each goal is a Boolean computation for a fixed prefix. The proof of search
soundness supplies the matrix coverage and permutation argument. -/
def H2 : Prop := ∀ s : State, Reached 3 s → walk 3 s = true

theorem main : H1 → H2 → OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1.H2 := by
  intro h1 h2 A bit row col _ hmax
  have hm : Maximal A := fun ρ τ => (hmax ρ τ).1
  exact walk_sound bit row col hm 13 (by decide) start
    (fits_empty A) (checked_prefixes h1 h2 10 13 rfl start .root)

end OMA.R_minc_greenstein_permanent_spectrum_cubic_zero_one_R1_H2_R1
