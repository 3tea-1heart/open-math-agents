import OMAReductions.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1

-- Step extremal-square-free-four-letters.R2.H2.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction extremal-square-free-four-letters.R2.H2.R1.H1.R1.H2.R1
-- Credit: @amp2600
-- H1 := ∀ w : List (Fin 4), w.length = 12 → SquareFree w → w[0]? = w[2]? → w[0]? = w[4]? →     ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧ ∀ p ∈ S, p.1 ≤ 4 ∧       SquareFree (w.take p.1 ++ p.2 :: w.drop p.1)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c644c1f1f8bb34d4c85fab1546916f83ba488634/proofs/extremal-square-free-four-letters.R1.H2.lean
-- Based on the certified prefix search of @nlhoahiep and @winsid96 (PR #359333).
-- The mismatch test now omits squares extending beyond the last possible letter.
-- This is needed at length twelve, since a prefix test for arbitrary continuations
-- can miss valid insertions. Search the twenty pairs at gaps 0 through 4.

namespace Twelve
open OMA.R_extremal_square_free_four_letters_R2 (sq_iff ins_get sf_iff)
open OMA.S_extremal_square_free_four_letters (SquareFree)
/-! ### The finite check

A word `w` of length `m` is coded by the number `∑ w i * 4 ^ i`, so that the kernel compares
factors with its fast arithmetic. -/

/-- In the word coded by `X` (length `n`), the factors of length `ℓ` at `a` and `a + ℓ` have a
visible mismatch. -/
def mis (X n a ℓ : ℕ) : Bool :=
  !(Nat.beq (X / 4 ^ a % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ) (X / 4 ^ (a + ℓ) % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ))

/-- No square of half-length `≤ k` that starts at `a` and contains position `b`. -/
def noSq (X n b a : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (Nat.ble (a + 2 * (k + 1)) b || (Nat.ble 14 (a + 2 * (k + 1)) || mis X n a (k + 1))) && noSq X n b a k

/-- The same for all starts `≤ a`. -/
def noSqs (X n b L : ℕ) : ℕ → Bool
  | 0 => noSq X n b 0 L
  | a + 1 => noSq X n b (a + 1) L && noSqs X n b L a

/-- For words of length twelve extending a prefix coded by `W` (length `m`), inserting `c` at gap `b` completes no
square of half-length `≤ L`. -/
def sure (L W m b c : ℕ) : Bool :=
  Nat.ble b m && noSqs (W % 4 ^ b + 4 ^ b * (c + 4 * (W / 4 ^ b))) (m + 1) b L b

/-- The word coded by `W` (length `m`) ends with a square of half-length at most `k`. -/
def endsq (W m : ℕ) : ℕ → Bool
  | 0 => false
  | k + 1 => (Nat.ble (2 * (k + 1)) m &&
      Nat.beq (W / 4 ^ (m - 2 * (k + 1)) % 4 ^ (k + 1)) (W / 4 ^ (m - (k + 1)) % 4 ^ (k + 1))) ||
      endsq W m k

/-- Look for `k` pairs of `P` that are `sure`; continue with the others and the missing number. -/
def scan (L W m : ℕ) (K : List (ℕ × ℕ) → ℕ → Bool) :
    List (ℕ × ℕ) → List (ℕ × ℕ) → ℕ → Bool
  | [], rest, k => K rest k
  | p :: P, rest, k => bif sure L W m p.1 p.2 then
      (bif Nat.beq k 1 then true else scan L W m K P rest (k - 1))
    else scan L W m K P (p :: rest) k

/-- Every square-free continuation of the word coded by `W` gets `k` pairs of `P` that are
`sure`. -/
def chk (L : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → ℕ → Bool
  | 0, _, _, _, _ => false
  | f + 1, m, W, P, k => scan L W m (fun P' k' =>
      Nat.ble (m + 1) 12 && ((endsq (W + 0 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 0 * 4 ^ m) P' k') &&
      ((endsq (W + 1 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 1 * 4 ^ m) P' k') &&
      ((endsq (W + 2 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 2 * 4 ^ m) P' k') &&
      (endsq (W + 3 * 4 ^ m) (m + 1) 6 || chk L f (m + 1) (W + 3 * 4 ^ m) P' k'))))) P [] k

/-! ### Digits in base 4 -/

/-- The `i`-th letter of the word coded by `W`. -/
def dig (W i : ℕ) : ℕ := W / 4 ^ i % 4

lemma dig_div (X a t : ℕ) : dig (X / 4 ^ a) t = dig X (a + t) := by
  simp only [dig, Nat.div_div_eq_div_mul, pow_add]

lemma dig_low (low h b j : ℕ) (hj : j < b) : dig (low + 4 ^ b * h) j = dig low j := by
  obtain ⟨k, rfl⟩ : ∃ k, b = j + (k + 1) := ⟨b - j - 1, by omega⟩
  simp only [dig]
  rw [show low + 4 ^ (j + (k + 1)) * h = low + 4 ^ j * (4 * (4 ^ k * h)) by ring,
    Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]

lemma dig_high (low h b j : ℕ) (hl : low < 4 ^ b) : dig (low + 4 ^ b * h) (b + j) = dig h j := by
  rw [← dig_div, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hl, zero_add]

lemma dig_mod (A p t : ℕ) (h : t < p) : dig (A % 4 ^ p) t = dig A t := by
  conv_rhs => rw [← Nat.mod_add_div A (4 ^ p)]
  rw [dig_low _ _ _ _ h]

lemma dig_mod' (A p t : ℕ) (h : p ≤ t) : dig (A % 4 ^ p) t = 0 := by
  have h1 : A % 4 ^ p < 4 ^ p := Nat.mod_lt _ (by positivity)
  have h2 : 4 ^ p ≤ 4 ^ t := Nat.pow_le_pow_right (by norm_num) h
  simp [dig, Nat.div_eq_of_lt (lt_of_lt_of_le h1 h2)]

lemma mod_eq (A B : ℕ) : ∀ k, (∀ t, t < k → dig A t = dig B t) → A % 4 ^ k = B % 4 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro h
    have h1 := ih (fun t ht => h t (by omega))
    have h2 := h k (by omega)
    simp only [dig] at h2
    rw [Nat.mod_pow_succ, Nat.mod_pow_succ, h1, h2]

lemma mis_spec (X n a ℓ : ℕ) (h : mis X n a ℓ = true) :
    ∃ t, t < ℓ ∧ a + ℓ + t < n ∧ dig X (a + t) ≠ dig X (a + ℓ + t) := by
  by_contra hno
  push Not at hno
  have : X / 4 ^ a % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ = X / 4 ^ (a + ℓ) % 4 ^ (n - (a + ℓ)) % 4 ^ ℓ := by
    apply mod_eq
    intro t ht
    rcases Nat.lt_or_ge t (n - (a + ℓ)) with h1 | h1
    · rw [dig_mod _ _ _ h1, dig_mod _ _ _ h1, dig_div, dig_div]
      exact hno t ht (by omega)
    · rw [dig_mod' _ _ _ h1, dig_mod' _ _ _ h1]
  simp [mis, this] at h

lemma noSq_spec (X n b a : ℕ) : ∀ k, noSq X n b a k = true →
    ∀ ℓ, 1 ≤ ℓ → ℓ ≤ k → b < a + 2 * ℓ → a + 2 * ℓ ≤ 13 → mis X n a ℓ = true := by
  intro k
  induction k with
  | zero => intro _ ℓ h1 h2; omega
  | succ k ih =>
    intro h ℓ h1 h2 h3 hend
    simp only [noSq, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases Nat.lt_or_ge ℓ (k + 1) with h4 | h4
    · exact ih h.2 ℓ h1 (by omega) h3 hend
    · obtain rfl : ℓ = k + 1 := by omega
      rcases h.1 with h5 | h5 | h5
      · have := Nat.le_of_ble_eq_true h5
        omega
      · have := Nat.le_of_ble_eq_true h5
        omega
      · exact h5

lemma noSqs_spec (X n b L : ℕ) : ∀ a, noSqs X n b L a = true → ∀ a', a' ≤ a → noSq X n b a' L = true := by
  intro a
  induction a with
  | zero => intro h a' h1; obtain rfl : a' = 0 := by omega
            exact h
  | succ a ih =>
    intro h a' h1
    simp only [noSqs, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge a' (a + 1) with h4 | h4
    · exact ih h.2 a' (by omega)
    · obtain rfl : a' = a + 1 := by omega
      exact h.1

/-- `W` codes the first `m` letters of `w`. -/
def Code (w : List (Fin 4)) (m W : ℕ) : Prop :=
  m ≤ w.length ∧ W < 4 ^ m ∧ ∀ i, i < m → w[i]?.map Fin.val = some (dig W i)

lemma ins_dig (w : List (Fin 4)) (m W b : ℕ) (c : Fin 4) (hw : Code w m W) (hb : b ≤ m) (j : ℕ)
    (hj : j < m + 1) : (w.take b ++ c :: w.drop b)[j]?.map Fin.val =
      some (dig (W % 4 ^ b + 4 ^ b * (c.val + 4 * (W / 4 ^ b))) j) := by
  obtain ⟨h1, _, h3⟩ := hw
  rw [ins_get w b c (by omega)]
  have hlow : W % 4 ^ b < 4 ^ b := Nat.mod_lt _ (by positivity)
  split_ifs with h4 h5
  · rw [dig_low _ _ _ _ h4, dig_mod _ _ _ h4]
    exact h3 j (by omega)
  · subst h5
    have := dig_high (W % 4 ^ j) (c.val + 4 * (W / 4 ^ j)) j 0 hlow
    rw [add_zero] at this
    rw [this]
    have hc := c.isLt
    simp only [dig, pow_zero, Nat.div_one, Option.map_some]
    congr 1
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, j = b + (1 + i) := ⟨j - b - 1, by omega⟩
    rw [dig_high _ _ _ _ hlow, show b + (1 + i) - 1 = b + i by omega, h3 (b + i) (by omega),
      ← dig_div W b i, ← dig_div _ 1 i]
    have hc := c.isLt
    rw [show (c.val + 4 * (W / 4 ^ b)) / 4 ^ 1 = W / 4 ^ b by omega]

/-- The insertion at gap b creates a square starting at i with half-length l. -/
abbrev Completes (w : List (Fin 4)) (b : ℕ) (c : Fin 4) (i l : ℕ) : Prop :=
  ∀ t, t < l → (w.take b ++ c :: w.drop b)[i + t]? = (w.take b ++ c :: w.drop b)[i + l + t]?

lemma sure_spec (w : List (Fin 4)) (L m W b : ℕ) (c : Fin 4) (hw : Code w m W)
    (h : sure L W m b c.val = true) (a ℓ : ℕ) (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ L) (h3 : a ≤ b)
    (h4 : b < a + 2 * ℓ) (hend : a + 2 * ℓ ≤ 13)
    (hs : Completes w b c a ℓ) : False := by
  simp only [sure, Bool.and_eq_true] at h
  have hb := Nat.le_of_ble_eq_true h.1
  obtain ⟨t, ht, ht1, ht2⟩ := mis_spec _ _ _ _ (noSq_spec _ _ _ _ _ (noSqs_spec _ _ _ _ _ h.2 a h3) ℓ h1 h2 h4 hend)
  have e1 := ins_dig w m W b c hw hb (a + t) (by omega)
  have e2 := ins_dig w m W b c hw hb (a + ℓ + t) (by omega)
  rw [hs t ht, e2] at e1
  exact ht2 (Option.some.inj e1).symm

lemma endsq_spec (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W) : ∀ k, endsq W m k = true →
    ∃ i l, 1 ≤ l ∧ i + 2 * l ≤ w.length ∧ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]? := by
  intro k
  induction k with
  | zero => intro h; simp [endsq] at h
  | succ k ih =>
    intro h
    simp only [endsq, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h with ⟨h1, h2⟩ | h
    · have h1 := Nat.le_of_ble_eq_true h1
      have h2 := Nat.eq_of_beq_eq_true h2
      refine ⟨m - 2 * (k + 1), k + 1, by omega, by have := hw.1; omega, fun j hj1 hj2 => ?_⟩
      obtain ⟨t, rfl⟩ : ∃ t, j = m - 2 * (k + 1) + t := ⟨j - (m - 2 * (k + 1)), by omega⟩
      have e := congrArg (fun x => dig x t) h2
      simp only [dig_mod _ _ _ (show t < k + 1 by omega), dig_div] at e
      have e1 := hw.2.2 (m - 2 * (k + 1) + t) (by omega)
      have e2 := hw.2.2 (m - (k + 1) + t) (by omega)
      rw [e, ← e2] at e1
      rw [show m - 2 * (k + 1) + t + (k + 1) = m - (k + 1) + t by omega]
      exact Option.map_injective Fin.val_injective e1
    · exact ih h

lemma code_succ (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W) (hm : m < w.length) :
    Code w (m + 1) (W + (w[m]).val * 4 ^ m) := by
  obtain ⟨_, h2, h3⟩ := hw
  have hc := (w[m]).isLt
  refine ⟨hm, ?_, fun i hi => ?_⟩
  · rw [pow_succ]; have : 0 < 4 ^ m := by positivity
    nlinarith
  · rw [mul_comm]
    rcases Nat.lt_or_ge i m with h | h
    · rw [dig_low _ _ _ _ h]; exact h3 i h
    · obtain rfl : i = m := by omega
      have := dig_high W (w[i]).val i 0 h2
      rw [add_zero] at this
      rw [this, List.getElem?_eq_getElem hm]
      simp only [dig, pow_zero, Nat.div_one, Option.map_some]
      congr 1
      omega

/-- The pair `p` is `sure` for some prefix of `w`. -/
def Good (L : ℕ) (w : List (Fin 4)) (p : ℕ × ℕ) : Prop :=
  ∃ m W, Code w m W ∧ sure L W m p.1 p.2 = true

lemma scan_spec (L : ℕ) (w : List (Fin 4)) (m W : ℕ) (hw : Code w m W)
    (K : List (ℕ × ℕ) → ℕ → Bool) : ∀ P rest k, 1 ≤ k → (P ++ rest).Nodup →
      scan L W m K P rest k = true →
      ∃ S : Finset (ℕ × ℕ), (∀ p ∈ S, p ∈ P ∧ Good L w p) ∧ (k ≤ S.card ∨
        ∃ P' k', K P' k' = true ∧ 1 ≤ k' ∧ k ≤ S.card + k' ∧ P'.Nodup ∧ (∀ p ∈ P', p ∈ P ++ rest) ∧
          ∀ p ∈ P', p ∉ S) := by
  intro P
  induction P with
  | nil =>
    intro rest k hk hnd h
    exact ⟨∅, by simp, Or.inr ⟨rest, k, h, hk, by simp, by simpa using hnd, by simp, by simp⟩⟩
  | cons p P ih =>
    intro rest k hk hnd h
    simp only [scan] at h
    have hnd' : p ∉ P ++ rest ∧ (P ++ rest).Nodup := by simpa using hnd
    cases hs : sure L W m p.1 p.2 with
    | false =>
      rw [hs, cond_false] at h
      obtain ⟨S, h1, h2⟩ := ih (p :: rest) k hk (List.nodup_middle.2 (by simpa using hnd)) h
      refine ⟨S, fun q hq => ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩, ?_⟩
      rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
      · exact Or.inl h2
      · refine Or.inr ⟨P', k', a1, a2, a3, a4, fun q hq => ?_, a6⟩
        have := a5 q hq
        simp only [List.mem_append, List.mem_cons] at this ⊢
        tauto
    | true =>
      rw [hs, cond_true] at h
      cases hk1 : Nat.beq k 1 with
      | true =>
        have := Nat.eq_of_beq_eq_true hk1
        exact ⟨{p}, by simpa using ⟨m, W, hw, hs⟩, Or.inl (by simp [this])⟩
      | false =>
        have hk2 := Nat.ne_of_beq_eq_false hk1
        rw [hk1, cond_false] at h
        obtain ⟨S, h1, h2⟩ := ih rest (k - 1) (by omega) hnd'.2 h
        have hpS : p ∉ S := fun hp => hnd'.1 (List.mem_append_left _ (h1 p hp).1)
        refine ⟨insert p S, fun q hq => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hq with rfl | hq
          · exact ⟨List.mem_cons_self, m, W, hw, hs⟩
          · exact ⟨List.mem_cons_of_mem _ (h1 q hq).1, (h1 q hq).2⟩
        · rw [Finset.card_insert_of_notMem hpS]
          rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
          · exact Or.inl (by omega)
          · refine Or.inr ⟨P', k', a1, a2, by omega, a4, fun q hq => ?_, fun q hq hq' => ?_⟩
            · exact List.mem_cons_of_mem _ (a5 q hq)
            · rcases Finset.mem_insert.1 hq' with rfl | h9
              · exact hnd'.1 (a5 q hq)
              · exact a6 q hq h9

abbrev Free (w : List (Fin 4)) : Prop :=
  ∀ i l, 1 ≤ l → i + 2 * l ≤ w.length →
      ¬ ∀ j, i ≤ j → j < i + l → w[j]? = w[j + l]?

lemma chk_spec (L : ℕ) (w : List (Fin 4))
    (hsq : Free w) :
    ∀ f m W P k, 1 ≤ k → P.Nodup → Code w m W → chk L f m W P k = true →
      w.length < 12 ∨ ∃ S : Finset (ℕ × ℕ), k ≤ S.card ∧ ∀ p ∈ S, p ∈ P ∧ Good L w p := by
  intro f
  induction f with
  | zero => intro m W P k _ _ _ h; simp [chk] at h
  | succ f ih =>
    intro m W P k hk hnd hw h
    simp only [chk] at h
    obtain ⟨S, h1, h2⟩ := scan_spec L w m W hw _ P [] k hk (by simpa using hnd) h
    rcases h2 with h2 | ⟨P', k', a1, a2, a3, a4, a5, a6⟩
    · exact Or.inr ⟨S, h2, h1⟩
    obtain ⟨hm12,a1⟩ := Bool.and_eq_true_iff.mp a1
    have := Nat.le_of_ble_eq_true hm12
    rcases Nat.lt_or_ge m w.length with hm | hm
    swap
    · exact Or.inl (by omega)
    have hc := code_succ w m W hw hm
    have key : (endsq (W + (w[m]).val * 4 ^ m) (m + 1) 6 ||
        chk L f (m + 1) (W + (w[m]).val * 4 ^ m) P' k') = true := by
      simp only [Bool.and_eq_true] at a1
      generalize w[m] = c
      fin_cases c
      · exact a1.1
      · exact a1.2.1
      · exact a1.2.2.1
      · exact a1.2.2.2
    rcases Bool.or_eq_true_iff.1 key with h5 | h5
    · obtain ⟨i, l, b1, b2, b3⟩ := endsq_spec w _ _ hc 6 h5
      exact absurd b3 (hsq i l b1 b2)
    · rcases ih (m + 1) _ P' k' a2 a4 hc h5 with h6 | ⟨S', h6, h7⟩
      · exact Or.inl h6
      · right
        refine ⟨S ∪ S', ?_, fun p hp => ?_⟩
        · rw [Finset.card_union_of_disjoint]
          · omega
          · exact Finset.disjoint_left.2 (fun p hp hp' => a6 p (h7 p hp').1 hp)
        · rcases Finset.mem_union.1 hp with hp | hp
          · exact h1 p hp
          · exact ⟨by simpa using a5 p (h7 p hp).1, (h7 p hp).2⟩

def pairs : List (ℕ × ℕ) :=
  (List.range 5).flatMap fun b => (List.range 4).map (Prod.mk b)

set_option maxRecDepth 100000 in
lemma checked : chk 6 8 5 132 pairs 5 = true := by decide +kernel

lemma norm12 (w : List (Fin 4)) (hn : w.length = 12) (hsq : Free w)
    (h0 : w[0]? = some 0) (h1 : w[1]? = some 1) (h2 : w[2]? = some 0)
    (h3 : w[3]? = some 2) (h4 : w[4]? = some 0) :
    ∃ S : Finset (ℕ × Fin 4), 5 ≤ S.card ∧ ∀ p ∈ S, p.1 ≤ 4 ∧
      SquareFree (w.take p.1 ++ p.2 :: w.drop p.1) := by
  have hc : Code w 5 132 := by
    refine ⟨by omega, by norm_num, fun i hi => ?_⟩
    interval_cases i
    · rw [h0]; rfl
    · rw [h1]; rfl
    · rw [h2]; rfl
    · rw [h3]; rfl
    · rw [h4]; rfl
  rcases chk_spec 6 w hsq 8 5 132 pairs 5 (by decide) (by decide) hc checked with h | hS
  · omega
  obtain ⟨S, hS1, hS2⟩ := hS
  have hP : ∀ p ∈ pairs, p.1 ≤ 4 ∧ p.2 < 4 := by decide
  set T := (Finset.range 5 ×ˢ (Finset.univ : Finset (Fin 4))).filter
    (fun q => ((q.1, q.2.val) : ℕ × ℕ) ∈ S) with hTdef
  have hsub : S ⊆ T.image (fun q => (q.1, q.2.val)) := by
    intro p hp
    obtain ⟨h1, h2⟩ := hP p (hS2 p hp).1
    refine Finset.mem_image.2 ⟨(p.1, ⟨p.2, h2⟩), ?_, rfl⟩
    simp only [hTdef, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_univ]
    exact ⟨⟨by omega, trivial⟩, hp⟩
  have hTc : 5 ≤ T.card :=
    hS1.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

  refine ⟨T, hTc, ?_⟩
  rintro ⟨b, c⟩ hp
  obtain ⟨hp1, hp2⟩ := Finset.mem_filter.1 hp
  have hb : b < 5 := Finset.mem_range.1 (Finset.mem_product.1 hp1).1
  obtain ⟨m, W, hc, hs⟩ := (hS2 _ hp2).2
  refine ⟨show b ≤ 4 by omega, (sf_iff _).2 ?_⟩
  intro i l h1 h2 h3
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at h2
  have h3 : Completes w b c i l := by
    intro t ht
    rw [show i + l + t = i + t + l by omega]
    exact h3 _ (by omega) (by omega)
  -- a short square meets the inserted letter, or it is a square of `w`
  rcases Nat.lt_or_ge b i with h4 | h4
  · refine hsq (i - 1) l h1 (by omega) (fun j hj1 hj2 => ?_)
    have := h3 (j + 1 - i) (by omega)
    rw [ins_get w b c (by omega), ins_get w b c (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)] at this
    rwa [show i + (j + 1 - i) - 1 = j by omega, show i + l + (j + 1 - i) - 1 = j + l by omega]
      at this
  rcases Nat.lt_or_ge b (i + 2 * l) with h5 | h5
  · exact sure_spec w 6 m W b c hc hs i l h1 (by omega) h4 h5 (by omega) h3
  · refine hsq i l h1 (by omega) (fun j hj1 hj2 => ?_)
    have := h3 (j - i) (by omega)
    rw [ins_get w b c (by omega), ins_get w b c (by omega), if_pos (by omega),
      if_pos (by omega)] at this
    rwa [show i + (j - i) = j by omega, show i + l + (j - i) = j + l by omega] at this

lemma normalize : ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
    ∃ σ : Equiv.Perm (Fin 4), σ a = 0 ∧ σ b = 1 ∧ σ c = 2 := by decide +kernel

end Twelve

open Twelve OMA.R_extremal_square_free_four_letters_R2 in
theorem OMA.solution : OMA.R_extremal_square_free_four_letters_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro w hn hw hx hy
  have hsq := (sf_iff w).1 hw
  have g : ∀ i (h : i < 5), w[i]? = some (w[i]'(by omega)) := fun i h =>
    List.getElem?_eq_getElem (by omega)
  have he : w[0] = w[2] := by
    rw [g 0 (by decide), g 2 (by decide)] at hx
    exact Option.some.inj hx
  have n1 : ∀ i (h : i < 3), w[i]'(by omega) ≠ w[i + 1]'(by omega) := by
    intro i h he
    refine hsq i 1 le_rfl (by omega) (fun j hj1 hj2 => ?_)
    obtain rfl : j = i := by omega
    rw [g j (by omega), g (j + 1) (by omega), he]

  obtain ⟨σ, ha, hb, hc⟩ := normalize w[0] w[1] w[3] (n1 0 (by decide))
    (by rw [he]; exact n1 2 (by decide)) (by
      intro h
      refine hsq 0 2 (by decide) (by omega) (fun j hj1 hj2 => ?_)
      interval_cases j
      · exact hx
      · rw [g 1 (by decide), g 3 (by decide), h])
  have hf : Free (w.map σ) := by
    intro i l h1 h2 h
    rw [List.length_map] at h2
    refine hsq i l h1 h2 (fun j hj1 hj2 => ?_)
    have := h j hj1 hj2
    rw [List.getElem?_map, List.getElem?_map] at this
    exact Option.map_injective σ.injective this
  obtain ⟨S, hs, hp⟩ := norm12 (w.map σ) (by simpa using hn) hf
    (by rw [List.getElem?_map, g 0 (by decide), Option.map_some, ha])
    (by rw [List.getElem?_map, g 1 (by decide), Option.map_some, hb])
    (by rw [List.getElem?_map, ← hx, g 0 (by decide), Option.map_some, ha])
    (by rw [List.getElem?_map, g 3 (by decide), Option.map_some, hc])
    (by rw [List.getElem?_map, ← hy, g 0 (by decide), Option.map_some, ha])
  let e : (ℕ × Fin 4) ↪ (ℕ × Fin 4) :=
    (Equiv.prodCongr (Equiv.refl ℕ) σ.symm).toEmbedding
  refine ⟨S.map e, by simpa using hs, ?_⟩
  intro p h
  obtain ⟨⟨b,c⟩,hm,rfl⟩ := Finset.mem_map.1 h
  obtain ⟨h1,h2⟩ := hp (b,c) hm
  refine ⟨h1, (sf_iff _).2 ?_⟩
  have h3 := (sf_iff _).1 h2
  have heq : (w.map σ).take b ++ c :: (w.map σ).drop b =
      (w.take b ++ σ.symm c :: w.drop b).map σ := by simp
  dsimp only at h3
  rw [heq] at h3
  intro i l hi hl h
  refine h3 i l hi (by rw [List.length_map]; exact hl) (fun j hj hk => ?_)
  rw [List.getElem?_map, List.getElem?_map, show (w.take b ++ σ.symm c :: w.drop b)[j]? =
    (w.take b ++ σ.symm c :: w.drop b)[j + l]? from h j hj hk]
