import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H4.R1.H2`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H4.R1.H2`
(isomorphism classes `['14']`) via finite orbit-reduced 7-coloring
refutation certificates verified by kernel `decide`.
-/

section
open Finset
open scoped Classical
namespace E19CertN45
abbrev Block13 := Finset (Fin 13)
/- ## 1. Bitmask primitives -/
lemma nat_eq_zero_iff_testBit (n : Nat) : n = 0 ↔ ∀ k, n.testBit k = false := by
  constructor
  · intro h k; subst h; simp
  · intro h; apply Nat.eq_of_testBit_eq; intro k; simp [h k]
lemma nat_add_eq_or {a b : Nat} (h : a &&& b = 0) : a + b = a ||| b := by
  induction h_n : a + b using Nat.strong_induction_on generalizing a b with
  | _ n ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp at h_n ⊢; omega
    · by_cases hb0 : b = 0
      · subst hb0; simp at h_n ⊢; omega
      · have hbit0 : (a &&& b).testBit 0 = false := by rw [h]; simp
        rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero] at hbit0
        have ha_div : a / 2 + b / 2 < n := by omega
        have h_and_div : (a / 2) &&& (b / 2) = 0 := by
          rw [nat_eq_zero_iff_testBit]; intro k
          have hk := congrArg (fun x => x.testBit (k + 1)) h
          rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ, Nat.zero_testBit] at hk
          rw [Nat.testBit_and]; exact hk
        have hrec : a / 2 + b / 2 = (a / 2) ||| (b / 2) := ih _ ha_div h_and_div rfl
        subst h_n
        apply Nat.eq_of_testBit_eq
        intro k
        have hmod : a % 2 + b % 2 < 2 := by
          by_contra hge
          have ha1 : a % 2 = 1 := by omega
          have hb1 : b % 2 = 1 := by omega
          simp [ha1, hb1] at hbit0
        have hsum_div : (a + b) / 2 = a / 2 + b / 2 := by omega
        have hsum_mod : (a + b) % 2 = a % 2 + b % 2 := by omega
        cases k with
        | zero =>
          rw [Nat.testBit_or, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, hsum_mod]
          have : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have : b % 2 = 0 ∨ b % 2 = 1 := by omega
          rcases ‹a % 2 = 0 ∨ a % 2 = 1› with ha' | ha' <;> rcases ‹b % 2 = 0 ∨ b % 2 = 1› with hb' | hb' <;> simp_all
        | succ k' =>
          rw [Nat.testBit_or, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, hsum_div, hrec, Nat.testBit_or]
def blkMask (b : Block13) : Nat :=
  ∑ v ∈ b, (1 <<< v.1)
lemma shiftLeft_one_eq_two_pow (n : Nat) : (1 <<< n) = 2 ^ n := by
  simp [Nat.shiftLeft_eq]
lemma sum_shiftLeft_testBit (s : Finset (Fin 13)) (k : Nat) :
    (∑ x ∈ s, (1 <<< x.1)).testBit k = decide (∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ s) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : (1 <<< a.1) &&& (∑ x ∈ s, (1 <<< x.1)) = 0 := by
      rw [nat_eq_zero_iff_testBit]
      intro j
      rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow, ih j]
      by_cases hja : a.1 = j
      · subst hja; simp [ha]
      · simp [hja]
    rw [Finset.sum_insert ha, nat_add_eq_or hdisj, Nat.testBit_or,
        shiftLeft_one_eq_two_pow, Nat.testBit_two_pow, ih k]
    by_cases hka : a.1 = k
    · subst hka; simp [a.2]
    · simp only [hka, decide_false, Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨hk, hmem⟩; exact ⟨hk, mem_insert_of_mem hmem⟩
      · rintro ⟨hk, hmem⟩
        rcases mem_insert.mp hmem with heq | hmem'
        · exact absurd (congrArg Fin.val heq).symm hka
        · exact ⟨hk, hmem'⟩
lemma blkMask_testBit (b : Block13) (k : Nat) :
    (blkMask b).testBit k = decide (∃ hk : k < 13, (⟨k, hk⟩ : Fin 13) ∈ b) :=
  sum_shiftLeft_testBit b k
lemma blkMask_testBit_fin (b : Block13) (v : Fin 13) :
    (blkMask b).testBit v.1 = decide (v ∈ b) := by
  rw [blkMask_testBit]; simp [v.2]
lemma blkMask_inj {b1 b2 : Block13} (h : blkMask b1 = blkMask b2) : b1 = b2 := by
  ext v
  have hv := congrArg (fun n => n.testBit v.1) h
  simpa [blkMask_testBit_fin] using hv
lemma blkMask_and_eq_zero_iff (b1 b2 : Block13) :
    (blkMask b1 &&& blkMask b2) = 0 ↔ Disjoint b1 b2 := by
  rw [nat_eq_zero_iff_testBit, Finset.disjoint_left]
  constructor
  · intro h v hv1 hv2
    have := h v.1
    rw [Nat.testBit_and, blkMask_testBit_fin, blkMask_testBit_fin] at this
    simp [hv1, hv2] at this
  · intro h k
    rw [Nat.testBit_and, blkMask_testBit, blkMask_testBit]
    by_cases hk : k < 13
    · by_cases h1 : (⟨k, hk⟩ : Fin 13) ∈ b1
      · have h2 : (⟨k, hk⟩ : Fin 13) ∉ b2 := h h1
        simp [hk, h1, h2]
      · simp [hk, h1]
    · simp [hk]
lemma sub_and_testBit (U A i : Nat) :
    (U - (U &&& A)).testBit i = (U.testBit i && !A.testBit i) := by
  have hX : ∀ k, (Nat.bitwise (fun a b => a && !b) U A).testBit k = (U.testBit k && !A.testBit k) :=
    fun k => Nat.testBit_bitwise (by rfl) U A k
  have hXd : Nat.bitwise (fun a b => a && !b) U A &&& (U &&& A) = 0 := by
    rw [nat_eq_zero_iff_testBit]
    intro k; rw [Nat.testBit_and, Nat.testBit_and, hX]
    cases U.testBit k <;> cases A.testBit k <;> rfl
  have hXsum : Nat.bitwise (fun a b => a && !b) U A + (U &&& A) = U := by
    rw [nat_add_eq_or hXd]
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_or, Nat.testBit_and, hX]
    cases U.testBit k <;> cases A.testBit k <;> rfl
  have hXeq : U - (U &&& A) = Nat.bitwise (fun a b => a && !b) U A := by omega
  rw [hXeq, hX]
lemma div_sub_one_eq_of_mod_pos {x d : Nat} (hd : 0 < d) (hr : 0 < x % d) :
    (x - 1) / d = x / d := by
  have hdm := Nat.div_add_mod x d
  have hlt := Nat.mod_lt x hd
  have hsub : x - 1 = d * (x / d) + (x % d - 1) := by omega
  have hdiv0 : (x % d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
  rw [hsub, Nat.mul_add_div hd, hdiv0, Nat.add_zero]
lemma testBit_eq_div_mod (x j : Nat) : x.testBit j = decide ((x / 2 ^ j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have : 1 &&& x / 2 ^ j = (x / 2 ^ j) % 2 := by rw [Nat.and_comm, Nat.and_one_is_mod]
  rw [this]
  have : (x / 2 ^ j) % 2 = 0 ∨ (x / 2 ^ j) % 2 = 1 := by omega
  rcases this with h | h <;> simp [h]
lemma and_sub_one_eq_zero_iff (x : Nat) :
    (x &&& (x - 1)) = 0 ↔ ∀ i j : Nat, x.testBit i = true → x.testBit j = true → i = j := by
  constructor
  · intro h i j hi hj
    by_contra hne
    wlog hlt : i < j generalizing i j
    · exact this j i hj hi (Ne.symm hne) (by omega)
    have hr : 0 < x % 2 ^ j := by
      have h1 : (x % 2 ^ j).testBit i = true := by rw [Nat.testBit_mod_two_pow]; simp [hlt, hi]
      by_contra h0
      have h0' : x % 2 ^ j = 0 := by omega
      rw [h0'] at h1; simp at h1
    have hdiv := div_sub_one_eq_of_mod_pos (Nat.two_pow_pos j) hr
    have hbit : (x - 1).testBit j = true := by
      rw [testBit_eq_div_mod, hdiv, ← testBit_eq_div_mod]; exact hj
    have h0 := congrArg (fun n => n.testBit j) h
    rw [Nat.testBit_and, hj, hbit] at h0; simp at h0
  · intro h
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hex : ∃ i, x.testBit i = true := by
        by_contra hall
        apply hx0; rw [nat_eq_zero_iff_testBit]
        intro k; cases hk : x.testBit k <;> [rfl; exact absurd ⟨k, hk⟩ hall]
      obtain ⟨i, hi⟩ := hex
      have hx_eq : x = 2 ^ i := by
        apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_two_pow]
        by_cases hki : i = k
        · subst hki; simp [hi]
        · simp only [hki, decide_false]
          cases hk : x.testBit k
          · rfl
          · exact absurd (h i k hi hk) hki
      rw [hx_eq, nat_eq_zero_iff_testBit]
      intro k; rw [Nat.testBit_and, Nat.testBit_two_pow]
      by_cases hik : i = k
      · subst hik
        have hlt : 2 ^ i - 1 < 2 ^ i := by have := Nat.two_pow_pos i; omega
        simp [Nat.testBit_lt_two_pow hlt]
      · simp [hik]
lemma lowBit_decomp (x : Nat) (hx : x ≠ 0) :
    let x1 := x &&& (x - 1)
    let p0 := x - x1
    (p0 &&& (p0 - 1)) = 0 ∧ (∀ k, x.testBit k = (p0.testBit k || x1.testBit k)) := by
  dsimp only
  have hex : ∃ k, x.testBit k = true := by
    by_contra hall
    apply hx; rw [nat_eq_zero_iff_testBit]
    intro k; cases hk : x.testBit k <;> [rfl; exact absurd ⟨k, hk⟩ hall]
  let l := Nat.find hex
  have hl : x.testBit l = true := Nat.find_spec hex
  have hmin : ∀ k < l, x.testBit k = false := fun k hk => by
    have := Nat.find_min hex hk
    cases h : x.testBit k <;> [rfl; exact absurd h this]
  have hx1_bit : ∀ k, (x &&& (x - 1)).testBit k = if k = l then false else x.testBit k := by
    intro k
    rw [Nat.testBit_and]
    by_cases hkl : k < l
    · rw [hmin k hkl]; simp [show k ≠ l by omega]
    · by_cases heq : k = l
      · subst heq
        have hmod0 : x % 2 ^ l = 0 := by
          rw [nat_eq_zero_iff_testBit]
          intro j; rw [Nat.testBit_mod_two_pow]
          by_cases hjl : j < l
          · simp [hjl, hmin j hjl]
          · simp [hjl]
        have hdm := Nat.div_add_mod x (2 ^ l)
        have hqpos : 0 < x / 2 ^ l := by
          rw [Nat.pos_iff_ne_zero]; intro hq0
          rw [hq0, hmod0, Nat.mul_zero, Nat.zero_add] at hdm; exact hx hdm.symm
        have hp2 := Nat.two_pow_pos l
        have hsub : x - 1 = 2 ^ l * (x / 2 ^ l - 1) + (2 ^ l - 1) := by
          have hm : 2 ^ l * (x / 2 ^ l) = 2 ^ l * (x / 2 ^ l - 1) + 2 ^ l := by
            rw [← Nat.mul_add_one]; congr 1; omega
          omega
        have hdiv0 : (2 ^ l - 1) / 2 ^ l = 0 := Nat.div_eq_of_lt (by omega)
        have hdiv : (x - 1) / 2 ^ l = x / 2 ^ l - 1 := by
          rw [hsub, Nat.mul_add_div hp2, hdiv0, Nat.add_zero]
        have hodd : (x / 2 ^ l) % 2 = 1 := by
          rw [testBit_eq_div_mod] at hl; simpa using hl
        have heven : (x - 1).testBit l = false := by
          rw [testBit_eq_div_mod, hdiv]
          have : (x / 2 ^ l - 1) % 2 = 0 := by omega
          simp [this]
        simp [heven]
      · have hgt : l < k := by omega
        have hr : 0 < x % 2 ^ k := by
          have h1 : (x % 2 ^ k).testBit l = true := by rw [Nat.testBit_mod_two_pow]; simp [hgt, hl]
          by_contra h0
          have h0' : x % 2 ^ k = 0 := by omega
          rw [h0'] at h1; simp at h1
        have hdiv := div_sub_one_eq_of_mod_pos (Nat.two_pow_pos k) hr
        have hsame : (x - 1).testBit k = x.testBit k := by
          rw [testBit_eq_div_mod, testBit_eq_div_mod, hdiv]
        simp [heq, hsame]
  have hp0_eq : x - (x &&& (x - 1)) = 2 ^ l := by
    have hd : (2 ^ l) &&& (x &&& (x - 1)) = 0 := by
      rw [nat_eq_zero_iff_testBit]
      intro k; rw [Nat.testBit_and, Nat.testBit_two_pow, hx1_bit]
      by_cases hkl : l = k
      · subst hkl; simp
      · simp [hkl]
    have hsum : 2 ^ l + (x &&& (x - 1)) = x := by
      rw [nat_add_eq_or hd]
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_or, Nat.testBit_two_pow, hx1_bit]
      by_cases hkl : l = k
      · subst hkl; simp [hl]
      · simp [hkl, Ne.symm hkl]
    exact Nat.sub_eq_of_eq_add hsum.symm
  constructor
  · rw [hp0_eq, and_sub_one_eq_zero_iff]
    intro i j hi hj
    rw [Nat.testBit_two_pow] at hi hj
    have hi' : l = i := by simpa using hi
    have hj' : l = j := by simpa using hj
    omega
  · intro k
    rw [hp0_eq, Nat.testBit_two_pow, hx1_bit]
    by_cases hkl : l = k
    · subst hkl; simp [hl]
    · simp [hkl, Ne.symm hkl]
lemma blkMask_inter_card_le_one_iff (b1 b2 : Block13) :
    let x := blkMask b1 &&& blkMask b2
    (x &&& (x - 1)) = 0 ↔ (b1 ∩ b2).card ≤ 1 := by
  dsimp only
  rw [and_sub_one_eq_zero_iff, Finset.card_le_one]
  constructor
  · intro h u hu v hv
    have hu' : (blkMask b1 &&& blkMask b2).testBit u.1 = true := by
      rw [Nat.testBit_and, blkMask_testBit_fin, blkMask_testBit_fin]
      simp [(mem_inter.mp hu).1, (mem_inter.mp hu).2]
    have hv' : (blkMask b1 &&& blkMask b2).testBit v.1 = true := by
      rw [Nat.testBit_and, blkMask_testBit_fin, blkMask_testBit_fin]
      simp [(mem_inter.mp hv).1, (mem_inter.mp hv).2]
    exact Fin.ext (h u.1 v.1 hu' hv')
  · intro h i j hi hj
    rw [Nat.testBit_and, blkMask_testBit, blkMask_testBit] at hi hj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hi hj
    obtain ⟨⟨hi13, hi1⟩, ⟨_, hi2⟩⟩ := hi
    obtain ⟨⟨hj13, hj1⟩, ⟨_, hj2⟩⟩ := hj
    have heq := h (a := (⟨i, hi13⟩ : Fin 13)) (mem_inter.mpr ⟨hi1, hi2⟩) (b := (⟨j, hj13⟩ : Fin 13)) (mem_inter.mpr ⟨hj1, hj2⟩)
    exact congrArg Fin.val heq
/- ## 2. Fast O(1) singleton+pencil+triangle coloring verifier & Cert tree -/
inductive Cert where
  | c (m b0 b1 b2 : Nat) : Cert
  | s (m b0 b1 b2 : Nat) (ch : List (Nat × Cert)) : Cert
  | dc (pk : Nat) : Cert
  | ds (pk : Nat) (ch : List (Nat × Cert)) : Cert
def opsClr (acc : Nat) : Nat → Nat → Nat
  | 0, _ => acc
  | fuel + 1, pk =>
    if pk == 0 then acc
    else opsClr (acc ||| (1 <<< (((pk &&& 1023) - 1) >>> 3))) fuel (pk >>> 10)
def opsSet (bitMask acc : Nat) : Nat → Nat → Nat
  | 0, _ => acc
  | fuel + 1, pk =>
    if pk == 0 then acc
    else
      let e := (pk &&& 1023) - 1
      let acc' := if (e &&& bitMask) != 0 then acc ||| (1 <<< (e >>> 3)) else acc
      opsSet bitMask acc' fuel (pk >>> 10)
def chkPencil (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (x : Nat) (skip : Nat) : Bool :=
  (skip != 0 && (x &&& v0) == x) || (skip != 1 && (x &&& v1) == x) ||
  (skip != 2 && (x &&& v2) == x) || (skip != 3 && (x &&& v3) == x) ||
  (skip != 4 && (x &&& v4) == x) || (skip != 5 && (x &&& v5) == x) ||
  (skip != 6 && (x &&& v6) == x) || (skip != 7 && (x &&& v7) == x) ||
  (skip != 8 && (x &&& v8) == x) || (skip != 9 && (x &&& v9) == x) ||
  (skip != 10 && (x &&& v10) == x) || (skip != 11 && (x &&& v11) == x) ||
  (skip != 12 && (x &&& v12) == x)
def chkV (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (mc vm : Nat) (v : Nat) : Bool :=
  let x := mc &&& vm
  let x1 := x &&& (x - 1)
  if x1 == 0 then true
  else if chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 x v then true
  else
    let x2 := x1 &&& (x1 - 1)
    if x2 == 0 || (x2 &&& (x2 - 1)) != 0 then false
    else
      let p0 := x - x1
      let p1 := x1 - x2
      chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p0 ||| p1) v &&
      chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p0 ||| x2) v &&
      chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p1 ||| x2) v
def checkOne (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (mc bad : Nat) : Bool :=
  if (mc &&& bad) != 0 then false
  else
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v0 0 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v1 1 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v2 2 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v3 3 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v4 4 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v5 5 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v6 6 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v7 7 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v8 8 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v9 9 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v10 10 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v11 11 &&
    chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc v12 12
def checkCol (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat)
    (bc0 bc1 bc2 bc3 bc4 bc5 bc6 : Nat) (U b0 b1 b2 : Nat) : Bool :=
  let p0 := U &&& b0
  let p1 := U &&& b1
  let p2 := U &&& b2
  let n0 := U - p0
  let n1 := U - p1
  let n2 := U - p2
  if (p0 &&& p1 &&& p2) != 0 then false
  else
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (n0 &&& n1 &&& n2) bc0 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p0 &&& n1 &&& n2) bc1 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (n0 &&& p1 &&& n2) bc2 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p0 &&& p1 &&& n2) bc3 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (n0 &&& n1 &&& p2) bc4 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (p0 &&& n1 &&& p2) bc5 &&
    checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (n0 &&& p1 &&& p2) bc6
def foldH : List (Nat × Cert) → Nat → Nat
  | [], acc => acc
  | (u, _) :: xs, acc => foldH xs (acc ||| (1 <<< u))
def vmAt (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (v : Fin 13) : Nat :=
  match v.1 with
  | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6
  | 7 => v7 | 8 => v8 | 9 => v9 | 10 => v10 | 11 => v11 | _ => v12
lemma chkPencil_sound (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (x : Nat) (v : Fin 13)
    (h : chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 x v.1 = true) :
    ∃ w : Fin 13, w ≠ v ∧ (x &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w) = x := by
  unfold chkPencil at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with (((((((((((⟨hne, heq⟩ | ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) |
    ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) | ⟨hne, heq⟩) |
    ⟨hne, heq⟩) | ⟨hne, heq⟩
  · exact ⟨0, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨1, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨2, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨3, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨4, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨5, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨6, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨7, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨8, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨9, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨10, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨11, fun h => hne (congrArg Fin.val h.symm), heq⟩
  · exact ⟨12, fun h => hne (congrArg Fin.val h.symm), heq⟩
lemma chkV_sound (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (mc : Nat) (v : Fin 13)
    (h : chkV v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v) v.1 = true) :
    ∀ i j : Nat, i ≠ j →
      (mc &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i = true →
      (mc &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit j = true →
      ∃ w : Fin 13, w ≠ v ∧
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit i = true ∧
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit j = true := by
  intro i j hij hi hj
  generalize hx_eq : (mc &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v) = x at h hi hj
  unfold chkV at h; rw [hx_eq] at h
  dsimp only at h
  have hxne : x ≠ 0 := by intro h0; rw [h0] at hi; simp at hi
  by_cases hx1 : (x &&& (x - 1)) = 0
  · exact absurd ((and_sub_one_eq_zero_iff x).mp hx1 i j hi hj) hij
  · rw [if_neg (by simp [hx1])] at h
    by_cases hpen : chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 x v.1 = true
    · obtain ⟨w, hwne, hweq⟩ := chkPencil_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 x v hpen
      refine ⟨w, hwne, ?_, ?_⟩
      · have := congrArg (fun n => n.testBit i) hweq; rw [Nat.testBit_and, hi] at this; simpa using this
      · have := congrArg (fun n => n.testBit j) hweq; rw [Nat.testBit_and, hj] at this; simpa using this
    · rw [if_neg hpen] at h
      set x1 := x &&& (x - 1)
      set x2 := x1 &&& (x1 - 1)
      have hx2_ok : ¬ ((x2 == 0 || (x2 &&& (x2 - 1)) != 0) = true) := by
        intro hbad; rw [if_pos hbad] at h; simp at h
      rw [if_neg hx2_ok] at h
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not] at hx2_ok
      obtain ⟨hx2_ne, hx2_sing⟩ := hx2_ok
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨hp01, hp02⟩, hp12⟩ := h
      have ⟨hp0_sing, hx_dec⟩ := lowBit_decomp x hxne
      have ⟨hp1_sing, hx1_dec⟩ := lowBit_decomp x1 hx1
      set p0 := x - x1
      set p1 := x1 - x2
      have hmem3 : ∀ k, x.testBit k = true → p0.testBit k = true ∨ p1.testBit k = true ∨ x2.testBit k = true := by
        intro k hk
        have h1 := hx_dec k; rw [hk] at h1
        rcases Bool.or_eq_true_iff.mp h1.symm with h0 | h1'
        · exact Or.inl h0
        · have h2 := hx1_dec k; rw [h1'] at h2
          rcases Bool.or_eq_true_iff.mp h2.symm with h1'' | h2'
          · exact Or.inr (Or.inl h1'')
          · exact Or.inr (Or.inr h2')
      have hpair : ∀ (A B : Nat),
          chkPencil v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (A ||| B) v.1 = true →
          (A ||| B).testBit i = true → (A ||| B).testBit j = true →
          ∃ w : Fin 13, w ≠ v ∧
            (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit i = true ∧
            (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit j = true := by
        intro A B hAB hAi hAj
        obtain ⟨w, hwne, hweq⟩ := chkPencil_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 (A ||| B) v hAB
        refine ⟨w, hwne, ?_, ?_⟩
        · have := congrArg (fun n => n.testBit i) hweq; rw [Nat.testBit_and, hAi] at this; simpa using this
        · have := congrArg (fun n => n.testBit j) hweq; rw [Nat.testBit_and, hAj] at this; simpa using this
      rcases hmem3 i hi with hi0 | hi1 | hi2 <;> rcases hmem3 j hj with hj0 | hj1 | hj2
      · exact absurd ((and_sub_one_eq_zero_iff p0).mp hp0_sing i j hi0 hj0) hij
      · exact hpair p0 p1 hp01 (by rw [Nat.testBit_or, hi0]; rfl) (by rw [Nat.testBit_or, hj1]; simp)
      · exact hpair p0 x2 hp02 (by rw [Nat.testBit_or, hi0]; rfl) (by rw [Nat.testBit_or, hj2]; simp)
      · exact hpair p0 p1 hp01 (by rw [Nat.testBit_or, hi1]; simp) (by rw [Nat.testBit_or, hj0]; rfl)
      · exact absurd ((and_sub_one_eq_zero_iff p1).mp hp1_sing i j hi1 hj1) hij
      · exact hpair p1 x2 hp12 (by rw [Nat.testBit_or, hi1]; rfl) (by rw [Nat.testBit_or, hj2]; simp)
      · exact hpair p0 x2 hp02 (by rw [Nat.testBit_or, hi2]; simp) (by rw [Nat.testBit_or, hj0]; rfl)
      · exact hpair p1 x2 hp12 (by rw [Nat.testBit_or, hi2]; simp) (by rw [Nat.testBit_or, hj1]; simp)
      · exact absurd ((and_sub_one_eq_zero_iff x2).mp hx2_sing i j hi2 hj2) hij
lemma checkOne_sound (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (mc bad : Nat)
    (h : checkOne v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc bad = true) :
    (mc &&& bad) = 0 ∧
    ∀ v : Fin 13, ∀ i j : Nat, i ≠ j →
      (mc &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i = true →
      (mc &&& vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit j = true →
      ∃ w : Fin 13, w ≠ v ∧
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit i = true ∧
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit j = true := by
  unfold checkOne at h
  split at h
  · simp at h
  · rename_i hbad
    simp only [bne_iff_ne, ne_eq, not_not] at hbad
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩ := h
    refine ⟨hbad, fun v => ?_⟩
    fin_cases v
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 0 h0
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 1 h1
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 2 h2
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 3 h3
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 4 h4
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 5 h5
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 6 h6
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 7 h7
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 8 h8
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 9 h9
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 10 h10
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 11 h11
    · exact chkV_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 mc 12 h12
def bitColor (b0 b1 b2 i : Nat) : Nat :=
  (if b0.testBit i then 1 else 0) +
  (if b1.testBit i then 2 else 0) +
  (if b2.testBit i then 4 else 0)
def bcAt (bc0 bc1 bc2 bc3 bc4 bc5 bc6 c : Nat) : Nat :=
  match c with
  | 0 => bc0 | 1 => bc1 | 2 => bc2 | 3 => bc3 | 4 => bc4 | 5 => bc5 | _ => bc6
lemma checkCol_sound (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat)
    (bc0 bc1 bc2 bc3 bc4 bc5 bc6 U b0 b1 b2 : Nat)
    (hchk : checkCol v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 bc0 bc1 bc2 bc3 bc4 bc5 bc6 U b0 b1 b2 = true) :
    (∀ i, U.testBit i = true → bitColor b0 b1 b2 i < 7) ∧
    (∀ i, U.testBit i = true → (bcAt bc0 bc1 bc2 bc3 bc4 bc5 bc6 (bitColor b0 b1 b2 i)).testBit i = false) ∧
    (∀ i j, i ≠ j → U.testBit i = true → U.testBit j = true →
      bitColor b0 b1 b2 i = bitColor b0 b1 b2 j →
      ∀ v : Fin 13,
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i = true →
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit j = true →
        ∃ w : Fin 13, w ≠ v ∧
          (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit i = true ∧
          (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 w).testBit j = true) := by
  unfold checkCol at hchk; dsimp only at hchk
  split at hchk
  · simp at hchk
  · rename_i hno7
    simp only [bne_iff_ne, ne_eq, not_not] at hno7
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩, hc6⟩ := hchk
    have hlt7 : ∀ i, U.testBit i = true → bitColor b0 b1 b2 i < 7 := by
      intro i hi
      have h0 := congrArg (fun n => n.testBit i) hno7
      simp only [Nat.testBit_and, hi, Bool.true_and, Nat.zero_testBit] at h0
      unfold bitColor
      cases hb0 : b0.testBit i <;> cases hb1 : b1.testBit i <;> cases hb2 : b2.testBit i <;> simp_all
    have hbit_eq : ∀ i j, bitColor b0 b1 b2 i = bitColor b0 b1 b2 j →
        b0.testBit i = b0.testBit j ∧ b1.testBit i = b1.testBit j ∧ b2.testBit i = b2.testBit j := by
      intro i j heq
      unfold bitColor at heq
      cases h0i : b0.testBit i <;> cases h1i : b1.testBit i <;> cases h2i : b2.testBit i <;>
      cases h0j : b0.testBit j <;> cases h1j : b1.testBit j <;> cases h2j : b2.testBit j <;>
        simp_all
    refine ⟨hlt7, ?_, ?_⟩
    · intro i hi
      have h0 := hlt7 i hi
      unfold bitColor
      cases hb0 : b0.testBit i <;> cases hb1 : b1.testBit i <;> cases hb2 : b2.testBit i
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc0).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc4).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc2).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc6).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc1).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc5).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · have hm := (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc3).1
        have := congrArg (fun n => n.testBit i) hm
        simpa [bcAt, Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2] using this
      · exfalso; unfold bitColor at h0; simp [hb0, hb1, hb2] at h0
    · intro i j hij hi hj hceq v hvi hvj
      have ⟨h0, h1, h2⟩ := hbit_eq i j hceq
      have hlt := hlt7 i hi
      cases hb0 : b0.testBit i <;> cases hb1 : b1.testBit i <;> cases hb2 : b2.testBit i
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc0).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc4).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc2).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc6).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc1).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc5).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exact (checkOne_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ hc3).2 v i j hij
          (by simp [Nat.testBit_and, sub_and_testBit, hi, hb0, hb1, hb2, hvi])
          (by simp [Nat.testBit_and, sub_and_testBit, hj, ← h0, ← h1, ← h2, hb0, hb1, hb2, hvj])
      · exfalso; unfold bitColor at hlt; simp [hb0, hb1, hb2] at hlt
mutual
def checkCertG (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (pm pb0 pb1 pb2 P allowed rem : Nat) : Cert → Bool
  | .c m b0 b1 b2 =>
    let U := if rem == 0 then P else (P ||| allowed)
    chkMode m U b0 b1 b2
  | .dc pk =>
    let U := if rem == 0 then P else (P ||| allowed)
    let keep := 0x3fffffffffffffffffff - opsClr 0 12 pk
    chkMode pm U ((pb0 &&& keep) ||| opsSet 1 0 12 pk) ((pb1 &&& keep) ||| opsSet 2 0 12 pk) ((pb2 &&& keep) ||| opsSet 4 0 12 pk)
  | .s m b0 b1 b2 ch =>
    match rem with
    | 0 => false
    | rem' + 1 =>
      let H := foldH ch 0
      let U := P ||| allowed
      chkMode m (U - (U &&& H)) b0 b1 b2 &&
      checkChG chkMode compat m b0 b1 b2 P allowed rem' ch
  | .ds pk ch =>
    match rem with
    | 0 => false
    | rem' + 1 =>
      let H := foldH ch 0
      let U := P ||| allowed
      let keep := 0x3fffffffffffffffffff - opsClr 0 12 pk
      let b0 := (pb0 &&& keep) ||| opsSet 1 0 12 pk
      let b1 := (pb1 &&& keep) ||| opsSet 2 0 12 pk
      let b2 := (pb2 &&& keep) ||| opsSet 4 0 12 pk
      chkMode pm (U - (U &&& H)) b0 b1 b2 &&
      checkChG chkMode compat pm b0 b1 b2 P allowed rem' ch
def checkChG (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (pm pb0 pb1 pb2 P allowed rem' : Nat) : List (Nat × Cert) → Bool
  | [] => true
  | (u, ch) :: rest =>
    let bit := 1 <<< u
    if (allowed &&& bit) == 0 then false
    else
      let al' := allowed - bit
      checkCertG chkMode compat pm pb0 pb1 pb2 (P ||| bit) (al' &&& compat u) rem' ch &&
      checkChG chkMode compat pm pb0 pb1 pb2 P al' rem' rest
end
lemma foldH_testBit (ch : List (Nat × Cert)) (acc k : Nat) :
    (foldH ch acc).testBit k = (acc.testBit k || decide (∃ c, (k, c) ∈ ch)) := by
  induction ch generalizing acc with
  | nil => simp [foldH]
  | cons p rest ih =>
    rcases p with ⟨u, cu⟩
    simp only [foldH, ih, Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
    by_cases huk : u = k
    · subst huk; simp
    · simp only [huk, decide_false, Bool.or_false, List.mem_cons, Prod.mk.injEq]
      congr 1; simp [Ne.symm huk]
mutual
lemma checkCertG_refutes (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (S : Finset Nat)
    (hS_compat : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → (compat u).testBit w = true)
    (hS_uncol : ∀ m U b0 b1 b2, chkMode m U b0 b1 b2 = true → (∀ i ∈ S, U.testBit i = true) → False)
    (pm pb0 pb1 pb2 P allowed rem : Nat) : ∀ (cert : Cert),
      checkCertG chkMode compat pm pb0 pb1 pb2 P allowed rem cert = true →
      (∀ u, P.testBit u = true → u ∈ S) →
      (∀ u ∈ S, P.testBit u = true ∨ allowed.testBit u = true) →
      (P &&& allowed) = 0 →
      (S.filter fun u => !P.testBit u).card ≤ rem →
      False
  | .c m b0 b1 b2, hchk, _, hSub, _, hrem => by
    unfold checkCertG at hchk
    refine hS_uncol m _ b0 b1 b2 hchk (fun i hi => ?_)
    by_cases hr0 : rem = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      have hcard0 : (S.filter fun u => !P.testBit u).card = 0 := by omega
      have hnot : i ∉ S.filter fun u => !P.testBit u := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [mem_filter, hi, true_and, Bool.not_eq_true'] at hnot
      cases hPi : P.testBit i <;> [exact absurd hPi hnot; rfl]
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      rcases hSub i hi with h1 | h2
      · simp [h1]
      · simp [h2]
  | .dc pk, hchk, _, hSub, _, hrem => by
    unfold checkCertG at hchk
    dsimp only at hchk
    refine hS_uncol pm _ _ _ _ hchk (fun i hi => ?_)
    by_cases hr0 : rem = 0
    · simp only [hr0, beq_self_eq_true, ↓reduceIte]
      have hcard0 : (S.filter fun u => !P.testBit u).card = 0 := by omega
      have hnot : i ∉ S.filter fun u => !P.testBit u := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [mem_filter, hi, true_and, Bool.not_eq_true'] at hnot
      cases hPi : P.testBit i <;> [exact absurd hPi hnot; rfl]
    · simp only [beq_false_of_ne hr0, Bool.false_eq_true, ↓reduceIte, Nat.testBit_or]
      rcases hSub i hi with h1 | h2
      · simp [h1]
      · simp [h2]
  | .s m b0 b1 b2 ch, hchk, hPsub, hSub, hdisj, hrem => by
    unfold checkCertG at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hcol, hch⟩ := hchk
      by_cases hhit : ∃ p ∈ ch, p.1 ∈ S
      · exact checkChG_refutes chkMode compat S hS_compat hS_uncol m b0 b1 b2 P allowed rem' ch hch hPsub hSub hdisj hrem hhit
      · refine hS_uncol m _ b0 b1 b2 hcol (fun i hi => ?_)
        rw [sub_and_testBit, Nat.testBit_or, foldH_testBit]
        have hiU : (P.testBit i || allowed.testBit i) = true := by
          rcases hSub i hi with h1 | h2
          · simp [h1]
          · simp [h2]
        have hiH : ¬ ∃ c, (i, c) ∈ ch := fun ⟨c, hc⟩ => hhit ⟨(i, c), hc, hi⟩
        simp [hiU, hiH]
  | .ds pk ch, hchk, hPsub, hSub, hdisj, hrem => by
    unfold checkCertG at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      dsimp only at hchk
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hcol, hch⟩ := hchk
      by_cases hhit : ∃ p ∈ ch, p.1 ∈ S
      · exact checkChG_refutes chkMode compat S hS_compat hS_uncol pm _ _ _ P allowed rem' ch hch hPsub hSub hdisj hrem hhit
      · refine hS_uncol pm _ _ _ _ hcol (fun i hi => ?_)
        rw [sub_and_testBit, Nat.testBit_or, foldH_testBit]
        have hiU : (P.testBit i || allowed.testBit i) = true := by
          rcases hSub i hi with h1 | h2
          · simp [h1]
          · simp [h2]
        have hiH : ¬ ∃ c, (i, c) ∈ ch := fun ⟨c, hc⟩ => hhit ⟨(i, c), hc, hi⟩
        simp [hiU, hiH]
lemma checkChG_refutes (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (S : Finset Nat)
    (hS_compat : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → (compat u).testBit w = true)
    (hS_uncol : ∀ m U b0 b1 b2, chkMode m U b0 b1 b2 = true → (∀ i ∈ S, U.testBit i = true) → False)
    (pm pb0 pb1 pb2 P allowed rem' : Nat) : ∀ (ch : List (Nat × Cert)),
      checkChG chkMode compat pm pb0 pb1 pb2 P allowed rem' ch = true →
      (∀ u, P.testBit u = true → u ∈ S) →
      (∀ u ∈ S, P.testBit u = true ∨ allowed.testBit u = true) →
      (P &&& allowed) = 0 →
      (S.filter fun u => !P.testBit u).card ≤ rem' + 1 →
      (∃ p ∈ ch, p.1 ∈ S) →
      False
  | [], _, _, _, _, _, ⟨p, hp, _⟩ => by simp at hp
  | (u, cu) :: rest, hchk, hPsub, hSub, hdisj, hrem, hhit => by
    unfold checkChG at hchk
    dsimp only at hchk
    have hal_u : (allowed &&& (1 <<< u)) ≠ 0 := by
      intro h0; rw [if_pos (beq_iff_eq.mpr h0)] at hchk; simp at hchk
    rw [if_neg (by simp [hal_u])] at hchk
    simp only [Bool.and_eq_true] at hchk
    obtain ⟨hcu, hrest⟩ := hchk
    have hbit_u : allowed.testBit u = true := by
      by_contra hf
      have hf' : allowed.testBit u = false := by cases h : allowed.testBit u <;> [rfl; exact absurd h hf]
      apply hal_u; rw [nat_eq_zero_iff_testBit]; intro k
      rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
      by_cases huk : u = k
      · subst huk; simp [hf']
      · simp [huk]
    have hPu_false : P.testBit u = false := by
      have := congrArg (fun n => n.testBit u) hdisj
      rw [Nat.testBit_and, hbit_u] at this; simpa using this
    have hal'_eq : allowed - (1 <<< u) = allowed - (allowed &&& (1 <<< u)) := by
      have : allowed &&& (1 <<< u) = 1 <<< u := by
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
        by_cases huk : u = k
        · subst huk; simp [hbit_u]
        · simp [huk]
      rw [this]
    have hal'_bit : ∀ k, (allowed - (1 <<< u)).testBit k = (allowed.testBit k && decide (k ≠ u)) := by
      intro k
      rw [hal'_eq, sub_and_testBit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
      by_cases hku : k = u
      · subst hku; simp
      · simp [hku, Ne.symm hku]
    by_cases huS : u ∈ S
    · have hP'sub : ∀ w, (P ||| (1 <<< u)).testBit w = true → w ∈ S := by
        intro w hw
        rw [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at hw
        rcases Bool.or_eq_true_iff.mp hw with h1 | h2
        · exact hPsub w h1
        · have : u = w := by simpa using h2
          exact this ▸ huS
      have hSub' : ∀ w ∈ S, (P ||| (1 <<< u)).testBit w = true ∨ ((allowed - (1 <<< u)) &&& compat u).testBit w = true := by
        intro w hw
        by_cases hwu : w = u
        · left; subst hwu; rw [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]; simp
        · rcases hSub w hw with h1 | h2
          · left; rw [Nat.testBit_or, h1]; rfl
          · right; rw [Nat.testBit_and, hal'_bit, h2, hS_compat u huS w hw (Ne.symm hwu)]; simp [hwu]
      have hdisj' : ((P ||| (1 <<< u)) &&& ((allowed - (1 <<< u)) &&& compat u)) = 0 := by
        rw [nat_eq_zero_iff_testBit]; intro k
        rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, hal'_bit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
        by_cases hku : k = u
        · subst hku; simp
        · have h0 := congrArg (fun n => n.testBit k) hdisj
          rw [Nat.testBit_and] at h0
          cases hPk : P.testBit k <;> cases hAk : allowed.testBit k <;> simp_all [Ne.symm hku]
      have hrem' : (S.filter fun w => !(P ||| (1 <<< u)).testBit w).card ≤ rem' := by
        have hsub_f : (S.filter fun w => !(P ||| (1 <<< u)).testBit w) ⊆ (S.filter fun w => !P.testBit w).erase u := by
          intro w hw
          simp only [mem_filter, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff,
                     shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at hw
          refine mem_erase.mpr ⟨?_, mem_filter.mpr ⟨hw.1, by simp [hw.2.1]⟩⟩
          intro hwu; subst hwu; simp at hw
        have hu_in : u ∈ S.filter fun w => !P.testBit w := mem_filter.mpr ⟨huS, by simp [hPu_false]⟩
        have hle := Finset.card_le_card hsub_f
        rw [Finset.card_erase_of_mem hu_in] at hle
        omega
      exact checkCertG_refutes chkMode compat S hS_compat hS_uncol pm pb0 pb1 pb2 (P ||| (1 <<< u)) ((allowed - (1 <<< u)) &&& compat u) rem' cu hcu hP'sub hSub' hdisj' hrem'
    · have hhit' : ∃ p ∈ rest, p.1 ∈ S := by
        obtain ⟨p, hp, hpS⟩ := hhit
        rcases List.mem_cons.mp hp with rfl | hp'
        · exact absurd hpS huS
        · exact ⟨p, hp', hpS⟩
      have hSub' : ∀ w ∈ S, P.testBit w = true ∨ (allowed - (1 <<< u)).testBit w = true := by
        intro w hw
        have hwu : w ≠ u := fun h => huS (h ▸ hw)
        rcases hSub w hw with h1 | h2
        · exact Or.inl h1
        · right; rw [hal'_bit, h2]; simp [hwu]
      have hdisj' : (P &&& (allowed - (1 <<< u))) = 0 := by
        rw [nat_eq_zero_iff_testBit]; intro k
        rw [Nat.testBit_and, hal'_bit]
        have h0 := congrArg (fun n => n.testBit k) hdisj
        rw [Nat.testBit_and] at h0
        cases hPk : P.testBit k <;> cases hAk : allowed.testBit k <;> simp_all
      exact checkChG_refutes chkMode compat S hS_compat hS_uncol pm pb0 pb1 pb2 P (allowed - (1 <<< u)) rem' rest hrest hPsub hSub' hdisj' hrem hhit'
end
end E19CertN45
end

namespace E19K6Bridge
open Finset E19CertN45
open scoped Classical
def mapBlk (σ : Equiv.Perm (Fin 13)) (b : Block13) : Block13 :=
  b.map σ.toEmbedding
def mapFam (σ : Equiv.Perm (Fin 13)) (L : Finset Block13) : Finset Block13 :=
  L.image (mapBlk σ)
lemma mapBlk_inj (σ : Equiv.Perm (Fin 13)) : Function.Injective (mapBlk σ) := by
  intro a b h
  ext v
  have hv := Finset.ext_iff.mp h (σ v)
  simpa [mapBlk] using hv
lemma mapBlk_card (σ : Equiv.Perm (Fin 13)) (b : Block13) : (mapBlk σ b).card = b.card :=
  Finset.card_map _
lemma mapBlk_inter (σ : Equiv.Perm (Fin 13)) (a b : Block13) :
    mapBlk σ a ∩ mapBlk σ b = mapBlk σ (a ∩ b) := by
  ext y
  obtain ⟨x, rfl⟩ := σ.surjective y
  simp [mapBlk]
lemma mapBlk_disjoint (σ : Equiv.Perm (Fin 13)) (a b : Block13) :
    Disjoint (mapBlk σ a) (mapBlk σ b) ↔ Disjoint a b := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  constructor
  · intro h x hxa hxb
    exact h (mem_map.mpr ⟨x, hxa, rfl⟩) (mem_map.mpr ⟨x, hxb, rfl⟩)
  · intro h y hya hyb
    obtain ⟨x1, hx1, rfl⟩ := mem_map.mp hya
    obtain ⟨x2, hx2, heq⟩ := mem_map.mp hyb
    have : x2 = x1 := σ.injective heq
    exact h hx1 (this ▸ hx2)
lemma mapBlk_inter_nonempty (σ : Equiv.Perm (Fin 13)) (a b : Block13) :
    (mapBlk σ a ∩ mapBlk σ b).Nonempty ↔ (a ∩ b).Nonempty := by
  rw [mapBlk_inter]; exact Finset.map_nonempty
lemma mapFam_filter_card (σ : Equiv.Perm (Fin 13)) (L : Finset Block13) (p : Nat → Prop) [DecidablePred p] :
    (mapFam σ L).filter (fun b => p b.card) = (L.filter (fun b => p b.card)).image (mapBlk σ) := by
  ext y
  simp only [mem_filter, mapFam, mem_image]
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hp⟩; exact ⟨x, ⟨hx, by simpa [mapBlk_card] using hp⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hp⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, by simpa [mapBlk_card] using hp⟩
lemma mapFam_no7 (σ : Equiv.Perm (Fin 13)) {L : Finset Block13}
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ¬ ∃ c3 : ↑((mapFam σ L).filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  rintro ⟨c3, hc3⟩
  apply hno7
  let f : ↑(L.filter fun b => 3 ≤ b.card) → ↑((mapFam σ L).filter fun b => 3 ≤ b.card) :=
    fun A => ⟨mapBlk σ A.1, by
      have hA := mem_filter.mp A.2
      exact mem_filter.mpr ⟨mem_image.mpr ⟨A.1, hA.1, rfl⟩, by rw [mapBlk_card]; exact hA.2⟩⟩
  refine ⟨fun A => c3 (f A), ?_⟩
  intro A B hAB hne
  apply hc3 (f A) (f B)
  · intro heq; exact hAB (Subtype.ext (mapBlk_inj σ (congrArg Subtype.val heq)))
  · exact (mapBlk_inter_nonempty σ A.1 B.1).mpr hne
def permApplyMask (p : List Nat) (m : Nat) : Nat :=
  (List.range 13).foldl (fun acc v => if m.testBit v then acc ||| (1 <<< p.getD v 0) else acc) 0
def isPerm13 (p : List Nat) : Bool :=
  p.length == 13 && (List.range 13).all (fun v => p.contains v)
lemma list_getD_eq_getElem {l : List Nat} {i : Nat} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have hi' : i < xs.length := by simpa using hi
      have h1 : (x :: xs).getD (i + 1) 0 = xs.getD i 0 := rfl
      rw [h1, ih hi']; rfl
lemma isPerm13_props {p : List Nat} (hp : isPerm13 p = true) :
    p.length = 13 ∧ (∀ i < 13, p.getD i 0 < 13) ∧
    (∀ w < 13, ∃ i < 13, p.getD i 0 = w) := by
  unfold isPerm13 at hp
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, List.contains_iff_mem] at hp
  obtain ⟨hlen, hall⟩ := hp
  have hsub : Finset.range 13 ⊆ p.toFinset := by
    intro w hw; exact List.mem_toFinset.mpr (hall w (Finset.mem_range.mp hw))
  have hcle : p.toFinset.card ≤ 13 := by
    have := List.toFinset_card_le p; omega
  have heq : Finset.range 13 = p.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by simpa using hcle)
  refine ⟨hlen, ?_, ?_⟩
  · intro i hi
    have hi' : i < p.length := by omega
    rw [list_getD_eq_getElem hi']
    have hmem : p[i] ∈ Finset.range 13 := by rw [heq]; exact List.mem_toFinset.mpr (List.getElem_mem hi')
    exact Finset.mem_range.mp hmem
  · intro w hw
    obtain ⟨i, hi, hget⟩ := List.getElem_of_mem (hall w hw)
    refine ⟨i, by omega, ?_⟩
    rw [list_getD_eq_getElem hi]; exact hget
noncomputable def permOfList (p : List Nat) (hp : isPerm13 p = true) : Equiv.Perm (Fin 13) :=
  let h := isPerm13_props hp
  let f : Fin 13 → Fin 13 := fun v => ⟨p.getD v.1 0, h.2.1 v.1 v.2⟩
  have hsurj : Function.Surjective f := fun w => by
    obtain ⟨i, hi, hget⟩ := h.2.2 w.1 w.2
    exact ⟨⟨i, hi⟩, Fin.ext hget⟩
  Equiv.ofBijective f ⟨(Finite.injective_iff_surjective).mpr hsurj, hsurj⟩
lemma permOfList_apply (p : List Nat) (hp : isPerm13 p = true) (v : Fin 13) :
    (permOfList p hp v).1 = p.getD v.1 0 := rfl
lemma foldl_permApply_testBit (p : List Nat) (hp : isPerm13 p = true) (m : Nat) :
    ∀ (l : List Nat) (acc : Nat) (k : Nat),
      (l.foldl (fun a v => if m.testBit v then a ||| (1 <<< p.getD v 0) else a) acc).testBit k =
      (acc.testBit k || decide (∃ v ∈ l, m.testBit v = true ∧ p.getD v 0 = k)) := by
  intro l
  induction l with
  | nil => intro acc k; simp
  | cons x xs ih =>
    intro acc k
    simp only [List.foldl_cons, ih]
    by_cases hmx : m.testBit x = true
    · simp only [hmx, ↓reduceIte, Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
      rw [Bool.or_assoc]
      congr 1
      by_cases hpk : p.getD x 0 = k
      · simp [hpk, hmx]
      · simp only [hpk, decide_false, Bool.false_or, decide_eq_decide]
        constructor
        · rintro ⟨v, hv, hmv, hpv⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hmv, hpv⟩
        · rintro ⟨v, hv, hmv, hpv⟩
          rcases List.mem_cons.mp hv with rfl | hv'
          · exact absurd hpv hpk
          · exact ⟨v, hv', hmv, hpv⟩
    · simp only [hmx, ↓reduceIte]
      congr 1; simp only [decide_eq_decide]
      constructor
      · rintro ⟨v, hv, hmv, hpv⟩; exact ⟨v, List.mem_cons_of_mem _ hv, hmv, hpv⟩
      · rintro ⟨v, hv, hmv, hpv⟩
        rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hmv hmx
        · exact ⟨v, hv', hmv, hpv⟩
lemma blkMask_mapBlk_permOfList (p : List Nat) (hp : isPerm13 p = true) (b : Block13) :
    blkMask (mapBlk (permOfList p hp) b) = permApplyMask p (blkMask b) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [blkMask_testBit, permApplyMask, foldl_permApply_testBit p hp (blkMask b)]
  simp only [Nat.zero_testBit, Bool.false_or, List.mem_range, decide_eq_decide]
  constructor
  · rintro ⟨hk, hmem⟩
    obtain ⟨v, hv, hfv⟩ := mem_map.mp hmem
    refine ⟨v.1, v.2, ?_, ?_⟩
    · rw [blkMask_testBit_fin]; simp [hv]
    · have := congrArg Fin.val hfv; simpa [permOfList_apply] using this
  · rintro ⟨v, hv13, hmv, hpv⟩
    have hv_in : (⟨v, hv13⟩ : Fin 13) ∈ b := by
      rw [blkMask_testBit] at hmv
      simpa [hv13] using hmv
    have hk13 : k < 13 := hpv ▸ (isPerm13_props hp).2.1 v hv13
    refine ⟨hk13, mem_map.mpr ⟨⟨v, hv13⟩, hv_in, Fin.ext ?_⟩⟩
    simpa [permOfList_apply] using hpv
end E19K6Bridge
namespace E19RootBridgeN45
open Finset E19CertN45 E19K6Bridge
open scoped Classical
inductive D1Cert where
  | plain (c : Cert) : D1Cert
  | o (m b0 b1 b2 : Nat) (orbs : List (Nat × Nat × Cert)) : D1Cert
def checkModesOk5 (l4 cands : List Nat) (modes badCols : List (List Nat)) : Bool :=
  (l4.length == 5) &&
  (modes.length == badCols.length) &&
  (List.range modes.length).all fun m =>
    let mc := modes.getD m []
    let bc := badCols.getD m []
    (mc.length == 5) && (bc.length == 7) &&
    ((List.range 5).all fun j => mc.getD j 0 < 7) &&
    ((List.range 5).all fun j1 =>
      (List.range 5).all fun j2 =>
        if j1 == j2 || (l4.getD j1 0 &&& l4.getD j2 0) == 0 then true
        else mc.getD j1 0 != mc.getD j2 0) &&
    ((List.range cands.length).all fun i =>
      (List.range 5).all fun j =>
        if (cands.getD i 0 &&& l4.getD j 0) == 0 then true
        else (bc.getD (mc.getD j 0) 0).testBit i)
def checkVmCompatOk (cands : List Nat) (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat)
    (compat : Nat → Nat) : Bool :=
  (List.range 13).all (fun v =>
    let vm := match v with
      | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4 | 5 => v5 | 6 => v6
      | 7 => v7 | 8 => v8 | 9 => v9 | 10 => v10 | 11 => v11 | _ => v12
    (List.range cands.length).all fun i => vm.testBit i == (cands.getD i 0).testBit v) &&
  (List.range cands.length).all fun i =>
    (List.range cands.length).all fun j =>
      if i == j then true
      else
        let x := cands.getD i 0 &&& cands.getD j 0
        if (x &&& (x - 1)) == 0 then (compat i).testBit j else true
def checkCandsComplete (l4 cands : List Nat) : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b =>
      if b <= a then true else
      (List.range 13).all fun c =>
        if c <= b then true else
        let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c)
        let lin := l4.all fun b4 =>
          let x := m &&& b4
          (x &&& (x - 1)) == 0
        if lin then cands.contains m else true
def checkImgInMask (om img : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, w => (if img == c then om.testBit w else true) && checkImgInMask om img cs (w + 1)
lemma checkImgInMask_spec (om img : Nat) :
    ∀ (cs : List Nat) (off : Nat), checkImgInMask om img cs off = true →
      ∀ k (hk : k < cs.length), img = cs[k] → om.testBit (off + k) = true
  | [], _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | c :: cs, off, h, 0, _, himg => by
    simp only [checkImgInMask, Bool.and_eq_true, List.getElem_cons_zero] at h himg ⊢
    simpa [himg] using h.1
  | c :: cs, off, h, k + 1, hk, himg => by
    simp only [checkImgInMask, Bool.and_eq_true] at h
    have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
    have := checkImgInMask_spec om img cs (off + 1) h.2 k hk' (by simpa using himg)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
def checkOrbInv (g : List Nat) (om : Nat) (cands : List Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, u =>
    (if om.testBit u then checkImgInMask om (permApplyMask g c) cands 0 else true) &&
    checkOrbInv g om cands cs (u + 1)
lemma checkOrbInv_spec (g : List Nat) (om : Nat) (cands : List Nat) :
    ∀ (cs : List Nat) (off : Nat), checkOrbInv g om cands cs off = true →
      ∀ k (hk : k < cs.length), om.testBit (off + k) = true →
        ∀ w (hw : w < cands.length), permApplyMask g cs[k] = cands[w] → om.testBit w = true
  | [], _, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | c :: cs, off, h, 0, _, hom, w, hw, heq => by
    simp only [checkOrbInv, Bool.and_eq_true] at h
    simp only [Nat.add_zero] at hom
    simp only [hom, ite_true] at h
    have := checkImgInMask_spec om (permApplyMask g c) cands 0 h.1 w hw (by simpa using heq)
    simpa using this
  | c :: cs, off, h, k + 1, hk, hom, w, hw, heq => by
    simp only [checkOrbInv, Bool.and_eq_true] at h
    have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
    have hom' : om.testBit (off + 1 + k) = true := by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hom
    exact checkOrbInv_spec g om cands cs (off + 1) h.2 k hk' hom' w hw (by simpa using heq)
def checkOrbHits (auts : List (List Nat)) (rMask om : Nat) : List Nat → Nat → Bool
  | [], _ => true
  | c :: cs, u =>
    (if om.testBit u then auts.any (fun g => permApplyMask g c == rMask) else true) &&
    checkOrbHits auts rMask om cs (u + 1)
lemma checkOrbHits_spec (auts : List (List Nat)) (rMask om : Nat) :
    ∀ (cs : List Nat) (off : Nat), checkOrbHits auts rMask om cs off = true →
      ∀ k (hk : k < cs.length), om.testBit (off + k) = true →
        ∃ g ∈ auts, permApplyMask g cs[k] = rMask
  | [], _, _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | c :: cs, off, h, 0, _, hom => by
    simp only [checkOrbHits, Bool.and_eq_true] at h
    simp only [Nat.add_zero] at hom
    simp only [hom, ite_true, List.any_eq_true, beq_iff_eq] at h
    simpa using h.1
  | c :: cs, off, h, k + 1, hk, hom => by
    simp only [checkOrbHits, Bool.and_eq_true] at h
    have hk' : k < cs.length := Nat.lt_of_succ_lt_succ hk
    have hom' : om.testBit (off + 1 + k) = true := by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hom
    exact checkOrbHits_spec auts rMask om cs (off + 1) h.2 k hk' hom'
def checkD1AutsOk (cands : List Nat) (auts : List (List Nat)) (r : Nat) : D1Cert → Bool
  | .plain _ => true
  | .o _ _ _ _ d1orbs =>
    let rMask := cands.getD r 0
    let stab := auts.filter fun g => permApplyMask g rMask == rMask
    d1orbs.all fun (r1, om1, _) =>
      (r1 < cands.length) &&
      (om1 < (1 <<< cands.length)) &&
      checkOrbHits stab (cands.getD r1 0) om1 cands 0 &&
      stab.all fun g => checkOrbInv g om1 cands cands 0
def checkAutsOk5 (l4 cands : List Nat) (auts : List (List Nat)) (orbs : List (Nat × Nat × D1Cert)) : Bool :=
  auts.all (fun g =>
    isPerm13 g &&
    l4.all (fun b4 => l4.contains (permApplyMask g b4)) &&
    auts.any (fun g' => (List.range 13).all fun v => g'.getD (g.getD v 0) 0 == v)) &&
  orbs.all fun (r, om, d1) =>
    (r < cands.length) &&
    (om < (1 <<< cands.length)) &&
    checkOrbHits auts (cands.getD r 0) om cands 0 &&
    (auts.all fun g => checkOrbInv g om cands cands 0) &&
    checkD1AutsOk cands auts r d1
def checkColByMode (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (badCols : List (List Nat))
    (m U b0 b1 b2 : Nat) : Bool :=
  if m < badCols.length then
    let bc := badCols.getD m []
    checkCol v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      (bc.getD 0 0) (bc.getD 1 0) (bc.getD 2 0) (bc.getD 3 0)
      (bc.getD 4 0) (bc.getD 5 0) (bc.getD 6 0) U b0 b1 b2
  else false
def foldOrbsD1 : List (Nat × Nat × D1Cert) → Nat → Nat
  | [], acc => acc
  | (_, om, _) :: xs, acc => foldOrbsD1 xs (acc ||| om)
def foldOrbsC : List (Nat × Nat × Cert) → Nat → Nat
  | [], acc => acc
  | (_, om, _) :: xs, acc => foldOrbsC xs (acc ||| om)
lemma foldOrbsD1_testBit (orbs : List (Nat × Nat × D1Cert)) (acc k : Nat) :
    (foldOrbsD1 orbs acc).testBit k = (acc.testBit k || decide (∃ p ∈ orbs, p.2.1.testBit k = true)) := by
  induction orbs generalizing acc with
  | nil => simp [foldOrbsD1]
  | cons p rest ih =>
    rcases p with ⟨r, om, ch⟩
    simp only [foldOrbsD1, ih, Nat.testBit_or]
    rw [Bool.or_assoc]; congr 1
    by_cases hom : om.testBit k = true
    · simp [hom]
    · simp only [hom, Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨q, hq, hqk⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
      · rintro ⟨q, hq, hqk⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hqk hom
        · exact ⟨q, hq', hqk⟩
lemma foldOrbsC_testBit (orbs : List (Nat × Nat × Cert)) (acc k : Nat) :
    (foldOrbsC orbs acc).testBit k = (acc.testBit k || decide (∃ p ∈ orbs, p.2.1.testBit k = true)) := by
  induction orbs generalizing acc with
  | nil => simp [foldOrbsC]
  | cons p rest ih =>
    rcases p with ⟨r, om, ch⟩
    simp only [foldOrbsC, ih, Nat.testBit_or]
    rw [Bool.or_assoc]; congr 1
    by_cases hom : om.testBit k = true
    · simp [hom]
    · simp only [hom, Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨q, hq, hqk⟩; exact ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
      · rintro ⟨q, hq, hqk⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact absurd hqk hom
        · exact ⟨q, hq', hqk⟩
lemma cands_mem_of_complete {l4 cands : List Nat}
    (hcomp : checkCandsComplete l4 cands = true)
    {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4)
    {t : Block13} (htL : t ∈ L) (ht3 : t.card = 3) :
    ∃ i < cands.length, cands.getD i 0 = blkMask t := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp ht3
  have hsorted : ∃ a b c : Fin 13, a.1 < b.1 ∧ b.1 < c.1 ∧ ({x, y, z} : Block13) = {a, b, c} := by
    have h1 : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
    have h2 : x.1 ≠ z.1 := fun h => hxz (Fin.ext h)
    have h3 : y.1 ≠ z.1 := fun h => hyz (Fin.ext h)
    by_cases hxy' : x.1 < y.1
    · by_cases hyz' : y.1 < z.1
      · exact ⟨x, y, z, hxy', hyz', rfl⟩
      · by_cases hxz' : x.1 < z.1
        · exact ⟨x, z, y, hxz', by omega, by ext v; simp; tauto⟩
        · exact ⟨z, x, y, by omega, hxy', by ext v; simp; tauto⟩
    · by_cases hxz' : x.1 < z.1
      · exact ⟨y, x, z, by omega, hxz', by ext v; simp; tauto⟩
      · by_cases hyz' : y.1 < z.1
        · exact ⟨y, z, x, hyz', by omega, by ext v; simp; tauto⟩
        · exact ⟨z, y, x, by omega, by omega, by ext v; simp; tauto⟩
  obtain ⟨a, b, c, hab, hbc, heq_t⟩ := hsorted
  rw [heq_t] at htL ⊢
  have hmask : blkMask ({a, b, c} : Block13) = (1 <<< a.1) ||| (1 <<< b.1) ||| (1 <<< c.1) := by
    apply Nat.eq_of_testBit_eq; intro k
    rw [blkMask_testBit, Nat.testBit_or, Nat.testBit_or,
        shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow,
        Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases hka : a.1 = k
    · subst hka; simp [a.2]
    · by_cases hkb : b.1 = k
      · subst hkb; simp [b.2]
      · by_cases hkc : c.1 = k
        · subst hkc; simp [c.2]
        · simp only [hka, hkb, hkc, decide_false, Bool.or_false, decide_eq_false_iff_not]
          rintro ⟨hk, hmem⟩
          simp only [mem_insert, mem_singleton] at hmem
          rcases hmem with h | h | h
          · exact hka (congrArg Fin.val h).symm
          · exact hkb (congrArg Fin.val h).symm
          · exact hkc (congrArg Fin.val h).symm
  unfold checkCandsComplete at hcomp
  simp only [List.all_eq_true, List.mem_range] at hcomp
  have h1 := hcomp a.1 a.2 b.1 b.2
  rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c.1 c.2
  rw [if_neg (by omega)] at h2
  have hlin_all : ∀ b4 ∈ l4, ((((1 <<< a.1 ||| 1 <<< b.1 ||| 1 <<< c.1) &&& b4) &&&
      (((1 <<< a.1 ||| 1 <<< b.1 ||| 1 <<< c.1) &&& b4) - 1)) == 0) = true := by
    intro b4 hb4_in
    obtain ⟨B4, hB4f, rfl⟩ := (hL4_eq b4).mpr hb4_in
    have hB4L := (mem_filter.mp hB4f).1
    have hB4c := (mem_filter.mp hB4f).2
    have hne : ({a, b, c} : Block13) ≠ B4 := by
      intro h; have : ({a, b, c} : Block13).card = 4 := h ▸ hB4c
      rw [Finset.card_insert_of_notMem (by simp [show a ≠ b from fun e => by omega, show a ≠ c from fun e => by omega]),
          Finset.card_pair (show b ≠ c from fun e => by omega)] at this; omega
    rw [← hmask, beq_iff_eq]
    exact (blkMask_inter_card_le_one_iff {a, b, c} B4).mpr (hlin _ htL _ hB4L hne)
  rw [if_pos hlin_all, List.contains_iff_mem] at h2
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem h2
  refine ⟨i, hi, ?_⟩
  rw [list_getD_eq_getElem hi, hget, hmask]
lemma checkColByMode_gives_col7 {l4 cands : List Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat} {compat : Nat → Nat}
    {modes badCols : List (List Nat)}
    (hmodes : checkModesOk5 l4 cands modes badCols = true)
    (hvm : checkVmCompatOk cands v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 compat = true)
    (hcomp : checkCandsComplete l4 cands = true)
    {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4)
    {m U b0 b1 b2 : Nat}
    (hchk : checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols m U b0 b1 b2 = true)
    (hSU : ∀ b ∈ L, b.card = 3 → ∀ i < cands.length, cands.getD i 0 = blkMask b → U.testBit i = true) :
    ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := by
  unfold checkColByMode at hchk
  split at hchk
  · rename_i hm_bc
    unfold checkModesOk5 at hmodes
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hmodes
    obtain ⟨⟨hl4len, hmlen⟩, hmall⟩ := hmodes
    have hm : m < modes.length := hmlen.symm ▸ hm_bc
    have hm_spec := hmall m hm
    obtain ⟨⟨⟨⟨hmclen, hbclen⟩, hmc7⟩, hmc_prop⟩, hbad_prop⟩ := hm_spec
    unfold checkVmCompatOk at hvm
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hvm
    obtain ⟨hvm_spec, _⟩ := hvm
    have hvm_at : ∀ (v : Fin 13) (i : Nat), i < cands.length →
        (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i = (cands.getD i 0).testBit v.1 := by
      intro v i hi
      have := hvm_spec v.1 v.2 i hi
      fin_cases v <;> simpa [vmAt] using this
    obtain ⟨hlt7, hbc_ok, hpair_ok⟩ := checkCol_sound v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 _ _ _ _ _ _ _ U b0 b1 b2 hchk
    have hL4_idx : ∀ b ∈ L, b.card = 4 → ∃ j < 5, l4.getD j 0 = blkMask b := by
      intro b hbL hbc4
      have hmem : blkMask b ∈ l4 := (hL4_eq (blkMask b)).mp ⟨b, mem_filter.mpr ⟨hbL, hbc4⟩, rfl⟩
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
      exact ⟨j, by omega, by rw [list_getD_eq_getElem hj]; exact hget⟩
    have hT_idx : ∀ b ∈ L, b.card = 3 → ∃ i < cands.length, cands.getD i 0 = blkMask b :=
      fun b hbL hbc3 => cands_mem_of_complete hcomp hlin hL4_eq hbL hbc3
    let c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7 := fun A =>
      if h4 : A.1.card = 4 then
        let hA := hL4_idx A.1 (mem_filter.mp A.2).1 h4
        ⟨(modes.getD m []).getD hA.choose 0, of_decide_eq_true (hmc7 hA.choose hA.choose_spec.1)⟩
      else
        have h3 : A.1.card = 3 := by
          have := (mem_filter.mp A.2).2; have := hb4 A.1 (mem_filter.mp A.2).1; omega
        let hA := hT_idx A.1 (mem_filter.mp A.2).1 h3
        ⟨bitColor b0 b1 b2 hA.choose,
          hlt7 hA.choose (hSU A.1 (mem_filter.mp A.2).1 h3 hA.choose hA.choose_spec.1 hA.choose_spec.2)⟩
    refine ⟨c3, ?_⟩
    intro A B hAB hne
    have hAL := (mem_filter.mp A.2).1
    have hBL := (mem_filter.mp B.2).1
    have hABv : A.1 ≠ B.1 := fun h => hAB (Subtype.ext h)
    have hand_ne : (blkMask A.1 &&& blkMask B.1) ≠ 0 := by
      intro h0; exact Finset.not_disjoint_iff_nonempty_inter.mpr hne ((blkMask_and_eq_zero_iff A.1 B.1).mp h0)
    by_cases hA4 : A.1.card = 4 <;> by_cases hB4 : B.1.card = 4
    · simp only [c3, dif_pos hA4, dif_pos hB4]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      have hj1 := (hL4_idx A.1 hAL hA4).choose_spec; have hj2 := (hL4_idx B.1 hBL hB4).choose_spec
      generalize (hL4_idx A.1 hAL hA4).choose = j1 at hval hj1
      generalize (hL4_idx B.1 hBL hB4).choose = j2 at hval hj2
      have hjne : j1 ≠ j2 := fun h => hABv (blkMask_inj (hj1.2.symm.trans (by rw [h]; exact hj2.2)))
      have hp := hmc_prop j1 hj1.1 j2 hj2.1
      rw [hj1.2, hj2.2] at hp
      rw [if_neg (by simp [hjne, hand_ne])] at hp
      exact absurd hval (bne_iff_ne.mp hp)
    · have hB3 : B.1.card = 3 := by have := (mem_filter.mp B.2).2; have := hb4 B.1 hBL; omega
      simp only [c3, dif_pos hA4, dif_neg hB4]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      have hj := (hL4_idx A.1 hAL hA4).choose_spec; have hi := (hT_idx B.1 hBL hB3).choose_spec
      generalize (hL4_idx A.1 hAL hA4).choose = j at hval hj
      generalize (hT_idx B.1 hBL hB3).choose = i at hval hi
      have hiU := hSU B.1 hBL hB3 i hi.1 hi.2
      have hb := hbad_prop i hi.1 j hj.1
      rw [if_neg (by rw [hi.2, hj.2, Nat.and_comm]; exact hand_ne)] at hb
      rw [hval] at hb
      have hbc := hbc_ok i hiU
      have hlt := hlt7 i hiU
      have hbc_eq : bcAt ((badCols.getD m []).getD 0 0) ((badCols.getD m []).getD 1 0)
          ((badCols.getD m []).getD 2 0) ((badCols.getD m []).getD 3 0)
          ((badCols.getD m []).getD 4 0) ((badCols.getD m []).getD 5 0)
          ((badCols.getD m []).getD 6 0) (bitColor b0 b1 b2 i) =
          (badCols.getD m []).getD (bitColor b0 b1 b2 i) 0 := by
        interval_cases (bitColor b0 b1 b2 i) <;> rfl
      rw [hbc_eq, hb] at hbc; simp at hbc
    · have hA3 : A.1.card = 3 := by have := (mem_filter.mp A.2).2; have := hb4 A.1 hAL; omega
      simp only [c3, dif_neg hA4, dif_pos hB4]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      have hi := (hT_idx A.1 hAL hA3).choose_spec; have hj := (hL4_idx B.1 hBL hB4).choose_spec
      generalize (hT_idx A.1 hAL hA3).choose = i at hval hi
      generalize (hL4_idx B.1 hBL hB4).choose = j at hval hj
      have hiU := hSU A.1 hAL hA3 i hi.1 hi.2
      have hb := hbad_prop i hi.1 j hj.1
      rw [if_neg (by rw [hi.2, hj.2]; exact hand_ne)] at hb
      rw [← hval] at hb
      have hbc := hbc_ok i hiU
      have hlt := hlt7 i hiU
      have hbc_eq : bcAt ((badCols.getD m []).getD 0 0) ((badCols.getD m []).getD 1 0)
          ((badCols.getD m []).getD 2 0) ((badCols.getD m []).getD 3 0)
          ((badCols.getD m []).getD 4 0) ((badCols.getD m []).getD 5 0)
          ((badCols.getD m []).getD 6 0) (bitColor b0 b1 b2 i) =
          (badCols.getD m []).getD (bitColor b0 b1 b2 i) 0 := by
        interval_cases (bitColor b0 b1 b2 i) <;> rfl
      rw [hbc_eq, hb] at hbc; simp at hbc
    · have hA3 : A.1.card = 3 := by have := (mem_filter.mp A.2).2; have := hb4 A.1 hAL; omega
      have hB3 : B.1.card = 3 := by have := (mem_filter.mp B.2).2; have := hb4 B.1 hBL; omega
      simp only [c3, dif_neg hA4, dif_neg hB4]; intro heq
      have hval := congrArg Fin.val heq; dsimp only at hval
      have hi1 := (hT_idx A.1 hAL hA3).choose_spec; have hi2 := (hT_idx B.1 hBL hB3).choose_spec
      generalize (hT_idx A.1 hAL hA3).choose = i1 at hval hi1
      generalize (hT_idx B.1 hBL hB3).choose = i2 at hval hi2
      have hi1U := hSU A.1 hAL hA3 i1 hi1.1 hi1.2
      have hi2U := hSU B.1 hBL hB3 i2 hi2.1 hi2.2
      have hine : i1 ≠ i2 := fun h => hABv (blkMask_inj (hi1.2.symm.trans (by rw [h]; exact hi2.2)))
      obtain ⟨v, hv⟩ := hne
      have hv1 : (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i1 = true := by
        rw [hvm_at v i1 hi1.1, hi1.2, blkMask_testBit_fin]; simp [(mem_inter.mp hv).1]
      have hv2 : (vmAt v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v).testBit i2 = true := by
        rw [hvm_at v i2 hi2.1, hi2.2, blkMask_testBit_fin]; simp [(mem_inter.mp hv).2]
      obtain ⟨w, hwv, hw1, hw2⟩ := hpair_ok i1 i2 hine hi1U hi2U hval v hv1 hv2
      rw [hvm_at w i1 hi1.1, hi1.2, blkMask_testBit_fin] at hw1
      rw [hvm_at w i2 hi2.1, hi2.2, blkMask_testBit_fin] at hw2
      have hwA : w ∈ A.1 := by simpa using hw1
      have hwB : w ∈ B.1 := by simpa using hw2
      have hsub2 : ({v, w} : Block13) ⊆ A.1 ∩ B.1 := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact hv
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨hwA, hwB⟩
      have hle := hlin A.1 hAL B.1 hBL hABv
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair hwv.symm] at h2; omega
  · simp at hchk
def checkD1OrbsG (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (pm pb0 pb1 pb2 P al : Nat) : List (Nat × Nat × Cert) → Bool
  | [] => true
  | (r1, om1, ch) :: rest =>
    let bit := 1 <<< r1
    if (al &&& bit) == 0 then false
    else
      checkCertG chkMode compat pm pb0 pb1 pb2 (P ||| bit) ((al - bit) &&& compat r1) 6 ch &&
      checkD1OrbsG chkMode compat pm pb0 pb1 pb2 P (al - (al &&& om1)) rest
def checkD1Cert (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (pm pb0 pb1 pb2 P al : Nat) : D1Cert → Bool
  | .plain ch => checkCertG chkMode compat pm pb0 pb1 pb2 P al 7 ch
  | .o m1 b10 b11 b12 d1orbs =>
    let U1 := P ||| al
    chkMode m1 (U1 - (U1 &&& foldOrbsC d1orbs 0)) b10 b11 b12 &&
    checkD1OrbsG chkMode compat m1 b10 b11 b12 P al d1orbs
def checkOrbsG5 (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (m0 b0 b1 b2 al : Nat) : List (Nat × Nat × D1Cert) → Bool
  | [] => true
  | (r, om, d1) :: rest =>
    let bit := 1 <<< r
    if (al &&& bit) == 0 then false
    else
      checkD1Cert chkMode compat m0 b0 b1 b2 bit ((al - bit) &&& compat r) d1 &&
      checkOrbsG5 chkMode compat m0 b0 b1 b2 (al - (al &&& om)) rest
private lemma mapBlk_inv_eq {g g' : List Nat} (hp : isPerm13 g = true) (hp' : isPerm13 g' = true)
    (hinv : ∀ v < 13, g'.getD (g.getD v 0) 0 = v) (a : Block13) :
    mapBlk (permOfList g' hp') (mapBlk (permOfList g hp) a) = a := by
  have hinv_perm : permOfList g' hp' * permOfList g hp = 1 := by
    ext v; simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permOfList_apply]
    exact hinv v.1 v.2
  ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
    have := Equiv.Perm.ext_iff.mp hinv_perm x
    simpa using this ▸ hx
  · intro hv
    refine ⟨permOfList g hp v, ⟨v, hv, rfl⟩, ?_⟩
    exact Equiv.Perm.ext_iff.mp hinv_perm v
private lemma sub_bit_testBit {al r : Nat} (hbit : al.testBit r = true) (k : Nat) :
    (al - (1 <<< r)).testBit k = (al.testBit k && decide (k ≠ r)) := by
  have heq_and : al &&& (1 <<< r) = 1 <<< r := by
    apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
    by_cases hrj : r = j
    · subst hrj; simp [hbit]
    · simp [hrj]
  rw [← heq_and, sub_and_testBit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
  by_cases hkr : k = r
  · subst hkr; simp
  · simp [hkr, Ne.symm hkr]
def checkInitInv (cands : List Nat) (auts : List (List Nat)) (init_al : Nat) : Bool :=
  auts.all fun g =>
    (List.range cands.length).all fun i =>
      if !init_al.testBit i then true
      else
        let img := permApplyMask g (cands.getD i 0)
        (List.range cands.length).all fun j =>
          if cands.getD j 0 == img then init_al.testBit j else true
/-- Generalized 2-level root+depth-1 orbit soundness theorem for `n_4 = 5`, `|L_3| <= 13`,
supporting arbitrary `Aut`-invariant `init_al` and either root-coloring fallback or forced orbit hit. -/
lemma solve_class_of_orbs5_gen {l4 cands : List Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat} {compat : Nat → Nat}
    {modes badCols auts : List (List Nat)}
    {m0 b0 b1 b2 init_al : Nat} {orbs : List (Nat × Nat × D1Cert)}
    (hmodes : checkModesOk5 l4 cands modes badCols = true)
    (hvm : checkVmCompatOk cands v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 compat = true)
    (hcomp : checkCandsComplete l4 cands = true)
    (hauts : checkAutsOk5 l4 cands auts orbs = true)
    (hcands_nodup : cands.Nodup)
    (hinit_inv : checkInitInv cands auts init_al = true)
    (horbs_ok : checkOrbsG5 (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols) compat
      m0 b0 b1 b2 init_al orbs = true)
    {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hS_init : ∀ u < cands.length, (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands.getD u 0) → init_al.testBit u = true)
    (hroot_or_hit :
      (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols m0
        (init_al - (init_al &&& foldOrbsD1 orbs 0)) b0 b1 b2 = true) ∨
      (∃ p ∈ orbs, ∃ u < cands.length,
        (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands.getD u 0) ∧ p.2.1.testBit u = true)) :
    False := by
  let chkMode := checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols
  let mkS : Finset Block13 → Finset Nat := fun F =>
    (Finset.range cands.length).filter fun i => ∃ b ∈ F.filter (fun b => b.card = 3), blkMask b = cands.getD i 0
  have hS_le8 : ∀ F : Finset Block13,
      (F.filter fun b => 3 ≤ b.card).card ≤ 13 → (F.filter fun b => b.card = 4).card = 5 →
      (∀ b ∈ F, b.card ≤ 4) → (mkS F).card ≤ 8 := by
    intro F hF13 hF4 hFb4
    have hF3_le8 : (F.filter fun b => b.card = 3).card ≤ 8 := by
      have hdisj : Disjoint (F.filter fun b => b.card = 3) (F.filter fun b => b.card = 4) :=
        Finset.disjoint_filter.mpr fun _ _ h3 h4 => by omega
      have hunion : (F.filter fun b => b.card = 3) ∪ (F.filter fun b => b.card = 4) = F.filter (fun b => 3 ≤ b.card) := by
        ext b; simp only [mem_union, mem_filter]
        constructor
        · rintro (⟨hb, h3⟩ | ⟨hb, h4⟩) <;> exact ⟨hb, by omega⟩
        · rintro ⟨hb, h34⟩; have := hFb4 b hb
          rcases (by omega : b.card = 3 ∨ b.card = 4) with h3 | h4
          · exact Or.inl ⟨hb, h3⟩
          · exact Or.inr ⟨hb, h4⟩
      have hc := Finset.card_union_of_disjoint hdisj
      rw [hunion, hF4] at hc; omega
    have hinj : ∀ i ∈ mkS F, ∃ b ∈ F.filter (fun b => b.card = 3), blkMask b = cands.getD i 0 :=
      fun i hi => (mem_filter.mp hi).2
    have hcard_le : (mkS F).card ≤ (F.filter fun b => b.card = 3).card := by
      let f : Nat → Block13 := fun i => if h : i ∈ mkS F then (hinj i h).choose else ∅
      refine Finset.card_le_card_of_injOn f ?_ ?_
      · intro i hi; have hi' : i ∈ mkS F := hi
        change f i ∈ F.filter (fun b => b.card = 3)
        dsimp only [f]; rw [dif_pos hi']; exact (hinj i hi').choose_spec.1
      · intro i1 hi1 i2 hi2 heq
        have hi1' : i1 ∈ mkS F := hi1; have hi2' : i2 ∈ mkS F := hi2
        dsimp only [f] at heq; rw [dif_pos hi1', dif_pos hi2'] at heq
        have h1 := (hinj i1 hi1').choose_spec.2
        have h2 := (hinj i2 hi2').choose_spec.2
        have hcm : cands.getD i1 0 = cands.getD i2 0 := h1.symm.trans ((congrArg blkMask heq).trans h2)
        have hi1l := Finset.mem_range.mp (mem_filter.mp hi1').1
        have hi2l := Finset.mem_range.mp (mem_filter.mp hi2').1
        rw [list_getD_eq_getElem hi1l, list_getD_eq_getElem hi2l] at hcm
        exact (List.Nodup.getElem_inj_iff hcands_nodup).mp hcm
    omega
  have hmkS_compat : ∀ F : Finset Block13,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      ∀ a ∈ mkS F, ∀ b ∈ mkS F, a ≠ b → (compat a).testBit b = true := by
    intro F hFlin a ha b hb hab
    have hal := Finset.mem_range.mp (mem_filter.mp ha).1
    have hbl := Finset.mem_range.mp (mem_filter.mp hb).1
    obtain ⟨ba, hba3, hbam⟩ := (mem_filter.mp ha).2
    obtain ⟨bb, hbb3, hbbm⟩ := (mem_filter.mp hb).2
    have hne_b : ba ≠ bb := fun h => hab (by
      have heq_c : cands.getD a 0 = cands.getD b 0 := hbam.symm.trans (h ▸ hbbm)
      rw [list_getD_eq_getElem hal, list_getD_eq_getElem hbl] at heq_c
      exact (List.Nodup.getElem_inj_iff hcands_nodup).mp heq_c)
    have hlin_b := (blkMask_inter_card_le_one_iff ba bb).mpr (hFlin ba (mem_filter.mp hba3).1 bb (mem_filter.mp hbb3).1 hne_b)
    have hvm2 := (Bool.and_eq_true _ _).mp hvm
    have hcomp_ok := List.all_eq_true.mp hvm2.2 a (List.mem_range.mpr hal)
    have hcomp_ok2 := List.all_eq_true.mp hcomp_ok b (List.mem_range.mpr hbl)
    rw [if_neg (by simp [hab]), if_pos (by rw [← hbam, ← hbbm]; exact beq_iff_eq.mpr hlin_b)] at hcomp_ok2
    exact hcomp_ok2
  have hmkS_uncol : ∀ F : Finset Block13,
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∀ b ∈ F, b.card ≤ 4) →
      (∀ m, (∃ b ∈ F.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4) →
      (¬ ∃ c3 : ↑(F.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      ∀ m U b0' b1' b2', chkMode m U b0' b1' b2' = true → (∀ i ∈ mkS F, U.testBit i = true) → False := by
    intro F hFlin hFb4 hFL4 hFno7 m U b0' b1' b2' hchk hU
    apply hFno7
    refine checkColByMode_gives_col7 hmodes hvm hcomp hFlin hFb4 hFL4 hchk ?_
    intro b hbF hbc3 i hil hic
    exact hU i (mem_filter.mpr ⟨Finset.mem_range.mpr hil, ⟨b, mem_filter.mpr ⟨hbF, hbc3⟩, hic.symm⟩⟩)
  unfold checkAutsOk5 at hauts
  simp only [Bool.and_eq_true, List.all_eq_true] at hauts
  obtain ⟨hauts_perm, horbs_aut⟩ := hauts
  have hmap_props : ∀ (F : Finset Block13) (g : List Nat) (hg : g ∈ auts),
      (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (∀ b ∈ F, b.card ≤ 4) →
      (F.filter fun b => 3 ≤ b.card).card ≤ 13 →
      (F.filter fun b => b.card = 4).card = 5 →
      (∀ m, (∃ b ∈ F.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4) →
      (¬ ∃ c3 : ↑(F.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
      ∃ hp : isPerm13 g = true,
        let F' := mapFam (permOfList g hp) F
        (∀ a ∈ F', ∀ b ∈ F', a ≠ b → (a ∩ b).card ≤ 1) ∧
        (∀ b ∈ F', b.card ≤ 4) ∧
        (F'.filter fun b => 3 ≤ b.card).card ≤ 13 ∧
        (F'.filter fun b => b.card = 4).card = 5 ∧
        (∀ m, (∃ b ∈ F'.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4) ∧
        (¬ ∃ c3 : ↑(F'.filter fun b => 3 ≤ b.card) → Fin 7,
          ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) := by
    intro F g hg hFlin hFb4 hF13 hF4 hFL4 hFno7
    have hg_spec := hauts_perm g hg
    simp only [List.contains_iff_mem] at hg_spec
    obtain ⟨⟨hgp, hgl4⟩, _⟩ := hg_spec
    let σ := permOfList g hgp
    let F' := mapFam σ F
    refine ⟨hgp, ?_, ?_, ?_, ?_, ?_, mapFam_no7 σ hFno7⟩
    · intro a ha b hb hne
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
      rw [mapBlk_inter, mapBlk_card]; exact hFlin x hx y hy (fun h => hne (h ▸ rfl))
    · intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [mapBlk_card]; exact hFb4 x hx
    · rw [mapFam_filter_card σ F (3 ≤ ·), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hF13
    · rw [mapFam_filter_card σ F (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hF4
    · intro m
      have hsub4 : ((F'.filter fun b => b.card = 4).image blkMask) ⊆ l4.toFinset := by
        intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
        obtain ⟨hbF', hbc4⟩ := mem_filter.mp hb
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hbF'
        rw [blkMask_mapBlk_permOfList]
        exact List.mem_toFinset.mpr (hgl4 _ ((hFL4 _).mp ⟨a, mem_filter.mpr ⟨ha, by simpa [mapBlk_card] using hbc4⟩, rfl⟩))
      have hl4_card : l4.toFinset.card ≤ 5 := by
        have hl4l : l4.length = 5 := by
          unfold checkModesOk5 at hmodes; simp only [Bool.and_eq_true, beq_iff_eq] at hmodes; exact hmodes.1.1
        have := List.toFinset_card_le l4; omega
      have hcard_img : ((F'.filter fun b => b.card = 4).image blkMask).card = 5 := by
        rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h)]
        dsimp only [F']
        rw [mapFam_filter_card σ F (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ), hF4]
      have heq := Finset.eq_of_subset_of_card_le hsub4 (by omega)
      constructor
      · rintro ⟨b, hb, rfl⟩; exact List.mem_toFinset.mp (heq ▸ mem_image.mpr ⟨b, hb, rfl⟩)
      · intro hm; exact mem_image.mp (heq.symm ▸ List.mem_toFinset.mpr hm)
  have hauts_inv : ∀ g ∈ auts, ∀ hp : isPerm13 g = true,
      ∃ g' ∈ auts, ∃ hp' : isPerm13 g' = true, ∀ v < 13, g'.getD (g.getD v 0) 0 = v := by
    intro g hg _
    have hsp := hauts_perm g hg
    simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hsp
    obtain ⟨⟨_, _⟩, ⟨g', hg', hg'inv⟩⟩ := hsp
    exact ⟨g', hg', (hauts_perm g' hg').1.1, hg'inv⟩
  have hal_inv_step : ∀ (al om : Nat),
      (∀ g ∈ auts, checkOrbInv g om cands cands 0 = true) →
      (∀ g ∈ auts, ∀ hp : isPerm13 g = true, ∀ b : Block13,
        ∀ i < cands.length, cands.getD i 0 = blkMask b →
        ∀ j < cands.length, cands.getD j 0 = blkMask (mapBlk (permOfList g hp) b) →
        al.testBit i = true → al.testBit j = true) →
      ∀ g ∈ auts, ∀ hp : isPerm13 g = true, ∀ b : Block13,
        ∀ i < cands.length, cands.getD i 0 = blkMask b →
        ∀ j < cands.length, cands.getD j 0 = blkMask (mapBlk (permOfList g hp) b) →
        (al - (al &&& om)).testBit i = true → (al - (al &&& om)).testBit j = true := by
    intro al om hom_inv hal_inv g hg hp b i hi hib j hj hjb hbit
    rw [sub_and_testBit, Bool.and_eq_true, Bool.not_eq_true'] at hbit ⊢
    refine ⟨hal_inv g hg hp b i hi hib j hj hjb hbit.1, ?_⟩
    cases homj : om.testBit j
    · rfl
    · exfalso
      obtain ⟨g', hg', hp', hinv⟩ := hauts_inv g hg hp
      have hback := mapBlk_inv_eq hp hp' hinv b
      have hmap : permApplyMask g' cands[j] = cands[i] := by
        rw [← list_getD_eq_getElem hj, ← list_getD_eq_getElem hi, hjb, hib,
            ← blkMask_mapBlk_permOfList g' hp', hback]
      have homi := checkOrbInv_spec g' om cands cands 0 (hom_inv g' hg') j hj (by simpa using homj) i hi hmap
      exact absurd homi (by simp [hbit.2])
  by_cases hhit : ∃ p ∈ orbs, ∃ u ∈ mkS L, p.2.1.testBit u = true
  · have hwalk0 : ∀ (al : Nat) (os : List (Nat × Nat × D1Cert)),
        (∀ p ∈ os, p ∈ orbs) →
        checkOrbsG5 chkMode compat m0 b0 b1 b2 al os = true →
        (∀ u ∈ mkS L, al.testBit u = true) →
        (∀ g ∈ auts, ∀ hp : isPerm13 g = true, ∀ b : Block13,
          ∀ i < cands.length, cands.getD i 0 = blkMask b →
          ∀ j < cands.length, cands.getD j 0 = blkMask (mapBlk (permOfList g hp) b) →
          al.testBit i = true → al.testBit j = true) →
        (∃ p ∈ os, ∃ u ∈ mkS L, p.2.1.testBit u = true) →
        False := by
      intro al os
      induction os generalizing al with
      | nil => intro _ _ _ _ ⟨p, hp, _⟩; simp at hp
      | cons p rest ih =>
        rcases p with ⟨r, om, d1⟩
        intro hos_sub hgo hSal hal_inv hhit_os
        unfold checkOrbsG5 at hgo; dsimp only at hgo
        have hal_r : (al &&& (1 <<< r)) ≠ 0 := by
          intro h0; rw [if_pos (beq_iff_eq.mpr h0)] at hgo; simp at hgo
        rw [if_neg (by simp [hal_r])] at hgo
        simp only [Bool.and_eq_true] at hgo
        obtain ⟨hd1_ok, hrest_ok⟩ := hgo
        have hpo := horbs_aut (r, om, d1) (hos_sub _ (List.mem_cons_self ..))
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpo
        obtain ⟨⟨⟨⟨hr_lt, hom_lt⟩, hom_orb⟩, hom_inv⟩, hd1_aut⟩ := hpo
        by_cases hhit_here : ∃ u ∈ mkS L, om.testBit u = true
        · obtain ⟨u, huS, huom⟩ := hhit_here
          have hu_lt := Finset.mem_range.mp (mem_filter.mp huS).1
          obtain ⟨g, hg_in, hgu_eq'⟩ := checkOrbHits_spec auts (cands.getD r 0) om cands 0 hom_orb u hu_lt (by simpa using huom)
          have hgu_eq : permApplyMask g (cands.getD u 0) = cands.getD r 0 := by
            rw [list_getD_eq_getElem hu_lt]; exact hgu_eq'
          obtain ⟨hgp, hL'_lin, hL'_b4, hL'_13, hL'_n4, hL'_4eq, hL'_no7⟩ :=
            hmap_props L g hg_in hlin hb4 hL3_le13 hn4 hL4_eq hno7
          let σ := permOfList g hgp
          let L' := mapFam σ L
          have hr_in_S' : r ∈ mkS L' := by
            refine mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩
            obtain ⟨b, hb3, hbm⟩ := (mem_filter.mp huS).2
            refine ⟨mapBlk σ b, mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb3).1, rfl⟩,
              by rw [mapBlk_card]; exact (mem_filter.mp hb3).2⟩, ?_⟩
            rw [blkMask_mapBlk_permOfList, hbm]; exact hgu_eq
          have hS'_al : ∀ x ∈ mkS L', al.testBit x = true := by
            intro x hx
            have hxl := Finset.mem_range.mp (mem_filter.mp hx).1
            obtain ⟨b', hb'3, hbm'⟩ := (mem_filter.mp hx).2
            obtain ⟨a, haL, rfl⟩ := mem_image.mp (mem_filter.mp hb'3).1
            have ha3 : a.card = 3 := by simpa [mapBlk_card] using (mem_filter.mp hb'3).2
            obtain ⟨ia, hial, hiam⟩ := cands_mem_of_complete hcomp hlin hL4_eq haL ha3
            have hiaS : ia ∈ mkS L := mem_filter.mpr ⟨Finset.mem_range.mpr hial, ⟨a, mem_filter.mpr ⟨haL, ha3⟩, hiam.symm⟩⟩
            exact hal_inv g hg_in hgp a ia hial hiam x hxl hbm'.symm (hSal ia hiaS)
          have hal_r_bit : al.testBit r = true := hS'_al r hr_in_S'
          have hS'_compat := hmkS_compat L' hL'_lin
          have hS'_uncol := hmkS_uncol L' hL'_lin hL'_b4 hL'_4eq hL'_no7
          let al1 := (al - (1 <<< r)) &&& compat r
          have hal1_r0 : al1.testBit r = false := by
            rw [Nat.testBit_and, sub_bit_testBit hal_r_bit]; simp
          have hSub1 : ∀ x ∈ mkS L', (1 <<< r).testBit x = true ∨ al1.testBit x = true := by
            intro x hx
            by_cases hxr : x = r
            · left; subst hxr; rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]; simp
            · right; rw [Nat.testBit_and, sub_bit_testBit hal_r_bit, hS'_al x hx, hS'_compat r hr_in_S' x hx (Ne.symm hxr)]
              simp [hxr]
          have hdisj1 : ((1 <<< r) &&& al1) = 0 := by
            rw [nat_eq_zero_iff_testBit]; intro k
            rw [Nat.testBit_and, Nat.testBit_and, sub_bit_testBit hal_r_bit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
            by_cases hkr : k = r
            · subst hkr; simp
            · simp [Ne.symm hkr]
          have hP1sub : ∀ x, (1 <<< r).testBit x = true → x ∈ mkS L' := by
            intro x hx; rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at hx
            have : r = x := by simpa using hx
            exact this ▸ hr_in_S'
          cases d1 with
          | plain ch =>
            unfold checkD1Cert at hd1_ok
            have hrem7 : ((mkS L').filter fun x => !(1 <<< r).testBit x).card ≤ 7 := by
              have hle8 := hS_le8 L' hL'_13 hL'_n4 hL'_b4
              have hsub_e : ((mkS L').filter fun x => !(1 <<< r).testBit x) ⊆ (mkS L').erase r := by
                intro x hx; refine mem_erase.mpr ⟨?_, (mem_filter.mp hx).1⟩
                intro hxr; subst hxr
                have := (mem_filter.mp hx).2
                rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at this; simp at this
              have hle := Finset.card_le_card hsub_e
              rw [Finset.card_erase_of_mem hr_in_S'] at hle; omega
            exact checkCertG_refutes chkMode compat (mkS L') hS'_compat hS'_uncol m0 b0 b1 b2
              (1 <<< r) al1 7 ch hd1_ok hP1sub hSub1 hdisj1 hrem7
          | o m1 b10 b11 b12 d1orbs =>
            unfold checkD1Cert at hd1_ok
            simp only [Bool.and_eq_true] at hd1_ok
            obtain ⟨hd1_col, hd1_orbs_ok⟩ := hd1_ok
            unfold checkD1AutsOk at hd1_aut
            dsimp only at hd1_aut
            let stab := auts.filter fun g1 => permApplyMask g1 (cands.getD r 0) == cands.getD r 0
            have hstab_sub : ∀ g1 ∈ stab, g1 ∈ auts := fun g1 hg1 => (List.mem_filter.mp hg1).1
            have hstab_fix : ∀ g1 ∈ stab, permApplyMask g1 (cands.getD r 0) = cands.getD r 0 :=
              fun g1 hg1 => beq_iff_eq.mp (List.mem_filter.mp hg1).2
            have hstab_inv : ∀ g1 ∈ stab, ∀ hp1 : isPerm13 g1 = true,
                ∃ g1' ∈ stab, ∃ hp1' : isPerm13 g1' = true, ∀ v < 13, g1'.getD (g1.getD v 0) 0 = v := by
              intro g1 hg1 hp1
              obtain ⟨g1', hg1'_in, hp1', hg1'_inv⟩ := hauts_inv g1 (hstab_sub g1 hg1) hp1
              have hfix' : permApplyMask g1' (cands.getD r 0) = cands.getD r 0 := by
                obtain ⟨br, _, hbr_m⟩ := (mem_filter.mp hr_in_S').2
                have h1 : permApplyMask g1 (blkMask br) = blkMask br := by rw [hbr_m]; exact hstab_fix g1 hg1
                rw [← blkMask_mapBlk_permOfList g1 hp1] at h1
                have hback := mapBlk_inv_eq hp1 hp1' hg1'_inv br
                rw [← hbr_m, ← blkMask_mapBlk_permOfList g1' hp1']
                have : mapBlk (permOfList g1 hp1) br = br := blkMask_inj h1
                have h2 : mapBlk (permOfList g1' hp1') br = br := by
                  conv_lhs => rw [← this]
                  exact hback
                rw [h2]
              exact ⟨g1', List.mem_filter.mpr ⟨hg1'_in, beq_iff_eq.mpr hfix'⟩, hp1', hg1'_inv⟩
            have hd1_aut' : ∀ q ∈ d1orbs,
                q.1 < cands.length ∧ q.2.1 < 1 <<< cands.length ∧
                checkOrbHits stab (cands.getD q.1 0) q.2.1 cands 0 = true ∧
                ∀ g1 ∈ stab, checkOrbInv g1 q.2.1 cands cands 0 = true := by
              intro q hq
              have := List.all_eq_true.mp hd1_aut q hq
              rcases q with ⟨r1, om1, ch1⟩
              simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
              exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
            by_cases hhit1 : ∃ q ∈ d1orbs, ∃ u1 ∈ mkS L', q.2.1.testBit u1 = true
            · have hwalk1 : ∀ (al_c : Nat) (os1 : List (Nat × Nat × Cert)),
                  (∀ q ∈ os1, q ∈ d1orbs) →
                  checkD1OrbsG chkMode compat m1 b10 b11 b12 (1 <<< r) al_c os1 = true →
                  al_c.testBit r = false →
                  (∀ x ∈ mkS L', x ≠ r → al_c.testBit x = true) →
                  (∀ g1 ∈ stab, ∀ hp1 : isPerm13 g1 = true,
                    ∀ x ∈ mkS (mapFam (permOfList g1 hp1) L'), x ≠ r → al_c.testBit x = true) →
                  (∃ q ∈ os1, ∃ u1 ∈ mkS L', q.2.1.testBit u1 = true) →
                  False := by
                intro al_c os1
                induction os1 generalizing al_c with
                | nil => intro _ _ _ _ _ ⟨q, hq, _⟩; simp at hq
                | cons q rest1 ih1 =>
                  rcases q with ⟨r1, om1, ch1⟩
                  intro hos1 hgo1 halc_r0 hS1al hG1al hhit1_os
                  unfold checkD1OrbsG at hgo1; dsimp only at hgo1
                  have hal_r1 : (al_c &&& (1 <<< r1)) ≠ 0 := by
                    intro h0; rw [if_pos (beq_iff_eq.mpr h0)] at hgo1; simp at hgo1
                  rw [if_neg (by simp [hal_r1])] at hgo1
                  simp only [Bool.and_eq_true] at hgo1
                  obtain ⟨hch1_ok, hrest1_ok⟩ := hgo1
                  obtain ⟨hr1_lt, _, hom1_orb, hom1_inv⟩ := hd1_aut' (r1, om1, ch1) (hos1 _ (List.mem_cons_self ..))
                  have hal_r1_bit : al_c.testBit r1 = true := by
                    by_contra hf
                    have hf' : al_c.testBit r1 = false := by cases h : al_c.testBit r1 <;> [rfl; exact absurd h hf]
                    apply hal_r1; rw [nat_eq_zero_iff_testBit]; intro k
                    rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
                    by_cases hk : r1 = k
                    · subst hk; simp [hf']
                    · simp [hk]
                  have hr1_ne_r : r1 ≠ r := fun h => by subst h; rw [halc_r0] at hal_r1_bit; simp at hal_r1_bit
                  by_cases hhit1_here : ∃ u1 ∈ mkS L', om1.testBit u1 = true
                  · obtain ⟨u1, hu1S, hu1om⟩ := hhit1_here
                    have hu1_lt := Finset.mem_range.mp (mem_filter.mp hu1S).1
                    obtain ⟨g1, hg1_in, hg1u_eq'⟩ := checkOrbHits_spec stab (cands.getD r1 0) om1 cands 0 hom1_orb u1 hu1_lt (by simpa using hu1om)
                    have hg1u_eq : permApplyMask g1 (cands.getD u1 0) = cands.getD r1 0 := by
                      rw [list_getD_eq_getElem hu1_lt]; exact hg1u_eq'
                    obtain ⟨hp1, hL2_lin, hL2_b4, hL2_13, hL2_n4, hL2_4eq, hL2_no7⟩ :=
                      hmap_props L' g1 (hstab_sub g1 hg1_in) hL'_lin hL'_b4 hL'_13 hL'_n4 hL'_4eq hL'_no7
                    let σ1 := permOfList g1 hp1
                    let L2 := mapFam σ1 L'
                    have hr_in_S2 : r ∈ mkS L2 := by
                      refine mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩
                      obtain ⟨br, hbr3, hbr_m⟩ := (mem_filter.mp hr_in_S').2
                      refine ⟨mapBlk σ1 br, mem_filter.mpr ⟨mem_image.mpr ⟨br, (mem_filter.mp hbr3).1, rfl⟩,
                        by rw [mapBlk_card]; exact (mem_filter.mp hbr3).2⟩, ?_⟩
                      rw [blkMask_mapBlk_permOfList, hbr_m]; exact hstab_fix g1 hg1_in
                    have hr1_in_S2 : r1 ∈ mkS L2 := by
                      refine mem_filter.mpr ⟨Finset.mem_range.mpr hr1_lt, ?_⟩
                      obtain ⟨b1, hb13, hb1_m⟩ := (mem_filter.mp hu1S).2
                      refine ⟨mapBlk σ1 b1, mem_filter.mpr ⟨mem_image.mpr ⟨b1, (mem_filter.mp hb13).1, rfl⟩,
                        by rw [mapBlk_card]; exact (mem_filter.mp hb13).2⟩, ?_⟩
                      rw [blkMask_mapBlk_permOfList, hb1_m]; exact hg1u_eq
                    have hS2_compat := hmkS_compat L2 hL2_lin
                    have hS2_uncol := hmkS_uncol L2 hL2_lin hL2_b4 hL2_4eq hL2_no7
                    let P2 := (1 <<< r) ||| (1 <<< r1)
                    let al2 := (al_c - (1 <<< r1)) &&& compat r1
                    have hP2sub : ∀ x, P2.testBit x = true → x ∈ mkS L2 := by
                      intro x hx
                      rw [Nat.testBit_or, shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow,
                          Nat.testBit_two_pow, Nat.testBit_two_pow] at hx
                      rcases Bool.or_eq_true_iff.mp hx with h1 | h2
                      · have : r = x := by simpa using h1
                        exact this ▸ hr_in_S2
                      · have : r1 = x := by simpa using h2
                        exact this ▸ hr1_in_S2
                    have hSub2 : ∀ x ∈ mkS L2, P2.testBit x = true ∨ al2.testBit x = true := by
                      intro x hx
                      by_cases hxr : x = r
                      · left; subst hxr; rw [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]; simp
                      · by_cases hxr1 : x = r1
                        · left; subst hxr1; rw [Nat.testBit_or, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]; simp
                        · right
                          rw [Nat.testBit_and, sub_bit_testBit hal_r1_bit,
                              hG1al g1 hg1_in hp1 x hx hxr, hS2_compat r1 hr1_in_S2 x hx (Ne.symm hxr1)]
                          simp [hxr1]
                    have hdisj2 : (P2 &&& al2) = 0 := by
                      rw [nat_eq_zero_iff_testBit]; intro k
                      rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_and, sub_bit_testBit hal_r1_bit,
                          shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow,
                          Nat.testBit_two_pow, Nat.testBit_two_pow]
                      by_cases hkr : k = r
                      · subst hkr; simp [halc_r0]
                      · by_cases hkr1 : k = r1
                        · subst hkr1; simp
                        · simp [Ne.symm hkr, Ne.symm hkr1]
                    have hrem6 : ((mkS L2).filter fun x => !P2.testBit x).card ≤ 6 := by
                      have hle8 := hS_le8 L2 hL2_13 hL2_n4 hL2_b4
                      have hsub_e : ((mkS L2).filter fun x => !P2.testBit x) ⊆ ((mkS L2).erase r).erase r1 := by
                        intro x hx
                        have hxS := (mem_filter.mp hx).1
                        have hxP := (mem_filter.mp hx).2
                        simp only [P2, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff,
                                   shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at hxP
                        refine mem_erase.mpr ⟨fun h => by subst h; simp at hxP,
                          mem_erase.mpr ⟨fun h => by subst h; simp at hxP, hxS⟩⟩
                      have hle := Finset.card_le_card hsub_e
                      have hr1_in_er : r1 ∈ (mkS L2).erase r := mem_erase.mpr ⟨hr1_ne_r, hr1_in_S2⟩
                      rw [Finset.card_erase_of_mem hr1_in_er, Finset.card_erase_of_mem hr_in_S2] at hle
                      omega
                    exact checkCertG_refutes chkMode compat (mkS L2) hS2_compat hS2_uncol m1 b10 b11 b12
                      P2 al2 6 ch1 hch1_ok hP2sub hSub2 hdisj2 hrem6
                  · have hhit1_rest : ∃ q ∈ rest1, ∃ u1 ∈ mkS L', q.2.1.testBit u1 = true := by
                      obtain ⟨q, hq, u1, hu1, hqu⟩ := hhit1_os
                      rcases List.mem_cons.mp hq with rfl | hq'
                      · exact absurd ⟨u1, hu1, hqu⟩ hhit1_here
                      · exact ⟨q, hq', u1, hu1, hqu⟩
                    have halc_r0' : (al_c - (al_c &&& om1)).testBit r = false := by
                      rw [sub_and_testBit, halc_r0]; rfl
                    have hS1al' : ∀ x ∈ mkS L', x ≠ r → (al_c - (al_c &&& om1)).testBit x = true := by
                      intro x hx hxr
                      rw [sub_and_testBit, hS1al x hx hxr]
                      have hnot : om1.testBit x = false := by
                        cases h : om1.testBit x <;> [rfl; exact absurd ⟨x, hx, h⟩ hhit1_here]
                      simp [hnot]
                    have hG1al' : ∀ g1 ∈ stab, ∀ hp1 : isPerm13 g1 = true,
                        ∀ w ∈ mkS (mapFam (permOfList g1 hp1) L'), w ≠ r → (al_c - (al_c &&& om1)).testBit w = true := by
                      intro g1 hg1 hp1 w hw hwr
                      rw [sub_and_testBit, hG1al g1 hg1 hp1 w hw hwr]
                      have hnot : om1.testBit w = false := by
                        cases h : om1.testBit w
                        · rfl
                        · exfalso; apply hhit1_here
                          obtain ⟨b', hb'3, hbm'⟩ := (mem_filter.mp hw).2
                          obtain ⟨a, haL', rfl⟩ := mem_image.mp (mem_filter.mp hb'3).1
                          have ha3 : a.card = 3 := by simpa [mapBlk_card] using (mem_filter.mp hb'3).2
                          obtain ⟨ia, hial, hiam⟩ := cands_mem_of_complete hcomp hL'_lin hL'_4eq haL' ha3
                          have hiaS : ia ∈ mkS L' := mem_filter.mpr ⟨Finset.mem_range.mpr hial, ⟨a, mem_filter.mpr ⟨haL', ha3⟩, hiam.symm⟩⟩
                          obtain ⟨g1', hg1'_in, hp1', hg1'_inv⟩ := hstab_inv g1 hg1 hp1
                          have hback := mapBlk_inv_eq hp1 hp1' hg1'_inv a
                          have hw_lt := Finset.mem_range.mp (mem_filter.mp hw).1
                          have hmap : permApplyMask g1' cands[w] = cands[ia] := by
                            rw [← list_getD_eq_getElem hw_lt, ← list_getD_eq_getElem hial, ← hbm', hiam,
                                ← blkMask_mapBlk_permOfList g1' hp1', hback]
                          exact ⟨ia, hiaS, checkOrbInv_spec g1' om1 cands cands 0 (hom1_inv g1' hg1'_in) w hw_lt (by simpa using h) ia hial hmap⟩
                      simp [hnot]
                    exact ih1 (al_c - (al_c &&& om1)) (fun q hq => hos1 q (List.mem_cons_of_mem _ hq))
                      hrest1_ok halc_r0' hS1al' hG1al' hhit1_rest
              refine hwalk1 al1 d1orbs (fun _ h => h) hd1_orbs_ok hal1_r0 ?_ ?_ hhit1
              · intro x hx hxr
                rcases hSub1 x hx with h1 | h2
                · rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at h1
                  have : r = x := by simpa using h1
                  exact absurd this.symm hxr
                · exact h2
              · intro g1 hg1 hp1 x hx hxr
                have hxl := Finset.mem_range.mp (mem_filter.mp hx).1
                obtain ⟨b', hb'3, hbm'⟩ := (mem_filter.mp hx).2
                obtain ⟨a, haL', rfl⟩ := mem_image.mp (mem_filter.mp hb'3).1
                have ha3 : a.card = 3 := by simpa [mapBlk_card] using (mem_filter.mp hb'3).2
                obtain ⟨ia, hial, hiam⟩ := cands_mem_of_complete hcomp hL'_lin hL'_4eq haL' ha3
                have hiaS : ia ∈ mkS L' := mem_filter.mpr ⟨Finset.mem_range.mpr hial, ⟨a, mem_filter.mpr ⟨haL', ha3⟩, hiam.symm⟩⟩
                have hal_x : al.testBit x = true :=
                  hal_inv g1 (hstab_sub g1 hg1) hp1 a ia hial hiam x hxl hbm'.symm (hS'_al ia hiaS)
                obtain ⟨hp1', hL2_lin, _, _, _, _, _⟩ :=
                  hmap_props L' g1 (hstab_sub g1 hg1) hL'_lin hL'_b4 hL'_13 hL'_n4 hL'_4eq hL'_no7
                have hr_in_S2 : r ∈ mkS (mapFam (permOfList g1 hp1) L') := by
                  refine mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩
                  obtain ⟨br, hbr3, hbr_m⟩ := (mem_filter.mp hr_in_S').2
                  refine ⟨mapBlk (permOfList g1 hp1) br, mem_filter.mpr ⟨mem_image.mpr ⟨br, (mem_filter.mp hbr3).1, rfl⟩,
                    by rw [mapBlk_card]; exact (mem_filter.mp hbr3).2⟩, ?_⟩
                  rw [blkMask_mapBlk_permOfList, hbr_m]; exact hstab_fix g1 hg1
                have hcomp_rx : (compat r).testBit x = true :=
                  hmkS_compat (mapFam (permOfList g1 hp1) L') hL2_lin r hr_in_S2 x hx (Ne.symm hxr)
                rw [Nat.testBit_and, sub_bit_testBit hal_r_bit, hal_x, hcomp_rx]; simp [hxr]
            · exfalso
              apply hL'_no7
              refine checkColByMode_gives_col7 hmodes hvm hcomp hL'_lin hL'_b4 hL'_4eq hd1_col ?_
              intro b hbL' hb3 i hil hic
              have hiS : i ∈ mkS L' := mem_filter.mpr ⟨Finset.mem_range.mpr hil, ⟨b, mem_filter.mpr ⟨hbL', hb3⟩, hic.symm⟩⟩
              rw [sub_and_testBit, Nat.testBit_or, foldOrbsC_testBit]
              have hiU : ((1 <<< r).testBit i || al1.testBit i) = true := by
                rcases hSub1 i hiS with h1 | h2
                · simp [h1]
                · simp [h2]
              have hnot : ¬ ∃ q ∈ d1orbs, q.2.1.testBit i = true := fun ⟨q, hq, hqi⟩ => hhit1 ⟨q, hq, i, hiS, hqi⟩
              simpa [al1, hnot] using hiU
        · have hhit_rest : ∃ q ∈ rest, ∃ u ∈ mkS L, q.2.1.testBit u = true := by
            obtain ⟨q, hq, u, hu, hqu⟩ := hhit_os
            rcases List.mem_cons.mp hq with rfl | hq'
            · exact absurd ⟨u, hu, hqu⟩ hhit_here
            · exact ⟨q, hq', u, hu, hqu⟩
          have hSal' : ∀ u ∈ mkS L, (al - (al &&& om)).testBit u = true := by
            intro u hu
            rw [sub_and_testBit, hSal u hu]
            have hnot : om.testBit u = false := by
              cases h : om.testBit u <;> [rfl; exact absurd ⟨u, hu, h⟩ hhit_here]
            simp [hnot]
          have hal_inv' := hal_inv_step al om hom_inv hal_inv
          exact ih (al - (al &&& om)) (fun q hq => hos_sub q (List.mem_cons_of_mem _ hq)) hrest_ok hSal' hal_inv' hhit_rest
    have hinit_inv_use : ∀ g ∈ auts, ∀ (hp : isPerm13 g = true),
        ∀ (a : Block13) (i : Nat), i < cands.length → cands.getD i 0 = blkMask a →
        ∀ j < cands.length, cands.getD j 0 = blkMask (mapBlk (permOfList g hp) a) →
        init_al.testBit i = true → init_al.testBit j = true := by
      intro g hg hp a i hil hia j hjl hja hi_bit
      unfold checkInitInv at hinit_inv
      simp only [List.all_eq_true, List.mem_range] at hinit_inv
      have h1 := hinit_inv g hg i hil
      simp only [hi_bit, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range] at h1
      have h2 := h1 j hjl
      have himg : cands.getD j 0 = permApplyMask g (cands.getD i 0) := by
        rw [hja, hia, blkMask_mapBlk_permOfList g hp a]
      rw [himg, beq_self_eq_true, if_pos rfl] at h2
      exact h2
    exact hwalk0 init_al orbs (fun _ h => h) horbs_ok
      (fun u hu => hS_init u (Finset.mem_range.mp (mem_filter.mp hu).1) (mem_filter.mp hu).2)
      hinit_inv_use hhit
  · rcases hroot_or_hit with hroot_col | ⟨p, hp, u, hul, hu3, hpu⟩
    · exfalso; apply hno7
      refine checkColByMode_gives_col7 hmodes hvm hcomp hlin hb4 hL4_eq hroot_col ?_
      intro b hbL hb3 i hil hic
      rw [sub_and_testBit, hS_init i hil ⟨b, mem_filter.mpr ⟨hbL, hb3⟩, hic.symm⟩, foldOrbsD1_testBit]
      have hnot : ¬ ∃ p ∈ orbs, p.2.1.testBit i = true := by
        rintro ⟨p, hp, hpi⟩
        exact hhit ⟨p, hp, i, mem_filter.mpr ⟨Finset.mem_range.mpr hil, ⟨b, mem_filter.mpr ⟨hbL, hb3⟩, hic.symm⟩⟩, hpi⟩
      simp [hnot]
    · exact hhit ⟨p, hp, u, mem_filter.mpr ⟨Finset.mem_range.mpr hul, hu3⟩, hpu⟩
/-- Standard wrapper when `init_al = all` and root fallback coloring is verified. -/
lemma solve_class_of_orbs5 {l4 cands : List Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat} {compat : Nat → Nat}
    {modes badCols auts : List (List Nat)}
    {m0 b0 b1 b2 : Nat} {orbs : List (Nat × Nat × D1Cert)}
    (hmodes : checkModesOk5 l4 cands modes badCols = true)
    (hvm : checkVmCompatOk cands v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 compat = true)
    (hcomp : checkCandsComplete l4 cands = true)
    (hauts : checkAutsOk5 l4 cands auts orbs = true)
    (hcands_nodup : cands.Nodup)
    (hroot_col : checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols m0
      (((1 <<< cands.length) - 1) - (((1 <<< cands.length) - 1) &&& foldOrbsD1 orbs 0)) b0 b1 b2 = true)
    (horbs_ok : checkOrbsG5 (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols) compat
      m0 b0 b1 b2 ((1 <<< cands.length) - 1) orbs = true)
    {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    False := by
  have hall_bit : ∀ i, i < cands.length → ((1 <<< cands.length) - 1).testBit i = true := by
    intro i hi
    have : (1 <<< cands.length) - 1 = 2 ^ cands.length - 1 := by simp [shiftLeft_one_eq_two_pow]
    rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
  have hinv : checkInitInv cands auts ((1 <<< cands.length) - 1) = true := by
    unfold checkInitInv
    simp only [List.all_eq_true, List.mem_range]
    intro g _ i hi
    simp only [hall_bit i hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    intro j hj; split_ifs; exact hall_bit j hj; rfl
  exact solve_class_of_orbs5_gen hmodes hvm hcomp hauts hcands_nodup hinv horbs_ok
    hlin hb4 hL3_le13 hn4 hL4_eq hno7 (fun u hu _ => hall_bit u hu) (Or.inl hroot_col)
def peelOrbsC (al : Nat) : List (Nat × Nat × Cert) → Nat
  | [] => al
  | (_, om1, _) :: rest => peelOrbsC (al - (al &&& om1)) rest
lemma checkD1OrbsG_append_of {chkMode : Nat → Nat → Nat → Nat → Nat → Bool} {compat : Nat → Nat}
    {pm pb0 pb1 pb2 P al : Nat} {xs ys : List (Nat × Nat × Cert)}
    (h1 : checkD1OrbsG chkMode compat pm pb0 pb1 pb2 P al xs = true)
    (h2 : checkD1OrbsG chkMode compat pm pb0 pb1 pb2 P (peelOrbsC al xs) ys = true) :
    checkD1OrbsG chkMode compat pm pb0 pb1 pb2 P al (xs ++ ys) = true := by
  induction xs generalizing al with
  | nil => simpa [peelOrbsC] using h2
  | cons hd tl ih =>
    rcases hd with ⟨r1, om1, ch⟩
    rw [List.cons_append]
    unfold checkD1OrbsG at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · contradiction
    · rename_i hne
      rw [if_neg hne]
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2 h2⟩
lemma checkOrbsG5_cons_of {chkMode : Nat → Nat → Nat → Nat → Nat → Bool} {compat : Nat → Nat}
    {m0 b0 b1 b2 al r om : Nat} {d1 : D1Cert} {rest : List (Nat × Nat × D1Cert)}
    (hne : ((al &&& (1 <<< r)) == 0) = false)
    (h1 : checkD1Cert chkMode compat m0 b0 b1 b2 (1 <<< r) ((al - (1 <<< r)) &&& compat r) d1 = true)
    (h2 : checkOrbsG5 chkMode compat m0 b0 b1 b2 (al - (al &&& om)) rest = true) :
    checkOrbsG5 chkMode compat m0 b0 b1 b2 al ((r, om, d1) :: rest) = true := by
  unfold checkOrbsG5; dsimp only; rw [hne, if_neg (by decide), h1, h2]; rfl
def peelCh (al : Nat) : List (Nat × Cert) → Nat
  | [] => al
  | (u, _) :: rest => peelCh (al - (1 <<< u)) rest
lemma checkChG_append_of {chkMode : Nat → Nat → Nat → Nat → Nat → Bool} {compat : Nat → Nat}
    {pm pb0 pb1 pb2 P al rem' : Nat} {xs ys : List (Nat × Cert)}
    (h1 : checkChG chkMode compat pm pb0 pb1 pb2 P al rem' xs = true)
    (h2 : checkChG chkMode compat pm pb0 pb1 pb2 P (peelCh al xs) rem' ys = true) :
    checkChG chkMode compat pm pb0 pb1 pb2 P al rem' (xs ++ ys) = true := by
  induction xs generalizing al with
  | nil => simpa [peelCh] using h2
  | cons hd tl ih =>
    rcases hd with ⟨u, ch⟩
    rw [List.cons_append]
    unfold checkChG at h1 ⊢
    dsimp only at h1 ⊢
    split at h1
    · contradiction
    · rename_i hne
      rw [if_neg hne]
      simp only [Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ih h1.2 h2⟩
lemma checkD1Cert_o_of {chkMode : Nat → Nat → Nat → Nat → Nat → Bool} {compat : Nat → Nat}
    {pm pb0 pb1 pb2 P al m1 b10 b11 b12 : Nat} {os : List (Nat × Nat × Cert)}
    (hc : chkMode m1 ((P ||| al) - ((P ||| al) &&& foldOrbsC os 0)) b10 b11 b12 = true)
    (ho : checkD1OrbsG chkMode compat m1 b10 b11 b12 P al os = true) :
    checkD1Cert chkMode compat pm pb0 pb1 pb2 P al (.o m1 b10 b11 b12 os) = true := by
  simp [checkD1Cert, hc, ho]
lemma checkD1Cert_plain_s_of {chkMode : Nat → Nat → Nat → Nat → Nat → Bool} {compat : Nat → Nat}
    {pm pb0 pb1 pb2 P al m1 b10 b11 b12 : Nat} {ch : List (Nat × Cert)}
    (hc : chkMode m1 ((P ||| al) - ((P ||| al) &&& foldH ch 0)) b10 b11 b12 = true)
    (ho : checkChG chkMode compat m1 b10 b11 b12 P al 6 ch = true) :
    checkD1Cert chkMode compat pm pb0 pb1 pb2 P al (.plain (.s m1 b10 b11 b12 ch)) = true := by
  simp [checkD1Cert, checkCertG, hc, ho]
end E19RootBridgeN45

namespace E19N45Classify
def n45TargetMasks (cid : Nat) : List Nat := match cid with
  | 0 => [0xf,0xf0,0x311,0xc21,0x1412]
  | 1 => [0xf,0xf0,0x311,0xc21,0x1142]
  | 2 => [0xf,0xf0,0x311,0xc21,0x1502]
  | 3 => [0xf,0xf0,0x311,0xc21,0x1540]
  | 4 => [0xf,0xf0,0x311,0x1c01,0x522]
  | 5 => [0xf,0xf0,0x311,0x522,0x1844]
  | 6 => [0xf,0xf0,0x311,0x522,0x1a04]
  | 7 => [0xf,0xf0,0x311,0xd02,0x1604]
  | 8 => [0xf,0x71,0x381,0x1c01,0x492]
  | 9 => [0xf,0xf0,0x311,0xc21,0x542]
  | 10 => [0xf,0xf0,0x311,0x522,0x944]
  | 11 => [0xf,0xf0,0x311,0x522,0xa44]
  | 12 => [0xf,0xf0,0x311,0x522,0xe04]
  | 13 => [0xf,0x71,0x381,0x492,0x922]
  | 14 => [0xf,0xf0,0x311,0x522,0x644]
  | 15 => [0xf,0x71,0x381,0x492,0x524]
  | 16 => [0xf,0x71,0x192,0x2a4,0x348]
  | _ => []
def n45RemMasks : List Nat := [0xc21,0x1421,0x1821,0xc41,0x1441,0x1841,0xc81,0x1481,0x1881,0x1c01,0xc12,0x1412,0x1812,0x522,0x922,0x1122,0x622,0xa22,0x1222,0xc22,0x1422,0x1822,0x542,0x942,0x1142,0x642,0xa42,0x1242,0xc42,0x1442,0x1842,0x582,0x982,0x1182,0x682,0xa82,0x1282,0xc82,0x1482,0x1882,0xd02,0x1502,0x1902,0xe02,0x1602,0x1a02,0x1c02,0xc14,0x1414,0x1814,0x524,0x924,0x1124,0x624,0xa24,0x1224,0xc24,0x1424,0x1824,0x544,0x944,0x1144,0x644,0xa44,0x1244,0xc44,0x1444,0x1844,0x584,0x984,0x1184,0x684,0xa84,0x1284,0xc84,0x1484,0x1884,0xd04,0x1504,0x1904,0xe04,0x1604,0x1a04,0x1c04,0xc18,0x1418,0x1818,0x528,0x928,0x1128,0x628,0xa28,0x1228,0xc28,0x1428,0x1828,0x548,0x948,0x1148,0x648,0xa48,0x1248,0xc48,0x1448,0x1848,0x588,0x988,0x1188,0x688,0xa88,0x1288,0xc88,0x1488,0x1888,0xd08,0x1508,0x1908,0xe08,0x1608,0x1a08,0x1c08,0x1c10,0xd20,0x1520,0x1920,0xe20,0x1620,0x1a20,0x1c20,0xd40,0x1540,0x1940,0xe40,0x1640,0x1a40,0x1c40,0xd80,0x1580,0x1980,0xe80,0x1680,0x1a80,0x1c80]
def n45B3Reps : List Nat := [0xc21,0x1c01,0x522,0xc22,0xd02,0x1c02]
def n45B3Table : List (Nat × Nat × List Nat) := [
  (0xc21,0,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x1421,0,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (0x1821,0,[0,1,2,3,4,5,6,7,8,9,12,10,11]),
  (0xc41,0,[0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (0x1441,0,[0,1,2,3,4,6,5,7,8,9,10,12,11]),
  (0x1841,0,[0,1,2,3,4,6,5,7,8,9,12,10,11]),
  (0xc81,0,[0,1,2,3,4,6,7,5,8,9,10,11,12]),
  (0x1481,0,[0,1,2,3,4,6,7,5,8,9,10,12,11]),
  (0x1881,0,[0,1,2,3,4,6,7,5,8,9,12,10,11]),
  (0x1c01,1,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0xc12,0,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (0x1412,0,[4,5,6,7,0,1,2,3,8,9,10,12,11]),
  (0x1812,0,[4,5,6,7,0,1,2,3,8,9,12,10,11]),
  (0x522,2,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x922,2,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0x1122,2,[0,1,2,3,4,5,6,7,8,9,11,12,10]),
  (0x622,2,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0xa22,2,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (0x1222,2,[0,1,2,3,4,5,6,7,9,8,11,12,10]),
  (0xc22,3,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x1422,3,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (0x1822,3,[0,1,2,3,4,5,6,7,8,9,12,10,11]),
  (0x542,2,[0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (0x942,2,[0,1,2,3,4,6,5,7,8,9,11,10,12]),
  (0x1142,2,[0,1,2,3,4,6,5,7,8,9,11,12,10]),
  (0x642,2,[0,1,2,3,4,6,5,7,9,8,10,11,12]),
  (0xa42,2,[0,1,2,3,4,6,5,7,9,8,11,10,12]),
  (0x1242,2,[0,1,2,3,4,6,5,7,9,8,11,12,10]),
  (0xc42,3,[0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (0x1442,3,[0,1,2,3,4,6,5,7,8,9,10,12,11]),
  (0x1842,3,[0,1,2,3,4,6,5,7,8,9,12,10,11]),
  (0x582,2,[0,1,2,3,4,6,7,5,8,9,10,11,12]),
  (0x982,2,[0,1,2,3,4,6,7,5,8,9,11,10,12]),
  (0x1182,2,[0,1,2,3,4,6,7,5,8,9,11,12,10]),
  (0x682,2,[0,1,2,3,4,6,7,5,9,8,10,11,12]),
  (0xa82,2,[0,1,2,3,4,6,7,5,9,8,11,10,12]),
  (0x1282,2,[0,1,2,3,4,6,7,5,9,8,11,12,10]),
  (0xc82,3,[0,1,2,3,4,6,7,5,8,9,10,11,12]),
  (0x1482,3,[0,1,2,3,4,6,7,5,8,9,10,12,11]),
  (0x1882,3,[0,1,2,3,4,6,7,5,8,9,12,10,11]),
  (0xd02,4,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x1502,4,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (0x1902,4,[0,1,2,3,4,5,6,7,8,9,12,10,11]),
  (0xe02,4,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0x1602,4,[0,1,2,3,4,5,6,7,9,8,10,12,11]),
  (0x1a02,4,[0,1,2,3,4,5,6,7,9,8,12,10,11]),
  (0x1c02,5,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0xc14,0,[4,6,5,7,0,1,2,3,8,9,10,11,12]),
  (0x1414,0,[4,6,5,7,0,1,2,3,8,9,10,12,11]),
  (0x1814,0,[4,6,5,7,0,1,2,3,8,9,12,10,11]),
  (0x524,2,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0x924,2,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0x1124,2,[0,2,1,3,4,5,6,7,8,9,11,12,10]),
  (0x624,2,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0xa24,2,[0,2,1,3,4,5,6,7,9,8,11,10,12]),
  (0x1224,2,[0,2,1,3,4,5,6,7,9,8,11,12,10]),
  (0xc24,3,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0x1424,3,[0,2,1,3,4,5,6,7,8,9,10,12,11]),
  (0x1824,3,[0,2,1,3,4,5,6,7,8,9,12,10,11]),
  (0x544,2,[0,2,1,3,4,6,5,7,8,9,10,11,12]),
  (0x944,2,[0,2,1,3,4,6,5,7,8,9,11,10,12]),
  (0x1144,2,[0,2,1,3,4,6,5,7,8,9,11,12,10]),
  (0x644,2,[0,2,1,3,4,6,5,7,9,8,10,11,12]),
  (0xa44,2,[0,2,1,3,4,6,5,7,9,8,11,10,12]),
  (0x1244,2,[0,2,1,3,4,6,5,7,9,8,11,12,10]),
  (0xc44,3,[0,2,1,3,4,6,5,7,8,9,10,11,12]),
  (0x1444,3,[0,2,1,3,4,6,5,7,8,9,10,12,11]),
  (0x1844,3,[0,2,1,3,4,6,5,7,8,9,12,10,11]),
  (0x584,2,[0,2,1,3,4,6,7,5,8,9,10,11,12]),
  (0x984,2,[0,2,1,3,4,6,7,5,8,9,11,10,12]),
  (0x1184,2,[0,2,1,3,4,6,7,5,8,9,11,12,10]),
  (0x684,2,[0,2,1,3,4,6,7,5,9,8,10,11,12]),
  (0xa84,2,[0,2,1,3,4,6,7,5,9,8,11,10,12]),
  (0x1284,2,[0,2,1,3,4,6,7,5,9,8,11,12,10]),
  (0xc84,3,[0,2,1,3,4,6,7,5,8,9,10,11,12]),
  (0x1484,3,[0,2,1,3,4,6,7,5,8,9,10,12,11]),
  (0x1884,3,[0,2,1,3,4,6,7,5,8,9,12,10,11]),
  (0xd04,4,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0x1504,4,[0,2,1,3,4,5,6,7,8,9,10,12,11]),
  (0x1904,4,[0,2,1,3,4,5,6,7,8,9,12,10,11]),
  (0xe04,4,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0x1604,4,[0,2,1,3,4,5,6,7,9,8,10,12,11]),
  (0x1a04,4,[0,2,1,3,4,5,6,7,9,8,12,10,11]),
  (0x1c04,5,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0xc18,0,[4,6,7,5,0,1,2,3,8,9,10,11,12]),
  (0x1418,0,[4,6,7,5,0,1,2,3,8,9,10,12,11]),
  (0x1818,0,[4,6,7,5,0,1,2,3,8,9,12,10,11]),
  (0x528,2,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0x928,2,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (0x1128,2,[0,2,3,1,4,5,6,7,8,9,11,12,10]),
  (0x628,2,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0xa28,2,[0,2,3,1,4,5,6,7,9,8,11,10,12]),
  (0x1228,2,[0,2,3,1,4,5,6,7,9,8,11,12,10]),
  (0xc28,3,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0x1428,3,[0,2,3,1,4,5,6,7,8,9,10,12,11]),
  (0x1828,3,[0,2,3,1,4,5,6,7,8,9,12,10,11]),
  (0x548,2,[0,2,3,1,4,6,5,7,8,9,10,11,12]),
  (0x948,2,[0,2,3,1,4,6,5,7,8,9,11,10,12]),
  (0x1148,2,[0,2,3,1,4,6,5,7,8,9,11,12,10]),
  (0x648,2,[0,2,3,1,4,6,5,7,9,8,10,11,12]),
  (0xa48,2,[0,2,3,1,4,6,5,7,9,8,11,10,12]),
  (0x1248,2,[0,2,3,1,4,6,5,7,9,8,11,12,10]),
  (0xc48,3,[0,2,3,1,4,6,5,7,8,9,10,11,12]),
  (0x1448,3,[0,2,3,1,4,6,5,7,8,9,10,12,11]),
  (0x1848,3,[0,2,3,1,4,6,5,7,8,9,12,10,11]),
  (0x588,2,[0,2,3,1,4,6,7,5,8,9,10,11,12]),
  (0x988,2,[0,2,3,1,4,6,7,5,8,9,11,10,12]),
  (0x1188,2,[0,2,3,1,4,6,7,5,8,9,11,12,10]),
  (0x688,2,[0,2,3,1,4,6,7,5,9,8,10,11,12]),
  (0xa88,2,[0,2,3,1,4,6,7,5,9,8,11,10,12]),
  (0x1288,2,[0,2,3,1,4,6,7,5,9,8,11,12,10]),
  (0xc88,3,[0,2,3,1,4,6,7,5,8,9,10,11,12]),
  (0x1488,3,[0,2,3,1,4,6,7,5,8,9,10,12,11]),
  (0x1888,3,[0,2,3,1,4,6,7,5,8,9,12,10,11]),
  (0xd08,4,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0x1508,4,[0,2,3,1,4,5,6,7,8,9,10,12,11]),
  (0x1908,4,[0,2,3,1,4,5,6,7,8,9,12,10,11]),
  (0xe08,4,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0x1608,4,[0,2,3,1,4,5,6,7,9,8,10,12,11]),
  (0x1a08,4,[0,2,3,1,4,5,6,7,9,8,12,10,11]),
  (0x1c08,5,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0x1c10,1,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (0xd20,4,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (0x1520,4,[4,5,6,7,0,1,2,3,8,9,10,12,11]),
  (0x1920,4,[4,5,6,7,0,1,2,3,8,9,12,10,11]),
  (0xe20,4,[4,5,6,7,0,1,2,3,9,8,10,11,12]),
  (0x1620,4,[4,5,6,7,0,1,2,3,9,8,10,12,11]),
  (0x1a20,4,[4,5,6,7,0,1,2,3,9,8,12,10,11]),
  (0x1c20,5,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (0xd40,4,[4,5,6,7,0,2,1,3,8,9,10,11,12]),
  (0x1540,4,[4,5,6,7,0,2,1,3,8,9,10,12,11]),
  (0x1940,4,[4,5,6,7,0,2,1,3,8,9,12,10,11]),
  (0xe40,4,[4,5,6,7,0,2,1,3,9,8,10,11,12]),
  (0x1640,4,[4,5,6,7,0,2,1,3,9,8,10,12,11]),
  (0x1a40,4,[4,5,6,7,0,2,1,3,9,8,12,10,11]),
  (0x1c40,5,[4,5,6,7,0,2,1,3,8,9,10,11,12]),
  (0xd80,4,[4,5,6,7,0,2,3,1,8,9,10,11,12]),
  (0x1580,4,[4,5,6,7,0,2,3,1,8,9,10,12,11]),
  (0x1980,4,[4,5,6,7,0,2,3,1,8,9,12,10,11]),
  (0xe80,4,[4,5,6,7,0,2,3,1,9,8,10,11,12]),
  (0x1680,4,[4,5,6,7,0,2,3,1,9,8,10,12,11]),
  (0x1a80,4,[4,5,6,7,0,2,3,1,9,8,12,10,11]),
  (0x1c80,5,[4,5,6,7,0,2,3,1,8,9,10,11,12])
]
def pop13 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) + (if m.testBit 2 then 1 else 0) +
  (if m.testBit 3 then 1 else 0) + (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) + (if m.testBit 8 then 1 else 0) +
  (if m.testBit 9 then 1 else 0) + (if m.testBit 10 then 1 else 0) + (if m.testBit 11 then 1 else 0) +
  (if m.testBit 12 then 1 else 0)
def n45B3Idx (m : Nat) : Nat :=
  match pop13 (m &&& 0x0011), pop13 (m &&& 0x0300), pop13 (m &&& 0x1c00) with
  | 1, 0, 2 => 0
  | 1, 0, 3 => 1
  | 0, 1, 1 => 2
  | 0, 0, 2 => 3
  | 0, 1, 2 => 4
  | 0, 0, 3 => 5
  | _, _, _ => 99
def n45B4ByO3 (o3 : Nat) : List (Nat × Nat × List Nat) := match o3 with
  | 0 => [(0x1412,0,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1812,0,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1122,0,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x1222,0,[0,1,2,3,5,4,6,7,11,10,8,9,12]),(0x542,9,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x942,9,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1142,1,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x642,9,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0xa42,9,[0,1,2,3,4,5,6,7,9,8,11,10,12]),(0x1242,1,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x1442,1,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x1842,1,[0,1,2,3,5,4,6,7,10,11,9,8,12]),(0x582,9,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x982,9,[0,1,2,3,4,5,7,6,8,9,11,10,12]),(0x1182,1,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x682,9,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0xa82,9,[0,1,2,3,4,5,7,6,9,8,11,10,12]),(0x1282,1,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0x1482,1,[0,1,2,3,5,4,7,6,10,11,8,9,12]),(0x1882,1,[0,1,2,3,5,4,7,6,10,11,9,8,12]),(0x1502,2,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1902,2,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1602,2,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x1a02,2,[0,1,2,3,4,5,6,7,9,8,11,10,12]),(0x1414,0,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x1814,0,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1124,0,[0,2,1,3,5,4,6,7,10,11,8,9,12]),(0x1224,0,[0,2,1,3,5,4,6,7,11,10,8,9,12]),(0x544,9,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x944,9,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1144,1,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x644,9,[0,2,1,3,4,5,6,7,9,8,10,11,12]),(0xa44,9,[0,2,1,3,4,5,6,7,9,8,11,10,12]),(0x1244,1,[0,2,1,3,4,5,6,7,9,8,10,11,12]),(0x1444,1,[0,2,1,3,5,4,6,7,10,11,8,9,12]),(0x1844,1,[0,2,1,3,5,4,6,7,10,11,9,8,12]),(0x584,9,[0,2,1,3,4,5,7,6,8,9,10,11,12]),(0x984,9,[0,2,1,3,4,5,7,6,8,9,11,10,12]),(0x1184,1,[0,2,1,3,4,5,7,6,8,9,10,11,12]),(0x684,9,[0,2,1,3,4,5,7,6,9,8,10,11,12]),(0xa84,9,[0,2,1,3,4,5,7,6,9,8,11,10,12]),(0x1284,1,[0,2,1,3,4,5,7,6,9,8,10,11,12]),(0x1484,1,[0,2,1,3,5,4,7,6,10,11,8,9,12]),(0x1884,1,[0,2,1,3,5,4,7,6,10,11,9,8,12]),(0x1504,2,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x1904,2,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1604,2,[0,2,1,3,4,5,6,7,9,8,10,11,12]),(0x1a04,2,[0,2,1,3,4,5,6,7,9,8,11,10,12]),(0x1418,0,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x1818,0,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1128,0,[0,2,3,1,5,4,6,7,10,11,8,9,12]),(0x1228,0,[0,2,3,1,5,4,6,7,11,10,8,9,12]),(0x548,9,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x948,9,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1148,1,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x648,9,[0,2,3,1,4,5,6,7,9,8,10,11,12]),(0xa48,9,[0,2,3,1,4,5,6,7,9,8,11,10,12]),(0x1248,1,[0,2,3,1,4,5,6,7,9,8,10,11,12]),(0x1448,1,[0,2,3,1,5,4,6,7,10,11,8,9,12]),(0x1848,1,[0,2,3,1,5,4,6,7,10,11,9,8,12]),(0x588,9,[0,2,3,1,4,5,7,6,8,9,10,11,12]),(0x988,9,[0,2,3,1,4,5,7,6,8,9,11,10,12]),(0x1188,1,[0,2,3,1,4,5,7,6,8,9,10,11,12]),(0x688,9,[0,2,3,1,4,5,7,6,9,8,10,11,12]),(0xa88,9,[0,2,3,1,4,5,7,6,9,8,11,10,12]),(0x1288,1,[0,2,3,1,4,5,7,6,9,8,10,11,12]),(0x1488,1,[0,2,3,1,5,4,7,6,10,11,8,9,12]),(0x1888,1,[0,2,3,1,5,4,7,6,10,11,9,8,12]),(0x1508,2,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x1908,2,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1608,2,[0,2,3,1,4,5,6,7,9,8,10,11,12]),(0x1a08,2,[0,2,3,1,4,5,6,7,9,8,11,10,12]),(0x1540,3,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1940,3,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1640,3,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x1a40,3,[0,1,2,3,4,5,6,7,9,8,11,10,12]),(0x1580,3,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1980,3,[0,1,2,3,4,5,7,6,8,9,11,10,12]),(0x1680,3,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0x1a80,3,[0,1,2,3,4,5,7,6,9,8,11,10,12])]
  | 1 => [(0x522,4,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x922,4,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1122,4,[0,1,2,3,4,5,6,7,8,9,11,12,10]),(0x622,4,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0xa22,4,[0,1,2,3,4,5,6,7,9,8,11,10,12]),(0x1222,4,[0,1,2,3,4,5,6,7,9,8,11,12,10]),(0x542,4,[0,1,2,3,4,6,5,7,8,9,10,11,12]),(0x942,4,[0,1,2,3,4,6,5,7,8,9,11,10,12]),(0x1142,4,[0,1,2,3,4,6,5,7,8,9,11,12,10]),(0x642,4,[0,1,2,3,4,6,5,7,9,8,10,11,12]),(0xa42,4,[0,1,2,3,4,6,5,7,9,8,11,10,12]),(0x1242,4,[0,1,2,3,4,6,5,7,9,8,11,12,10]),(0x582,4,[0,1,2,3,4,6,7,5,8,9,10,11,12]),(0x982,4,[0,1,2,3,4,6,7,5,8,9,11,10,12]),(0x1182,4,[0,1,2,3,4,6,7,5,8,9,11,12,10]),(0x682,4,[0,1,2,3,4,6,7,5,9,8,10,11,12]),(0xa82,4,[0,1,2,3,4,6,7,5,9,8,11,10,12]),(0x1282,4,[0,1,2,3,4,6,7,5,9,8,11,12,10]),(0x524,4,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x924,4,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1124,4,[0,2,1,3,4,5,6,7,8,9,11,12,10]),(0x624,4,[0,2,1,3,4,5,6,7,9,8,10,11,12]),(0xa24,4,[0,2,1,3,4,5,6,7,9,8,11,10,12]),(0x1224,4,[0,2,1,3,4,5,6,7,9,8,11,12,10]),(0x544,4,[0,2,1,3,4,6,5,7,8,9,10,11,12]),(0x944,4,[0,2,1,3,4,6,5,7,8,9,11,10,12]),(0x1144,4,[0,2,1,3,4,6,5,7,8,9,11,12,10]),(0x644,4,[0,2,1,3,4,6,5,7,9,8,10,11,12]),(0xa44,4,[0,2,1,3,4,6,5,7,9,8,11,10,12]),(0x1244,4,[0,2,1,3,4,6,5,7,9,8,11,12,10]),(0x584,4,[0,2,1,3,4,6,7,5,8,9,10,11,12]),(0x984,4,[0,2,1,3,4,6,7,5,8,9,11,10,12]),(0x1184,4,[0,2,1,3,4,6,7,5,8,9,11,12,10]),(0x684,4,[0,2,1,3,4,6,7,5,9,8,10,11,12]),(0xa84,4,[0,2,1,3,4,6,7,5,9,8,11,10,12]),(0x1284,4,[0,2,1,3,4,6,7,5,9,8,11,12,10]),(0x528,4,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x928,4,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1128,4,[0,2,3,1,4,5,6,7,8,9,11,12,10]),(0x628,4,[0,2,3,1,4,5,6,7,9,8,10,11,12]),(0xa28,4,[0,2,3,1,4,5,6,7,9,8,11,10,12]),(0x1228,4,[0,2,3,1,4,5,6,7,9,8,11,12,10]),(0x548,4,[0,2,3,1,4,6,5,7,8,9,10,11,12]),(0x948,4,[0,2,3,1,4,6,5,7,8,9,11,10,12]),(0x1148,4,[0,2,3,1,4,6,5,7,8,9,11,12,10]),(0x648,4,[0,2,3,1,4,6,5,7,9,8,10,11,12]),(0xa48,4,[0,2,3,1,4,6,5,7,9,8,11,10,12]),(0x1248,4,[0,2,3,1,4,6,5,7,9,8,11,12,10]),(0x588,4,[0,2,3,1,4,6,7,5,8,9,10,11,12]),(0x988,4,[0,2,3,1,4,6,7,5,8,9,11,10,12]),(0x1188,4,[0,2,3,1,4,6,7,5,8,9,11,12,10]),(0x688,4,[0,2,3,1,4,6,7,5,9,8,10,11,12]),(0xa88,4,[0,2,3,1,4,6,7,5,9,8,11,10,12]),(0x1288,4,[0,2,3,1,4,6,7,5,9,8,11,12,10])]
  | 2 => [(0xa42,9,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1242,9,[1,0,2,3,6,4,5,7,8,10,9,12,11]),(0x1842,1,[1,0,2,3,6,4,5,7,8,12,9,10,11]),(0xa82,9,[1,0,2,3,6,4,7,5,8,10,9,11,12]),(0x1282,9,[1,0,2,3,6,4,7,5,8,10,9,12,11]),(0x1882,1,[1,0,2,3,6,4,7,5,8,12,9,10,11]),(0x1a02,4,[1,0,2,3,5,4,6,7,8,10,9,11,12]),(0xa24,9,[6,4,5,7,1,0,2,3,8,10,9,11,12]),(0x1224,9,[6,4,5,7,1,0,2,3,8,10,9,12,11]),(0x1824,1,[6,4,5,7,1,0,2,3,8,12,9,10,11]),(0x944,10,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1144,10,[0,1,2,3,4,5,6,7,8,9,10,12,11]),(0x644,14,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0xa44,11,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1244,11,[0,1,2,3,4,5,6,7,8,9,10,12,11]),(0xc44,11,[1,0,2,3,5,4,6,7,8,10,9,11,12]),(0x1444,11,[1,0,2,3,5,4,6,7,8,10,9,12,11]),(0x1844,5,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x984,10,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1184,10,[0,1,2,3,4,5,7,6,8,9,10,12,11]),(0x684,14,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0xa84,11,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1284,11,[0,1,2,3,4,5,7,6,8,9,10,12,11]),(0xc84,11,[1,0,2,3,5,4,7,6,8,10,9,11,12]),(0x1484,11,[1,0,2,3,5,4,7,6,8,10,9,12,11]),(0x1884,5,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1904,2,[8,10,1,12,4,5,6,7,0,9,11,2,3]),(0xe04,12,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1604,12,[0,1,2,3,4,5,6,7,8,9,10,12,11]),(0x1a04,6,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1c04,6,[1,0,2,3,5,4,6,7,8,10,9,11,12]),(0xa28,9,[6,4,7,5,1,0,2,3,8,10,9,11,12]),(0x1228,9,[6,4,7,5,1,0,2,3,8,10,9,12,11]),(0x1828,1,[6,4,7,5,1,0,2,3,8,12,9,10,11]),(0x948,10,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1148,10,[0,1,3,2,4,5,6,7,8,9,10,12,11]),(0x648,14,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0xa48,11,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1248,11,[0,1,3,2,4,5,6,7,8,9,10,12,11]),(0xc48,11,[1,0,3,2,5,4,6,7,8,10,9,11,12]),(0x1448,11,[1,0,3,2,5,4,6,7,8,10,9,12,11]),(0x1848,5,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x988,10,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1188,10,[0,1,3,2,4,5,7,6,8,9,10,12,11]),(0x688,14,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0xa88,11,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1288,11,[0,1,3,2,4,5,7,6,8,9,10,12,11]),(0xc88,11,[1,0,3,2,5,4,7,6,8,10,9,11,12]),(0x1488,11,[1,0,3,2,5,4,7,6,8,10,9,12,11]),(0x1888,5,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1908,2,[8,10,12,1,4,5,6,7,0,9,11,2,3]),(0xe08,12,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1608,12,[0,1,3,2,4,5,6,7,8,9,10,12,11]),(0x1a08,6,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1c08,6,[1,0,3,2,5,4,6,7,8,10,9,11,12]),(0x1a20,4,[5,4,6,7,1,0,2,3,8,10,9,11,12]),(0x1940,2,[4,5,6,7,8,10,1,12,0,9,11,2,3]),(0xe40,12,[4,5,6,7,0,1,2,3,8,9,10,11,12]),(0x1640,12,[4,5,6,7,0,1,2,3,8,9,10,12,11]),(0x1a40,6,[4,5,6,7,0,1,2,3,8,9,10,11,12]),(0x1c40,6,[5,4,6,7,1,0,2,3,8,10,9,11,12]),(0x1980,2,[4,5,6,7,8,10,12,1,0,9,11,2,3]),(0xe80,12,[4,5,6,7,0,1,3,2,8,9,10,11,12]),(0x1680,12,[4,5,6,7,0,1,3,2,8,9,10,12,11]),(0x1a80,6,[4,5,6,7,0,1,3,2,8,9,10,11,12]),(0x1c80,6,[5,4,6,7,1,0,3,2,8,10,9,11,12])]
  | 3 => [(0x1444,5,[2,0,1,3,6,4,5,7,11,12,8,9,10]),(0x1844,5,[2,0,1,3,6,4,5,7,11,12,9,8,10]),(0x1484,5,[2,0,1,3,6,4,7,5,11,12,8,9,10]),(0x1884,5,[2,0,1,3,6,4,7,5,11,12,9,8,10]),(0x1504,5,[0,4,8,9,2,6,11,12,1,3,5,7,10]),(0x1904,5,[0,4,8,9,2,6,11,12,1,3,7,5,10]),(0x1604,5,[0,4,8,9,2,6,11,12,3,1,5,7,10]),(0x1a04,5,[0,4,8,9,2,6,11,12,3,1,7,5,10]),(0x1448,5,[2,0,3,1,6,4,5,7,11,12,8,9,10]),(0x1848,5,[2,0,3,1,6,4,5,7,11,12,9,8,10]),(0x1488,5,[2,0,3,1,6,4,7,5,11,12,8,9,10]),(0x1888,5,[2,0,3,1,6,4,7,5,11,12,9,8,10]),(0x1508,5,[0,4,9,8,2,6,11,12,1,3,5,7,10]),(0x1908,5,[0,4,9,8,2,6,11,12,1,3,7,5,10]),(0x1608,5,[0,4,9,8,2,6,11,12,3,1,5,7,10]),(0x1a08,5,[0,4,9,8,2,6,11,12,3,1,7,5,10]),(0x1540,5,[2,6,11,12,0,4,8,9,1,3,5,7,10]),(0x1940,5,[2,6,11,12,0,4,8,9,1,3,7,5,10]),(0x1640,5,[2,6,11,12,0,4,8,9,3,1,5,7,10]),(0x1a40,5,[2,6,11,12,0,4,8,9,3,1,7,5,10]),(0x1580,5,[2,6,11,12,0,4,9,8,1,3,5,7,10]),(0x1980,5,[2,6,11,12,0,4,9,8,1,3,7,5,10]),(0x1680,5,[2,6,11,12,0,4,9,8,3,1,5,7,10]),(0x1a80,5,[2,6,11,12,0,4,9,8,3,1,7,5,10])]
  | 4 => [(0x1604,7,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1a04,7,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1608,7,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1a08,7,[0,1,3,2,4,5,6,7,8,9,11,10,12]),(0x1620,6,[4,5,6,7,9,2,11,12,8,0,1,10,3]),(0x1a20,6,[4,5,6,7,9,2,11,12,8,0,10,1,3]),(0x1640,6,[4,5,6,7,9,11,2,12,8,0,1,10,3]),(0x1a40,6,[4,5,6,7,9,11,2,12,8,0,10,1,3]),(0x1680,6,[4,5,6,7,9,11,12,2,8,0,1,10,3]),(0x1a80,6,[4,5,6,7,9,11,12,2,8,0,10,1,3])]
  | 5 => []
  | _ => []

end E19N45Classify

namespace E19N45Classify
open Finset E19CertN45 E19K6Bridge
open scoped Classical

def checkN45Rem4 : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b => if b <= a then true else
      (List.range 13).all fun c => if c <= b then true else
        (List.range 13).all fun d => if d <= c then true else
          let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
          let ok := ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun b4 =>
            let x := m &&& b4
            (x &&& (x - 1)) == 0) && ((m &&& (0x000f ||| 0x00f0)) != 0)
          if ok then n45RemMasks.contains m else true
set_option maxHeartbeats 2000000 in
lemma checkN45Rem4_ok : checkN45Rem4 = true := by decide
def checkN45B3Table : Bool :=
  n45B3Table.all fun (m3, o3, p) =>
    isPerm13 p &&
    (o3 < n45B3Reps.length) &&
    ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun bm => ([0x000f, 0x00f0, 0x0311] : List Nat).contains (permApplyMask p bm)) &&
    (permApplyMask p m3 == n45B3Reps.getD o3 0) &&
    (permApplyMask p 0x0011 == 0x0011) &&
    (permApplyMask p 0x0300 == 0x0300) &&
    (permApplyMask p 0x1c00 == 0x1c00)
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checkN45B3Table_ok : checkN45B3Table = true := by decide
def checkN45B3Complete : Bool :=
  n45RemMasks.all fun m => n45B3Table.any fun e => e.1 == m
set_option maxRecDepth 4096 in
lemma checkN45B3Complete_ok : checkN45B3Complete = true := by decide
set_option maxRecDepth 4096 in
lemma n45B3Idx_table_ok : n45B3Table.all (fun e => n45B3Idx e.1 == e.2.1) = true := by decide
def hasThreeDisj5 (xs : List Nat) : Bool :=
  (List.range 5).any fun i =>
    (List.range 5).any fun j =>
      if j <= i then false else
      (List.range 5).any fun k =>
        if k <= j then false else
        let a := xs.getD i 0; let b := xs.getD j 0; let c := xs.getD k 0
        (a &&& b) == 0 && (a &&& c) == 0 && (b &&& c) == 0
def checkN45B4Table : Bool :=
  (List.range n45B3Reps.length).all fun o3 =>
    let r3 := n45B3Reps.getD o3 0
    (n45B4ByO3 o3).all fun (m4, cid, p) =>
      isPerm13 p &&
      (cid < 17) &&
      (let tgt := n45TargetMasks cid
       ([0x000f, 0x00f0, 0x0311, r3, m4] : List Nat).all fun bm => tgt.contains (permApplyMask p bm))
set_option maxHeartbeats 4000000 in
lemma checkN45B4Table_ok : checkN45B4Table = true := by decide
def checkN45B4Complete : Bool :=
  (List.range n45B3Reps.length).all fun o3 =>
    let r3 := n45B3Reps.getD o3 0
    let tbl := n45B4ByO3 o3
    n45RemMasks.all fun m4 =>
      let x := m4 &&& r3
      if m4 == r3 || (x &&& (x - 1)) != 0 || n45B3Idx m4 < o3 then true
      else if hasThreeDisj5 [0x000f, 0x00f0, 0x0311, r3, m4] then true
      else tbl.any fun e => e.1 == m4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkN45B4Complete_ok : checkN45B4Complete = true := by decide

lemma blkMask_inter (a b : Block13) : blkMask (a ∩ b) = blkMask a &&& blkMask b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, blkMask_testBit, blkMask_testBit, blkMask_testBit]
  by_cases hk : k < 13 <;> simp [hk]
lemma pop13_blkMask (b : Block13) : pop13 (blkMask b) = b.card := by
  have hsum : b.card = ∑ k ∈ Finset.range 13, if h : k < 13 then (if (⟨k, h⟩ : Fin 13) ∈ b then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < 13 then (if (⟨k, h⟩ : Fin 13) ∈ b then 1 else 0) else 0) 13]
    have h1 : b.card = ∑ v : Fin 13, if v ∈ b then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp
    rw [h1]; refine Finset.sum_congr rfl fun v _ => by simp [v.2]
  have hbit : ∀ k (hk : k < 13), (if (blkMask b).testBit k = true then 1 else 0) = if (⟨k, hk⟩ : Fin 13) ∈ b then 1 else 0 := by
    intro k hk; rw [blkMask_testBit]; simp [hk]
  rw [hsum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pop13,
      show (0 : Nat) < 13 by decide, show (1 : Nat) < 13 by decide, show (2 : Nat) < 13 by decide,
      show (3 : Nat) < 13 by decide, show (4 : Nat) < 13 by decide, show (5 : Nat) < 13 by decide,
      show (6 : Nat) < 13 by decide, show (7 : Nat) < 13 by decide, show (8 : Nat) < 13 by decide,
      show (9 : Nat) < 13 by decide, show (10 : Nat) < 13 by decide, show (11 : Nat) < 13 by decide,
      show (12 : Nat) < 13 by decide, ↓reduceDIte]
  rw [hbit 0 (by decide), hbit 1 (by decide), hbit 2 (by decide), hbit 3 (by decide),
      hbit 4 (by decide), hbit 5 (by decide), hbit 6 (by decide), hbit 7 (by decide),
      hbit 8 (by decide), hbit 9 (by decide), hbit 10 (by decide), hbit 11 (by decide),
      hbit 12 (by decide)]
  omega
lemma mapBlk_mul_eq (σ τ : Equiv.Perm (Fin 13)) (b : Block13) :
    mapBlk (σ * τ) b = mapBlk σ (mapBlk τ b) := by
  ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨τ u, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, h⟩⟩

lemma n45B3Idx_eq_of_mem {m o3 : Nat} {p : List Nat} (hmem : (m, o3, p) ∈ n45B3Table) :
    n45B3Idx m = o3 :=
  beq_iff_eq.mp (List.all_eq_true.mp n45B3Idx_table_ok (m, o3, p) hmem)
lemma n45B3Idx_mapBlk_eq {p : List Nat} (hp : isPerm13 p = true)
    (h04 : permApplyMask p 0x0011 = 0x0011)
    (h89 : permApplyMask p 0x0300 = 0x0300)
    (h10 : permApplyMask p 0x1c00 = 0x1c00)
    (b : Block13) :
    n45B3Idx (blkMask (mapBlk (permOfList p hp) b)) = n45B3Idx (blkMask b) := by
  let σ := permOfList p hp
  have hfix : ∀ (S : Block13) (sm : Nat), blkMask S = sm → permApplyMask p sm = sm →
      pop13 (blkMask (mapBlk σ b) &&& sm) = pop13 (blkMask b &&& sm) := by
    intro S sm hSm hpS
    have hS_eq : mapBlk σ S = S := blkMask_inj (by rw [blkMask_mapBlk_permOfList, hSm]; exact hpS)
    rw [← hSm, ← blkMask_inter, ← blkMask_inter, pop13_blkMask, pop13_blkMask]
    conv_lhs => rw [← hS_eq]
    rw [mapBlk_inter, mapBlk_card]
  unfold n45B3Idx
  rw [hfix {0, 4} 0x0011 (by decide) h04,
      hfix {8, 9} 0x0300 (by decide) h89,
      hfix {10, 11, 12} 0x1c00 (by decide) h10]

lemma blk4_mask_sorted (b : Block13) (hc4 : b.card = 4) :
    ∃ a b' c d : Fin 13, a.1 < b'.1 ∧ b'.1 < c.1 ∧ c.1 < d.1 ∧
      blkMask b = (1 <<< a.1) ||| (1 <<< b'.1) ||| (1 <<< c.1) ||| (1 <<< d.1) := by
  let l := b.sort (· ≤ ·)
  have hlen : l.length = 4 := by rw [Finset.length_sort, hc4]
  have hle_pw : l.Pairwise (· ≤ ·) := b.pairwise_sort (· ≤ ·)
  have hnodup : l.Nodup := b.sort_nodup (· ≤ ·)
  have hsorted : l.Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem] at hle_pw ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hle_pw i j hi hj hij) (fun h => by
      have := (List.Nodup.getElem_inj_iff hnodup).mp h; omega)
  let a := l[0]'(by omega); let b' := l[1]'(by omega); let c := l[2]'(by omega); let d := l[3]'(by omega)
  have hab : a.1 < b'.1 := List.pairwise_iff_getElem.mp hsorted 0 1 (by omega) (by omega) (by omega)
  have hbc : b'.1 < c.1 := List.pairwise_iff_getElem.mp hsorted 1 2 (by omega) (by omega) (by omega)
  have hcd : c.1 < d.1 := List.pairwise_iff_getElem.mp hsorted 2 3 (by omega) (by omega) (by omega)
  have hmem_iff : ∀ v : Fin 13, v ∈ b ↔ v = a ∨ v = b' ∨ v = c ∨ v = d := by
    intro v; rw [← Finset.mem_sort (· ≤ ·)]
    have hl_eq : l = [a, b', c, d] := by
      match h : l with
      | [x0, x1, x2, x3] => simp [a, b', c, d, h]
      | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
          simp only [List.length_cons, List.length_nil] at hlen; omega
    change v ∈ l ↔ _; rw [hl_eq]; simp
  refine ⟨a, b', c, d, hab, hbc, hcd, ?_⟩
  apply Nat.eq_of_testBit_eq; intro k
  rw [blkMask_testBit, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
      shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow, shiftLeft_one_eq_two_pow,
      Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow]
  by_cases hka : a.1 = k
  · subst hka; simp [a.2, hmem_iff]
  · by_cases hkb : b'.1 = k
    · subst hkb; simp [b'.2, hmem_iff]
    · by_cases hkc : c.1 = k
      · subst hkc; simp [c.2, hmem_iff]
      · by_cases hkd : d.1 = k
        · subst hkd; simp [d.2, hmem_iff]
        · simp only [hka, hkb, hkc, hkd, decide_false, Bool.or_false]
          by_cases hk13 : k < 13
          · simp only [hk13, exists_true_left, decide_eq_false_iff_not, hmem_iff]
            rintro (h | h | h | h)
            · exact hka (congrArg Fin.val h).symm
            · exact hkb (congrArg Fin.val h).symm
            · exact hkc (congrArg Fin.val h).symm
            · exact hkd (congrArg Fin.val h).symm
          · simp [hk13]

lemma n45_rem_complete_blk (b : Block13) (hc4 : b.card = 4)
    (hinter : ∀ bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat),
      ((blkMask b &&& bm) &&& ((blkMask b &&& bm) - 1)) = 0)
    (hhit01 : (blkMask b &&& (0x000f ||| 0x00f0)) ≠ 0) :
    blkMask b ∈ n45RemMasks := by
  obtain ⟨a, b', c, d, hab, hbc, hcd, hmask⟩ := blk4_mask_sorted b hc4
  have hchk := checkN45Rem4_ok; unfold checkN45Rem4 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have h1 := hchk a.1 a.2 b'.1 b'.2; rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c.1 c.2; rw [if_neg (by omega)] at h2
  simp only [List.all_eq_true, List.mem_range] at h2
  have h3 := h2 d.1 d.2; rw [if_neg (by omega)] at h3
  have hok_true : ((([0x000f, 0x00f0, 0x0311] : List Nat).all fun b4 =>
      (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& b4) &&&
        (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& b4) - 1)) == 0) &&
      (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& (0x000f ||| 0x00f0)) != 0)) = true := by
    rw [← hmask, Bool.and_eq_true, List.all_eq_true, bne_iff_ne]
    exact ⟨fun bm hbm => beq_iff_eq.mpr (hinter bm hbm), hhit01⟩
  rw [if_pos hok_true, List.contains_iff_mem, ← hmask] at h3; exact h3

lemma exists_perm_of_disj4 {A0 A1 R : Block13}
    (hD01 : Disjoint A0 A1) (hD0R : Disjoint A0 R) (hD1R : Disjoint A1 R)
    (hc0 : A0.card = 4) (hc1 : A1.card = 4) (hcR : R.card = 5) :
    ∃ σ : Equiv.Perm (Fin 13),
      mapBlk σ A0 = {0, 1, 2, 3} ∧ mapBlk σ A1 = {4, 5, 6, 7} ∧ mapBlk σ R = {8, 9, 10, 11, 12} := by
  have e0 : A0 ≃ Fin 4 := A0.equivFinOfCardEq hc0
  have e1 : A1 ≃ Fin 4 := A1.equivFinOfCardEq hc1
  have eR : R ≃ Fin 5 := R.equivFinOfCardEq hcR
  have hcov : ∀ v : Fin 13, v ∈ A0 ∨ v ∈ A1 ∨ v ∈ R := by
    have hunion : (A0 ∪ A1 ∪ R).card = 13 := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD0R, hD1R⟩),
          Finset.card_union_of_disjoint hD01, hc0, hc1, hcR]
    have heq : A0 ∪ A1 ∪ R = Finset.univ := Finset.eq_univ_of_card _ (by rw [hunion]; decide)
    intro v; have : v ∈ A0 ∪ A1 ∪ R := heq ▸ mem_univ v
    simp only [mem_union] at this; tauto
  let f : Fin 13 → Fin 13 := fun v =>
    if h0 : v ∈ A0 then ⟨(e0 ⟨v, h0⟩).1, by omega⟩
    else if h1 : v ∈ A1 then ⟨4 + (e1 ⟨v, h1⟩).1, by omega⟩
    else if hR : v ∈ R then ⟨8 + (eR ⟨v, hR⟩).1, by omega⟩
    else 0
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_cases hu0 : u ∈ A0 <;> by_cases hv0 : v ∈ A0
    · simp only [f, dif_pos hu0, dif_pos hv0, Fin.mk.injEq] at huv
      exact congrArg Subtype.val (e0.injective (Fin.ext huv))
    · exfalso; simp only [f, dif_pos hu0, dif_neg hv0] at huv
      split_ifs at huv with hv1 hvR
      · have := congrArg Fin.val huv; dsimp only at this; omega
      · have := congrArg Fin.val huv; dsimp only at this; omega
      · rcases hcov v with h | h | h <;> contradiction
    · exfalso; simp only [f, dif_neg hu0, dif_pos hv0] at huv
      split_ifs at huv with hu1 huR
      · have := congrArg Fin.val huv; dsimp only at this; omega
      · have := congrArg Fin.val huv; dsimp only at this; omega
      · rcases hcov u with h | h | h <;> contradiction
    · by_cases hu1 : u ∈ A1 <;> by_cases hv1 : v ∈ A1
      · simp only [f, dif_neg hu0, dif_neg hv0, dif_pos hu1, dif_pos hv1, Fin.mk.injEq] at huv
        exact congrArg Subtype.val (e1.injective (Fin.ext (Nat.add_left_cancel huv)))
      · exfalso; simp only [f, dif_neg hu0, dif_neg hv0, dif_pos hu1, dif_neg hv1] at huv
        split_ifs at huv with hvR
        · have := congrArg Fin.val huv; dsimp only at this; omega
        · rcases hcov v with h | h | h <;> contradiction
      · exfalso; simp only [f, dif_neg hu0, dif_neg hv0, dif_neg hu1, dif_pos hv1] at huv
        split_ifs at huv with huR
        · have := congrArg Fin.val huv; dsimp only at this; omega
        · rcases hcov u with h | h | h <;> contradiction
      · have huR : u ∈ R := by rcases hcov u with h | h | h <;> [exact absurd h hu0; exact absurd h hu1; exact h]
        have hvR : v ∈ R := by rcases hcov v with h | h | h <;> [exact absurd h hv0; exact absurd h hv1; exact h]
        simp only [f, dif_neg hu0, dif_neg hv0, dif_neg hu1, dif_neg hv1, dif_pos huR, dif_pos hvR, Fin.mk.injEq] at huv
        exact congrArg Subtype.val (eR.injective (Fin.ext (Nat.add_left_cancel huv)))
  let σ : Equiv.Perm (Fin 13) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_, ?_, ?_⟩
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card, hc0]; decide)
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    have hlt : (σ v).1 < 4 := by simp [σ, f, dif_pos hv]
    have hsub : ∀ u : Fin 13, u.1 < 4 → u ∈ ({0, 1, 2, 3} : Block13) := by decide
    exact hsub (σ v) hlt
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card, hc1]; decide)
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    have hv0 : v ∉ A0 := Finset.disjoint_right.mp hD01 hv
    have h47 : 4 ≤ (σ v).1 ∧ (σ v).1 < 8 := by simp [σ, f, dif_neg hv0, dif_pos hv]; omega
    have hsub : ∀ u : Fin 13, 4 ≤ u.1 → u.1 < 8 → u ∈ ({4, 5, 6, 7} : Block13) := by decide
    exact hsub (σ v) h47.1 h47.2
  · refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card, hcR]; decide)
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    have hv0 : v ∉ A0 := Finset.disjoint_right.mp hD0R hv
    have hv1 : v ∉ A1 := Finset.disjoint_right.mp hD1R hv
    have h812 : 8 ≤ (σ v).1 ∧ (σ v).1 < 13 := by simp [σ, f, dif_neg hv0, dif_neg hv1, dif_pos hv]; omega
    have hsub : ∀ u : Fin 13, 8 ≤ u.1 → u.1 < 13 → u ∈ ({8, 9, 10, 11, 12} : Block13) := by decide
    exact hsub (σ v) h812.1 h812.2

set_option maxHeartbeats 400000 in
lemma n45_classify_disj {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hdisj : ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b) :
    ∃ (σ : Equiv.Perm (Fin 13)) (cid : Nat), cid < 17 ∧
      ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid := by
  obtain ⟨A0, hA0L, A1, hA1L, hcA0, hcA1, hDA01⟩ := hdisj
  let R := Finset.univ \ (A0 ∪ A1)
  have hcU01 : (A0 ∪ A1).card = 8 := by rw [Finset.card_union_of_disjoint hDA01, hcA0, hcA1]
  have hcR : R.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcU01]
  have hD0R : Disjoint A0 R := Finset.disjoint_left.mpr fun x hx hR => (mem_sdiff.mp hR).2 (mem_union_left _ hx)
  have hD1R : Disjoint A1 R := Finset.disjoint_left.mpr fun x hx hR => (mem_sdiff.mp hR).2 (mem_union_right _ hx)
  obtain ⟨σ1, hσ1_0, hσ1_1, _⟩ := exists_perm_of_disj4 hDA01 hD0R hD1R hcA0 hcA1 hcR
  let L1 := mapFam σ1 L
  let L14 := L1.filter fun b => b.card = 4
  have hL14_card : L14.card = 5 := by
    dsimp only [L14, L1]; rw [mapFam_filter_card σ1 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ1), hn4]
  have hB0_14 : ({0, 1, 2, 3} : Block13) ∈ L14 := mem_filter.mpr ⟨mem_image.mpr ⟨A0, hA0L, hσ1_0⟩, by decide⟩
  have hB1_14 : ({4, 5, 6, 7} : Block13) ∈ L14 := mem_filter.mpr ⟨mem_image.mpr ⟨A1, hA1L, hσ1_1⟩, by decide⟩
  have hL1_lin : ∀ a ∈ L1, ∀ b ∈ L1, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  let rem4 := L14 \ {{0, 1, 2, 3}, {4, 5, 6, 7}}
  have hsub01 : ({{0, 1, 2, 3}, {4, 5, 6, 7}} : Finset Block13) ⊆ L14 := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrem4_c : rem4.card = 3 := by
    rw [Finset.card_sdiff_of_subset hsub01, hL14_card]; decide
  have hB2_ex : ∃ B2 ∈ rem4, (B2 ∩ {0, 1, 2, 3}).Nonempty ∧ (B2 ∩ {4, 5, 6, 7}).Nonempty := by
    by_contra hnone
    push Not at hnone
    let R5 : Block13 := {8, 9, 10, 11, 12}
    have hcov13 : ∀ v : Fin 13, v ∈ ({0, 1, 2, 3} : Block13) ∨ v ∈ ({4, 5, 6, 7} : Block13) ∨ v ∈ R5 := by
      intro v; fin_cases v <;> decide
    have h3inR : ∀ b ∈ rem4, 3 ≤ (b ∩ R5).card := by
      intro b hb
      have hb14 := (mem_sdiff.mp hb).1; have hbnot := (mem_sdiff.mp hb).2
      have hbL := (mem_filter.mp hb14).1; have hbc4 := (mem_filter.mp hb14).2
      have hne0 : b ≠ {0, 1, 2, 3} := fun h => hbnot (h ▸ mem_insert_self _ _)
      have hne1 : b ≠ {4, 5, 6, 7} := fun h => hbnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hle0 : (b ∩ {0, 1, 2, 3}).card ≤ 1 := hL1_lin b hbL {0, 1, 2, 3} (mem_filter.mp hB0_14).1 hne0
      have hle1 : (b ∩ {4, 5, 6, 7}).card ≤ 1 := hL1_lin b hbL {4, 5, 6, 7} (mem_filter.mp hB1_14).1 hne1
      have h01 : (b ∩ {0, 1, 2, 3}).card + (b ∩ {4, 5, 6, 7}).card ≤ 1 := by
        by_cases h0 : (b ∩ {0, 1, 2, 3}).Nonempty
        · have h1 := hnone b hb h0; rw [h1, Finset.card_empty]; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at h0; rw [h0, Finset.card_empty]; omega
      have hsub : b ⊆ (b ∩ {0, 1, 2, 3}) ∪ (b ∩ {4, 5, 6, 7}) ∪ (b ∩ R5) := by
        intro v hv; rcases hcov13 v with h | h | h
        · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hv, h⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hv, h⟩))
        · exact mem_union_right _ (mem_inter.mpr ⟨hv, h⟩)
      have hc := Finset.card_le_card hsub
      have hu1 := Finset.card_union_le ((b ∩ {0, 1, 2, 3}) ∪ (b ∩ {4, 5, 6, 7})) (b ∩ R5)
      have hu2 := Finset.card_union_le (b ∩ {0, 1, 2, 3}) (b ∩ {4, 5, 6, 7})
      omega
    obtain ⟨X, Y, Z, hXY, hXZ, hYZ, hrem_eq⟩ := Finset.card_eq_three.mp hrem4_c
    have hX : X ∈ rem4 := hrem_eq ▸ mem_insert_self _ _
    have hY : Y ∈ rem4 := hrem_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
    have hZ : Z ∈ rem4 := hrem_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
    let SX := X ∩ R5; let SY := Y ∩ R5; let SZ := Z ∩ R5
    have hSX : 3 ≤ SX.card := h3inR X hX
    have hSY : 3 ≤ SY.card := h3inR Y hY
    have hSZ : 3 ≤ SZ.card := h3inR Z hZ
    have hXY1 : (SX ∩ SY).card ≤ 1 := le_trans (Finset.card_le_card fun v hv =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩)
      (hL1_lin X (mem_filter.mp (mem_sdiff.mp hX).1).1 Y (mem_filter.mp (mem_sdiff.mp hY).1).1 hXY)
    have hXZ1 : (SZ ∩ SX).card ≤ 1 := le_trans (Finset.card_le_card fun v hv =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩)
      (hL1_lin Z (mem_filter.mp (mem_sdiff.mp hZ).1).1 X (mem_filter.mp (mem_sdiff.mp hX).1).1 hXZ.symm)
    have hYZ1 : (SZ ∩ SY).card ≤ 1 := le_trans (Finset.card_le_card fun v hv =>
      mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hv).1).1, (mem_inter.mp (mem_inter.mp hv).2).1⟩)
      (hL1_lin Z (mem_filter.mp (mem_sdiff.mp hZ).1).1 Y (mem_filter.mp (mem_sdiff.mp hY).1).1 hYZ.symm)
    have hu_sub : SX ∪ SY ⊆ R5 := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
    have hu_ge5 : 5 ≤ (SX ∪ SY).card := by
      have := Finset.card_union_add_card_inter SX SY; omega
    have hu_eq : SX ∪ SY = R5 := Finset.eq_of_subset_of_card_le hu_sub (by rw [show R5.card = 5 by decide]; exact hu_ge5)
    have hZ_sub : SZ ⊆ (SZ ∩ SX) ∪ (SZ ∩ SY) := by
      intro v hv
      have hvR : v ∈ SX ∪ SY := hu_eq.symm ▸ (mem_inter.mp hv).2
      rcases mem_union.mp hvR with h | h
      · exact mem_union_left _ (mem_inter.mpr ⟨hv, h⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, h⟩)
    have hZ_le := le_trans (Finset.card_le_card hZ_sub) (Finset.card_union_le _ _)
    omega
  obtain ⟨B2, hB2_rem, ⟨x0, hx0⟩, ⟨x4, hx4⟩⟩ := hB2_ex
  have hB2_14 := (mem_sdiff.mp hB2_rem).1; have hB2_not := (mem_sdiff.mp hB2_rem).2
  have hB2_L := (mem_filter.mp hB2_14).1; have hB2_c4 := (mem_filter.mp hB2_14).2
  have hx0_B2 : x0 ∈ B2 := (mem_inter.mp hx0).1
  have hx0_03 : x0 ∈ ({0, 1, 2, 3} : Block13) := (mem_inter.mp hx0).2
  have hx4_B2 : x4 ∈ B2 := (mem_inter.mp hx4).1
  have hx4_47 : x4 ∈ ({4, 5, 6, 7} : Block13) := (mem_inter.mp hx4).2
  have hx0_v : x0.1 < 4 := by simp only [mem_insert, mem_singleton] at hx0_03; rcases hx0_03 with rfl | rfl | rfl | rfl <;> decide
  have hx4_v : 4 ≤ x4.1 ∧ x4.1 < 8 := by simp only [mem_insert, mem_singleton] at hx4_47; rcases hx4_47 with rfl | rfl | rfl | rfl <;> decide
  have hx04 : x0 ≠ x4 := fun h => by subst h; omega
  have hsub04 : ({x0, x4} : Block13) ⊆ B2 := by
    intro v hv; rcases mem_insert.mp hv with rfl | hv'; exact hx0_B2; rw [mem_singleton.mp hv']; exact hx4_B2
  have hc_rem2 : (B2 \ {x0, x4}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub04, hB2_c4, Finset.card_pair hx04]
  obtain ⟨x8, x9, hx89, hrem2_eq⟩ := Finset.card_eq_two.mp hc_rem2
  have hx8_in : x8 ∈ B2 \ {x0, x4} := hrem2_eq ▸ mem_insert_self _ _
  have hx9_in : x9 ∈ B2 \ {x0, x4} := hrem2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hge8_of_rem : ∀ v ∈ B2 \ {x0, x4}, 8 ≤ v.1 := by
    intro v hv
    have hvB2 := (mem_sdiff.mp hv).1; have hvnot := (mem_sdiff.mp hv).2
    have hvne0 : v ≠ x0 := fun h => hvnot (h ▸ mem_insert_self _ _)
    have hvne4 : v ≠ x4 := fun h => hvnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
    by_contra hlt8
    have hcase : v ∈ ({0, 1, 2, 3} : Block13) ∨ v ∈ ({4, 5, 6, 7} : Block13) := by
      have hall : ∀ u : Fin 13, u.1 < 8 → u ∈ ({0, 1, 2, 3} : Block13) ∨ u ∈ ({4, 5, 6, 7} : Block13) := by decide
      exact hall v (by omega)
    rcases hcase with hv0 | hv4
    · have hle := hL1_lin B2 hB2_L {0, 1, 2, 3} (mem_filter.mp hB0_14).1 (fun h => hB2_not (h ▸ mem_insert_self _ _))
      exact hvne0 (Finset.card_le_one.mp hle v (mem_inter.mpr ⟨hvB2, hv0⟩) x0 hx0)
    · have hle := hL1_lin B2 hB2_L {4, 5, 6, 7} (mem_filter.mp hB1_14).1 (fun h => hB2_not (h ▸ mem_insert_of_mem (mem_singleton_self _)))
      exact hvne4 (Finset.card_le_one.mp hle v (mem_inter.mpr ⟨hvB2, hv4⟩) x4 hx4)
  have hx8_v : 8 ≤ x8.1 := hge8_of_rem x8 hx8_in
  have hx9_v : 8 ≤ x9.1 := hge8_of_rem x9 hx9_in
  let y9 : Fin 13 := Equiv.swap x8 8 x9
  have hy9_ne8 : y9 ≠ 8 := by
    intro h; have := (Equiv.swap x8 8).injective (h.trans (Equiv.swap_apply_left x8 8).symm); exact hx89 this.symm
  have hy9_v : 8 ≤ y9.1 := by
    by_cases h98 : x9 = 8
    · subst h98; simp [y9, Equiv.swap_apply_right, hx8_v]
    · simp only [y9, Equiv.swap_apply_of_ne_of_ne hx89.symm h98]; exact hx9_v
  let σ2 : Equiv.Perm (Fin 13) :=
    Equiv.swap x0 0 * Equiv.swap x4 4 * Equiv.swap y9 9 * Equiv.swap x8 8
  have hsw_fix : ∀ (u w z : Fin 13), z.1 ≠ u.1 → z.1 ≠ w.1 → Equiv.swap u w z = z := fun u w z h1 h2 =>
    Equiv.swap_apply_of_ne_of_ne (fun h => h1 (congrArg Fin.val h)) (fun h => h2 (congrArg Fin.val h))
  have hσ2_B0 : mapBlk σ2 {0, 1, 2, 3} = {0, 1, 2, 3} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card])
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [Equiv.toEmbedding_apply, σ2, Equiv.Perm.mul_apply]
    have hv4 : v.1 < 4 := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
    rw [hsw_fix x8 8 v (by omega) (by omega), hsw_fix y9 9 v (by omega) (by omega),
        hsw_fix x4 4 v (by omega) (by omega)]
    have hlt : (Equiv.swap x0 0 v).1 < 4 := by
      by_cases h1 : v = x0
      · subst h1; rw [Equiv.swap_apply_left]; decide
      · by_cases h2 : v = 0
        · subst h2; rw [Equiv.swap_apply_right]; exact hx0_v
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv4
    have : ∀ u : Fin 13, u.1 < 4 → u ∈ ({0, 1, 2, 3} : Block13) := by decide
    exact this _ hlt
  have hσ2_B1 : mapBlk σ2 {4, 5, 6, 7} = {4, 5, 6, 7} := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card])
    intro w hw; obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
    simp only [Equiv.toEmbedding_apply, σ2, Equiv.Perm.mul_apply]
    have hv47 : 4 ≤ v.1 ∧ v.1 < 8 := by simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl | rfl | rfl <;> decide
    rw [hsw_fix x8 8 v (by omega) (by omega), hsw_fix y9 9 v (by omega) (by omega)]
    have h47 : 4 ≤ (Equiv.swap x4 4 v).1 ∧ (Equiv.swap x4 4 v).1 < 8 := by
      by_cases h1 : v = x4
      · subst h1; rw [Equiv.swap_apply_left]; decide
      · by_cases h2 : v = 4
        · subst h2; rw [Equiv.swap_apply_right]; exact hx4_v
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hv47
    rw [hsw_fix x0 0 _ (by omega) (by omega)]
    have : ∀ u : Fin 13, 4 ≤ u.1 → u.1 < 8 → u ∈ ({4, 5, 6, 7} : Block13) := by decide
    exact this _ h47.1 h47.2
  have hB2_eq_set : B2 = {x0, x4, x8, x9} := by
    ext v; constructor
    · intro hv
      by_cases h2 : v ∈ ({x0, x4} : Block13)
      · simp only [mem_insert, mem_singleton] at h2 ⊢; tauto
      · have : v ∈ B2 \ {x0, x4} := mem_sdiff.mpr ⟨hv, h2⟩
        rw [hrem2_eq] at this; simp only [mem_insert, mem_singleton] at this ⊢; tauto
    · intro hv; simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact hx0_B2
      · exact hx4_B2
      · exact (mem_sdiff.mp hx8_in).1
      · exact (mem_sdiff.mp hx9_in).1
  have hσ2_x0 : σ2 x0 = 0 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x8 8 x0 (by omega) (by omega), hsw_fix y9 9 x0 (by omega) (by omega),
        hsw_fix x4 4 x0 (by omega) (by omega), Equiv.swap_apply_left]
  have hσ2_x4 : σ2 x4 = 4 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    rw [hsw_fix x8 8 x4 (by omega) (by omega), hsw_fix y9 9 x4 (by omega) (by omega),
        Equiv.swap_apply_left, hsw_fix x0 0 4 (by omega) (by omega)]
  have hσ2_x8 : σ2 x8 = 8 := by
    simp only [σ2, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    rw [hsw_fix y9 9 8 (fun h => hy9_ne8 (Fin.ext h).symm) (by decide),
        hsw_fix x4 4 8 (by omega) (by omega), hsw_fix x0 0 8 (by omega) (by omega)]
  have hσ2_x9 : σ2 x9 = 9 := by
    simp only [σ2, Equiv.Perm.mul_apply]
    change Equiv.swap x0 0 (Equiv.swap x4 4 (Equiv.swap y9 9 y9)) = 9
    rw [Equiv.swap_apply_left, hsw_fix x4 4 9 (by omega) (by omega), hsw_fix x0 0 9 (by omega) (by omega)]
  have hσ2_B2 : mapBlk σ2 B2 = {0, 4, 8, 9} := by
    rw [hB2_eq_set]
    ext w; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    exact ⟨fun ⟨v, hv, h⟩ => by rcases hv with rfl | rfl | rfl | rfl; exact Or.inl (h ▸ hσ2_x0); exact Or.inr (Or.inl (h ▸ hσ2_x4)); exact Or.inr (Or.inr (Or.inl (h ▸ hσ2_x8))); exact Or.inr (Or.inr (Or.inr (h ▸ hσ2_x9))),
           fun hw => by rcases hw with rfl | rfl | rfl | rfl; exact ⟨x0, by simp, hσ2_x0⟩; exact ⟨x4, by simp, hσ2_x4⟩; exact ⟨x8, by simp, hσ2_x8⟩; exact ⟨x9, by simp, hσ2_x9⟩⟩
  let σ12 : Equiv.Perm (Fin 13) := σ2 * σ1
  let L2 := mapFam σ12 L
  let L24 := L2.filter fun b => b.card = 4
  have hL2_eq : L2 = mapFam σ2 L1 := by
    ext y; simp only [L2, L1, mapFam, mem_image]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨mapBlk σ1 x, ⟨x, hx, rfl⟩, (mapBlk_mul_eq σ2 σ1 x).symm.trans h⟩,
           fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, (mapBlk_mul_eq σ2 σ1 x).trans h⟩⟩
  have hL24_eq : L24 = L14.image (mapBlk σ2) := by
    dsimp only [L24, L14]; rw [hL2_eq, mapFam_filter_card σ2 L1 (· = 4)]
  have hL24_card : L24.card = 5 := by
    rw [hL24_eq, Finset.card_image_of_injective _ (mapBlk_inj σ2), hL14_card]
  have h2_0 : ({0, 1, 2, 3} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨{0, 1, 2, 3}, hB0_14, hσ2_B0⟩
  have h2_1 : ({4, 5, 6, 7} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨{4, 5, 6, 7}, hB1_14, hσ2_B1⟩
  have h2_2 : ({0, 4, 8, 9} : Block13) ∈ L24 := hL24_eq ▸ mem_image.mpr ⟨B2, hB2_14, hσ2_B2⟩
  have hL2_lin : ∀ a ∈ L2, ∀ b ∈ L2, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL2_no3 : ¬ ∃ b₁ ∈ L2, ∃ b₂ ∈ L2, ∃ b₃ ∈ L2,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ := by
    rintro ⟨b1, hb1, b2, hb2, b3, hb3, c1, c2, c3, d12, d13, d23⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hb1; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb2; obtain ⟨x3, hx3, rfl⟩ := mem_image.mp hb3
    exact hno3 ⟨x1, hx1, x2, hx2, x3, hx3, by simpa [mapBlk_card] using c1, by simpa [mapBlk_card] using c2,
      by simpa [mapBlk_card] using c3, (mapBlk_disjoint σ12 x1 x2).mp d12,
      (mapBlk_disjoint σ12 x1 x3).mp d13, (mapBlk_disjoint σ12 x2 x3).mp d23⟩
  let base3 : Finset Block13 := {{0, 1, 2, 3}, {4, 5, 6, 7}, {0, 4, 8, 9}}
  have hbase3_sub : base3 ⊆ L24 := by
    intro x hx; simp only [base3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hrem2_c : (L24 \ base3).card = 2 := by
    rw [Finset.card_sdiff_of_subset hbase3_sub, hL24_card]; decide
  obtain ⟨C3, C4, hC34, hrem2_eq'⟩ := Finset.card_eq_two.mp hrem2_c
  have hmin_ex : ∃ B3 B4 : Block13, B3 ≠ B4 ∧ L24 \ base3 = {B3, B4} ∧
      n45B3Idx (blkMask B3) ≤ n45B3Idx (blkMask B4) := by
    by_cases h1 : n45B3Idx (blkMask C3) ≤ n45B3Idx (blkMask C4)
    · exact ⟨C3, C4, hC34, hrem2_eq', h1⟩
    · refine ⟨C4, C3, hC34.symm, ?_, by omega⟩
      rw [hrem2_eq']; ext x; simp [or_comm]
  obtain ⟨B3, B4, h34, hremB_eq, hmin34⟩ := hmin_ex
  have hB3_in : B3 ∈ L24 \ base3 := hremB_eq ▸ mem_insert_self _ _
  have hB4_in : B4 ∈ L24 \ base3 := hremB_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hmem_rem : ∀ b ∈ L24 \ base3, blkMask b ∈ n45RemMasks := by
    intro b hb
    have hb24 := (mem_sdiff.mp hb).1; have hbnot := (mem_sdiff.mp hb).2
    refine n45_rem_complete_blk b (mem_filter.mp hb24).2 ?_ ?_
    · intro bm hbm
      have hX_ex : ∃ X ∈ base3, blkMask X = bm := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
        rcases hbm with rfl | rfl | rfl
        · exact ⟨{0, 1, 2, 3}, by simp [base3], by decide⟩
        · exact ⟨{4, 5, 6, 7}, by simp [base3], by decide⟩
        · exact ⟨{0, 4, 8, 9}, by simp [base3], by decide⟩
      obtain ⟨X, hXb, rfl⟩ := hX_ex
      exact (blkMask_inter_card_le_one_iff b X).mpr
        (hL2_lin b (mem_filter.mp hb24).1 X (mem_filter.mp (hbase3_sub hXb)).1 (fun h => hbnot (h ▸ hXb)))
    · intro h0
      have hd0 : Disjoint b {0, 1, 2, 3} := by
        rw [← blkMask_and_eq_zero_iff, show blkMask ({0, 1, 2, 3} : Block13) = 0x000f by decide]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask b).testBit k <;> cases h0k : (0x000f : Nat).testBit k <;> simp [hbk, h0k] at hk ⊢
      have hd1 : Disjoint b {4, 5, 6, 7} := by
        rw [← blkMask_and_eq_zero_iff, show blkMask ({4, 5, 6, 7} : Block13) = 0x00f0 by decide]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask b).testBit k <;> cases h1k : (0x00f0 : Nat).testBit k <;> simp [hbk, h1k] at hk ⊢
      exact hL2_no3 ⟨{0, 1, 2, 3}, (mem_filter.mp h2_0).1, {4, 5, 6, 7}, (mem_filter.mp h2_1).1, b, (mem_filter.mp hb24).1,
        by decide, by decide, (mem_filter.mp hb24).2, by decide, hd0.symm, hd1.symm⟩
  have hB3_found : ∃ o3 p3, (blkMask B3, o3, p3) ∈ n45B3Table := by
    have hcomp := checkN45B3Complete_ok; unfold checkN45B3Complete at hcomp
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcomp
    obtain ⟨⟨m', o3, p3⟩, hmem, hm'eq⟩ := hcomp (blkMask B3) (hmem_rem B3 hB3_in)
    exact ⟨o3, p3, hm'eq ▸ hmem⟩
  obtain ⟨o3, p3, hp3_mem⟩ := hB3_found
  have ho3_eq : n45B3Idx (blkMask B3) = o3 := n45B3Idx_eq_of_mem hp3_mem
  have hp3_ok := List.all_eq_true.mp checkN45B3Table_ok (blkMask B3, o3, p3) hp3_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hp3_ok
  obtain ⟨⟨⟨⟨⟨⟨hp3_perm, ho3_lt⟩, hp3_fix3⟩, hp3_B3⟩, hp3_04⟩, hp3_89⟩, hp3_10⟩ := hp3_ok
  let σ3 : Equiv.Perm (Fin 13) := permOfList p3 hp3_perm
  have hbase3_surj : ∀ bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat), ∃ X ∈ base3, permApplyMask p3 (blkMask X) = bm := by
    have hinj_m : ∀ a b, permApplyMask p3 a = permApplyMask p3 b →
        a ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) → b ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) → a = b := by
      intro a b hab ha hb
      have getB : ∀ m ∈ ([0x000f, 0x00f0, 0x0311] : List Nat), ∃ X ∈ base3, blkMask X = m := by
        intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨{0, 1, 2, 3}, by simp [base3], by decide⟩
        · exact ⟨{4, 5, 6, 7}, by simp [base3], by decide⟩
        · exact ⟨{0, 4, 8, 9}, by simp [base3], by decide⟩
      obtain ⟨Xa, _, rfl⟩ := getB a ha; obtain ⟨Xb, _, rfl⟩ := getB b hb
      rw [← blkMask_mapBlk_permOfList p3 hp3_perm, ← blkMask_mapBlk_permOfList p3 hp3_perm] at hab
      exact congrArg blkMask (mapBlk_inj σ3 (blkMask_inj hab))
    have hsub_i : (([0x000f, 0x00f0, 0x0311] : List Nat).toFinset.image (permApplyMask p3)) ⊆
        ([0x000f, 0x00f0, 0x0311] : List Nat).toFinset := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact List.mem_toFinset.mpr (hp3_fix3 x (List.mem_toFinset.mp hx))
    have hcard_i : (([0x000f, 0x00f0, 0x0311] : List Nat).toFinset.image (permApplyMask p3)).card =
        ([0x000f, 0x00f0, 0x0311] : List Nat).toFinset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj_m a b hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
    have heq_i := Finset.eq_of_subset_of_card_le hsub_i (le_of_eq hcard_i.symm)
    intro bm hbm
    obtain ⟨x, hx, hpx⟩ := mem_image.mp (heq_i.symm ▸ List.mem_toFinset.mpr hbm)
    have hx' := List.mem_toFinset.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact ⟨{0, 1, 2, 3}, by simp [base3], by simpa [show blkMask ({0, 1, 2, 3} : Block13) = 0x000f by decide] using hpx⟩
    · exact ⟨{4, 5, 6, 7}, by simp [base3], by simpa [show blkMask ({4, 5, 6, 7} : Block13) = 0x00f0 by decide] using hpx⟩
    · exact ⟨{0, 4, 8, 9}, by simp [base3], by simpa [show blkMask ({0, 4, 8, 9} : Block13) = 0x0311 by decide] using hpx⟩
  let B3' := mapBlk σ3 B3; let B4' := mapBlk σ3 B4
  have hB3'_m : blkMask B3' = n45B3Reps.getD o3 0 := by rw [blkMask_mapBlk_permOfList]; exact hp3_B3
  have hm4'_rem : blkMask B4' ∈ n45RemMasks := by
    have hbF := (mem_sdiff.mp hB4_in).1; have hbnot := (mem_sdiff.mp hB4_in).2
    refine n45_rem_complete_blk B4' (by rw [mapBlk_card]; exact (mem_filter.mp hbF).2) ?_ ?_
    · intro bm hbm
      obtain ⟨X, hXb, hXeq⟩ := hbase3_surj bm hbm
      rw [← blkMask_mapBlk_permOfList p3 hp3_perm X] at hXeq; subst hXeq
      refine (blkMask_inter_card_le_one_iff B4' (mapBlk σ3 X)).mpr ?_
      rw [mapBlk_inter, mapBlk_card]
      exact hL2_lin B4 (mem_filter.mp hbF).1 X (mem_filter.mp (hbase3_sub hXb)).1 (fun h => hbnot (h ▸ hXb))
    · intro h0
      obtain ⟨X0, hX0b, hX0eq⟩ := hbase3_surj 0x000f (by simp)
      obtain ⟨X1, hX1b, hX1eq⟩ := hbase3_surj 0x00f0 (by simp)
      rw [← blkMask_mapBlk_permOfList p3 hp3_perm X0] at hX0eq
      rw [← blkMask_mapBlk_permOfList p3 hp3_perm X1] at hX1eq
      have hd0 : Disjoint B4' (mapBlk σ3 X0) := by
        rw [← blkMask_and_eq_zero_iff, hX0eq]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask B4').testBit k <;> cases h0k : (0x000f : Nat).testBit k <;> simp [hbk, h0k] at hk ⊢
      have hd1 : Disjoint B4' (mapBlk σ3 X1) := by
        rw [← blkMask_and_eq_zero_iff, hX1eq]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask B4').testBit k <;> cases h1k : (0x00f0 : Nat).testBit k <;> simp [hbk, h1k] at hk ⊢
      have hd01 : Disjoint (mapBlk σ3 X0) (mapBlk σ3 X1) := by
        rw [← blkMask_and_eq_zero_iff, hX0eq, hX1eq]; decide
      exact hL2_no3 ⟨X0, (mem_filter.mp (hbase3_sub hX0b)).1, X1, (mem_filter.mp (hbase3_sub hX1b)).1, B4, (mem_filter.mp hbF).1,
        (mem_filter.mp (hbase3_sub hX0b)).2, (mem_filter.mp (hbase3_sub hX1b)).2, (mem_filter.mp hbF).2,
        (mapBlk_disjoint σ3 X0 X1).mp hd01, ((mapBlk_disjoint σ3 B4 X0).mp hd0).symm, ((mapBlk_disjoint σ3 B4 X1).mp hd1).symm⟩
  have ho3_le4' : o3 ≤ n45B3Idx (blkMask B4') := by
    rw [n45B3Idx_mapBlk_eq hp3_perm hp3_04 hp3_89 hp3_10 B4, ← ho3_eq]; exact hmin34
  let σ123 := σ3 * σ12
  have hL24_eq5 : L24 = insert B3 (insert B4 base3) := by
    ext x; by_cases hx : x ∈ base3
    · simp [hx, hbase3_sub hx]
    · simp only [mem_insert, hx, or_false]
      exact ⟨fun hx24 => by have : x ∈ L24 \ base3 := mem_sdiff.mpr ⟨hx24, hx⟩; rw [hremB_eq] at this; simpa using this,
             fun h => by rcases h with rfl | rfl; exact (mem_sdiff.mp hB3_in).1; exact (mem_sdiff.mp hB4_in).1⟩
  have hL4_all : ((mapFam σ123 L).filter fun b => b.card = 4).image blkMask =
      ([0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset := by
    have hsub : ((mapFam σ123 L).filter fun b => b.card = 4).image blkMask ⊆
        ([0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset := by
      intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
      have ha24 : mapBlk σ12 a ∈ L24 := mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩
      rw [mapBlk_mul_eq σ3 σ12 a, List.mem_toFinset]
      rw [hL24_eq5] at ha24; simp only [mem_insert] at ha24
      rcases ha24 with h | h | hbase
      · rw [h]; change blkMask B3' ∈ _; rw [hB3'_m]; simp
      · rw [h]; change blkMask B4' ∈ _; simp
      · have hXm : blkMask (mapBlk σ12 a) ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          simp only [base3, mem_insert, mem_singleton] at hbase; rcases hbase with h | h | h <;> rw [h] <;> decide
        have h3m : blkMask (mapBlk σ3 (mapBlk σ12 a)) ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          rw [blkMask_mapBlk_permOfList]; exact hp3_fix3 _ hXm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m ⊢
        rcases h3m with h | h | h <;> simp [h]
    have hcard_l : (((mapFam σ123 L).filter fun b => b.card = 4).image blkMask).card = 5 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h),
          mapFam_filter_card σ123 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ123), hn4]
    have hcard_r : ([0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset.card ≤ 5 :=
      List.toFinset_card_le _
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hB4_found : ∃ cid p4, (blkMask B4', cid, p4) ∈ n45B4ByO3 o3 := by
    have hcomp := checkN45B4Complete_ok; unfold checkN45B4Complete at hcomp
    simp only [List.all_eq_true, List.mem_range] at hcomp
    have h1 := hcomp o3 ho3_lt (blkMask B4') hm4'_rem
    have hne43 : blkMask B4' ≠ n45B3Reps.getD o3 0 := by
      rw [← hB3'_m]; intro h; exact h34 (mapBlk_inj σ3 (blkMask_inj h)).symm
    have hlin43 : ((blkMask B4' &&& n45B3Reps.getD o3 0) &&& ((blkMask B4' &&& n45B3Reps.getD o3 0) - 1)) = 0 := by
      rw [← hB3'_m]; exact (blkMask_inter_card_le_one_iff B4' B3').mpr (by
        rw [mapBlk_inter, mapBlk_card]; exact hL2_lin B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 B3 (mem_filter.mp (mem_sdiff.mp hB3_in).1).1 h34.symm)
    have hno3_blks : hasThreeDisj5 [0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4'] = false := by
      cases h : hasThreeDisj5 [0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4']
      · rfl
      · exfalso
        unfold hasThreeDisj5 at h; simp only [List.any_eq_true, List.mem_range] at h
        obtain ⟨i, hi, j, hj, h2⟩ := h
        by_cases hji : j ≤ i
        · rw [if_pos hji] at h2; simp at h2
        · rw [if_neg hji] at h2; simp only [List.any_eq_true, List.mem_range] at h2
          obtain ⟨k, hk, h3⟩ := h2
          by_cases hkj : k ≤ j
          · rw [if_pos hkj] at h3; simp at h3
          · rw [if_neg hkj] at h3; simp only [Bool.and_eq_true, beq_iff_eq] at h3
            let xs := ([0x000f, 0x00f0, 0x0311, n45B3Reps.getD o3 0, blkMask B4'] : List Nat)
            have getB : ∀ idx < 5, ∃ B ∈ (mapFam σ123 L).filter (fun b => b.card = 4), blkMask B = xs.getD idx 0 := by
              intro idx hidx
              have hmem : xs.getD idx 0 ∈ xs.toFinset := List.mem_toFinset.mpr (by
                rw [list_getD_eq_getElem (show idx < xs.length by simpa [xs] using hidx)]; exact List.getElem_mem _)
              exact mem_image.mp (hL4_all.symm ▸ hmem)
            obtain ⟨X1, hX1, hm1⟩ := getB i hi; obtain ⟨X2, hX2, hm2⟩ := getB j hj; obtain ⟨X3, hX3, hm3⟩ := getB k hk
            obtain ⟨a1, ha1, rfl⟩ := mem_image.mp (mem_filter.mp hX1).1
            obtain ⟨a2, ha2, rfl⟩ := mem_image.mp (mem_filter.mp hX2).1
            obtain ⟨a3, ha3, rfl⟩ := mem_image.mp (mem_filter.mp hX3).1
            exact hno3 ⟨a1, ha1, a2, ha2, a3, ha3,
              by simpa [mapBlk_card] using (mem_filter.mp hX1).2,
              by simpa [mapBlk_card] using (mem_filter.mp hX2).2,
              by simpa [mapBlk_card] using (mem_filter.mp hX3).2,
              (mapBlk_disjoint σ123 a1 a2).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm1, hm2]; exact h3.1.1)),
              (mapBlk_disjoint σ123 a1 a3).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm1, hm3]; exact h3.1.2)),
              (mapBlk_disjoint σ123 a2 a3).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm2, hm3]; exact h3.2))⟩
    rw [if_neg (by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not, not_lt]
      exact ⟨⟨hne43, hlin43⟩, ho3_le4'⟩)] at h1
    rw [hno3_blks, if_neg (by decide)] at h1
    simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨m4', cid, p4⟩, hmem, hm4'⟩ := h1
    exact ⟨cid, p4, hm4' ▸ hmem⟩
  obtain ⟨cid, p4, hp4_mem⟩ := hB4_found
  have hp4_ok_all := List.all_eq_true.mp checkN45B4Table_ok o3 (List.mem_range.mpr ho3_lt)
  have hp4_ok := List.all_eq_true.mp hp4_ok_all (blkMask B4', cid, p4) hp4_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hp4_ok
  obtain ⟨⟨hp4_perm, hcid_lt⟩, hp4_maps⟩ := hp4_ok
  let σ4 : Equiv.Perm (Fin 13) := permOfList p4 hp4_perm
  let σfin : Equiv.Perm (Fin 13) := σ4 * σ123
  refine ⟨σfin, cid, hcid_lt, fun m => ?_⟩
  have hsub_tgt : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask) ⊆ (n45TargetMasks cid).toFinset := by
    intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
    rw [mapBlk_mul_eq σ4 σ123 a, blkMask_mapBlk_permOfList, List.mem_toFinset]
    apply hp4_maps
    exact List.mem_toFinset.mp (hL4_all ▸ mem_image.mpr ⟨mapBlk σ123 a,
      mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, rfl⟩)
  have hcard_tgt : (n45TargetMasks cid).toFinset.card = 5 := by
    have hall : (List.range 17).all (fun c => (n45TargetMasks c).toFinset.card == 5) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid_lt))
  have hcard_img : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask).card = 5 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h),
        mapFam_filter_card σfin L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σfin), hn4]
  have heq_sets := Finset.eq_of_subset_of_card_le hsub_tgt (by omega)
  exact ⟨fun ⟨b, hb, h⟩ => List.mem_toFinset.mp (heq_sets ▸ mem_image.mpr ⟨b, hb, h⟩),
         fun hm => mem_image.mp (heq_sets.symm ▸ List.mem_toFinset.mpr hm)⟩

def maskDeg (ms : List Nat) (v : Nat) : Nat :=
  (ms.filter fun m => m.testBit v).length
def maskW0Count (ms : List Nat) : Nat :=
  ((List.range 13).filter fun v => maskDeg ms v == 0).length
def maskDisjOrd (ms : List Nat) : Nat :=
  ms.foldl (fun acc m1 => acc + (ms.filter fun m2 => m1 != m2 && (m1 &&& m2) == 0).length) 0
def maskHasAll2 (ms : List Nat) : Bool :=
  ms.any fun m => (List.range 13).all fun v => !m.testBit v || 2 ≤ maskDeg ms v
lemma deg4_eq_maskDeg {L : Finset Block13} {ms : List Nat}
    (hnd : ms.Nodup)
    (hm : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ ms)
    (v : Fin 13) :
    (L.filter fun b => b.card = 4 ∧ v ∈ b).card = maskDeg ms v.1 := by
  have heq : (L.filter fun b => b.card = 4 ∧ v ∈ b).image blkMask =
      (ms.filter fun m => m.testBit v.1).toFinset := by
    ext m; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨b, ⟨hbL, hc4, hvb⟩, rfl⟩
      exact ⟨(hm _).mp ⟨b, mem_filter.mpr ⟨hbL, hc4⟩, rfl⟩, by rw [blkMask_testBit]; simp [v.2, hvb]⟩
    · rintro ⟨hm_in, hbit⟩
      obtain ⟨b, hb4, rfl⟩ := (hm m).mpr hm_in
      rw [blkMask_testBit] at hbit; simp only [v.2, exists_true_left, decide_eq_true_eq] at hbit
      exact ⟨b, ⟨(mem_filter.mp hb4).1, (mem_filter.mp hb4).2, hbit⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h), heq,
      List.toFinset_card_of_nodup (hnd.filter _)]
  rfl
lemma w0_card_eq_of_masks {L : Finset Block13} {σ : Equiv.Perm (Fin 13)} {cid : Nat}
    (hcid : cid < 17)
    (hm : ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid) :
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card =
      maskW0Count (n45TargetMasks cid) := by
  have hnd : (n45TargetMasks cid).Nodup := by
    have hall : (List.range 17).all (fun c => (n45TargetMasks c).Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid))
  have hmapW : (Finset.univ.filter fun v : Fin 13 => ((mapFam σ L).filter fun b => b.card = 4 ∧ v ∈ b).card = 0) =
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).map σ.toEmbedding := by
    ext y; obtain ⟨x, rfl⟩ := σ.surjective y
    simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
    have hfc : ((mapFam σ L).filter fun b => b.card = 4 ∧ σ x ∈ b) =
        (L.filter fun b => b.card = 4 ∧ x ∈ b).image (mapBlk σ) := by
      ext z; simp only [mem_filter, mapFam, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩; exact ⟨a, ⟨ha, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩
    rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σ)]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => (σ.injective hzx) ▸ hz⟩
  rw [← Finset.card_map σ.toEmbedding, ← hmapW]
  have himg : (Finset.univ.filter fun v : Fin 13 => ((mapFam σ L).filter fun b => b.card = 4 ∧ v ∈ b).card = 0).image Fin.val =
      ((List.range 13).filter fun v => maskDeg (n45TargetMasks cid) v == 0).toFinset := by
    ext k; simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩; exact ⟨v.2, (deg4_eq_maskDeg hnd hm v).symm.trans hv⟩
    · rintro ⟨hk, h0⟩; exact ⟨⟨k, hk⟩, (deg4_eq_maskDeg hnd hm ⟨k, hk⟩).trans h0, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl
lemma disjOrd_eq_of_masks {L : Finset Block13} {σ : Equiv.Perm (Fin 13)} {cid : Nat}
    (hcid : cid < 17)
    (hm : ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid) :
    (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card =
      maskDisjOrd (n45TargetMasks cid) := by
  have hnd : (n45TargetMasks cid).Nodup := by
    have hall : (List.range 17).all (fun c => (n45TargetMasks c).Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid))
  let L4 := L.filter fun b => b.card = 4
  let M4 := (mapFam σ L).filter fun b => b.card = 4
  have hM4 : M4 = L4.image (mapBlk σ) := mapFam_filter_card σ L (· = 4)
  have hbij : (M4.offDiag.filter fun p => Disjoint p.1 p.2).card =
      (L4.offDiag.filter fun p => Disjoint p.1 p.2).card := by
    let f : Block13 × Block13 → Block13 × Block13 := fun p => (mapBlk σ p.1, mapBlk σ p.2)
    have hfinj : Function.Injective f := fun p q h =>
      Prod.ext (mapBlk_inj σ (congrArg Prod.fst h)) (mapBlk_inj σ (congrArg Prod.snd h))
    have heq : M4.offDiag.filter (fun p => Disjoint p.1 p.2) =
        (L4.offDiag.filter fun p => Disjoint p.1 p.2).image f := by
      ext ⟨x, y⟩; simp only [mem_filter, mem_offDiag, mem_image, Prod.exists, f, Prod.mk.injEq, hM4]
      constructor
      · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hne⟩, hd⟩
        exact ⟨a, b, ⟨⟨ha, hb, fun h => hne (h ▸ rfl)⟩, (mapBlk_disjoint σ a b).mp hd⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha, hb, hne⟩, hd⟩, rfl, rfl⟩
        exact ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, fun h => hne (mapBlk_inj σ h)⟩, (mapBlk_disjoint σ a b).mpr hd⟩
    rw [heq, Finset.card_image_of_injective _ hfinj]
  rw [← hbij]
  have hsum : (M4.offDiag.filter fun p => Disjoint p.1 p.2).card =
      ∑ a ∈ M4, (M4.filter fun b => a ≠ b ∧ Disjoint a b).card := by
    have heq : M4.offDiag.filter (fun p => Disjoint p.1 p.2) =
        (M4 ×ˢ M4).filter (fun p => p.1 ≠ p.2 ∧ Disjoint p.1 p.2) := by
      ext ⟨x, y⟩; simp [mem_offDiag, and_assoc]
    rw [heq, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun a _ => (Finset.card_filter _ _).symm
  rw [hsum]
  have hM4_img : M4.image blkMask = (n45TargetMasks cid).toFinset := by
    ext m; simp only [mem_image, List.mem_toFinset]; exact hm m
  have hterm : ∀ a ∈ M4, (M4.filter fun b => a ≠ b ∧ Disjoint a b).card =
      ((n45TargetMasks cid).filter fun m2 => blkMask a != m2 && (blkMask a &&& m2) == 0).length := by
    intro a ha
    have heq : (M4.filter fun b => a ≠ b ∧ Disjoint a b).image blkMask =
        ((n45TargetMasks cid).filter fun m2 => blkMask a != m2 && (blkMask a &&& m2) == 0).toFinset := by
      ext m; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
      constructor
      · rintro ⟨b, ⟨hb, hne, hd⟩, rfl⟩
        exact ⟨(hm _).mp ⟨b, hb, rfl⟩, fun h => hne (blkMask_inj h), (blkMask_and_eq_zero_iff a b).mpr hd⟩
      · rintro ⟨hm_in, hne, h0⟩
        obtain ⟨b, hb, rfl⟩ := (hm m).mpr hm_in
        exact ⟨b, ⟨hb, fun h => hne (h ▸ rfl), (blkMask_and_eq_zero_iff a b).mp h0⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h), heq,
        List.toFinset_card_of_nodup (hnd.filter _)]
  rw [Finset.sum_congr rfl hterm]
  have hsum_img : ∑ a ∈ M4, ((n45TargetMasks cid).filter fun m2 => blkMask a != m2 && (blkMask a &&& m2) == 0).length =
      ∑ m1 ∈ (n45TargetMasks cid).toFinset, ((n45TargetMasks cid).filter fun m2 => m1 != m2 && (m1 &&& m2) == 0).length := by
    rw [← hM4_img, Finset.sum_image (fun _ _ _ _ h => blkMask_inj h)]
  rw [hsum_img, List.sum_toFinset _ hnd]
  have hfold : ∀ (l : List Nat) (acc : Nat) (f : Nat → Nat),
      l.foldl (fun a x => a + f x) acc = acc + (l.map f).sum := by
    intro l; induction l with
    | nil => intro acc f; simp
    | cons x xs ih => intro acc f; simp [List.foldl, ih, Nat.add_assoc]
  unfold maskDisjOrd
  rw [hfold, Nat.zero_add]

lemma hasAll2_iff_of_masks {L : Finset Block13} {σ : Equiv.Perm (Fin 13)} {cid : Nat}
    (hcid : cid < 17)
    (hm : ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid) :
    (∃ b ∈ L, b.card = 4 ∧ ∀ v ∈ b, 2 ≤ (L.filter fun a => a.card = 4 ∧ v ∈ a).card) ↔
      maskHasAll2 (n45TargetMasks cid) = true := by
  have hnd : (n45TargetMasks cid).Nodup := by
    have hall : (List.range 17).all (fun c => (n45TargetMasks c).Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid))
  have hdeg_map : ∀ v : Fin 13, (L.filter fun a => a.card = 4 ∧ v ∈ a).card =
      ((mapFam σ L).filter fun a => a.card = 4 ∧ σ v ∈ a).card := by
    intro v
    have hfc : ((mapFam σ L).filter fun a => a.card = 4 ∧ σ v ∈ a) =
        (L.filter fun a => a.card = 4 ∧ v ∈ a).image (mapBlk σ) := by
      ext z; simp only [mem_filter, mapFam, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩; exact ⟨a, ⟨ha, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩
    rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σ)]
  unfold maskHasAll2
  simp only [List.any_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨b, hbL, hbc4, h2⟩
    refine ⟨blkMask (mapBlk σ b), (hm _).mp ⟨mapBlk σ b, mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, rfl⟩, ?_⟩
    intro k hk
    by_cases hbit : (blkMask (mapBlk σ b)).testBit k = true
    · right
      rw [blkMask_testBit] at hbit; simp only [hk, exists_true_left, decide_eq_true_eq] at hbit
      obtain ⟨u, hub, hu⟩ := mem_map.mp hbit
      have hdeg := h2 u hub
      rw [hdeg_map u] at hdeg
      have hu' : σ u = ⟨k, hk⟩ := hu
      rw [hu', deg4_eq_maskDeg hnd hm ⟨k, hk⟩] at hdeg
      exact hdeg
    · left; exact Bool.eq_false_iff.mpr hbit
  · rintro ⟨m, hm_in, hall⟩
    obtain ⟨b', hb'4, rfl⟩ := (hm m).mpr hm_in
    obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4
    obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
    refine ⟨b, hbL, by simpa [mapBlk_card] using hb'c4, fun v hv => ?_⟩
    have hbit : (blkMask (mapBlk σ b)).testBit (σ v).1 = true := by
      rw [blkMask_testBit]; simp [(σ v).2]; exact mem_map.mpr ⟨v, hv, rfl⟩
    rcases hall (σ v).1 (σ v).2 with hf | hge
    · rw [hf] at hbit; exact absurd hbit (by decide)
    · rw [hdeg_map v, deg4_eq_maskDeg hnd hm (σ v)]; exact hge

lemma disj_of_D4_ne_zero {L : Finset Block13}
    (hd : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card ≠ 0) :
    ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b := by
  obtain ⟨⟨a, b⟩, hp⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hd)
  obtain ⟨hmem, hdisj⟩ := mem_filter.mp hp
  obtain ⟨ha, hb, _⟩ := mem_offDiag.mp hmem
  exact ⟨a, (mem_filter.mp ha).1, b, (mem_filter.mp hb).1, (mem_filter.mp ha).2, (mem_filter.mp hb).2, hdisj⟩

def maskHasP34 (ms : List Nat) : Bool :=
  ms.any fun m =>
    (((List.range 13).filter fun v => m.testBit v && maskDeg ms v == 1).length == 3) ||
    ((List.range 13).all fun v => !m.testBit v || 2 ≤ maskDeg ms v)
lemma hasP34_iff_of_masks {L : Finset Block13} {σ : Equiv.Perm (Fin 13)} {cid : Nat}
    (hcid : cid < 17)
    (hm : ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid) :
    (∃ b ∈ L, b.card = 4 ∧
      ((b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card = 3 ∨
        ∀ v ∈ b, 2 ≤ (L.filter fun a => a.card = 4 ∧ v ∈ a).card)) ↔
      maskHasP34 (n45TargetMasks cid) = true := by
  have hnd : (n45TargetMasks cid).Nodup := by
    have hall : (List.range 17).all (fun c => (n45TargetMasks c).Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid (List.mem_range.mpr hcid))
  have hdeg_map : ∀ v : Fin 13, (L.filter fun a => a.card = 4 ∧ v ∈ a).card =
      ((mapFam σ L).filter fun a => a.card = 4 ∧ σ v ∈ a).card := by
    intro v
    have hfc : ((mapFam σ L).filter fun a => a.card = 4 ∧ σ v ∈ a) =
        (L.filter fun a => a.card = 4 ∧ v ∈ a).image (mapBlk σ) := by
      ext z; simp only [mem_filter, mapFam, mem_image]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩; exact ⟨a, ⟨ha, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩
    rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σ)]
  have hdeg1_card : ∀ b : Block13,
      (b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).card =
      ((List.range 13).filter fun k => (blkMask (mapBlk σ b)).testBit k && maskDeg (n45TargetMasks cid) k == 1).length := by
    intro b
    have himg : ((b.filter fun v => (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1).image (fun v => (σ v).1)) =
        ((List.range 13).filter fun k => (blkMask (mapBlk σ b)).testBit k && maskDeg (n45TargetMasks cid) k == 1).toFinset := by
      ext k; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨v, ⟨hvb, hv1⟩, rfl⟩
        refine ⟨(σ v).2, ?_, ?_⟩
        · rw [blkMask_testBit]; simp [(σ v).2]; exact mem_map.mpr ⟨v, hvb, rfl⟩
        · rw [← deg4_eq_maskDeg hnd hm (σ v), ← hdeg_map v]; exact hv1
      · rintro ⟨hk, hbit, hd1⟩
        rw [blkMask_testBit] at hbit; simp only [hk, exists_true_left, decide_eq_true_eq] at hbit
        obtain ⟨v, hvb, hvσ⟩ := mem_map.mp hbit
        refine ⟨v, ⟨hvb, ?_⟩, congrArg Fin.val hvσ⟩
        rw [hdeg_map v, show σ v = ⟨k, hk⟩ from hvσ, deg4_eq_maskDeg hnd hm ⟨k, hk⟩]; exact hd1
    have hinj : Function.Injective (fun v : Fin 13 => (σ v).1) := fun x y h => σ.injective (Fin.ext h)
    rw [← Finset.card_image_of_injective _ hinj, himg, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  unfold maskHasP34
  simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨b, hbL, hbc4, h3 | h2⟩
    · refine ⟨blkMask (mapBlk σ b), (hm _).mp ⟨mapBlk σ b, mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, rfl⟩, Or.inl ?_⟩
      rw [← hdeg1_card b]; exact h3
    · refine ⟨blkMask (mapBlk σ b), (hm _).mp ⟨mapBlk σ b, mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, rfl⟩, Or.inr fun k hk => ?_⟩
      by_cases hbit : (blkMask (mapBlk σ b)).testBit k = true
      · right; rw [blkMask_testBit] at hbit; simp only [hk, exists_true_left, decide_eq_true_eq] at hbit
        obtain ⟨u, hub, hu⟩ := mem_map.mp hbit
        have := h2 u hub; rw [hdeg_map u, show σ u = ⟨k, hk⟩ from hu, deg4_eq_maskDeg hnd hm ⟨k, hk⟩] at this; exact this
      · left; exact Bool.eq_false_iff.mpr hbit
  · rintro ⟨m, hm_in, h3 | h2⟩
    · obtain ⟨b', hb'4, rfl⟩ := (hm m).mpr hm_in
      obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4; obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
      exact ⟨b, hbL, by simpa [mapBlk_card] using hb'c4, Or.inl (by rw [hdeg1_card b]; exact h3)⟩
    · obtain ⟨b', hb'4, rfl⟩ := (hm m).mpr hm_in
      obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4; obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
      refine ⟨b, hbL, by simpa [mapBlk_card] using hb'c4, Or.inr fun v hv => ?_⟩
      have hbit : (blkMask (mapBlk σ b)).testBit (σ v).1 = true := by
        rw [blkMask_testBit]; simp [(σ v).2]; exact mem_map.mpr ⟨v, hv, rfl⟩
      rcases h2 (σ v).1 (σ v).2 with hf | hge
      · rw [hf] at hbit; exact absurd hbit (by decide)
      · rw [hdeg_map v, deg4_eq_maskDeg hnd hm (σ v)]; exact hge
end E19N45Classify

section

open Finset E19CertN45 E19K6Bridge E19RootBridgeN45 E19N45Classify
open scoped Classical

private def l4_14 : List Nat := [0xf,0xf0,0x311,0x522,0x644]
private def cands_14 : List Nat := [0x821,0x1021,0x841,0x1041,0x481,0x881,0x1081,0xc01,0x1401,0x1801,0x812,0x1012,0x842,0x1042,0x282,0x882,0x1082,0xa02,0x1202,0x1802,0x814,0x1014,0x824,0x1024,0x184,0x884,0x1084,0x904,0x1104,0x1804,0x418,0x818,0x1018,0x228,0x828,0x1028,0x148,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0xa08,0x1208,0xc08,0x1408,0x1808,0xc10,0x1410,0x1810,0xa20,0x1220,0x1820,0x940,0x1140,0x1840,0x980,0x1180,0xa80,0x1280,0xc80,0x1480,0x1880,0x1900,0x1a00,0x1c00]
private def compat_14 (i : Nat) : Nat := (if i < 35 then (if i < 17 then (if i < 8 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3ffebffffbffbffd58 else 0x3ffe7ffff7ff7ffcb4) else (if i < 3 then 0x3ff5ffffdfffffed52 else 0x3ff3ffffbfffffdcb1)) else (if i < 6 then (if i < 5 then 0x3cfffffdfffffffe0f else 0x3aaffffbfffdff7d0a) else (if i < 7 then 0x395ffff7fffbfefc85 else 0x1efff6fffffffffc4a))) else (if i < 12 then (if i < 10 then (if i < 9 then 0x1dffedfffffffffc25 else 0x3f6dbffffdff7fc10) else (if i < 11 then 0x3fffd7ffff7fe563ff else 0x3fffcffffeffd2d3ff)) else (if i < 14 then (if i < 13 then 0x3ff5ffffdffff54bfb else 0x3ff3ffffbffff2c7f7) else (if i < 15 then 0x3f3ffffefffff83fff else (if i < 16 then 0x3aaffffbfffdf42bdf else 0x395ffff7fffbf217bf))))) else (if i < 26 then (if i < 21 then (if i < 19 then (if i < 18 then 0x2fbfbfbffffff12bff else 0x2f7f7f7ffffff097ff) else (if i < 20 then 0x3f6dbffffdff041ff else 0x3fffd7ffff558ffbff)) else (if i < 23 then (if i < 22 then 0x3fffcffffecb4ff7ff else 0x3ffebffffbd52ffffe) else (if i < 24 then 0x3ffe7ffff7cb1ffffd else (if i < 25 then 0x3fcfffff7fe0ffffff else 0x3aaffffbffd0af7fdf)))) else (if i < 30 then (if i < 28 then (if i < 27 then 0x395ffff7ffc85effbf else 0x37edffefffc4afffff) else (if i < 29 then 0x37dbffdfffc25fffff else 0x3f6dbffffc107fdff)) else (if i < 32 then (if i < 31 then 0x3fffe4fdfe3fffffff else 0x3fffd2abda3feffbff) else (if i < 33 then 0x3fffc957b63fdff7ff else (if i < 34 then 0x3fff3f3ef1ffffffff else 0x3ffebaabd17fbffffe)))))) else (if i < 52 then (if i < 43 then (if i < 39 then (if i < 37 then (if i < 36 then 0x3ffe7957b0ff7ffffd else 0x3ff9ffcf0fffffffff) else (if i < 38 then 0x3ff5faab8b7fffeffb else 0x3ff3f95786ffffdff7)) else (if i < 41 then (if i < 40 then 0x3fcfffc06ffeffffff else 0x3f3fff307dffffbfff) else (if i < 42 then 0x3cfffcf07fbfffffef else 0x3aaffaa05b7dff7fdf))) else (if i < 47 then (if i < 45 then (if i < 44 then 0x395ff95036fbfeffbf else 0x37edfa8b4b77ffffff) else (if i < 46 then 0x37dbf94726efffffff else 0x2fbfba2ad97ffdffff)) else (if i < 49 then (if i < 48 then 0x2f7f7916b4fffbffff else 0x1efff0a9db3fffff7f) else (if i < 50 then 0x1dffe855b6bffffeff else (if i < 51 then 0x3f6d803925ff7fdff else 0x1effc6ffff3feffb7f))))) else (if i < 61 then (if i < 56 then (if i < 54 then (if i < 53 then 0x1dffc5fffebfdff6ff else 0x3f6c3fffe5fc7f1ff) else (if i < 55 then 0x2fbe3fbff9ffbdfffe else 0x2f7e3f7ff5ff7bfffd)) else (if i < 58 then (if i < 57 then 0x3f61bfff3df37fdfc else 0x37e1ffefcff7ffeffb) else (if i < 59 then 0x37d1ffdfafefffdff7 else (if i < 60 then 0x3f0dbff9fdff7cdf3 else 0x328dffeb7ff4ff7fdf)))) else (if i < 65 then (if i < 63 then (if i < 62 then 0x314bffd77feafeffbf else 0x2a2fbfbafffdfd3fdf) else (if i < 64 then 0x291f7f76fffbfabfbf else 0x18aff6f9fffdff7f4f)) else (if i < 67 then (if i < 66 then 0x185fedf5fffbfefeaf else 0x6dbf3ffd9f67d9f) else (if i < 68 then 0x3c0dbcfffc7f7fdff else (if i < 69 then 0x3361b3fffdff1fdff else 0xf6c0ffffdff7fc7f)))))))
private def modes_14 : List (List Nat) := [[0,0,1,2,3],[0,1,2,3,4]]
private def badCols_14 : List (List Nat) := [[0x7ffffffffffffffff,0x18f6f8f193d9364fff,0x2b37db329e59cffd93,0x33cedbc3727ff6719c,0x0,0x0,0x0],[0x7ffffffffffff,0x7fff80fffc7f1fc7f,0x18f6f8f193d9364fff,0x2b37db329e59cffd93,0x33cedbc3727ff6719c,0x0,0x0]]
private def auts_14 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,6,7,8,9,10,12,11],[0,2,1,3,4,6,5,7,9,8,10,11,12],[1,0,2,3,5,4,6,7,8,10,9,11,12],[1,0,2,3,5,4,6,7,8,10,9,12,11],[1,2,0,3,5,6,4,7,10,8,9,11,12],[1,2,0,3,5,6,4,7,10,8,9,12,11],[2,0,1,3,6,4,5,7,9,10,8,11,12],[2,0,1,3,6,4,5,7,9,10,8,12,11],[4,5,6,7,0,1,2,3,8,9,10,11,12],[4,5,6,7,0,1,2,3,8,9,10,12,11],[5,4,6,7,1,0,2,3,8,10,9,11,12],[5,4,6,7,1,0,2,3,8,10,9,12,11],[5,6,4,7,1,2,0,3,10,8,9,11,12],[5,6,4,7,1,2,0,3,10,8,9,12,11],[6,4,5,7,2,0,1,3,9,10,8,11,12],[6,4,5,7,2,0,1,3,9,10,8,12,11]]
private def chkMode_14 (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x3ff 0xffc00 0x3ff00000 0x7ffffc0000000 0x380001c0300c00 0x1c0000e00c00003 0xe0000700000300c 0x7f0000f800701c070 0x83600309019000000 0x10c0c0c10200064000 0x23001b020040000190 0x3d5b6d5424aa5a96a5 0x3eadb6a84934ad2b4a badCols_14 m U b0 b1 b2
private def c14_0 : Cert := .s 0 0x1001204e0c0804a 0x30909480300840 0x203000905520888a [(59,.ds 0x1da6dcbe [(22,.c 1 0x20008000d50000c0 0x20010129004600840 0x20101090d1208802),(27,.c 1 0x80004c808042 0x8000290042008c0 0x20000094c0a08882),(65,.s 1 0x800800051100080 0x809000b08800 0x8001094c1200800 [(1,.c 0 0x840000051008002 0x20000900480108002 0x200401094d1200880)])]),(58,.s 1 0x200009024a43000c0 0x130028021f00800 0x2003010a485008842 [(27,.s 1 0x8220cc0000c2 0x3000a084a08840 0x130028448200802 [(65,.dc 0x82dc66b12b44cda2f87d0fc0d)]),(30,.s 1 0x20800060b08082 0x20120002424700040 0x2000010a044808842 [(24,.c 1 0x20802401300880 0x520000060f08000 0x400102441008842)])]),(27,.s 1 0x82204c0000ca 0x3000b004a08840 0x20300294c820080a [(65,.ds 0x714fc [(13,.dc 0x6b53d44cbf1fc6b)]),(13,.ds 0x6e [(1,.dc 0x7a5133f07d1ac0d)])]),(57,.ds 0x1cf [(53,.c 1 0x20408004150000c8 0x20040c0a04a 0x2060008455808002),(65,.s 1 0x40808081102888 0x1000004b0f00008 0x40008031a0a802 [(30,.ds 0xf7 [(21,.dc 0x2b01e)])]),(54,.s 0 0x50028020a08802 0x20080008010804a 0x2250808015200880 [(30,.s 0 0x2040000055808042 0x200800020300042 0x2240808055002880 [(3,.dc 0xea348ad1f01b)]),(13,.c 1 0x2040800035300080 0x28020b0a000 0x2040028095002042)]),(39,.s 1 0x8000b4b000c8 0x48050a848 0x100008434e02802 [(30,.ds 0xf6 [(21,.dc 0xac0d81e)])]),(13,.s 1 0x100820060b00082 0x20000004b5702000 0x21000200d5808002 [(6,.c 0 0x3100204e0c00040 0x800490308040 0x21000005120a080)])]),(37,.s 1 0x2000802035300080 0x40028020f0a800 0x204002a015402842 [(52,.ds 0x1f [(56,.dc 0x71434),(67,.c 0 0x5002800040a002 0x200490804a 0x5080a005c00080)]),(65,.s 0 0x20140002040408002 0x800030b08002 0x140008071e02880 [(53,.dc 0x6ad7d4f07f1b81e),(3,.ds 0x1e [(56,.dc 0x7117f4f0e631cad1f81b)])]),(3,.dc 0x4f4f71741f),(30,.ds 0x12b3d8d331cb61f436 [(28,.dc 0x2dc34)])]),(65,.s 0 0x201201014a0400002 0x900090b08002 0x120009031a0a880 [(54,.s 1 0x20909080300880 0x200000e1902008 0x10904120a80a [(28,.dc 0x6bd654f5273d8e61f86b17c1c),(67,.c 0 0x400000c180a00a 0x20000800080100002 0x20040009041202888)]),(3,.s 0 0xa0120000450c08000 0x80120109080300808 0x909051a08880 [(29,.dc 0x1643bc5c)]),(30,.ds 0xf7 [(21,.dc 0x1c4598ae)])]),(13,.ds 0x2f86a [(29,.s 1 0x8200e00000c0 0x10109480002040 0x10129060008002 [(24,.c 0 0x101200e0008042 0x40900481002042 0x5000144100a080)]),(56,.dc 0x7b93d398d61fc6d),(54,.dc 0x6d94e2e87a1b80c)]),(54,.c 1 0x20408000d51000c8 0x101290a0b00848 0x2050109055208802)]
private def c14_1 : Cert := .s 1 0x2a0000104843400c0 0x821b9000f00002 0x2a080309d84808042 [(28,.s 1 0x880019010100082 0x208025b0480400040 0x80509d80108042 [(33,.s 0 0x8121201c0008002 0x8000189080540842 0x12009350448880 [(65,.ds 0x829db59cfe2c87c [(20,.c 0 0x800108050008002 0x20000108300100002 0x20000001250148880)])]),(63,.s 1 0x50400590000880 0x8002001980508000 0x8050509400500802 [(30,.c 1 0x8040500050100000 0x8000009400500880 0x40009850008882),(41,.c 1 0x8000001190500080 0x810520580000800 0x8010501c00508802)]),(30,.s 1 0x400900501000c0 0x20000199400540800 0x40109840048842 [(46,.dc 0x779720fc34),(55,.c 0 0x20000108450408800 0x800198000100840 0x880011050008080)]),(18,.ds 0x96 [(1,.ds 0xd [(32,.dc 0x1d96dd6639ca42480e)])]),(11,.ds 0x5f [(31,.dc 0x1b94fd273f836),(6,.c 1 0x40419010400880 0x82430800108000 0xc0129400500840)])]),(33,.s 0 0x208022a0108508000 0x8000309184808042 0x200021a9208f00882 [(61,.ds 0x1ed6994a3d8a3 [(21,.dc 0x1db62964538fc2bc961e80c),(11,.dc 0x5914e1fc5c),(18,.ds 0x96 [(49,.c 0 0x2100088d08002 0x2800100280000002 0x2002001208540080),(52,.dc 0x1db69d64538fc2e8a61e80c)])]),(52,.s 0 0x810120280008042 0x800018008c540042 0x10209208548080 [(23,.dc 0x5b1673fcde318bf28c951f033),(24,.dc 0x5bd2731495)]),(30,.ds 0x15b3d896 [(65,.ds 0x20a76d644f0c62c87f [(20,.dc 0x1df4950f31cbe28c951f80e)]),(24,.ds 0x314a3 [(21,.ds 0xaf [(1,.dc 0xc)])]),(20,.dc 0x354be28c9717c0e)]),(24,.ds 0xc5 [(21,.c 0 0x208021a0281400042 0x301080208042 0x8800201201048080),(18,.c 0 0x200023a1100c08002 0x800200380108040 0x800101201840082)]),(18,.c 1 0x10028c3400c0 0x200020a9080d00042 0x209304a08082)]),(46,.s 0 0x880220940808002 0x2a000680904700040 0x2a080089040d488c2 [(49,.s 0 0x2802000008500040 0x2080401004a08042 0x82009009d48882 [(63,.c 0 0x8002000008508002 0x800400001000802 0x8000409009f00880)]),(52,.s 0 0x28102a8009000000 0x2080688804808042 0x8090001809848082 [(22,.c 0 0x810420801008002 0xa000280804408042 0x2090609001440080),(20,.c 1 0xa0004800051400c0 0x88800a9000900042 0x2080609805808002)]),(24,.dc 0x15c49cc5),(27,.c 1 0x8040004c848042 0x8004290042008c0 0x80289940a08882)]),(52,.s 1 0x80000b008c5400c0 0x8880109084800042 0x803b9808d08002 [(61,.c 1 0x880101000040082 0x800030808d08000 0x2080131488500002),(34,.ds 0x5714b458d6318a4 [(40,.c 0 0x20000c908042 0x810210401008000 0x900014091400c2),(27,.dc 0x5b93e49915368d41fc3e)]),(24,.s 0 0x850121080400040 0x8080190880908042 0xd0001801c48082 [(45,.c 0 0x50220001c08000 0x800210080108042 0x80d00000811400c2)])]),(27,.s 0 0x2a002280d84008040 0x8802b0948000002 0x2a0800294cca000c2 [(11,.ds 0x5d [(23,.ds 0x63cba [(54,.ds 0x7b1b7578de [(31,.dc 0xfc)])]),(54,.s 0 0x20002220848008042 0x840219800008800 0xa04008904c0008c2 [(31,.c 1 0x800200108c008042 0x88000380840008c0 0x299800008882)])]),(18,.ds 0x97 [(1,.s 0 0x2000002044c048002 0x842290100008002 0x422a9148240080 [(61,.dc 0x7b18a450fc2bc951e80e),(31,.c 1 0x4020908c040000 0x200020b0084200080 0x40219000208082)]),(54,.c 1 0x28000100cc040040 0x208020b9000a00080 0x20002099c4a080c0)]),(54,.ds 0x1b6 [(63,.c 0 0x802020948008002 0x8040209880008002 0x42209148a00080),(31,.c 0 0x200020a0888808042 0x2840218080000042 0x220422a900c200080)])]),(24,.s 0 0x8422a0900408002 0x28000110c80308042 0x280423805814408c0 [(55,.s 0 0x200021a05c0408040 0x800111480300040 0x80001141308080 [(45,.c 0 0x20800200441408000 0x80220080108040 0x880030041200880),(11,.dc 0x1de6fd25318a31fc5d)]),(23,.s 0 0x800121480808040 0x80421905c0100040 0x42001141848880 [(45,.dc 0x20f5b1173f8f61f037),(65,.dc 0x20f76db649d063d8ba29c7a)]),(30,.s 1 0x80000800411400c2 0x28000181400700840 0x301841208802 [(40,.s 0 0x20800200c40408000 0x311800308042 0x8001010410408c2 [(54,.c 1 0x800210041300080 0x111800348800 0x800101041040842)]),(54,.dc 0x20976d6a2580d)]),(36,.ds 0x127 [(34,.dc 0x829db6295a45905318ad29c96),(31,.dc 0x20a76d8a569262c8ae)])]),(30,.ds 0x82cf6 [(34,.c 0 0x2880288040808002 0x2a000298404300040 0x280800014448488c2),(54,.ds 0x1b6 [(63,.c 0 0x800108840808002 0x8040308000100002 0x840201040200880),(11,.ds 0x16a17c0d [(23,.c 0 0x800108040808800 0x22040198000100840 0x228402010400000c0)])]),(11,.ds 0x16a5955c4f51f1fc5d [(36,.c 0 0x80000840808802 0x22800090000500840 0x2a0800810445000c2)])]),(54,.s 0 0x228401a0084000042 0x2310980308002 0x220422899040488c0 [(63,.dc 0x7ecbd2b45e),(23,.ds 0x5b16751527410fb2f4971f05f [(49,.c 0 0x42100080808000 0x2800110080100040 0x20420090001408c0)])]),(11,.s 1 0x80210800908082 0x2a0020b0484500040 0x2a080108c84808842 [(36,.c 0 0x200820a0c00408802 0xa800010480100840 0xa0800018849080c2)])]
private def c14_2 : Cert := .s 0 0x186124cc0808002 0x741105a0700800 0x21d0020340c00882 [(46,.s 1 0x30401000240888 0x380420068c0000a 0x2b0001948208802 [(38,.s 1 0x2000400000740080 0x180424040a08002 0x21a0020040d00802 [(29,.c 0 0x280024040048002 0x10400020000802 0x2290420040040880),(27,.dc 0x1e9719be69d4e3d8df2f80e)]),(49,.ds 0x63c0d [(20,.c 0 0x382001000808002 0x210040000010000a 0x2280401000842880),(55,.dc 0x1ed725b962cee2dc7b1bc5f),(13,.ds 0x718ee2b06b [(23,.c 0 0x20200000800a000 0x2020400000008000 0x2202401008800080)])]),(20,.s 1 0x400000142888 0x18002084090800a 0x2180420040802802 [(32,.c 0 0x380021100808002 0x2000400100108008 0x2280401000042082),(36,.s 0 0x200040080000a008 0x2180020040900002 0x18042104084288a [(52,.dc 0x1c269973498ba29c7e1b41b)])]),(13,.s 1 0x80400800a08082 0x210420148602000 0x2290000948808002 [(29,.c 0 0x21002094000a002 0x2000400820008002 0x2290401140000080),(36,.ds 0x126 [(35,.c 0 0x200002084840a000 0x2030400000200000 0x30021048602080)])])]),(37,.ds 0x1ac53d2e410f737c6f1701f [(56,.c 0 0x2100030208100008 0x2012002140208000 0x1201034814a888),(52,.s 1 0x100080002020840082 0x10000003082850a008 0x2080032008d0200a [(33,.c 0 0x10020228c08002 0x200000200010800a 0x2010002208042080)]),(54,.c 1 0x20030068342088 0x22012820b08002 0x2214880280a),(18,.ds 0x97 [(3,.c 1 0x2020048540088 0x20012220b00008 0x22030b68608000)])]),(27,.ds 0x7b1474950f40cdf2546f1741f [(50,.ds 0x193 [(21,.dc 0x1ef6f59250cde1f06e0780c),(52,.c 1 0x10010208040088 0x8002100080a00a 0x94011208808002),(54,.dc 0x6d8ba1b80f)]),(52,.s 1 0x100000010208042088 0x100180005800808002 0x218001168880200a [(41,.ds 0x14e [(33,.c 0 0x2110020288800000 0x200000508000800a 0x1000120804a082)])]),(54,.ds 0x1b61b80f [(23,.dc 0x6dd8f50d3741cde2e81e)])]),(36,.ds 0x127 [(32,.c 0 0x2140000620c08002 0x3010010a00a 0x20c0031600142088),(18,.s 1 0x120011020f40080 0x2203086030800a 0x1040214c0c0000a [(33,.s 0 0x2130020280e00000 0x20000000e010800a 0x3000124024808a [(50,.ds 0x193 [(20,.dc 0xa6)]),(49,.dc 0x1c66ad8a43cbe2ac0e)]),(52,.dc 0x70da664d133bcbf2dc7e0700d)]),(13,.s 0 0x2144020c80402000 0x20320104e0308000 0xd2021040c0a080 [(33,.c 0 0x160200c040a000 0x1240010a0b00002 0x2112001240808082),(1,.dc 0x1ed699946394a49cf61a80f)]),(3,.s 0 0x21300214a0e00800 0x20020104c0108008 0xb2001a40208880 [(50,.dc 0x7b5be6dda7651273d8af1f85f),(54,.c 0 0x20520008c0808000 0x20200300a0100008 0x72021060200880)])]),(18,.s 1 0x2060010220340080 0x122034860b08002 0x21441206c0800002 [(32,.c 0 0x2140020620c08002 0x20011000014800a 0x2240100700040080),(22,.c 1 0x240200c0440088 0x236014a80208000 0x21013024060000a),(3,.ds 0x1f [(56,.c 0 0x2112020040008000 0x2200100080140008 0x212110240248080),(23,.c 1 0x2020200c0140088 0x30010280908008 0x236130640000000)])]),(13,.s 0 0x561205c0402000 0xa4110ca0b08002 0x20d2000b40808082 [(56,.dc 0x739c259cff1f06f),(57,.ds 0x1ce [(54,.c 1 0x32010060308080 0x220030820b02002 0x2160009c0808002)])]),(57,.ds 0x1ce [(56,.c 0 0x21120201c0008000 0x2200004080100008 0x212010340208880),(3,.ds 0x1ef6b117410ad1741b [(29,.dc 0x7b1cf6f5b64510717c1e),(52,.dc 0x1ed73dbf6d9a653d142e8b6)])]),(3,.s 0 0x36100d80208800 0x1041304e0d00008 0x2130020360e00880 [(54,.c 1 0x30060900088 0x12110800308808 0x341201e0a00800),(55,.s 1 0x80010040108088 0x30030120700808 0xb41005c0208800 [(49,.c 0 0x22110420600800 0x80100480108808 0x20a0010020208080)])])]
private def c14_3 : Cert := .s 0 0x20016586d00008000 0x2898054a848 0x2001053a610442880 [(56,.s 1 0x2005030900408c0 0x243e08010a048 0x2001b9100142808 [(65,.ds 0x8385d [(18,.ds 0x1444b8fd25c1c [(30,.s 0 0x2010000a040008008 0x30010d000140000 0x200111250048088 [(46,.dc 0x173)]),(33,.c 0 0x2030010b000040000 0x10000c180108008 0x200107310048080)]),(30,.s 0 0x20100008050008000 0x30010f000100008 0x20011325000a880 [(46,.c 1 0x100400050100008 0xd000102888 0x100009040008880)]),(33,.c 0 0x2030010f000002000 0x100008290108008 0x20200103310008880)]),(52,.s 0 0x31010f000008000 0x8100488080102048 0x210513290002088 [(41,.ds 0x5cd4f3eca725c1b [(63,.ds 0x1f [(46,.dc 0x176)])]),(18,.c 1 0x4102901400c8 0x210107080108048 0x21059b210000000)]),(63,.ds 0x725c75953d438f72986e1741e [(32,.c 0 0x8300123100008000 0x400310108008 0x820050b210002080),(36,.c 0 0x102020050008000 0x8100400280102008 0x421250002888)]),(30,.s 0 0x10000c04004a000 0x30010b000100848 0x200113250042880 [(43,.ds 0x15b25c1e [(46,.c 1 0x480050102008 0x81000148880 0x100001040042888)]),(46,.c 1 0x200400050100048 0xd0001428c8 0x200009040048880)]),(33,.ds 0x10f [(39,.c 0 0x30000e000042800 0x102008180108048 0x202002310048880),(41,.c 0 0x20010710004a800 0x100020180108048 0x300123210040880)])]),(55,.s 1 0x804030900080c0 0x64be080502048 0xa003910050a808 [(44,.ds 0x20e6e566571443dca41ec36 [(52,.dc 0x69835)]),(34,.s 1 0xb80101020c8 0x20012084400108040 0x20030038500002808 [(30,.ds 0x5113d3d837 [(36,.c 0 0x2000045000a800 0x20020090000100848 0x200800810500080c0)]),(36,.s 0 0xa000150000a800 0x200220a0100100848 0x200820b1010008080 [(52,.dc 0x1bf6995c)])]),(30,.ds 0xf6 [(36,.c 0 0x20024080050408000 0x24410000102848 0x8041105000a880)])]),(53,.s 1 0x205124100000c0 0x620b4040402008 0x40522c4000a04a [(33,.s 0 0x220a804040800a 0x2822010f000000040 0x282001012500080ca [(13,.dc 0x20a6ad644bce61b40c),(18,.ds 0x82897 [(6,.dc 0x14e4c92f2d8961e833)])]),(36,.s 0 0x280020a1800408042 0x60410c0000a00a 0x80404014104020c8 [(18,.dc 0x494f6398b225437),(30,.ds 0x7f5b6494f639c1e [(13,.ds 0x6e [(6,.dc 0x1ac3987e1a833)])])]),(39,.s 1 0x404024104020c8 0x8202406840048040 0x824000844044200a [(65,.dc 0x725ac5dd2f45cf639c92)]),(18,.s 1 0x60030050040080 0x20022596400400040 0x20040522c50008042 [(3,.ds 0x8241f [(37,.c 0 0x200420a0840408008 0x20012810008000 0x40002050440088)])])]),(54,.s 0 0x460a4850008002 0x2021010308010804a 0x2025012b050042880 [(32,.c 1 0x82001030101400c8 0x3800010204a 0x820013b100048002),(63,.ds 0x1fb [(3,.c 1 0x420200d0100088 0x1410b080100808 0x52129840008800)]),(40,.ds 0x145 [(18,.c 1 0x100d0140088 0x206117800100048 0x2001030c0048042)])]),(63,.s 1 0x442a09010008a 0x164069c0408000 0x1212854050080a [(36,.s 1 0x109010808a 0x2420680502808 0x4401f0000a802 [(30,.c 0 0x4000c4040a00a 0x8000400210108002 0x401250402888),(52,.c 0 0x14021c0040a000 0x8004400c8010000a 0x1040121000808a)]),(33,.ds 0x13d4386e [(41,.s 0 0x402600040a00a 0x8210000180108802 0x210020310402888 [(44,.dc 0x7fda659d4a4cd062c86a1781b)]),(1,.ds 0xd [(11,.c 0 0x20210c040008802 0x800410a080500800 0x8200000250500082)])]),(13,.c 1 0x124021d0008080 0x4422c80502000 0x1212814050a002)]),(36,.s 0 0x200044b0e10400000 0x16000dc0108048 0x12411350048880 [(1,.s 0 0x200024a060000a802 0x4001180548002 0x411610542880 [(30,.s 0 0x20000000450408002 0x449020000a002 0x411250042880 [(20,.ds 0xa3 [(50,.dc 0x192)])]),(52,.ds 0x1a6 [(13,.c 0 0x1002100040a002 0x4490480108002 0x14401690000080)])]),(13,.s 0 0x20000021c00502040 0x16400dc0008000 0x200120113505080c0 [(43,.dc 0x57112)])]),(1,.ds 0xc [(32,.c 0 0x20200122100408002 0x410710108000 0x20050a610042082),(30,.ds 0xf7 [(39,.ds 0x88e0a739935cd2a448f629c96 [(38,.dc 0x885774f53343ce72c8a32545d),(11,.ds 0 [(20,.dc 0xa3)])]),(11,.c 0 0x200104440008802 0x20004582400500800 0x20200090250500082),(57,.c 1 0x100004484040142000 0x94610500080 0x1025004a082)]),(57,.s 1 0x1000044b8010500080 0x10000640440004a800 0xb8480542802 [(33,.c 0 0x20216084000008002 0x2808054a802 0x20210028210442880)])]),(30,.ds 0xf7 [(39,.s 0 0x20000000c50408000 0x4402a00108048 0x82501428c8 [(38,.dc 0x739774cce728c36),(57,.ds 0x1ce6511439c7f0cc1b [(20,.ds 0xa3 [(46,.dc 0x5dd3c3947a)])])]),(11,.s 0 0x104c40008848 0x20004582400500800 0x200000902505000c8 [(57,.c 1 0x100004400050108048 0x942005008c8 0x10e50008880)]),(57,.s 0 0x204004c40048000 0x20004480400500048 0x20200090250540080 [(13,.dc 0x88d93471122c87c1a837)])]),(57,.s 1 0x4006901400c8 0x203c08050a848 0x44b8f10402800 [(68,.s 0 0x20212084900408000 0x3898010a848 0x20210038210002880 [(34,.c 0 0x202120a0500000040 0x4410108048 0x21001811000a880)])])]
private def c14_4 : Cert := .ds 0x1d66d8b6 [(56,.s 0 0x281000a0108108040 0x1050a184208800 0x284101982083008c0 [(49,.c 0 0x102008009048800 0x810050a084300040 0x40051220d240880),(30,.s 0 0x100008049048000 0x810058a004200840 0x400512249240880 [(65,.ds 0x20f2aca3 [(11,.dc 0x20e71d735912b3dcc72985c)]),(20,.ds 0xa3 [(26,.dc 0x75dc65cd6451d2b43ca72545c)])]),(24,.s 1 0x10410201340880 0x28100132080300040 0x28010502381008840 [(43,.c 0 0x110582000200000 0x500000280108000 0x410502201248880)]),(18,.s 1 0x104021842480c0 0x200004b228c100040 0x110018308308000 [(44,.c 1 0x200000902041400c0 0x1100b0100308000 0x20010100304208040)])]),(55,.ds 0x1bf [(52,.s 0 0x14502420008000 0x4000b0004508040 0x49053a401500080 [(31,.dc 0x14a518ff378b2),(27,.dc 0x1945cd5a529464ad143787f)]),(27,.s 0 0x200a40225c8000000 0x424080184008040 0x480038048208880 [(49,.dc 0x629734f12b45cfb1e85c),(46,.dc 0x5cd5a)]),(11,.s 0 0x4061b0400500800 0x5024c4008840 0x480038041508080 [(65,.c 0 0x20400000440408800 0x45120a0100800 0x48450a0c1008080),(29,.dc 0x14a51cf63bc7e)])]),(23,.s 0 0x2450a480808800 0x8032088149100840 0x4165127c9000080 [(41,.s 1 0x80045024801400c0 0x8030020201900840 0x34502781008800 [(68,.c 0 0x10020109808800 0x102480108040 0x410102709000880),(27,.c 0 0x24020108848800 0x8074402780000040 0x450420608040880)]),(65,.ds 0x20e [(50,.c 0 0x20004000208908000 0x444010040000000 0x20440008249140880),(54,.c 1 0x20010149140080 0x20020012080908000 0x2000010a1c9000800),(18,.ds 0x97 [(32,.c 0 0x20000102108808000 0x400410700108000 0x20400508609040080)])]),(54,.s 1 0x80041820801400c0 0x8012080149908040 0x3610a1c9000800 [(40,.ds 0x144 [(6,.ds 0x36 [(50,.dc 0x195)])])]),(18,.ds 0x96 [(50,.dc 0x6513e),(46,.dc 0x75da6639774f5043d8de31895)])]),(63,.s 0 0x440420e20408002 0x80120009c9108002 0x452408749200880 [(50,.dc 0x75db76999253cde318b7),(53,.s 0 0x8002108848408002 0x2050a401000002 0x8400402649400080 [(54,.c 0 0x22100808008002 0x8460022040000000 0x440128049000082),(41,.dc 0x1665291c2c87c)]),(44,.dc 0x755a663967435063d8c62bc5f),(37,.ds 0x12b [(20,.dc 0x6dca6)])]),(52,.s 1 0x104022840480c0 0x4432cac500040 0x10138228508002 [(43,.s 0 0x10582400408002 0x29148002 0x410502609040080 [(31,.c 1 0x100010000289040000 0x800a0400080 0x10080209008082),(54,.c 1 0x10000029140080 0x182020100000 0x10102009008002)]),(68,.c 0 0x138808508002 0x1010a685000042 0x410030609500080),(24,.c 1 0x4502481140040 0x4000302a05000c0 0x404412e01008082)]),(33,.ds 0x10f [(27,.c 0 0x200260a01c8000042 0x424002384208000 0x4000082480488c2),(39,.s 0 0x2000000a024500042 0x260001c0008042 0x402008360508080 [(21,.dc 0x89dd66293f4acf62c8ad25c7e),(11,.c 0 0x4008060008802 0x2000200a084500840 0x20402000240508082),(18,.dc 0xfc3ac96)]),(18,.s 0 0x200021a02a4600042 0x4241001c0008042 0x400000265248080 [(20,.ds 0x7598f4ad07348a6 [(41,.dc 0x59d2f40cd71f037)]),(37,.c 1 0x21450400c0 0x200220a2224600040 0x20000361208002)]),(1,.ds 0xc [(32,.dc 0x1033a8a6)])]),(27,.s 0 0x200260a0d08000800 0x4204021c4008840 0x204020b8048208080 [(54,.s 1 0x40020c80400c2 0x200240ba084200800 0x20038948208842 [(49,.dc 0x62cd4)]),(18,.s 1 0x20030048240082 0x20022412484208040 0x200044a2dcc000042 [(39,.ds 0x13d46d04 [(50,.c 0 0x2000000004c040042 0x404000000008042 0x400008048248080)])]),(1,.ds 0x1740c [(32,.dc 0x829464f105),(53,.c 0 0x22028048008002 0x2002049a404000000 0x2040042244c000082)])]),(1,.ds 0xc [(32,.c 0 0x20440022504408000 0x510120108002 0x440528001440082)])]
private def c14_5 : Cert := .s 0 0x104722da0c08000 0x8220200948308000 0x820450a4c9002880 [(38,.s 1 0x80000200e8500080 0x8050404680308800 0x50528668600802 [(23,.ds 0x1ce31cbe [(27,.c 0 0x20028048808800 0x8070408680000800 0x50424648000080)]),(57,.s 1 0x30400621300880 0x16002c020708000 0x150428681400802 [(30,.dc 0x4f4f7)]),(24,.c 0 0x1401240c0408002 0x305006a1300802 0x8150420641400880)]),(49,.ds 0x7f9c76dd8a4fd27434eb2dc0c [(27,.c 0 0x12200000800800a 0x8160402680002800 0x40409608a0288a),(46,.s 0 0x88122001000508000 0x80120400020a00008 0x8000009021f02880 [(1,.dc 0x865ce6ad773acb22aca31f00c),(57,.c 1 0x20400021302088 0x122000020f08000 0x100408001c02808)]),(23,.c 0 0x6200860100a800 0x822010b080100808 0x8240103601802080),(57,.c 1 0x62000681102008 0x1200080a0700880 0x4000860120a88a),(3,.ds 0x1f [(56,.dc 0x7fdc459d3e4bcfb318ad1e81b),(36,.dc 0x4950f31cb2)])]),(36,.s 0 0x140420e21c0a00a 0x8030000980308802 0x70401701202888 [(50,.c 0 0x14000209008802 0x804002004050a00a 0x50021249e02888),(27,.c 0 0x10002084880a00a 0x170400780200802 0x8050421648202888),(30,.c 0 0x140000840c0a00a 0x120400621300802 0x8040401641402888)]),(52,.s 1 0x8000200209102088 0x81045224a0d00000 0x4502e8900a00a [(67,.c 0 0x50420e0140a002 0x800000288010800a 0x805040a601800080),(54,.s 1 0x8040202081002088 0x80000228a8908000 0x4012802910200a [(50,.dc 0x1954f80f)]),(39,.s 1 0x8004402088500080 0x4402e8080a008 0x810000860850200a [(29,.dc 0x5dd2e3f8ec)])]),(54,.ds 0x6d99359d2b3ecf6318ad1b81e [(53,.c 1 0x8040202041002088 0x8200022808808000 0x24012804900200a),(20,.dc 0x7ed925392a314bf1b40f),(1,.ds 0x7ed92538c51b40f [(21,.dc 0x21c739b765164378af1e80e)])]),(33,.ds 0x10d [(39,.ds 0x1934f92b3eca60780e [(53,.dc 0x4f12f3d8de2d87a1b80c),(21,.dc 0xad1b80c)]),(1,.ds 0xe [(50,.dc 0x73992538b7)]),(3,.ds 0x1b [(53,.dc 0x5914e4bcf6378b61e81e),(21,.dc 0x19359d2b3ecf6378c62b41e)])]),(1,.ds 0xc [(32,.c 0 0x820010040840a002 0x42a020108002 0x8200128129100080),(45,.c 1 0x20602421300880 0x2002006870a000 0x4224c9402802)]),(3,.ds 0x1b [(53,.c 1 0x2060a001000080 0x422848c08008 0x20128449400008),(21,.ds 0xad [(24,.c 1 0x402481200088 0x100422840608000 0x801043204c1400008)])])]
private def c14_6 : Cert := .s 0 0x628d900048880 0x469238c002048 0x18003924884288a [(34,.s 0 0x200000a044c00004a 0x22214500208040 0x222c14804a88a [(52,.ds 0x69d5b5193349cba [(45,.dc 0x6fda65b14f448bf1f03306c0f),(55,.dc 0x6f46e)]),(23,.ds 0x1252e86e [(43,.dc 0x89daf56c7a),(65,.dc 0x1ac449042f4961701b)]),(55,.ds 0x1be [(3,.dc 0x1bd4945c),(36,.dc 0x1bf6395c5152744903)]),(36,.c 0 0x200020a014800804a 0x2001050024a800 0x144c0428ca)]),(53,.ds 0x1ac [(43,.s 1 0x8004804008a 0x4048020080a000 0x6040024800200a [(37,.c 0 0x80002048848002 0x6000020000a00a 0xc0080248042088),(36,.c 0 0x8004804a002 0x6040020000800a 0xc0401248842088)]),(45,.s 1 0x630048042088 0x20040412204800048 0x2004002024804a042 [(55,.c 0 0x200a002204c000000 0x20600000008048 0x8023004800a080)]),(65,.s 0 0x684804a002 0x20060410a00008002 0x200c0409248842080 [(3,.dc 0xba2541e)]),(54,.ds 0x1b51b40f [(23,.ds 0xbe [(18,.ds 0x25c1d [(40,.dc 0x143)])])])]),(52,.s 1 0x41228c0420c8 0x18042e084808042 0x1842b8a0880200a [(68,.c 0 0x2b480800200a 0x10282a84008040 0x1003920880808a),(36,.dc 0x1c556d4b49c7f)]),(21,.ds 0xae [(54,.ds 0x1b51b40f [(65,.c 1 0x100c8242008 0x421f000200080 0x2098c000a08a),(18,.s 0 0x4022848048002 0x4228488000804a 0x422bc048240080 [(36,.dc 0x6295a49d1a)])]),(65,.s 0 0x2000020084800800a 0x4612a80208000 0x8041924824008a [(38,.c 0 0x18000c048048002 0x20100408080200002 0x200804102c8040080),(56,.c 0 0x2000020204804a000 0x100609080008008 0x100019248242080),(13,.dc 0x1bf5cd454fd27434ad1b80f)]),(18,.s 0 0x62a484800800a 0x612280208040 0x43924824008a [(56,.ds 0x71d73571454f127434ad2587a [(3,.ds 0x1b [(37,.dc 0x4a87c)])])])]),(54,.ds 0x1b51b40f [(65,.ds 0x20d4946e [(23,.s 0 0x420610804a800 0x20040201180008008 0x20040019008842880 [(30,.c 1 0x210048042088 0x4017000808008 0x904884a800)]),(30,.c 0 0x420684800800a 0x20040211800008000 0x2004000904804288a)]),(23,.ds 0x18d2e86f [(38,.c 0 0x200c8808040 0x40014080000040 0x4002c048040880)])]),(65,.s 0 0x20180209900808002 0x46029c804a000 0x180019248842882 [(38,.c 0 0x180008048848002 0x2010040c080000002 0x200804102c8040880),(3,.dc 0x71dbf5193d4950e378bf2541e)])]
private def c14_7 : Cert := .ds 0x6d81e [(52,.s 0 0x4002802480a002 0x21010308010804a 0x2503af800002080 [(50,.c 1 0x4018001142088 0x200031004900048 0x20000900504a0c2),(40,.s 0 0x50203804808000 0x3108a010804a 0x501010810420ca [(38,.dc 0x1cf591323f0d72fc7a0d00c),(57,.dc 0x1ce6dd6f518fb3a83306c0c)]),(24,.c 0 0x210123820808002 0x4028488010804a 0x250387001042080),(18,.s 0 0x210102824808002 0x4028488010804a 0x25038f000040080 [(41,.ds 0x14a [(26,.c 1 0x200003084140088 0x2488010800a 0x80200323004000002)])])]),(36,.s 0 0x20046081904008040 0x240901e030000a 0x200400010c50428ca [(23,.c 0 0x200260a01c0808000 0x64011180100048 0x4000104184a8c0),(41,.dc 0x53cfc)]),(23,.ds 0xbd [(65,.ds 0x83dcf59d454f52f3ecc61b83d [(11,.ds 0x1781b [(30,.dc 0x21c651644ccba1e85d)]),(18,.s 1 0x440021c1040080 0x2401a080908000 0x80060318141100000 [(38,.c 0 0x2001040c0808000 0x20060110080100000 0x20240008041840080),(3,.ds 0x1e [(32,.dc 0x104)])])]),(57,.dc 0x1cd535453ec36),(6,.ds 0x36 [(41,.c 0 0x80044304100808000 0x80024322080100040 0x60024101142880)])]),(1,.s 0 0x200041020c4008002 0x663941a0300000 0x4228c14104a882 [(41,.s 0 0x40304180008002 0x201220a4300002 0x60224121142880 [(50,.dc 0x1cf648d628c7c),(57,.dc 0x73dab3ecea348af28c7c)]),(57,.s 0 0x42284180008002 0x2200100e4300002 0x240288145042880 [(50,.dc 0x83d923d87c),(65,.c 1 0x60210161300080 0x2001c02034a800 0x400081c1042802)])]),(57,.ds 0x1cd [(31,.s 0 0x200488104a880 0x202000900a4200040 0x202400a80050428c8 [(45,.c 0 0x20040220024008000 0x200210080208048 0x20240030001242880)])])]
private def c14_8 : Cert := .ds 0x1ce [(56,.s 0 0x310030300208800 0x2684180108048 0x21229c201342880 [(65,.ds 0x20f5dd6c4ccff28c5d [(30,.c 1 0x204041142088 0x414200308808 0x100418241242800)]),(30,.s 0 0x300200044008040 0x694200108008 0x2004182450428c8 [(21,.dc 0x73dc65cd5c4f1322bc7a0cc1b)]),(26,.c 1 0x410284142088 0x102624184008000 0x221c30010a808)]),(52,.s 0 0x2142b0a20c00000 0x468088400804a 0x21001820104a08a [(34,.ds 0x73d4f51d3c4c9162fca31e81b [(26,.dc 0x739bf5193f4cd123487c),(29,.ds 0x1bf50ceb [(3,.dc 0x1bd57d4a51d3d3a87c),(6,.dc 0x739bd5bd4a4f5374507f1a834)]),(55,.dc 0x1bd57d3d1f06a)]),(38,.dc 0x1bd5dd333fcd728c7c0dc0c),(55,.c 1 0x844080a10000c8 0x4b0084502048 0x8023800150a080),(20,.dc 0x53d1a29c7a)]),(22,.ds 0x470b2 [(50,.s 0 0x20204020204400040 0x401004020800a 0x2020000824504a8ca [(55,.c 1 0x4000045002048 0x200000380046008c0 0x1804120a888)]),(33,.s 0 0x20202284304408040 0x202001c020800a 0x202000082c50428ca [(41,.dc 0x5390d40cd52586a17837)]),(3,.c 0 0x202022a0944408000 0x20610980208808 0x2a0018045240880)]),(33,.ds 0x10d [(31,.s 0 0x200020224a08002 0x228408000804a 0x20228c205242880 [(65,.ds 0x20e [(21,.dc 0x20a)])]),(3,.c 0 0x202062a0144800000 0x24200320308008 0x200008245848888)]),(3,.ds 0x1d [(26,.s 0 0x2a2028040048800 0x20418484100808 0x280620dc4040080 [(50,.dc 0x1944f45d)]),(65,.ds 0x8291c [(50,.dc 0x1944f4c52bc951fc5d0f41b)])])]
private def c14_9 : Cert := .ds 0x10f [(52,.s 0 0x1143a9020c00000 0x428208400804a 0x1010920100a08a [(38,.c 0 0x101002a4808042 0x100124080500042 0x110028201448080),(20,.s 0 0x14380204008000 0x430300090004a 0x1000b20184a082 [(56,.dc 0x709675714a4f0d7),(41,.ds 0x14a [(26,.dc 0x4ad2534ca71a81f)])]),(18,.ds 0x43c95 [(1,.dc 0x1674f5274387e)])]),(39,.ds 0x13e [(3,.s 0 0x2012400a124c00000 0x260001c0108008 0x102008260e08880 [(18,.ds 0x1c441c96 [(29,.dc 0x6393d43d063d8ef2547c),(23,.dc 0x20f6393d43d043d8ba2547e)])]),(22,.c 0 0x200c04044a002 0x2002400a184000042 0x200000022446428c0),(18,.s 0 0x26004320308000 0x1000021c4808042 0x120008260b40082 [(65,.ds 0x82993 [(38,.c 0 0x10000c0c0808002 0x20120008220300002 0x200000002c0840080)])]),(30,.c 0 0x10400e040808002 0x20120008024300042 0x2000000024480a8c0)]),(36,.s 0 0x200020a1104e08000 0x1000240001e000804a 0x12c5a028ca [(56,.s 0 0x201020a1100008000 0x18114a848 0x100001205242880 [(30,.dc 0xf73485d)]),(20,.s 0 0x6081100808802 0x20140142848 0x2124584a082 [(65,.dc 0x20a6505d)]),(18,.s 0 0x200020a020040804a 0x240011a4a08002 0x1225a400c8 [(30,.c 0 0x20000080041440042 0x2400022000804a 0x1245a48088)])]),(22,.ds 0x2c81e [(50,.c 0 0x2000002004444a002 0x400000100804a 0x4020241642880),(18,.ds 0x96 [(3,.dc 0x829675292f435033f8c525c3d),(1,.c 1 0x1060c1040002 0x200020a6204600080 0x2003c5208082)])]),(3,.ds 0x1e [(56,.dc 0x829675292f434fb318ad0f41b),(23,.ds 0xbd [(65,.c 0 0x302040808008 0x20024300380100000 0x20000000241148888),(18,.s 1 0x100281140088 0x20200c0908008 0x62a0341000080 [(37,.c 0 0x22a2140800000 0x20280300108008 0x2020241048088)])]),(18,.dc 0x8299459d4a4bd0d3fcc51f83d)]),(18,.ds 0x35c95 [(65,.ds 0x20a [(50,.dc 0x6510d314bf2587f0f40f),(38,.dc 0x20f590fc3147a0f40c)]),(6,.s 0 0x26204300308000 0x1042221e0800040 0x120020261b40080 [(44,.c 0 0x100120060840040 0x22104100308040 0x2024341048080)])])]
private def c14_10 : Cert := .s 0 0x1862a4940808002 0x2021812134a880 0x2018052a4c58428c2 [(47,c14_0),(59,c14_1),(61,c14_2),(28,c14_3),(58,c14_4),(63,c14_5),(27,c14_6),(54,c14_7),(57,c14_8),(33,c14_9),(36,.ds 0x126 [(52,.s 0 0x114410c24800000 0x184001c8010804a 0x9041100104a082 [(43,.c 0 0x110400421c08002 0x8008010a00a 0x90401481142088),(22,.c 0 0x14001800008042 0x43008440204a 0x9003100144a088),(41,.dc 0x17353d2629c7e)]),(30,.s 0 0x104080c01442800 0x2409086010800a 0x1445a4a88a [(55,.ds 0x20a6fd76 [(6,.c 0 0x8000044040a040 0x24410021300040 0x84401041008880),(3,.ds 0x1e [(11,.c 0 0x20084080444008000 0x4411420500008 0x80001061508880)])]),(6,.c 0 0x104000c40c08040 0x124410421302000 0x4010414428c0),(46,.c 0 0x20100080844c08002 0x2040082130a00a 0x100401041c42888),(65,.dc 0x829c4)]),(41,.s 0 0x1240205a1442800 0xa400098010804a 0x80001c05a4a882 [(46,.ds 0x173 [(20,.c 0 0x180001804808002 0x42080014a04a 0x180021101142880)])]),(22,.s 0 0x200a6080980408002 0x24410181042808 0x8000180524a882 [(6,.c 0 0x201080040a840 0x24400181200040 0x84411081442880)]),(3,.ds 0x1d [(26,.c 0 0x22400d84008800 0x180124010100100808 0x180184401484040080),(65,.ds 0x8291c [(50,.dc 0x1bd65cc52b8951f85c0f41b)])])]),(22,.ds 0x470b2 [(50,.s 0 0x20014030000600000 0x400004400804a 0x1001804124a88a [(55,.ds 0x1bf [(3,.dc 0x6f9a751d3f3d8d52bc7e17c1b)])]),(52,.s 0 0x10506880008002 0xb008440204a 0x9053a001442088 [(45,.dc 0x5cd6c529464acfb2c87c1a80f)]),(3,.ds 0x1e [(55,.ds 0x1bf [(11,.c 0 0xa00023a0040408008 0x80000712084000800 0x80018041008888)])])]),(52,.s 0 0x14786c00008000 0x18022008090804a 0x19052a401842082 [(29,.ds 0x51cef [(1,.dc 0x5bd6456d4a50d373f0ea1fc0c),(55,.ds 0x1bd [(13,.c 0 0x102a800000a000 0x79a4a0000040 0x905024810080c0)])]),(26,.ds 0x1945cd474fd2b34ca71e81f [(56,.c 0 0x110238000008000 0x706084108008 0x1051a084042080),(55,.dc 0x6f46f)]),(40,.ds 0x147 [(55,.dc 0x6f46f)])]),(3,.ds 0x1b [(53,.s 0 0x22a8840008008 0x2002079a404000000 0x20080522445040088 [(23,.c 1 0x412401040088 0x200024b0040808008 0x30a441808000)]),(29,.c 0 0x200022a09c0008008 0x712d20008800 0x8050a4c1040888),(21,.ds 0xad [(31,.dc 0x82945470fb),(65,.c 0 0x2000030a440008008 0x104718800200000 0x184000841048088)])])]
private def c14_11 : Cert := .s 0 0x43902008028584000 0x3000408014a01048 0x200001cf57880 [(53,.s 0 0x3002408015001002 0x102000800840004a 0xa00040101d4540c8 [(58,.s 0 0x8022000008451000 0x10a0408004800042 0x9480008008c54082 [(24,.c 1 0x80024000000540c0 0x80400001c01042 0x80a0000001055082)]),(23,.c 0 0x1022008009043000 0x220409000804048 0xb200001009856080),(57,.s 0 0x222008000416000 0x80a0408000040048 0xa282000015044080 [(1,.dc 0x7f9ab62977258861bc0c)]),(13,.c 1 0x2240100c004040 0x20004000154020c0 0x3020009011004082),(55,.c 0 0x10a2008008001000 0x20409000414048 0x308000101d414080)]),(58,.s 1 0x80408004a41482 0x4010240002c704000 0x82008008d95c02 [(63,.s 0 0x102008021881c00 0x8000408008780800 0x8402000009501480 [(60,.ds 0x1e4 [(19,.dc 0x1fb75d772f4b62b4a62680c),(1,.dc 0x1fe75d8a5dceb2c8a31740c)]),(1,.c 0 0x8002008008481c00 0x408021380c02 0x8400400009400082)]),(6,.ds 0xc62ec34 [(21,.c 0 0x11820080094c0000 0x100408000281440 0x14800000090454c0),(60,.dc 0x1e52f89b)]),(60,.ds 0x7949b [(16,.ds 0x83 [(29,.c 0 0x1082000000001402 0x400400020000402 0x1480400000010080),(56,.c 0 0x502000000101400 0x1100400000200000 0x1400000000110480)])]),(24,.ds 0xc6 [(23,.c 0 0x40002000000991400 0x400004000010d0800 0x402000001144c80)])]),(63,.s 0 0x1902008009083002 0x810040900050000a 0x9002001019f00080 [(29,.c 0 0x202000020001402 0x1000408001002c0a 0x9202009001003880),(57,.c 1 0x400011302088 0x102000000f00002 0x100408001882c0a),(10,.c 1 0x9000400019002008 0x8002009000e00080 0x1000009009a0248a),(11,.s 0 0x9002000008501800 0x110040900080080a 0x8100009019d00082 [(59,.c 1 0x9002400019100000 0x8000009000d00880 0x1002009009000882)])]),(57,.s 1 0x2400014704080 0x100408025ac2800 0x420020080015d6840 [(1,.s 0 0x202008000484402 0x2000408035380400 0x2200400015056882 [(66,.c 1 0x200400010304002 0x2008001742080 0x200008001046c82)]),(3,.s 0 0x423000080200d0c00 0x2002408000504408 0x202000014f54880 [(24,.ds 0x1bd314be2b89c254841d85c [(10,.dc 0x2146f8c72e8b22b4961d457)]),(55,.c 1 0x400030304088 0x42002400004410008 0x42000008024394c00)]),(10,.s 0 0x2202000000416440 0x42000400034a00440 0x282408011a44080 [(56,.c 0 0x302008000204000 0x2100408015000440 0x2200000011256480)])]),(24,.s 0 0xc0102001020784000 0xc018040000088144a 0x80001021b47c82 [(59,.c 0 0x880001000810442 0x2400000714040 0x82001001d44c82),(16,.c 0 0x102000001411402 0x10040002030000a 0x82001021b01480)]),(1,.c 1 0x240003c704000 0x8004010042d3880 0x2009000554c82),(10,.ds 0x54 [(60,.s 0 0x2400014e00440 0x1800000000042448 0x1000401014a56080 [(29,.dc 0x6fceb1b81e),(56,.c 1 0x401014254080 0x1002400004202008 0x1000001000056448),(55,.c 1 0x2401000414048 0x8004000142020c8 0x1014614480)]),(55,.ds 0x6f525 [(16,.dc 0x1bf4fd27394ad21057),(13,.dc 0x2135dd3d3acd31a834)]),(36,.c 1 0x24010080440c8 0x400034e12048 0x2000001034a44480)]),(55,.ds 0x6f525 [(16,.c 1 0x80000409038200088 0x802400000501008 0x2009000710080),(13,.dc 0x8513d3bc6a),(11,.dc 0x7bc5c)]),(36,.ds 0x125 [(13,.c 0 0xc3002000008502000 0xc3100401024000040 0x102001038f04080)])]
private def c14_12 : Cert := .s 0 0x4802100480093040 0x1a01094a0b10042 0x6182009215800082 [(27,.s 1 0x2880528c8 0x18200908080104a 0x1a0009208892c02 [(59,.ds 0x7b5dc454fd15c35 [(26,.c 0 0x8000068c000402 0x4802000080000402 0x4082009208040880),(21,.c 0 0x802000088000442 0x6000000680210442 0x2082009608050080)]),(37,.ds 0x4b0d4 [(61,.s 0 0x1220000080c2800 0x41a000200088000a 0x2080002208842882 [(10,.c 1 0x2208242088 0x182002000a00002 0x218000020880240a),(21,.c 1 0x4002000208200088 0x40800020000c2008 0x180002200240082)]),(21,.c 1 0x2002208200448 0x800020002d2080 0x1800082000404ca),(3,.c 0 0x122008008880c00 0x40a000a0000c0c08 0x8200220c050080)]),(26,.ds 0xd41741e [(34,.s 0 0xa2008008081c02 0x40200084000c2c08 0x8000140c042082 [(58,.c 1 0x8000000c040082 0x2000404001000 0xa0008408080c02)])]),(61,.ds 0x7d1ed705a9454fd2b057 [(19,.c 0 0x200200048800000a 0x6000000680280000 0x8000120888008a),(3,.dc 0xda2b83e)]),(34,.s 0 0x2200000808144a 0x40200004002d2c00 0x800094088528ca [(58,.c 1 0x22000408250800 0xa0008000a81080 0x80008400850cc2)]),(21,.ds 0x1f4705b93f4af0d40d [(19,.c 0 0x82008208080000 0x400000808028004a 0x4800012880000ca),(58,.c 0 0x2000088051442 0x4180008080200442 0x580008208050080)])]),(57,.s 0 0x222008400492c00 0x4020008090b80c48 0x6202000215a00080 [(29,.c 1 0x4000008021042888 0x6002000600010008 0x2000008681052cc2),(56,.s 0 0x302008000050800 0x4100008080300448 0x2200000295150cc8 [(13,.dc 0x7b1c26393f3f06f15034)]),(1,.ds 0x1f33fce52aca715c0f [(18,.c 1 0x2020000495340080 0x222000200700000 0x2200008695000402)]),(55,.c 1 0x20020000951000c8 0x4000000480712048 0x6020008015280c80),(18,.c 1 0x20000006951400c8 0x4002000080f00048 0x6020008615a00400)]),(58,.s 1 0x180008024a40082 0x22000225281c00 0x1a0108681890c42 [(20,.ds 0xa4 [(26,.ds 0x35c5d [(19,.dc 0x1664f52e45c9d),(37,.c 0 0x182008200100002 0x450000a004000002 0x4480000200140880)]),(37,.dc 0x7158a4acc62ec9621c3e0d00d)]),(22,.dc 0x12c2cc66),(37,.ds 0x12c [(29,.c 1 0x2000221000880 0x8000a020050000 0x80008201040cc2)])]),(11,.ds 0x4a85c [(22,.s 0 0x2103080400842 0x600010029400104a 0x208000b215001880 [(59,.dc 0x1f67b5db6fd3f49d0d394d5)]),(6,.ds 0x3ec33 [(29,.dc 0x6f4ef)]),(31,.ds 0x3ec1b [(29,.dc 0x7cdec6f98a4f9263f0ef1740e)]),(3,.ds 0x1b [(29,.dc 0x7cdef6f58a4f92f498ee)])]),(37,.ds 0x12a20854 [(19,.c 0 0x8200a000c80002 0x4000008000380048 0x6080002215a00082),(18,.ds 0x2e8b725c0c [(56,.c 0 0x210000a001040400 0x6002008000100448 0x4002002215240080),(3,.c 0 0x200200a014e00400 0x6020008220100408 0x20002235b40080)]),(13,.ds 0x1ec3486d [(28,.c 0 0x1a0008000502402 0x412200a000000040 0x4082000210100482),(22,.c 0 0x200200a004400442 0x4020008000202402 0x60800022050020c0)]),(22,.c 0 0x2082002001410042 0x6020008000010448 0xa000a215200482),(3,.ds 0x6b01b [(29,.dc 0x1ec6f4ef),(21,.dc 0x1ec31cad)])]),(10,.s 0 0x2082009400c10442 0x6000000634210048 0x80009235a42482 [(56,.ds 0x1c621454 [(24,.c 0 0x100100201012048 0x4002100000210440 0x2001201042488),(44,.dc 0x1c75990d394d52b4962186e)]),(59,.c 1 0x6000000215240480 0x4082009000e00002 0x2080109615810442),(44,.ds 0x164 [(61,.dc 0x59854)])]),(22,.ds 0x2dc97 [(3,.s 0 0x80022000001491000 0x840a01090000c0008 0x82109215241080 [(61,.dc 0x1ee62925438ff),(31,.dc 0x2196293e498ff31cb621062)]),(1,.ds 0xc [(16,.dc 0x1f377daf629262d886)]),(55,.s 0 0x2002100095411040 0x84820100080290040 0x828a0009015081080 [(13,.c 0 0x80109080402040 0x4022100080200040 0x6082009015000080)])]),(18,.ds 0x1f76293e498a62581f [(56,.dc 0x1c4598fb2bca30cc1b),(23,.c 1 0x20000006811400c8 0x4002001080901048 0x6000109601800000),(59,.c 0 0x2800100695000042 0x4002100080300042 0x6002009615040080)]),(3,.ds 0x6bd8a498ef2f8ae27c1b [(55,.c 1 0x86000000035080088 0x4022009000301008 0x2020109495310080)])]
private def c14_13 : Cert := .s 1 0x8002041088044088 0x2040042684811048 0xa0400096040d4cc0 [(13,.s 0 0x2002040488006400 0x4a180009084800442 0x182019208a04082 [(53,.ds 0x6b12b [(54,.c 1 0x800200300c8040c0 0x802005a004002040 0x20019000804082),(61,.c 1 0x22001008824002 0x20052600002080 0x2000011200826082),(17,.c 1 0x800201220c020040 0x808004b4048020c0 0x80019208800082)]),(54,.c 1 0x201200ca040c0 0x4004b004002040 0x40019080a04482),(17,.c 1 0x800201228c2000c0 0x800004b484822042 0x42000019200a20082),(37,.c 1 0x800201200ca040c0 0x4a000002204002040 0x42000018200a04482)]),(55,.ds 0x1be510ff [(17,.s 1 0x82009004220080 0x5240c200008 0x20800190880100c8 [(58,.ds 0x5f [(66,.dc 0x84dbf5192c4545e),(53,.dc 0x759bf555464f4d320c34)]),(11,.dc 0x1543f0d317c1c)]),(58,.ds 0x6b4ac [(66,.dc 0x1d66fd163f83f),(14,.c 0 0xa2008008081c00 0x2004a484280c40 0x48000048c0040c0)]),(21,.c 0 0x42800010488094048 0x2002042480211440 0x82019008005488),(14,.ds 0x34c77 [(6,.c 0 0x822000008085c00 0x20042480000c40 0x8204b488004080),(61,.dc 0x1e976dad)])]),(17,.s 1 0x8002009084a200c0 0x800005248c00004a 0x19008a1088a [(61,.dc 0x1ed51927438da2fc8f1781c),(58,.ds 0x215715ad5190f21c5f [(1,.c 1 0x8002010288200880 0x8400002484030000 0x400058200220882)]),(33,.ds 0x10f [(1,.dc 0x871780d)])]),(40,.ds 0x144 [(1,.ds 0x3f4ac1780d [(19,.dc 0x1b14bc9b),(58,.dc 0x75db662d474b116350922183f)]),(21,.s 0 0x42900010488080048 0x2002002480201440 0x2011008051488 [(58,.c 1 0x400012008240080 0x40002002000291400 0x4020104800014c0),(54,.c 1 0x802011008040088 0x40800012000291008 0x20000030802414c0)]),(31,.c 1 0x802011008040888 0x140900010004881008 0x1401000010800d08c0),(58,.dc 0x851d66c5ad518d325c34)]),(1,.ds 0x12c26c0d [(11,.c 0 0x802042088005002 0x4a440040684000002 0x2442009608004880),(21,.ds 0x1d72b086 [(31,.ds 0xfd [(39,.dc 0x224851fc76dd16c4fe2bc3f)])]),(58,.ds 0x1d6 [(63,.c 0 0x22008008081402 0x46004a680080400 0x8440000608000082),(18,.dc 0x75db662d16438d62483f)])]),(58,.ds 0x1d6 [(63,.dc 0x1fc75db16b557438ae),(18,.dc 0x6d93f4590e3f4d32b0970fc35),(21,.ds 0xac [(31,.c 0 0x40102000208091040 0x40140008080280000 0x4400082082140c0)])]),(21,.ds 0xac [(31,.dc 0x1ed2bc9b21834),(3,.dc 0x1ed4b09b2181f)])]
private def c14_14 : Cert := .s 0 0x41840148020092802 0x900214a085001442 0x42010011a17c80 [(61,.s 0 0x2842000000083400 0x20201520a0b00402 0x42143080840882 [(57,.c 1 0x220010020b44082 0x220400a0302008 0x200050080886c0a),(3,.c 1 0x51020344088 0x2152080801008 0x201030a0b84c00),(14,.c 1 0x22001020304080 0x8201420a0b83002 0x143080804c82)]),(53,.s 0 0x144204800000300a 0x922015b004010042 0x86401030040560c8 [(24,.ds 0xc5 [(14,.dc 0x7558f591524a925318ba19c34),(23,.c 1 0x2050001042088 0x8200153000811048 0x82201010010520c0)]),(28,.c 1 0x8220113010054080 0x1022058000003008 0x920014b00005604a),(23,.ds 0xbd [(18,.c 1 0x20059000040088 0x1202052000801008 0x1222109000000040)])]),(58,.s 1 0x480000100243500c0 0x21520a0b01002 0x4800014a084890c42 [(60,.ds 0x79477 [(19,.c 0 0x1042000000080002 0x9000002084b00042 0x442012004a04080),(10,.c 0 0x440002004800442 0x1002010020200442 0x9442000000054080)]),(14,.ds 0x77 [(42,.c 1 0x2040020384000 0x40005a01880 0x2000001104cc2),(24,.c 1 0x1020a0b04082 0x2000021381c00 0x40000102081884c42)]),(24,.ds 0x84d8e3189b20c66 [(63,.c 1 0x2000021380c00 0x8000002020b01080 0x8000140081080c82),(6,.dc 0x62c9e18c5e15835)])]),(57,.s 0 0x20000948004c2 0x82000100a0354442 0x8240008015856880 [(19,.c 0 0x42048001080002 0x820004808410004a 0x8242010015a04080),(66,.ds 0x851b651cfb2fcae2543d06c0f [(10,.c 0 0x4200800100240a 0x40200000000040402 0x240018011a46088)]),(42,.ds 0x1532b81b [(29,.dc 0x1b6638ea318952143d),(20,.dc 0x6d954394d5318bd1b85e0f433)]),(3,.c 0 0x42008025800c00 0x8200008080150c08 0x8242010011254080)]),(18,.s 1 0x42010021240080 0x120a4b0144a 0x104214808110044a [(28,.s 0 0x1800152010001402 0x104214008010004a 0x42019010040480 [(66,.c 1 0x119010140088 0x42012000101008 0x42109080040402)]),(36,.s 0 0x41042040005801000 0x418000500a010044a 0x420010811404ca [(21,.dc 0x768ab)])]),(20,.s 0 0x49800149004093042 0x104215800110000a 0x480420010158140c0 [(37,.s 0 0x1042008001092800 0x900001a00410484a 0x4201001190408a [(66,.c 0 0x40042000000000002 0x1201090400a 0x4200a011806880)]),(11,.ds 0x5c [(1,.c 0 0x1042148015001002 0x49800158000104002 0x8040011015104880)])]),(36,.ds 0x126 [(13,.ds 0x84de7548fc1a854 [(29,.dc 0x1fd3ac34)]),(3,.ds 0xd61701b [(63,.ds 0x7f5e754d25398ba2b89c18854 [(29,.dc 0x18a55cfc3acc617c1e)])])]),(3,.ds 0x1701e [(16,.c 1 0x40018031200088 0x2052020a01400 0x42108081011408)])]
private def c14_15 : Cert := .s 0 0x423020004a0094040 0x2020010494b30440 0x202008015866c80 [(63,.s 0 0x222008000c80c02 0x8020008481182c08 0x200000691a0208a [(29,.c 0 0x484a002040a 0x8202040480000000 0x202008201022c8a),(56,.c 1 0x2000211320080 0x100040080302008 0x48291002c88),(42,.c 1 0x220002011a0c08 0x10f02088 0x20040211a80c82),(17,.c 1 0x22000281120808 0x490f02088 0x20008211a00882)]),(55,.s 1 0x420200100343100c0 0x220104a1702008 0x42000008485092c48 [(42,.ds 0x157 [(17,.dc 0x18a554e63188a20c6b0f837),(24,.s 1 0x40001082888 0x22040020704008 0x20000021386c40 [(16,.dc 0x21456)]),(14,.s 1 0x20000005040c8 0x40034202048 0x22000034784c00 [(61,.dc 0x1ef629543b8b32b83f)])]),(17,.s 1 0x22000031220080 0x40020018024712008 0x2002018481522048 [(11,.dc 0x3aca417c1c)]),(14,.ds 0x77 [(24,.dc 0x2146b4ee2b8a61d834),(13,.c 0 0x2202000480406440 0x420a00080a0100440 0x282008014304080)])]),(42,.s 0 0x302000020c04442 0x400000d2c4a 0x22020002150d6880 [(53,.s 0 0x202040204410042 0x20040010824002 0x2000002158760c0 [(61,.c 1 0x20004000086400a 0x2040200402088 0x2200000200806082),(3,.c 0 0x22000000c24000 0x220040000050008 0x202000215074080)]),(21,.s 0 0x3020000004d4000 0x1000400002a044a 0x2000002010764ca [(61,.ds 0x1ed [(13,.dc 0x1cf6388e1dc6a1580c)])]),(17,.c 0 0x2100040035c20002 0x20204000010004a 0x2202000215032880),(20,.dc 0x7115228c33)]),(1,.s 0 0x2202010480414002 0x1420200084a10d2800 0x2000182152c6882 [(10,.dc 0x885ed4f11734cc52b8871500c),(20,.ds 0x884a3 [(66,.ds 0x2144f51743ce7314951b45d [(17,.c 1 0x10211122880 0x202010400100000 0x202008201002882)]),(17,.c 0 0x8400032802 0x202018000100800 0x2202000215020082)]),(17,.c 1 0x42002000235020080 0x40020018424612800 0x2020018291200882)]),(22,.s 0 0x220080004d2c00 0x220018080284448 0x2200010215656880 [(66,.s 0 0x40202010200400000 0x40000000090224008 0x200018211266880 [(10,.dc 0x43cae1d857)]),(17,.dc 0x18e43cb2238821a85c)]),(33,.ds 0x10d [(18,.c 1 0x20000002951404c8 0x20080a0b00048 0x42120008235a00400),(3,.s 0 0x40320008024a80c00 0x22008080124c08 0x2202000215a24080 [(16,.dc 0x1cf638c62e8ad23887)]),(39,.c 0 0x40120008034aa0c00 0x222008080104c40 0x202000214a36080)]),(3,.ds 0x1b [(53,.c 0 0x2002008401030008 0x2220010400054000 0x200008015864088),(21,.dc 0x1cf514fb318ad25c8e1dc56)])]
private def c14_16 : Cert := .s 0 0x419021480000a1402 0x100014848055284a 0x2010610473c80 [(53,.s 1 0x510100200ca 0x8002152400055008 0x802010b400074042 [(13,.c 1 0x22003000024040 0x126104020c0 0x1020159210004082),(33,.c 1 0x8002001000474048 0x22100010c8 0x9000149210454082),(22,.dc 0x1272cc66)]),(63,.ds 0x1fb [(37,.c 1 0x8000002210022880 0x800200200050040a 0x100008200182c8a),(36,.s 1 0x109012048a 0x802000280583008 0x8000416000a3c02 [(56,.c 1 0x2000290120088 0x8000001080103408 0x9000041210000c80),(60,.ds 0x1e5 [(34,.dc 0x79ddb63c9b1ac63)])]),(3,.dc 0x1701f)]),(37,.s 0 0x401020000104a4000 0x4010001a00018044a 0x18010176c8a [(55,.c 1 0x20100101240c8 0x80002000512048 0x8001a010084c80),(33,.ds 0x10d [(18,.dc 0x79ce529897158360780e),(60,.ds 0x1e4 [(19,.dc 0x4bd0e394a32787506c0c),(56,.dc 0x1c26392f39ca31dc5c1581b)])]),(60,.ds 0x1e4 [(19,.dc 0x639454bce52d8a62687506c0c),(56,.c 0 0x102002000030400 0x1100000000142848 0x1002010010066c80)])]),(55,.s 1 0x800090901004c8 0x8020000801a7048 0x82109400034c00 [(42,.c 1 0x2040010024088 0x800041000593048 0x2001000534c40),(40,.ds 0x779b962d4649cb32786e19857 [(66,.dc 0x6f98a51d2644ce72286b19c3e)]),(22,.ds 0xb7 [(17,.dc 0x1e57653d2cc83)])]),(14,.ds 0x75 [(36,.s 1 0x10901040ca 0x2000280481448 0x41600185c02 [(13,.c 0 0x41100041400406002 0x41002040080100440 0x102001210004482),(60,.ds 0x1e5 [(34,.c 0 0x1802000000081402 0x41010444a 0x1002001410004880)])]),(33,.dc 0x18f398771b45d)]),(36,.ds 0x127 [(13,.dc 0x21771d122c86a),(34,.c 1 0x1008000110100e0088 0x80201000010144a 0x1000000014001f0c42)])]
private def c14_17 : Cert := .s 0 0x419021400200a1402 0xb020152484310042 0xa00200a485073cc0 [(46,c14_11),(62,c14_12),(27,c14_13),(54,c14_14),(57,c14_15),(28,c14_16),(23,.s 0 0x1002148401033c00 0xc1820148280180848 0xc08220102018a5480 [(61,.s 0 0x220010008a5c00 0x8201524800c0c08 0x2000143680864080 [(13,.dc 0x7b1ab514fb28c6d),(20,.c 0 0x1000001434008e1800 0x802150400104808 0x1020020012001e4080)]),(18,.s 0 0x2142481801440 0x40c20110680100048 0x402019201141488 [(60,.dc 0x1e618857)]),(63,.ds 0x865fd75dab5492a494ba1bc1f [(19,.c 0 0x400140600180008 0x9002142481000000 0x1402009201900088),(34,.ds 0x117 [(59,.dc 0x1fb79dda4f51431cbd)])]),(37,.ds 0x12a [(13,.dc 0x2198513f434c72e8761b457),(58,.ds 0x21375ca7 [(19,.dc 0x7989c),(53,.dc 0x79dd56b18f434c72f876)])]),(58,.ds 0x849d745c9a [(53,.c 0 0x402100400035040 0x1020158400810040 0x1400048201824080)]),(36,.ds 0x125 [(40,.ds 0x147 [(66,.dc 0x8505f)])])]),(58,.ds 0x7553c31875 [(18,.ds 0x43497 [(26,.c 1 0x20012284140080 0x102002484401400 0x1022158200101402),(22,.s 1 0x400052200240080 0x204a001601400 0x400118281001442 [(53,.c 0 0x1402148000401002 0x102015a200000042 0x420010201440080)]),(6,.c 1 0x20020810414c0 0x1200126a0300040 0x1022158221301400)]),(11,.ds 0x5c [(55,.ds 0x6fd4534833 [(34,.dc 0x79d3f450c7),(22,.dc 0x21334cb2)]),(22,.c 0 0x1002148001421802 0x4900014a284000840 0x40400010201025082),(33,.dc 0x7ed8f4ad0d3ecd329c770cc0e),(1,.dc 0x1fb514fb3485f)]),(55,.s 0 0x2002485031440 0x10a01480a0300440 0x1482158001025080 [(66,.c 0 0x40002100480021400 0x400112480704000 0x482018001525480),(19,.s 0 0x1002140480080000 0x400152484704000 0x1482018001504080 [(6,.c 0 0x1082008001480000 0x142480380040 0x148015a401204080)]),(22,.s 0 0x1082148080410040 0x20100085231440 0x1480058005025480 [(37,.c 1 0x20120042240c0 0x108000a005410040 0x10a0018001204480)])]),(22,.s 0 0x10021480014a1402 0x49000142084014042 0x40001a2810b5480 [(53,.dc 0x1af6393c4ad0f20875),(21,.dc 0x849d76393c4acfb2dcad26882)]),(33,.ds 0x10d [(14,.dc 0x6bd2b43cfb34caf29c33)])]),(55,.ds 0x6f5253185c [(13,.ds 0xeb2c86a [(66,.dc 0x21459c77),(14,.s 0 0x3022009020704000 0x300014a484002040 0xa01414a1306080 [(10,.ds 0x54 [(60,.c 0 0x1002000400402440 0x80003024200440 0x1082003000004080)])])]),(3,.ds 0x1b [(53,.s 1 0x152400014088 0x2002050005421008 0x202010a405035000 [(36,.dc 0x1ed6b92645485)]),(21,.s 1 0x510002a4088 0x82058001401408 0x80109481215480 [(37,.c 0 0x430020080000b0400 0x300001a000604008 0x82010001424488)]),(22,.ds 0x1ee6296754cd62c89c21077 [(60,.dc 0x18e51d2b3ecd32dc9a2081f),(66,.dc 0x6396451d3c4acfb2dc1f)]),(14,.ds 0x77 [(61,.c 1 0x10a0184088 0x2142480101808 0x2000143400004c80),(26,.c 0 0x2102404081c00 0x1080048080180c08 0x108014b404004080)])]),(14,.ds 0x2d876 [(10,.c 0 0x3082148000400440 0x42800002425000440 0x108014b405204080),(12,.c 1 0x200010a43040c0 0x82008085401040 0xa0149421305800),(24,.c 0 0x82142401400800 0xc08201404a0180840 0xc08a0003021284080)]),(22,.ds 0xb2 [(66,.dc 0x851bf629672b45d),(19,.dc 0x79d8a599534b8fe358c727036),(59,.c 0 0x2002100085430440 0x1800150080210840 0x3080049005220c80)])]),(22,.s 0 0x1002148001423402 0xc982014a284080042 0xc08220012010f1c80 [(61,.s 0 0x20220000004a1c00 0x820052280082c08 0x2800011200067088 [(44,.ds 0x6ad642ac56 [(19,.dc 0x2b49f06c0c),(1,.dc 0x7bddb50cae1d86d19c5d15c0c)]),(21,.dc 0x1ec3f0ab27c670780e),(1,.s 0 0x2002040080421402 0x820053080044002 0x2000003200067c80 [(19,.dc 0x1ef54d464ad25438fb27875)])]),(40,.ds 0x147 [(66,.dc 0x848fc2dcab1bc1f),(3,.s 0 0x220000014a1c00 0x201120800d0808 0x103085271480 [(60,.c 1 0x1000000110000f0888 0x2012004601008 0x20003084211c80)]),(21,.dc 0x865da515272dcad2689721c62)]),(14,.ds 0x2b475 [(11,.c 0 0x180214a000405002 0x4100014908400004a 0x40002001205404880),(3,.c 0 0x41022148000400008 0x40020002285081400 0x1000149201285488)]),(3,.s 0 0x220080014a1c00 0x80201430800d0808 0x800010b205271480 [(66,.dc 0x8505d),(60,.c 0 0x220000046a1c00 0x1020002280080c08 0x9000001204271088)]),(21,.ds 0x2b482 [(18,.dc 0x8661376d8a4bd0e3fcc725c36)])]),(14,.ds 0x13c43476 [(10,.ds 0x4ac57 [(34,.c 0 0x100200800000244a 0x42800000425000442 0x3000009405206088),(3,.c 0 0x4210010b020204400 0x3002048000000408 0x1002103205204080),(36,.c 0 0x2100040204002442 0x41902000021000002 0x30020012052044c0)]),(12,.s 0 0x1002148400205002 0x1411200490a010004a 0x142120101625204080 [(11,.ds 0x5c [(1,.c 0 0x1002148080105002 0x43000148625000002 0x2000001681104880)])]),(3,.c 0 0x100214a400204800 0x411201490a0180808 0x42120003625284080),(36,.s 0 0x9200414a0384000 0x41002040485000040 0x1022001221306880 [(61,.c 0 0x2002001480104002 0x1029200404a0280000 0x100920001220186882),(1,.c 0 0x41800040621082802 0x1022040080104002 0x2001605206880)])]),(3,.ds 0x1253181b [(53,.c 1 0x2002050605020008 0x8000053000051088 0xb000109605050080),(21,.ds 0x7b16754d454f10d2b497 [(36,.dc 0x1fd79d434510f3f0af25484)]),(33,.dc 0x1ed4f127434fb354972145c)]),(33,.ds 0x4f10d [(18,.c 1 0x20000022850404c0 0x20030a4301040 0x3000149221300402),(36,.ds 0x127 [(61,.c 1 0x2002000220320080 0x1020383c00 0x2000041280000c82),(31,.dc 0x7ed8f498fb34cc72b88519c33)])]),(36,.ds 0x494c6 [(13,.c 1 0x3002010021320000 0x8000051424302080 0xb0000010850004c2)])]
private def c14_18 : Cert := .s 1 0x4000552490040088 0x2400043100010144a 0x41c3d80140442 [(38,.s 1 0x400200380001404c0 0x40040404610400040 0x60578690100402 [(56,.s 1 0x4000414210040080 0x24000064080100440 0x20100418290100440 [(44,.dc 0x20970d655394743cf619835),(30,.dc 0x174551444cd0f3d866),(12,.dc 0x7c57729066)]),(65,.s 1 0x20450490140080 0x20020014200501400 0x21000548690001402 [(57,.ds 0x73c55 [(30,.s 0 0x20220008440440400 0x402044c000100402 0x4200450250040082 [(54,.dc 0x1b7)])]),(30,.ds 0x825f46bd74550f629c66 [(34,.c 0 0x20000008450001402 0x502001c000100402 0x5000004050041080)])]),(57,.s 1 0x44040440610040080 0x4402007c000500400 0x60438690100442 [(30,.s 1 0x42000500400400c0 0x4040454610400000 0x240408650000442 [(20,.dc 0x1f1554a4)])]),(30,.ds 0x2115d13d438f7 [(34,.c 1 0x4050141080 0x2001c400100000 0x20018050001442),(12,.dc 0x6b1775110f3d8a419836)]),(12,.ds 0x66 [(53,.dc 0x1f4795a952d3d4d10e39837),(20,.c 1 0x40404610140080 0x1007c000101000 0x50558610000042)])]),(39,.s 1 0x4000408010540088 0x4214402540001008 0x2100081c0541442 [(35,.s 1 0x40404000d00400c8 0x800402880101448 0x4060008850100400 [(66,.ds 0x6dda75d92e46cfe3dcb729055 [(57,.c 1 0x2004000d0040088 0x40000408080500008 0x200008840540400)]),(22,.dc 0x1f7388b625855)]),(54,.c 1 0x640001d0040080 0x82400a18010140a 0x4004000805010044a),(33,.ds 0x83d0f [(32,.ds 0x104 [(3,.c 1 0x4000000310040480 0x400000a100501008 0x40100008210500408)]),(30,.ds 0x1f64f4f6398a424834 [(22,.dc 0x7d0e225837)])]),(65,.ds 0x20b [(50,.dc 0x20f7c53d3d8a4)])]),(54,.ds 0x1dc [(53,.c 1 0x400500500000c8 0x202001f3000041008 0x1240103840040042),(66,.s 0 0x400400200d0000402 0x20011308014040a 0x240123950040080 [(12,.ds 0x5912547d0725467 [(52,.c 1 0x101090140088 0x3088010100a 0x40000131000040002)]),(52,.c 1 0x200103090140088 0x40000030080100008 0x200133800040402)]),(57,.dc 0x739543fcf6),(60,.s 1 0xb0050041080 0x80409208010044a 0x10000209d010144a [(36,.s 1 0x8000110101004ca 0x8000b00c0041008 0x10000019c0140442 [(50,.c 1 0x30050141088 0x20054011000100008 0x20050021050001442)])]),(30,.s 1 0x800010050101088 0x41d2800140008 0x800142040041442 [(36,.dc 0x15449ca7)])]),(57,.ds 0x1cf3dcb3 [(20,.ds 0x825c970d54438e62481f [(66,.c 1 0x210010140140088 0x430610100008 0x210400f50000002),(30,.c 0 0x20304080c40040000 0x4104440c0010004a 0x4200450250040082)]),(33,.s 1 0x4000040210040088 0x242100e0140400008 0x2100003d00004c2 [(50,.c 0 0x4020040440442 0x2421000000000044a 0x20210020250440080)]),(52,.c 1 0x4000470010440088 0x441044d0c00000008 0x400000a0080440442),(10,.c 1 0x4000470050440088 0x43044d0d00000008 0x2000a0140440442)]),(60,.s 1 0x44024801400c8 0x200000b0210501448 0x1004412e90001402 [(32,.s 1 0x4122100410c0 0x2000042240050044a 0x100003031010140a [(36,.ds 0x49c1c [(41,.ds 0x14b [(34,.dc 0x116)])])]),(30,.ds 0x1945d12c44cf6398a71981f [(43,.ds 0 [(34,.c 0 0x182000004000140a 0x20080410100400 0x100000145004008a),(36,.ds 0x49c1c [(33,.c 0 0x1000080040040000 0x1000001000000000 0x1250040080)])]),(6,.ds 0 [(50,.c 0 0x1000000040041440 0x4001000500440 0x1000011250540080),(36,.s 0 0x1100000c50401000 0x1020410a00100440 0x20011250141480 [(59,.dc 0x1da)])]),(36,.ds 0x6bd4449c1c [(50,.c 0 0x2100000004000140a 0x4001000540400 0x100001125054008a),(33,.s 0 0x2102000004000140a 0x820001000540400 0x100000125054008a [(56,.dc 0x1c2)])])]),(52,.s 1 0x800412490040088 0x8000b100010144a 0x104403c90100442 [(33,.s 1 0x2901414c8 0x100a3080500048 0x1010003210001402 [(50,.dc 0x1e1685922dca725c631543e)]),(22,.c 1 0x4010904400c8 0x80043208000144a 0x40b1800440402)]),(36,.ds 0x5d1263f0a6 [(50,.c 0 0x21000030210401402 0x100400000010004a 0x4011210041480),(34,.c 0 0x210000a000010144a 0x1820010410000002 0x14101404c8)])]),(33,.s 1 0x2101414c8 0x240100a0140500048 0x40141403d0001400 [(37,.ds 0x4b00d [(20,.ds 0x1f171d5d53d2b4140f [(52,.dc 0x855a1)]),(3,.c 1 0xa0140440088 0x20000082310000400 0x40120020250400408)]),(1,.ds 0xd [(50,.c 0 0x24010020040001402 0x4001000540402 0x4010001250540080),(36,.s 1 0x24010000310001080 0x40000e1100540000 0x20010001280541402 [(30,.s 0 0x20800080040001402 0x44000041000540402 0x800001250541080 [(53,.dc 0x1ab)])])]),(36,.ds 0x127 [(32,.dc 0x20f7d153414b729c37),(30,.s 0 0x40904080040001440 0x40000c1000540408 0x12505410c0 [(53,.dc 0x20a6b15a),(65,.dc 0x20f711942d89618857)])])]),(30,.ds 0x16556d5546d153d8b6 [(37,.dc 0x15d4ad1d),(65,.ds 0 [(35,.dc 0x83d54)])]),(22,.ds 0xb3 [(12,.ds 0x67 [(52,.c 1 0x104010804400c8 0x44b0890001048 0x10171010401002),(36,.c 1 0x4000451010440088 0x240044f0900001008 0x4001980440042)]),(52,.c 1 0x4010553010000088 0x40044f0800440008 0x10123080440442)]),(52,.ds 0x1db [(66,.c 0 0x40010502c00000402 0x3089010140a 0x10533410041080),(56,.dc 0x7dda75dd5b55d263f4a415435)])]
private def c14_19 : Cert := .s 1 0x455a088a40080 0x601044e20a4400040 0x60000098804a004c2 [(34,.c 1 0x1030000169340080 0x20020038424b01402 0x410100b8149801442),(53,.s 1 0x200005d20040400c0 0x10000f0049c00002 0x2102050a04d000042 [(33,.ds 0x43866 [(44,.dc 0x82dac5955b318bf0d40d),(37,.c 0 0x210200a8049440000 0x402000a004800042 0x5400000249840082)]),(35,.s 1 0x20030048440080 0x20020512804001040 0x2100056a04c400040 [(24,.c 0 0x460020840401000 0x24020552000000040 0x204401220414400c0)]),(12,.ds 0x63 [(22,.c 0 0x210001e8044401042 0x5420558000000002 0x44004100450410c0)])]),(32,.s 1 0x47a000841482 0x6000044202c500040 0x21000038108d01442 [(44,.s 1 0x400000001050410c0 0x40500030224d00440 0x400110301101402 [(65,.dc 0x1f4)]),(56,.ds 0x70d0f [(24,.c 0 0x500020300100400 0x24000452100001040 0x204000022011414c0),(26,.c 1 0x4400450208040080 0x400047a004101400 0x1400028300100480)]),(24,.ds 0x85d4b43cc62ecb3 [(40,.c 1 0x10121140080 0x440012020d01000 0x440000101400442),(20,.dc 0x855765552e41063)]),(33,.ds 0x10f [(22,.dc 0x21735cb3)])]),(20,.s 1 0x400044820050400c0 0x405000b0804900040 0x140457a001100002 [(65,.s 1 0x20004442200140080 0x104442841801002 0x21100108241100002 [(40,.c 0 0x20544002840001000 0x1104110800900002 0x1440100041840082)]),(33,.ds 0x52d0f [(30,.dc 0x745c6651544acf634c630dc0e),(12,.dc 0x71863)]),(30,.ds 0x3d866 [(50,.dc 0x799d16553f34ca418c0e),(46,.c 0 0x41100000844801002 0x500480800100042 0x41400408041040080),(37,.c 1 0x1000098001140080 0x40000092044900040 0x41100008841000042)]),(12,.ds 0x63 [(56,.dc 0x1c65d15b)])]),(60,.ds 0x1e5438bb19c57 [(30,.ds 0x799955754443cf62f8ac0e80e [(37,.c 0 0x1100000860c40402 0x20040082804200442 0x214400902400400c0)]),(52,.dc 0x1a61983a)]),(33,.s 1 0x414228c240080 0x10406a0a1c01402 0x400000882052014c2 [(65,.ds 0x20e5953d3dcdf198560e80d [(21,.ds 0x654fd2b00f [(39,.c 1 0x1040000c8440000 0x20004002280201080 0x100008240600482)])]),(52,.c 1 0x10a08d041442 0x5000222a4c000c0 0x404040c8201001482),(30,.ds 0xf7 [(39,.ds 0x13d15437 [(66,.c 0 0xa048c41402 0x40000008000200402 0x40400000248440080)]),(10,.c 1 0x10220d240080 0x401040c2064e00000 0x100000261c004c2)])]),(52,.ds 0x1a7578c72ec67 [(66,.ds 0x84cbe [(22,.c 0 0x10502880001402 0x40400030080400402 0x41053a001440080),(41,.c 1 0x40010000009040080 0x40000522080801000 0x10502889000402)]),(26,.c 1 0x14540088040080 0x10447a084401000 0x110138808400402),(6,.dc 0x1474fd1e31835)]),(24,.s 1 0x4542881041402 0x1044720a0e00080 0x400000908012014c2 [(65,.c 1 0x450801240482 0x20100452060e01000 0x1041008e1c00402),(30,.ds 0xf6 [(35,.ds 0x7d17759d444bd1d2b0550e837 [(66,.c 1 0x410801240480 0x440412040601000 0x440100841400400)]),(10,.c 0 0x40544080060400440 0x40005d2000a00442 0x440102041c40082)])]),(30,.ds 0xf7 [(43,.dc 0x15d19c0f),(65,.c 1 0x104540068c40000 0x2000445a000201080 0x100018860e00482),(12,.ds 0x67 [(66,.c 0 0x108848c41002 0x40440508000000002 0x440410048640080)])]),(12,.ds 0x67 [(66,.c 0 0x120888c41002 0x40440500080000002 0x440438008640080)])]
private def c14_20 : Cert := .s 0 0x43b04100488040040 0x200042248020044a 0x120032480804048a [(54,.ds 0x6dc54 [(12,.s 1 0x40000001240088 0x4224800201000 0x4430488100004a [(27,.c 1 0x20088241048 0x400042040800000c8 0x224800201082)]),(1,.ds 0xc [(61,.dc 0x7b532),(24,.c 0 0x40224080000402 0x40a04102080200402 0x240306001240080)]),(24,.c 0 0x40844220800200400 0x200302880040448 0x240126001240080)]),(22,.s 1 0xa00422000241080 0x40608060044a 0x80a0432008000144a [(61,.ds 0x7ddee765c952d0e3f456 [(38,.dc 0x4dc0d),(35,.c 0 0x2a00102080201400 0x6000420080440408 0x200120800640080)]),(35,.ds 0x215795d97256752d1e31856 [(62,.c 0 0xa00102080201440 0x4000020080440448 0x200120801640080)]),(24,.ds 0xc7 [(6,.c 1 0x4000600201201480 0x4004426000640000 0x120281441440),(33,.c 1 0x80400608104048a 0xa04026200601000 0x8020030028120140a)]),(33,.dc 0x7719452d34438ae)]),(33,.s 1 0x2000102209240080 0x80002208020144a 0x820042002810004ca [(57,.c 1 0x4004204001040088 0x4300024200200008 0x2000002812404c2),(56,.ds 0x1f47b5e659d2f378550e81e [(38,.c 0 0x3000120088041440 0x6100004081000440 0x1100100209240080)]),(38,.c 0 0x1000120088041442 0xc6000000280200442 0xc3000104209040080)]),(12,.ds 0x7cc67 [(3,.c 1 0x4000600009200088 0x4000520080241000 0x104100c89040008),(24,.dc 0x87e1771d975914a458c61880c)]),(62,.ds 0x1f3 [(37,.dc 0x1f75bd4a47cc6254540780e),(24,.dc 0x164538c7)]),(24,.dc 0x164538c7)]
private def c14_21 : Cert := .s 0 0x41b041000c8040002 0x22000142280201442 0x232002842480414c0 [(39,.ds 0x8393d438f737cb7254661501f [(38,.c 0 0x401000000c8440442 0x24200004280001442 0x20200008248641080),(62,.ds 0x1f3 [(37,.dc 0x1c44a856)])]),(24,.ds 0xc6 [(57,.ds 0x1f373c54 [(3,.c 1 0x4000240201200488 0x242000c0040640000 0x2040002c1040408),(22,.c 1 0x4004240201200080 0x42000c4040640000 0x2000002c10404c2)]),(3,.s 1 0x4000200201200488 0x24000002040641000 0x41402c1440408 [(43,.c 0 0x100080041401400 0x4000182080040408 0x1022c1241080)]),(62,.ds 0x1f3 [(37,.dc 0x7d96c570c52c8951500e),(22,.c 1 0x40000000c1240082 0x24000084200601440 0x200043002c1001442)]),(22,.c 1 0x420c1240082 0x200000c6200601440 0x200043002c1001442)]),(3,.s 1 0x204042280241080 0x21004142088400008 0x3200380208201408 [(62,.s 0 0x22000280048441400 0x6004302080000408 0x41022c8640080 [(57,.dc 0x83def739c26515c2c857),(56,.c 1 0x40001000c8040008 0x24000002200201088 0x20002802c0200480)]),(30,.ds 0xf7 [(44,.c 0 0x40100100040440000 0x22000180000001408 0x22000080240641480)])]),(62,.ds 0x1f3 [(37,.dc 0x1c44a8b6),(22,.c 1 0x4000200040640080 0x26004084200201400 0x220001002c0441442)]),(22,.ds 0xb6 [(57,.c 1 0x240040640080 0x620040c4200200000 0x620000002c0440442),(60,.c 0 0x210000020c0041442 0x804284080400442 0x1000280240640080)])]
private def c14_22 : Cert := .ds 0x2ac0c [(36,.s 1 0x24040451000640080 0x5004450c4920000a 0x2304008104940044a [(31,.ds 0x15b3f463 [(33,.ds 0x52d0f [(1,.c 1 0x4800000209241000 0x240000a1000600080 0x800001281001082)]),(41,.ds 0x14b [(35,.c 0 0xc3800020008441000 0xc7040001080200048 0x4040001809640080)])]),(33,.s 0 0xc11040a004940000a 0xe6104040200201440 0x230000012490414ca [(59,.dc 0x20a7b1df15034)]),(41,.s 0 0xc190402000900100a 0xc6144400400600040 0x30400014094400ca [(35,.c 1 0x4000400009240088 0x4840421000601040 0x40001809400448),(10,.s 0 0x42944020000400440 0x700040000920044a 0x104002100944008a [(34,.dc 0x2137994a45cde318af0780e)])]),(12,.c 0 0xc110408084900100a 0xe6144450400600040 0x230400014494400ca)]),(41,c14_20),(54,.s 1 0x10002020c90400c0 0x204096880201040 0x1200158049241002 [(66,.s 0 0x4004000804100040a 0x11a080240402 0x403068c1040088 [(57,.dc 0x1ce6dd3f3f0c72581f),(27,.s 0 0x40000000848040402 0x4020488000040a 0x4021c048240080 [(37,.dc 0x5b1464acf72ac950780e),(12,.s 1 0x1004824008a 0x40218800201000 0x402080c800000a [(38,.dc 0x136)])]),(12,.c 1 0x100c124008a 0x40014800201000 0x4030c0c100000a)]),(67,.c 0 0x200400020c000144a 0xd4880200442 0x4008c841040088),(59,.dc 0x7716755d444fcfd15435),(3,.s 0 0x20040280841001408 0x12043c2888040400 0x1240118049240088 [(61,.dc 0x7b11a)]),(10,.dc 0x5b567551444bcac248550dc0f)]),(33,c14_21),(3,.s 0 0x11041404c9440000 0x4204552480201008 0x320028a049241080 [(66,.s 1 0x200512008241008 0x410c01400088 0x20020a801201480 [(31,.dc 0x518fc),(30,.s 0 0x40000200848400400 0x712c00200408 0x50a449640080 [(57,.dc 0x21673d73448b2),(12,.dc 0x84d645153c468c72b4961881f)])]),(35,.s 0 0x21200102808041400 0x60004408c1000408 0x32001180c9240080 [(22,.ds 0x143314b72b895 [(31,.dc 0x83de42c866)])]),(65,.ds 0x20a [(56,.c 1 0x4000450081240488 0x25200452048201000 0x12003080c9000408),(10,.c 1 0x4000450049240088 0x24004552400600000 0x430a049000408)]),(10,.c 1 0x4000450049240088 0x4104552400600000 0x200438a049000408)]),(12,.ds 0x590f531467 [(34,.c 0 0x63000080449040040 0x46000098000201042 0x100020c049041082),(31,.c 1 0x5000014809240080 0x26000298000601000 0x300020c889001042),(22,.c 1 0x4004454801240080 0x240004d0040601042 0x430c841001042)]),(22,.s 0 0x22804286800400440 0x52007d0800200402 0x232001080014400c2 [(66,.ds 0x859774bcff3d8b2 [(57,.c 0 0x402000000c0040402 0x618080600402 0x20020c841440080)]),(31,.c 1 0x5000014801240080 0x26000298000600000 0x300020c881000042),(30,.ds 0xf6 [(65,.ds 0x20f [(60,.dc 0x829e677d975b5354bcb22580c),(1,.c 1 0x84004758001240080 0x4800456040600000 0x8041440482)])])]),(24,.ds 0x1673d4c5 [(57,.c 0 0x602000800c0040442 0x4104450481200442 0x304204c41040080)]),(30,.c 1 0x5200450048240082 0x240045d6c00200040 0x2320030a448000442)]
private def c14_23 : Cert := .s 0 0x220001e0480900440 0x850550681000000 0x220504892011404c0 [(60,.ds 0x83de66996c57117418f615037 [(31,.c 1 0x800010280040080 0x20040021080800040 0x20840291200000040),(20,.ds 0x1da56d042f8a3 [(52,.c 1 0x8404106000400c0 0x800031000900000 0x40681600100040)])]),(45,.s 0 0x4800270000800400 0x20050600680100440 0x24050450601840080 [(30,.s 1 0x4040450041040080 0x24000450208900040 0x20040200249100440 [(34,.c 0 0x20000200408100440 0x4800210040800400 0x240000000499400c0)]),(27,.c 1 0x208000102080400c0 0x800470480800000 0x20000600688000440)]),(32,.ds 0x43907 [(46,.c 0 0x800020109040000 0x22000400100100440 0x220000090099404c0),(62,.c 0 0x800120409040000 0x26000100700100440 0x220000092099404c0),(27,.dc 0x20f7bd5245d0f418de15037)]),(62,.ds 0x7dcf7 [(24,.s 1 0x800080041040080 0x200000a0200900440 0x208001006c1100440 [(36,.ds 0x127 [(33,.dc 0x10e)])]),(27,.s 0 0x28000a0048040440 0x26010080600000440 0x20010029648840080 [(31,.dc 0x839f76994a438fb2fc95)]),(33,.ds 0x10e [(43,.ds 0x1de56ca3 [(10,.dc 0x54)])])]),(27,.c 0 0x28000200c8040440 0x220504d0680000440 0x20050429648840080),(30,.s 0 0x800148041800000 0x22040598600100040 0x228404016410400c0 [(10,.ds 0x54 [(44,.c 1 0x800090041040080 0x90200800400 0x800100241000440)])])]
private def c14_24 : Cert := .ds 0x14a2e862 [(50,.ds 0x7b99449d0e3d4c629c57 [(39,.c 1 0x2000000409410c8 0x20014000208100048 0x20210008248801400),(52,.s 1 0x5010010209040088 0x4000031000901448 0x1014001209100440 [(57,.dc 0x7c5ee73da129056)]),(54,.ds 0x6dca3 [(10,.s 0 0x22044020000000440 0x3200010048040448 0x21240021048840080 [(24,.dc 0x20a64d4a51cf6318bf2541e)])])]),(66,.s 1 0x30080941488 0x100061c9100008 0x10338149801400 [(46,.c 0 0x40210020148801000 0x40000605000100408 0x21020d149140480),(36,.s 0 0x100205c9801000 0x40000010680100408 0x10011349140488 [(54,.dc 0x1b637c54)]),(34,.dc 0x7393444c55),(57,.ds 0x1ce6dc55 [(33,.c 1 0x41c1140088 0x40000024200900008 0x400002083c1000400)]),(33,.ds 0x10f [(32,.c 0 0x28208901408 0x4000010a000040400 0x102309140088),(30,.c 0 0x30a008841400 0x4000020c040100408 0x40000100249040080)]),(54,.ds 0x1b7 [(27,.ds 0x2176c5a1410de2ec631541e [(38,.dc 0x21451d3f3f4f62fc67)])])]),(59,c14_23),(36,.ds 0x1b74950f3f0a5 [(60,.s 0 0x210000b0100801400 0x1060400780100048 0x404116008414c8 [(30,.dc 0x83de6571433d8ba188540d01e),(52,.dc 0x1a70cc1b)]),(30,.s 0 0x22000080449041040 0x6020450600100448 0x20001249940480 [(54,.c 0 0x20020080008901440 0x2060050041000408 0x220400810491400c0)]),(52,.dc 0x7b1a7538de31ca60f434),(27,.dc 0x3783d),(24,.dc 0x1b657d1643904318a715c3d)]),(20,.s 1 0x220404046001400c8 0xfe000901008 0xa20407f8600000040 [(32,.s 1 0x4000038100140088 0x26040402300801040 0x22040578600100048 [(24,.ds 0xc7 [(6,.ds 0x35 [(42,.dc 0x153)]),(65,.dc 0x6d97455144418c629c1c)])]),(62,.s 0 0x260000a0440801040 0x2210106400100048 0x421010a041840080 [(45,.c 1 0x2011400c8 0x20200022440901048 0x200220241801000),(33,.ds 0x839f35710e2e8a6 [(30,.c 0 0x20010a040841000 0x2400018c000100048 0x222000802411400c0)])]),(24,.ds 0x824c6 [(6,.ds 0x34 [(30,.s 0 0x80200342040801000 0x80040704600100040 0x2404006410410c0 [(40,.dc 0x143)]),(38,.c 0 0x210170600801040 0x40504400100040 0x250410201041080)]),(30,.s 0 0x142441841000 0x20040550600100008 0x20040684241040080 [(57,.dc 0x7396c5715245cc5)])]),(30,.c 0 0x120014a040841000 0x23040558600100048 0x222406846400400c0)]),(24,.s 0 0x2001224c0841040 0x4020550681000448 0x2202a4341040480 [(52,.c 0 0x50020681801440 0x4200552080040448 0x250386601040080),(54,.s 0 0x602a4180801400 0x20220152080000448 0x202403861010400c0 [(30,.ds 0x15b3d81e [(38,.c 1 0x20014001040480 0x220050040801040 0x80200104041001440),(45,.dc 0x6ad6c5492a19c36)])]),(65,.s 1 0x84000754101000088 0x4000452040841008 0x200041c1040480 [(34,.c 0 0x20220000440801400 0x4020214100000408 0x200204141841080),(33,.s 1 0x40000041c1040088 0x4000046200801408 0x800003003c1001400 [(53,.dc 0x20f73c66)])])]),(52,.s 1 0x752480040088 0x81200430208801008 0x832001c2688040440 [(39,.c 0 0x210002088801440 0x4040404680000448 0x250408608040080),(38,.c 0 0x3200120088841440 0x6050450680000440 0x1250104608040080)]),(54,.ds 0x1b7 [(31,.c 0 0x232002a8008041000 0x204020c080000048 0x1240014008840080),(37,.c 1 0x10000001480400c8 0x80020032000800048 0x810202b8148000400),(30,.ds 0xf5 [(44,.c 0 0x22060080040001440 0x20104000040408 0x20401100408400c0)])]),(30,.ds 0x12a43cf5 [(44,.c 1 0x4000084040040088 0x20094200801400 0x4020110240000448)]),(33,.s 1 0x26000104208041448 0x40002ec000800088 0x220202883800014c0 [(37,.c 1 0x5000000308040088 0x24000022100800040 0x2300028a208000448)])]
private def c14_25 : Cert := .s 1 0x6620c0440080 0x220044c6a84001440 0x23000128244441442 [(32,.s 0 0x180017200040100a 0x67000140304000042 0x620000392044400c8 [(57,.c 0 0x20200020100400442 0x4600045020400044a 0x42200008305040080),(46,.c 0 0x2100042010140000a 0x43800000104001440 0x20004090050414ca),(24,.c 1 0x4000050201041488 0x2400017300040004a 0x103301001442),(10,.ds 0x57 [(66,.c 0 0x12b000440402 0x4000001820000040a 0x40000103300040080)])]),(40,.s 1 0x800215000440088 0x22800010884001448 0xe2024205084400440 [(37,.c 1 0x20450400ca 0x20030012004400040 0x3021084100040a),(44,.s 1 0x810010040440088 0x800014805001408 0x10100045401442 [(53,.dc 0x6b01e)]),(1,.ds 0x82cd331c0f [(61,.c 0 0xa140040c0001402 0x2020010080400402 0x2210001040441080),(30,.ds 0xf7 [(10,.ds 0x21984c55 [(50,.dc 0x193)])])]),(24,.ds 0x824c7 [(6,.c 0 0x2140048c0001440 0x820211080400440 0x210201041441080),(30,.c 0 0xe0224000040440000 0xc0824010801001408 0x200205841041480)]),(30,.s 1 0x200010044041088 0x20004015800400048 0x22200201044401440 [(60,.c 0 0x1004204840400008 0x20824210804001440 0x210000010440414c8)])]),(57,.ds 0x2171541c [(53,.ds 0x7d1ad [(1,.c 1 0x6000604205000080 0x242000a4040440000 0x2200448245040002),(24,.c 0 0x202000a0040440040 0x4020440201000048 0x220204a41040080)]),(24,.c 1 0x44000640201000088 0x440040e4840440000 0x4202c144044a),(62,.ds 0x1f4 [(31,.dc 0x4f8fd)])]),(36,.ds 0x7d9a66514b4991d2cc92 [(3,.ds 0x20b31c1c [(50,.c 0 0x21014020041400000 0x6004000204001408 0x3010001245041480),(30,.c 0 0xe3020080044001400 0x4020441000440408 0xc3000001a41440080)]),(24,.ds 0x82d1f31c35 [(30,.s 0 0xe0024080040400042 0xc4024440a01001400 0x1a410414c2 [(59,.dc 0x1de0d00c)])]),(30,.ds 0x82cf7 [(10,.s 0 0x5000080840400402 0x62004440a04000442 0x670000012440400c0 [(59,.dc 0x20a7cde477857)]),(33,.c 0 0x250000c0040400002 0x43824040204001042 0x60000012440410c0)])]),(62,.ds 0x7d01c [(31,.s 0 0x40002a4880400002 0x2280000028400104a 0x2600020ca050410c0 [(52,.c 1 0x82800204205000088 0x8000ac800441008 0x20000282854400c2)]),(37,.s 0 0x240002a084040040a 0x30282a04000440 0x403000824104008a [(61,.dc 0x1f37b54e4a90d2d89606c0c)]),(24,.s 1 0x4000004a01041488 0x240000a404040004a 0x4300a41001442 [(52,.dc 0x87df1771975bd670d40d)]),(52,.c 1 0x82804304204000088 0x8000ac800441008 0x20000282044404c2)]),(52,.s 0 0x10141c6800001002 0x100056808044004a 0x201002a205441080 [(66,.s 1 0x10402281041080 0x42608040040a 0x1032820100140a [(35,.c 0 0x40010122000400000 0x40000400880001408 0x1010a801041480)]),(45,.c 1 0x8004022850410c0 0x46208440004a 0x80026020100140a),(59,.c 1 0x800000a01040480 0x28004a0084400040 0x3000548a85000442),(10,.ds 0x16655854 [(60,.dc 0x1e65752a4710e)])]),(24,.ds 0x31c35 [(3,.c 0 0x200002a2840441400 0x400247c0880000408 0x5602c1440088),(65,.s 1 0x4206a01001480 0x20004006040440000 0x140ac1041402 [(46,.c 0 0x20000000840441402 0x820400801000402 0x820204041440080)])]),(3,.ds 0x1c [(37,.c 0 0x200002a2844440400 0x41020288800000408 0x3000028240440088)])]
private def c14_26 : Cert := .s 0 0x629644006a4000440 0x10200d00c900040a 0x2304040164d0400ca [(32,.ds 0x1f37917353d47410a719856 [(34,.s 0 0x2300000050d001040 0x4280003042010044a 0x100003110914048a [(62,.s 0 0x22800020424001440 0x400000050810000a 0x2200000100c1414ca [(24,.c 1 0x400000010104048a 0x24000021120101000 0x142110044a)])]),(54,.s 0 0x41840060121000000 0x63000050004101448 0x220400011050414c0 [(27,.c 1 0x5100c040088 0x840070100001008 0x400011040004c2),(1,.c 1 0x40010121140080 0x20800031024101400 0x20040041105000402)]),(24,.ds 0x126314a619c1b [(33,.ds 0x20f43c0e [(41,.c 0 0x80002020010144a 0x44100001120000042 0x40100001221140488)])])]),(35,.s 1 0x240404510040000c8 0x5000450849041008 0x230400010cd040440 [(29,.ds 0x825b13b835 [(41,.c 0 0x5050021820000000 0x3000400880001448 0x6050001001041480)]),(20,.ds 0x1e9785db6dda752d1d29892 [(26,.c 0 0x1840020844001000 0x5010450800100008 0x4050451044040080)]),(41,.s 1 0x4050401088040048 0x28004200850010c8 0x6050001805000480 [(60,.dc 0x79da13583a)]),(52,.dc 0x799b769d27478de34cc624835)]),(62,.s 0 0x200000a1080141442 0x849240000a000044a 0x82924001225140080 [(27,.s 1 0x400000100804044a 0x260000a0204001088 0x20040016840004c2 [(30,.s 0 0x2012408004c00004a 0x6124000200001400 0x20000012480414ca [(59,.dc 0x1ec77d5c44854),(34,.dc 0x57d12)]),(52,.s 0 0x914020688000000 0x6004080484001448 0x201008120c0414c0 [(1,.c 1 0x280400060c040000 0x8040a1000001080 0x2000001684000482)])]),(34,.s 0 0x26010080444001040 0x282002042010044a 0x401002104014048a [(24,.ds 0x528c7 [(20,.dc 0x83dda69d5b49cc528c330780e)])]),(30,.s 0 0x492400006000040a 0x2020080205101440 0x600000124504108a [(65,.dc 0x83df3318a71981b)]),(52,.s 1 0x40100010801400c8 0x20000202a5101448 0x6014081205001400 [(1,.c 0 0x4010081084001402 0x8040200a0140402 0x6010021201140080)])]),(41,.s 1 0x40108814044a 0x2800420285001088 0xc21240012051004c2 [(29,.c 0 0x1050020620000002 0x300040008100144a 0x2050001601041480),(34,.c 0 0x301000040d001040 0x4282002040010044a 0x101002100914048a),(54,.ds 0 [(60,.dc 0x1b66bd97358a41543a0d00d)])]),(20,.ds 0x550a3 [(52,.dc 0x7bde46995f35cc619c3706c0c),(12,.ds 0x79067 [(3,.ds 0x1b [(43,.c 0 0x81100080041001000 0x80140400600100008 0x1040401641040080)])])]),(52,.ds 0x69c0c [(3,.s 0 0x411140406a9000000 0x20044d0484001408 0x301008120d041480 [(54,.ds 0x6dd9254c54 [(12,.c 1 0x50029040088 0x500d1004001008 0x54001081040080)])]),(12,.ds 0x67 [(60,.dc 0x791a65cd5f51cfb34c33),(27,.s 0 0x4200009000c001042 0x42054440680000040 0x50011608040082 [(56,.dc 0x1ef711a657d0e35c37)])])]),(12,.ds 0x66 [(34,.dc 0x1ab57914),(46,.dc 0x5cd5e),(54,.c 1 0x2001006904008a 0x20060091024001040 0x440410c900004a)])]
private def c14_27 : Cert := .ds 0x7917759154534f528c0c [(62,.s 0 0x22804282f04001040 0x4014284940100008 0x260100086450400c0 [(44,.s 1 0x200001040041400c8 0x90002404110100a 0x20100180945000042 [(61,.c 0 0x4910020940001002 0x10010480014000a 0x6010100340040080),(33,.c 1 0x4205140088 0x240100a4140101008 0x4010100345000042)]),(56,.s 0 0x61102a8140000000 0x2220028c204101048 0x242100003450410c0 [(37,.ds 0x12f [(33,.ds 0x7dda74ad0e41cf734ca60cc1e [(65,.dc 0x20e)])])]),(57,.s 0 0x202042a0d44000002 0x6004284b00100048 0x22000282411400c2 [(52,.c 1 0x20002006051000c8 0x2040a4800140048 0x2200028605040002)]),(41,.ds 0x7cd4f29c0f [(52,.s 1 0x200001410ca 0x804006605100048 0x82000220605001002 [(35,.dc 0x1de47cd3)])]),(1,.ds 0xf [(52,.c 1 0x2000084605140080 0x80804286000101000 0x82004208605000002)])]),(54,.ds 0x1b7 [(37,.c 1 0x500000411400c8 0x2000003a00410004a 0x502b8941000002),(24,.s 1 0x411410ca 0xc0a00070000100048 0x80a042b0941001002 [(38,.dc 0x1654d035),(44,.c 1 0x50010141140088 0x200000b0800101008 0x20050120141000042)]),(12,.s 1 0x420040841440400c0 0x40bc90010100a 0xc300013804410004a [(45,.c 1 0x230040140088 0x41000050004101008 0x41000060040040042),(42,.c 0 0x10040940001002 0x2204000480410004a 0x220500001440410c0)]),(52,.s 1 0x4000007800014008a 0x420440c4804000040 0x8204033800410004a [(59,.c 1 0x290800140080 0x28000b0004100040 0x3000348804000042)])]),(33,.ds 0x43c67 [(37,.s 0 0xe3000282304000000 0x1002a014010004a 0xc3100028241040082 [(52,.c 0 0x43110288201000000 0x20002aa00410004a 0x101002020114008a)]),(24,.ds 0x73da731433 [(41,.dc 0x6996d53d3543905318971983d)]),(52,.c 1 0x20000842041410c0 0x409040ec00010000a 0x8200036820400104a)]),(24,.s 0 0x40b042b0900001002 0x147c2d00100048 0x210572401041082 [(38,.s 0 0xe0110560400000000 0xc0300004040101042 0x2105404410410c2 [(40,.dc 0x86612739c759147450f619834)]),(65,.c 1 0x10001004114008a 0x20000552400101008 0x104740d41000002),(30,.dc 0x1433d836)]),(12,.ds 0x67 [(34,.s 0 0x21000028400041002 0x4300001804410004a 0x420002845440400c0 [(52,.c 1 0x3c00014108a 0x40000084404100048 0xc20002b8000001042)]),(46,.s 0 0xe0100028004141000 0xc1110400040000048 0x10102ac940140080 [(61,.c 0 0x110020940001002 0x210040480010000a 0x2010400140040080),(1,.c 0 0x61010088044001002 0x1000428000140002 0x10224140141080)]),(52,.ds 0x1a751c33 [(61,.dc 0x1ee4cd1a),(26,.c 0 0x1014348804001000 0x10423480010000a 0x1110178000040082)])]),(52,.s 1 0x12104020040400c0 0x4be80410004a 0x121417840010000a [(45,.dc 0x16d54d13),(61,.c 0 0x914546c00000002 0x30003080014000a 0x2210560400040080)])]
private def c14_28 : Cert := .s 1 0x40005064840400c8 0x4b10024228000008 0x214702f8c000040 [(53,.ds 0x7b5e747c63 [(24,.dc 0x1ce6dd774751731c0e),(54,.ds 0x7b9b65940f [(37,.dc 0x12c4741f)]),(1,.dc 0x1ee7956a5954f4ad0e25c0d)]),(54,.s 0 0x2040020085001442 0x41a041000a8040442 0x324030490d040080 [(37,.c 1 0x200d0400ca 0x50022124000040 0x5020090900040a),(3,.ds 0x7b01e [(26,.c 0 0x121030080c001400 0x44220980000408 0x1250120008040088),(52,.s 1 0x81200100088040088 0x20000200a1001408 0x83204300809001400 [(66,.c 1 0x40040100009040008 0x40000220800001080 0x40200881000488)])]),(52,.ds 0x1a6 [(61,.c 1 0x214100028040080 0x804024820001000 0x210104888000402),(26,.c 1 0x8120010000c040080 0x804224804001000 0x81204304888000402)])]),(24,.ds 0x31c67 [(57,.c 0 0x401144006a1000442 0x420002408004044a 0x210620f01040080),(1,.s 1 0x4010004301041080 0x40045265a0000000 0x14502681001402 [(45,.dc 0x1f176d745bd2c458fc19c57)]),(10,.ds 0x57 [(52,.ds 0x1a6 [(6,.c 0 0x914722c20000000 0x4004204a00000440 0x105026010404c0)])])]),(1,.s 0 0x41a04120028040002 0x3000502284001402 0x220022430c041480 [(34,.s 0 0x800020400041402 0x4121000002c000402 0x1210204508040080 [(61,.c 0 0x2a10020428000000 0x6000004500001402 0x210000008041482),(62,.s 1 0x4a00024100041080 0x8400000452c000000 0x80a00020028001402 [(45,.dc 0x7c5db5a94b45cec378d425863)])]),(62,.ds 0x7ccfc [(37,.c 1 0x8200000220c040000 0x222124000080 0x82000200300000482),(52,.s 1 0x80a04004208040080 0x2804024024001400 0x8220010028c001402 [(45,.dc 0x1db5bcd4)])]),(52,.ds 0x69cd3 [(61,.c 1 0x2004402280041480 0x8044260a8000000 0x2000104208001402),(10,.ds 0x79c54 [(44,.dc 0x21776da65994a4ccef35c95)])])]),(12,.ds 0x67 [(27,.c 1 0x4010004208040088 0x6000424484001048 0x2014600f8c000040)]),(10,.ds 0x55 [(50,.c 0 0x3214000008000440 0x6000020000040448 0x121002020c040080),(32,.ds 0x104 [(3,.ds 0x1f [(57,.c 0 0x40300020020040400 0x6000400604000408 0x2200020704040080)])])])]
private def c14_29 : Cert := .ds 0x95 [(28,c14_18),(58,c14_19),(21,c14_22),(23,c14_24),(22,c14_25),(36,c14_26),(20,c14_27),(41,c14_28),(54,.s 0 0x220401c2084001042 0x418241400e9040002 0x2304028494d0400c0 [(39,.ds 0x20a73d3e348540d01e [(52,.ds 0x1a6 [(3,.c 1 0x200000888040088 0xc00040020a4001008 0xc0204008828000400)])]),(57,.s 1 0x24294920040080 0x42060050065000000 0x20442849c5000442 [(3,.dc 0x6b5543ac1c)]),(52,.s 1 0x80015208004008a 0x2804094804001448 0xc30001c2084001442 [(45,.c 1 0x1000250009040088 0x40800052024001008 0x410000000ad040442),(29,.c 1 0x1000014021040088 0x101d2820001000 0x101014608100044a),(27,.c 1 0x800014808040088 0x428040d2004001008 0x200000688c001442),(24,.c 1 0x50050001040088 0x40d6800001408 0x50180881001442)]),(3,.s 0 0xa30001c2084041000 0xc3064000061000008 0x403429c1040088 [(27,.s 1 0x50048040088 0x42d2904001008 0x242809c8040400 [(66,.dc 0x2145b547475063f8df2481f)]),(10,.c 1 0x40050141040088 0x20004152024000008 0x20040382945000400),(40,.c 1 0x60010061040088 0x200201120a4001000 0x443009c1000008)]),(10,.ds 0x54854 [(44,.dc 0x21282967569433d8d231834),(40,.ds 0x64943 [(66,.dc 0x6dd6f51532471073d8de31896)])]),(40,.ds 0x143 [(50,.dc 0x829ef791b7518de348c525437),(66,.c 1 0x40110149040000 0x216800001080 0x402049c1000082)])]),(24,.ds 0x1673d4c5 [(57,.s 0 0x603140002a0000442 0x40004500c104044a 0x20210284b41040080 [(53,.dc 0x829af4490f3d896),(34,.ds 0x117 [(30,.c 1 0x400001004104008a 0x44000294020000400 0x28444100044a)])]),(12,.s 1 0x4000450141041088 0x240144d4e00000008 0x200101007c1001042 [(45,.ds 0x84dc36856d3f8eb19c370780e [(34,.dc 0x21582df16b16a3b09718c35)]),(29,.ds 0x825a151cef [(34,.dc 0x7dd44454ec07c0f)])]),(33,.s 0 0x409041420a0040442 0x403000020100044a 0x303c6381040080 [(65,.s 1 0x4000221040488 0x24004206120000000 0x400034438100040a [(30,.s 1 0x400000404104008a 0x24004046200000408 0x20000300241000402 [(29,.s 0 0x2400020004000040a 0x342020040400 0x400014224104008a [(38,.dc 0x4dc96)])])]),(30,.ds 0x591533d857 [(37,.c 0 0x4410028006000040a 0x80020282200000440 0x8402000024104008a)])]),(52,.dc 0x69cfc0d00c),(1,.ds 0xc [(53,.c 0 0x20000102441040002 0x4020550000000002 0x20284041040080)])]),(52,.s 1 0x40003d4808040088 0x469044524a4000048 0x200068ec840004c2 [(67,.c 0 0x10002684001442 0x40004d488000044a 0x1008ce00040080),(33,.s 1 0xa000042040410c8 0x409041460a000000a 0x22003ca284001442 [(27,.ds 0x1db5512c3f0df1581f [(38,.dc 0x1ee4dc0d)])]),(12,.ds 0x5d067 [(34,.c 1 0x9400804008a 0x4000028c024001000 0x200021840800104a),(31,.ds 0xfd [(39,.dc 0x85df1714fc3bcde34c630e834)])])]),(1,.ds 0xc [(53,.ds 0x6ad77591544a90f3d462 [(62,.c 1 0x4200104048041002 0x24000006604000080 0x2200288240001082)]),(12,.ds 0x5910f3d467 [(31,.c 1 0x4000014228040000 0x2400028c004001080 0x2182a0000082),(34,.c 1 0x80000084168040080 0x20000094504001002 0x82000218068001002)]),(33,.s 0 0x1a00108028040402 0x6200404a284000402 0x6320038430c040080 [(62,.ds 0x7cded73d924cd2e40cfe37cd5 [(45,.c 0 0x202000020cc040402 0x48002000a0000402 0x4200200248040080),(30,.ds 0x1ef7396457d0d3d8de35c57 [(37,.dc 0x20a7ddec5712a3acd21500f)])]),(30,.dc 0x849ed791db591544ccf634857)]),(30,.ds 0xf5 [(44,.dc 0x59057)])]),(33,.ds 0x43c67 [(31,.c 0 0x41b000000a8040000 0x24000004284001048 0x2320028820c0410c0),(37,.c 1 0x50000001400400c8 0x2000000222c000048 0x7000288368000400),(30,.ds 0xf5 [(44,.c 1 0x4000000064040088 0x26000084200001448 0x22000100264001440)])]),(12,.ds 0x67 [(31,.c 1 0x100a80400c8 0x25000084884001048 0x700021c828000000),(34,.s 0 0x26000284504001040 0x43020000468000048 0x500020c148040088 [(40,.c 0 0x2300000044c041040 0xc2020010420000048 0xc1020204168040080)]),(30,.ds 0xf5 [(44,.c 1 0x40000100440410c8 0x4120094820000008 0x120100064001040)])]),(30,.ds 0xf5 [(44,.c 1 0x4000010064040088 0x24000194800000008 0x22000100064000440)])]
private def c14_30 : Cert := .ds 0x1d6 [(23,.s 0 0x604041e04c0030000 0x8034950581100800 0x430028141820880 [(60,.ds 0x1e76b15b4a91243d04 [(6,.c 1 0x8200c09200c0 0x404012680100040 0x1400030340820800)]),(37,.ds 0x8515b4a834 [(27,.s 0 0x2002002a100830800 0x48030080148000840 0x410038248820080 [(47,.c 1 0x400008200408200c0 0x60010002008010040 0x30028048820800)]),(33,.ds 0x10f [(32,.dc 0x1d54f90d2f833)])]),(6,.ds 0x755525293f435062e834 [(50,.dc 0x1a664d454f0df318a717037),(27,.ds 0x759ab5fd474f50f40cfb37c5d [(52,.dc 0x5ecfc)])]),(27,.ds 0xdf [(53,.dc 0x7fdd56ad7f571454f112434be),(33,.ds 0x10f [(32,.dc 0x84e0f755525293c435062e887)])]),(33,.ds 0x10f [(32,.c 0 0x168101820000 0x68000108000110000 0x68400000301030080)])]),(55,.s 0 0x610141c058c010800 0x4241704e0320000 0x1490028149020880 [(6,.s 0 0x4041624c0020040 0x10301101a8300840 0x1490028149020880 [(22,.ds 0xb7 [(60,.c 1 0x4000220c00200c0 0x10012080600840 0x434030140220800)])]),(37,.ds 0x2145712a [(22,.c 1 0x10002141220080 0x604000b2004610000 0x430038141420800)]),(22,.ds 0xb6 [(60,.c 1 0x400020044020080 0x20010090004610800 0x4340301c0220800)])]),(27,.s 0 0x20014052688010800 0x480048c0d840000c0 0x4108b0b48020880 [(53,.c 0 0x2040006a444030002 0x80200d8008000042 0x84008a0a480200c0),(56,.ds 0x1c44f0fb [(42,.s 0 0x110040140020800 0x2800004000c210840 0x284100003480300c0 [(47,.c 1 0x8400442200c0 0x20110040008200000 0x2001000004c030840)]),(21,.dc 0x5f95a4acaf)]),(21,.s 0 0x604040e04c0030000 0x8004842e88000040 0x400838a48220080 [(1,.ds 0x2137555b4f92a434f72b80f [(47,.dc 0x1d654d3d448f62b40c)])]),(39,.ds 0x13c4480c [(50,.dc 0x8399221c5f),(31,.dc 0x848fb)]),(1,.c 1 0x4048a0140020080 0x1489270c010800 0x4100702c8020802)]),(52,.s 0 0x1104162ca0400002 0x49010088805020042 0x41415a681020080 [(47,.ds 0x5ed54358a321836 [(66,.c 0 0x1010a481020002 0x40400120080500002 0x410828001520080)]),(16,.s 0 0x1110108c01020002 0x140417a080500002 0x410030201530080 [(29,.dc 0x79dd5529454f91f450ea2100f)]),(20,.ds 0xa3 [(66,.c 0 0x40400128000020002 0x1011a400100002 0x410022e01020080),(26,.c 0 0x504062c00020002 0x1110118800100002 0x1410128204020080)])]),(22,.ds 0x15a314b2 [(50,.c 0 0x21400028040430002 0x9004008005000042 0x404030241220880),(66,.ds 0x1474fd2b3f0b717c0c [(33,.dc 0x1d753d3c435063ecf72b85d)]),(33,.dc 0x435031740c),(1,.c 0 0x214001e8040430002 0x902015a084200802 0x420830141220880)]),(1,.ds 0xc [(11,.dc 0x17b56d0d3145d),(24,.ds 0x15a3acc5 [(33,.ds 0x10d [(32,.dc 0x217829fb4a90f3bc82)])]),(33,.ds 0x15a434eb [(32,.dc 0x755675493e4100e)])]),(33,.ds 0x434c5 [(43,.ds 0x568eb [(56,.dc 0x56cc72b45d)]),(32,.dc 0x7ed2b43cd329c33)]),(24,.ds 0xc5 [(43,.dc 0x1123acc7)])]
private def c14_31 : Cert := .s 1 0x4a841480000ca 0x2000488f104a30000 0x494c8a2004a [(35,.s 1 0x801000b0842200c0 0x800003288c002048 0x10039008232808 [(65,.c 0 0x20000042880020000 0x8200500c8002008 0x9848222888),(61,.s 0 0x2000042880020000 0x28200300c8002008 0x21848222888 [(52,.dc 0x1ed769a654d474991c3ec1b)]),(42,.ds 0x554f7 [(16,.dc 0x21c1c)]),(30,.ds 0xf7 [(40,.c 0 0x2844030048 0x40820010808002000 0x110482228c8)])]),(63,.ds 0x76dad5514e4cd2c414fc1ac5d [(34,.ds 0x1dc4d113 [(52,.c 0 0x228400822002 0x81020c008000008 0x8010021008820082)]),(56,.ds 0x1c369c6e [(38,.c 0 0x110068040020000 0x810000c088000000 0x10004248220880),(33,.ds 0x52d0e [(30,.c 0 0x100208040020008 0x24a208202800 0x8000001248022888)])]),(52,.dc 0x771a754d4b4d10e3f4bb1b80d),(33,.s 0 0x80420d100a02080 0x8004202388000800 0x29248a2088a [(53,.c 0 0x20068040822002 0x802000a208000008 0x20524882008a),(42,.dc 0x7fd53434f72b48e1743d06c0e)])]),(61,.ds 0x7b5535394743cdf2ec8e1bc5f [(21,.ds 0x76d935e9544ccac [(36,.c 0 0x2904001480020002 0x20000704c8202008 0x8082124802208a)]),(52,.s 0 0x280002440002200a 0x2014052688000000 0x9003120882008a [(56,.dc 0x709a65f54a515374990d1bc1f),(47,.c 1 0x84108082008a 0x800062088002008 0x2000021408822002)]),(55,.c 0 0x20240425c0020000 0x820034188002808 0x2080031048022880),(36,.ds 0x52d26 [(3,.s 0 0x21040604c0820000 0x4850788000008 0x2000011248020888 [(53,.dc 0x7b1ab5fd52539122f41e)]),(30,.s 0 0x2000040440822002 0x2824810208000000 0x811248820882 [(56,.dc 0x7b9c4)])])]),(40,.ds 0x51835 [(11,.s 0 0x600040004c402004a 0x804016488000800 0x800110488208ca [(56,.dc 0x7116d4d4fb),(45,.c 1 0x802000c802004a 0x200000124848000c8 0x80010048800882)]),(52,.ds 0x1a72ec85 [(13,.c 1 0x2030848200c2 0x1001248c002040 0x40014011008820002),(55,.dc 0x2137712c)]),(13,.ds 0x1131b80d [(55,.ds 0x2156b0fc [(30,.dc 0x20f64d4435cac)]),(30,.dc 0x825c56b195511152ecac0dc0f)]),(30,.s 0 0x60104207404030000 0x4012401004820004a 0x802050488200ca [(59,.dc 0x1db5b0ae)]),(55,.s 1 0x200202011042200c0 0x824016108200008 0x2000001148c030048 [(66,.c 0 0x40000204580020000 0x12488200008 0x80215108020088)])]),(55,.ds 0x1be69d4e [(6,.ds 0x54c35 [(11,.c 0 0x804066440020800 0x80040488000840 0x80229048020080),(13,.c 0 0x34040500222000 0xa40221c8000040 0x90229048220080)]),(11,.dc 0x84ddc6e55b4b08a17c3f),(13,.dc 0x2156e5ac575133f06e),(3,.c 0 0x6003400b404230000 0x400a40600c8000008 0x902a9148220080)]),(11,.ds 0x5d [(31,.ds 0x17a56d4b438fc3500f [(38,.dc 0x20e53d33)]),(41,.ds 0x14e2ec37 [(33,.c 0 0x40904020000820802 0x220c000848 0x22520882008a)]),(33,.ds 0x4380f [(30,.ds 0x4f4f7 [(36,.c 0 0x401040c0044820002 0x2090000020800004a 0x2000000124c8208c0)])])]),(41,.s 1 0x4a05104a20080 0x4826508012008 0x2108ca020ca [(52,.s 1 0x40000a2000c0020c8 0x40804007004820042 0x2148883200a [(56,.c 0 0x110021000030000 0x228c012048 0x10a05208022088),(33,.s 0 0x4080002400003204a 0x40014002288010040 0x1002120c82008a [(45,.c 1 0x40800200200032080 0x4080002200c800008 0x202880120ca)])]),(33,.ds 0x10e [(23,.c 0 0x40804026000830040 0x40020000388012048 0x221208822088),(36,.c 0 0x4090002000002204a 0x40124000388010000 0x120c2300ca)])]),(52,.ds 0x1a7 [(13,.c 0 0x40104049400822002 0x4011400228c000040 0x10a89208820082),(23,.dc 0x54d0e2ec85),(33,.dc 0x4380d)]),(33,.ds 0x4380d [(13,.ds 0x6e [(6,.c 0 0x1240001c0820040 0x24042388202000 0x2092480220c0),(30,.c 0 0x60124080044820002 0x124042208202000 0x209248822082)]),(30,.ds 0x4f4f7 [(36,.c 0 0x401040c004002004a 0x20920000208010002 0x2000000124ca300c8),(21,.c 0 0x4090400604002004a 0x60100040208210000 0x200002882480300ca)])]),(13,.ds 0x1131b80d [(6,.dc 0x54c35)])]
private def c14_32 : Cert := .ds 0x1cf [(61,.s 0 0x2100020460c2000a 0x2214050680200800 0x210834b4022088a [(53,.c 1 0x7004082008a 0x280854a00402008 0x2280820e40820002),(55,.ds 0x7b9bd651545294341cfc28c1b [(38,.dc 0x51d33),(13,.dc 0x3ac6a)]),(20,.ds 0x1ed6517b551434690d41ca3 [(38,.dc 0x51d33),(13,.dc 0x1c45491c2f86a)]),(13,.ds 0x2f86a [(56,.dc 0x1ee711525294543503),(29,.dc 0x1523f0eb)])]),(23,.s 0 0x20204060680810040 0x8004a94580120000 0x2020028c3010328c0 [(66,.s 0 0x40000028400822000 0x40210010280100808 0x210a3c300820880 [(30,.ds 0x5ed454f5333d8c62f41e [(45,.dc 0x5b943434f7314bf1741b)]),(24,.ds 0xc5 [(45,.c 1 0x210201122888 0x40000030000900008 0x40000000681002880)])]),(53,.s 0 0x268440822000 0x28220298000010040 0x282008a02418300c0 [(38,.dc 0x7edac4d50f),(3,.c 1 0x8000a90041020088 0x280000f0600810000 0x20020008641030008)]),(52,.c 1 0x14a8c001020080 0x40f4200902008 0x10018681132048),(30,.s 0 0x4048401820008 0x82048c4440110040 0x82000182410328c8 [(45,.dc 0x83d6c54943448f6314be1a81b),(65,.dc 0x20a5fd474f50f3d8c52f81b)]),(3,.c 1 0xa98001120088 0xf0600910800 0x4008781030808)]),(34,.s 1 0x48000a800450200ca 0x480000b8424312040 0x2003816132080a [(38,.ds 0x6bd3345485 [(55,.ds 0x1a6 [(65,.c 0 0x20000008440020800 0x2a0018020300800 0x280004041020080)])]),(55,.ds 0 [(65,.c 0 0x20000200540020008 0x2a0210120300000 0x280008041022888),(52,.c 1 0x10218021120080 0x30424112008 0x400100a8001022048)])]),(55,.s 0 0x600042c4184030000 0x240580a1302880 0x2802ac141022880 [(6,.ds 0x1cf5293d3dcc52c86a0f437 [(11,.c 1 0x2000c11200c0 0x40340a0500040 0x78061420800),(52,.c 1 0x2040811220c0 0x100380a0500040 0x1405c001002080)]),(52,.s 1 0x10208021120080 0x400000b0024512008 0x14078081422008 [(38,.dc 0x4d0ef)]),(3,.ds 0x73dbf5693d3dcc62345e0f81d [(45,.c 1 0x20200061320088 0x60020030024710800 0x700c1420808),(22,.c 1 0x20000141220088 0x600200b8104610800 0x40780c1420808)]),(22,.s 1 0x20200141220080 0x600200b8104612800 0x40780c1422800 [(38,.ds 0x136 [(30,.dc 0x5113d3dc5d)])])]),(31,.s 0 0x401000a802143004a 0x48210090284210840 0x210a1ca0122088a [(65,.s 1 0xa04881020088 0x102a0402808 0x10001ca01022802 [(21,.dc 0x2bc6b)]),(13,.ds 0x7115d1a833 [(29,.c 0 0x2208a0020042 0x8210890280000042 0x210208a01022080)])]),(52,.ds 0x698c606c0c [(41,.s 1 0x48000a040050200c8 0x48000020224512040 0x100004a0113200a [(50,.dc 0x6540e)]),(22,.c 0 0x404800143200a 0x482140d0204000040 0x210a1ca0102008a),(33,.c 1 0x204201122088 0x48104084024110048 0x80000c82050120c2),(13,.c 1 0xa18021120082 0x480000d0024102040 0x48104088805020042)]),(22,.ds 0x528c62c86a [(50,.dc 0x64d45434ad),(66,.dc 0x84d4743caf),(33,.ds 0x10f [(63,.c 1 0x20200301200088 0x20024140622002 0x6824102080a)])]),(33,.ds 0x10f [(63,.s 0 0x426810102000a 0x8224200160300000 0x820000824102288a [(38,.dc 0x1c44f1363140c),(56,.dc 0x7edc45b53c43d053d8af1a85f)]),(13,.ds 0x214711ac65152528eb3186a [(39,.dc 0x849c26ad92435061b40c)]),(24,.ds 0xc6 [(41,.ds 0x1945b14a4d90d410851740f [(66,.dc 0x14e4ccc52b81b)])])]),(13,.s 0 0x68324060004002040 0x40124a90920300080 0x28200a889050200c2 [(30,.c 1 0x20a18021302080 0x400240d0064320040 0x100008845022042)]),(24,.ds 0xc6 [(41,.ds 0x1fe7394f3148f2103607c0f [(45,.dc 0x16c2185d)])])]
private def c14_33 : Cert := .ds 0xbe [(13,.s 1 0x48000ab80001020c0 0x48010082141820040 0x141785c1122000 [(61,.c 0 0x240605c0822000 0x34913180100000 0x2010123240820080),(60,.s 1 0x8000aa00409200c0 0x28000092600102040 0x240303c0822000 [(36,.ds 0x126 [(30,.c 0 0x20024000440020040 0x9024890200102000 0x10000012408220c0),(41,.dc 0x52d17)])]),(65,.s 0 0x4249100822000 0x20024312580100000 0x2000090b681820080 [(30,.ds 0x127448f6 [(39,.dc 0x6b1925ed3c4a86d)])]),(36,.s 0 0xc0034060141022000 0xc8024890600100040 0x100017418200c0 [(31,.dc 0x866174990d3f0c52e86d)]),(33,.s 0 0xc0034060141820000 0xc8024002280102040 0x10288341122080 [(44,.dc 0x85dff6ad6457d0d314a31b437)])]),(36,.s 0 0x140605c1820000 0x6a0048d0480100040 0x6a0100811410308c0 [(53,.ds 0x7edac56d5245d0f21c1e [(60,.s 1 0x28000891000020080 0x90008b0040800008 0x21000001440030048 [(33,.c 0 0x210000a0040830000 0x1020000200000048 0x8020021240820080)])]),(59,.s 0 0x2800021480830040 0xb0108805c1110040 0x1010011341820880 [(65,.s 1 0x811000920080 0x200000105c1100000 0x10000411c1820800 [(33,.c 0 0x1800040141020800 0x21000040280100800 0x20000001341820080)]),(42,.dc 0x1df699524950f418f6318ba)]),(60,.ds 0x7915b45cff [(50,.ds 0x7f5a76494e51d0f2f85c0cc1b [(65,.dc 0x143)]),(33,.c 0 0x200100a0140030800 0x9000000280110848 0x1010001340820088),(3,.c 0 0x200000205c0030008 0x9010890180100800 0x1010021040820888)]),(33,.c 0 0x200140e1100820000 0x4a0040801c0110048 0x6a010001241030880),(3,.ds 0x1b [(47,.dc 0x87e0e5f552498fb3dcc52105c)])]),(52,.s 1 0x8000af8000900080 0x8814886001120000 0x10178481830040 [(3,.s 0 0x420040ea400830000 0x43010080281110008 0x9010838201820080 [(44,.c 0 0x10120000820000 0x4a000190000110008 0x4a010880201030080),(45,.c 1 0x210201120088 0x8000072480900008 0x48000002681010080)]),(33,.s 0 0x408040ae000830040 0x490101c0080110040 0x3010168201820080 [(45,.c 1 0x80002002811200c0 0x8800062080900040 0x40800020201010080)])]),(3,.ds 0x1b [(53,.ds 0x1ec5b16757152434c52e81e [(60,.dc 0x829fd79d454a91243cbe2081f)]),(33,.ds 0x15a434c5 [(45,.c 1 0x1000200281100088 0x620c0920008 0x1000020241030800),(32,.dc 0x1ed59d524f904)]),(24,.c 1 0x80004b90101100880 0x8f2040920008 0x205c1030888)]),(24,.ds 0xc5 [(43,.dc 0x87ddf6bd5b4a914434fc2e85d),(45,.c 1 0x20210201120880 0x820072040900000 0x8000206c10108c0),(33,.ds 0x10d [(32,.c 0 0x20000162000830000 0xc8800100200110040 0xe0800020301020080),(38,.dc 0x2134c8a7)])]),(33,.ds 0x85d2a43cfb [(63,.dc 0x7edaf)])]
private def c14_34 : Cert := .s 0 0x184860e81400080 0x8340514a0220000 0x6a090881a052300c0 [(32,.ds 0x1e4410ea06c0f [(42,.s 0 0x900040121020002 0x2200004020411004a 0x2a0800013050300c0 [(13,.c 0 0x22100040024420042 0x8080041100100002 0x2a0800012051220c0),(22,.dc 0x76cb2)]),(34,.ds 0x1da454a3 [(66,.c 0 0x4000002040002200a 0x40000010101100000 0x8002110102008a),(13,.dc 0x3ac6a)]),(13,.ds 0x28c6e [(55,.c 0 0x20000021104422040 0xc3000010120100000 0xe30800010050200c0)]),(20,.dc 0x768a3)]),(11,.s 0 0x6b9040404a4000840 0x10008f004012080a 0x2a0800214c40200ca [(35,.s 0 0x1000060840020808 0x29800051020500840 0x2a0000210455200c8 [(66,.dc 0x85d4a5151c3ecc62c8a31741b),(31,.c 0 0x21000021024420840 0xb800010080000808 0x2a0000018850200c0)]),(33,.s 0 0x4190406006002080a 0x290000c1004500840 0x2200002124152008a [(31,.ds 0xfb [(43,.dc 0x87ddf71d5a498ef2c85d06c0c)])]),(22,.ds 0xb6 [(26,.dc 0x5fd4e51cfb3d8d32dc8e0780e),(24,.s 0 0x200000e1000420840 0x408040400c100080a 0x280808010c10200ca [(40,.dc 0x82947494fc3d8c617c340780c)]),(31,.c 1 0x800011000020888 0x288808b0000400008 0x80808010800008c2)]),(24,.ds 0xc7 [(41,.dc 0x1fb5f526450fb3148e0cc0e)])]),(20,.ds 0x1da28c1b [(1,.s 0 0x610100c1004030002 0x9800870040102002 0x2810021241022080 [(50,.dc 0x20e79d94528d531c851a80f),(34,.c 0 0xc3800020041022002 0xeb010890400100000 0x20010001445030082)]),(60,.s 0 0x20914021400022000 0x1184800e00100048 0x29090881a04030080 [(40,.c 1 0x100441100c8 0x20810011000122008 0x20114001c44030040),(30,.c 0 0x20904001404030040 0x9000880440112048 0x21080001a44022088)]),(13,.c 0 0x114060c41022000 0x6a104890e04100040 0x620900012450200c0),(30,.c 0 0x421040c0c44020040 0x688000d1000110008 0x2a0808012451300c0)]),(1,.ds 0x1a80c [(50,.s 0 0x1010020041422002 0x29004001004010002 0x28010011245230080 [(61,.dc 0x7b9a7)]),(34,.ds 0x79112 [(41,.c 0 0x1810021000222002 0x4b020000424010002 0xa010801405230080),(30,.c 0 0xe3000001404030002 0xc3820000061202000 0x8800891041022082)]),(60,.ds 0x1e4 [(30,.s 1 0x820810060402080 0x820091024230000 0x1000001040622002 [(33,.c 0 0x21000080040430002 0x1820000220202002 0x8800001244022080)]),(31,.ds 0xfd [(43,.dc 0x5686d)])]),(30,.s 0 0x200000c1000620002 0x4a820050064010002 0x4a000801245230080 [(13,.ds 0x6d [(47,.dc 0x83dee49cf6358c62ac6a)])])]),(60,.s 1 0x830811020220080 0x288200b0024412040 0x28114081c04230040 [(33,.s 0 0x110021080620040 0x18240002a0002048 0x9010081204232088 [(65,.dc 0x839ac6510d3dcea2b41b),(30,.ds 0x1c46b194569253d8ab0d81e [(59,.dc 0xaf)])]),(31,.s 1 0x80108010842200c0 0x288000b0084412048 0x910031800222008 [(29,.c 0 0x200100210a0030040 0x9000890080012048 0x21090001800022088)]),(3,.ds 0x3ac1c [(53,.c 0 0x200000a0c40430008 0x10a0890800000000 0x9080821044020088),(30,.c 0 0x20104080c40430008 0x1184810c20200000 0x9080801044020088)]),(30,.s 1 0x1080810060200080 0x20000011424632040 0x21084081844020040 [(63,.c 0 0x100000c40422000 0x1924000820200000 0x9000001040220080)])]),(30,.ds 0x15c448f5 [(65,.c 0 0x20104041420420000 0x824050440202008 0x20880801a41022088),(13,.ds 0x6a [(56,.dc 0x1c456d52)]),(3,.ds 0x1b [(29,.c 0 0x20000c0440030008 0xa000091020010000 0x8080801a41020088),(53,.ds 0x6b153 [(43,.dc 0x1bd6bd0d3d8c52383d)])])]),(13,.ds 0x6a [(56,.dc 0x7115b548fd)]),(3,.ds 0x3a81b [(53,.dc 0x6b15a54d15)])]
private def c14_35 : Cert := .s 0 0x1080168001402880 0x418243c4120020800 0x2208028e5850300c0 [(21,.s 0 0x10841404c1412000 0x228041c4480020048 0x230800980412200c0 [(66,.c 1 0x80218001220080 0x36040602008 0x801284c1402088),(45,.c 1 0x242041220088 0x20800072400612000 0x8000300c1022048),(37,.c 0 0x220000a0040430048 0x3080002001200040 0x1080038041022088),(41,.c 0 0x2000020480630040 0x3804104080012048 0x1080120001222088)]),(52,.s 1 0x400002b00245000c0 0x4081008c005022040 0x141784a1520000 [(61,.s 0 0x2010020420420000 0x2880146480000008 0x90152080022080 [(50,.dc 0x7bdbd6514328c6a),(20,.dc 0x768a3)]),(67,.s 0 0x100e0480030040 0x6484512048 0x9000c001522088 [(40,.dc 0x51d32)]),(37,.c 1 0x10208021120080 0x32024512008 0x400100b8001422048),(16,.dc 0x7713420c1c),(3,.dc 0x3ac1e)]),(20,.ds 0x7694328c1b [(50,.c 0 0x22004020044020040 0x1084018001100008 0x30800080450328c0),(66,.c 1 0x40000200141020080 0x4000003e000102008 0x138541122808),(30,.s 0 0x23000142444030840 0x18001d4000102808 0x288000c0410220c8 [(45,.c 1 0x2000411200c8 0x20800012404112048 0x1800050041022800)])]),(30,.s 0 0x2200028a444030048 0x438a43c8020000000 0x10801400410228c8 [(38,.c 0 0x2100014c400430800 0x43020158064000840 0x420800040450200c0),(40,.s 1 0x80824310061020008 0x20820012424002880 0x420000000410328c8 [(22,.ds 0xb3 [(26,.dc 0x21d6b59559d2f3586b0e81c),(37,.dc 0x21d7b9ad51cb720c3a0d01c)])]),(22,.ds 0xb2 [(26,.dc 0x791bd5b964550f72dc6f1701f),(37,.c 1 0x202041022048 0x200800820004100c0 0xa0008041002888)])]),(40,.ds 0x143 [(50,.c 0 0x23000000004432840 0x1004010000000808 0x220840000050200c0),(66,.c 0 0x40000204500420000 0x40080112080000008 0x80306181022880),(3,.c 1 0x80210001020088 0x200001124a4410008 0x200a0102585010880)]),(3,.ds 0x5681f [(45,.c 1 0x80240001020088 0x200000624a4410008 0x21080002485010880),(32,.c 0 0xc3000020120420000 0xe3000142404010008 0x2008010a505030080)])]
private def c14_36 : Cert := .s 0 0x4190416806002080a 0x2b02015a484310840 0x2a000aa6dc40300ca [(58,c14_30),(27,c14_31),(57,c14_32),(23,c14_33),(36,c14_34),(55,c14_35),(22,.ds 0x528c62c86a [(50,.ds 0x64d45434ad [(52,.c 0 0x402000042204a 0x9014018001000000 0x30100082050300ca)]),(66,.ds 0x21469d474f92b43cfb2bc5f [(30,.ds 0x2135b1454f1324bd0d [(35,.dc 0x1674f51c2b45d)]),(44,.c 0 0x10104100622800 0x4000013000000080a 0x10830b0122008a)]),(59,.ds 0x1db [(52,.c 1 0x800a10a01020080 0xa8000b0084410040 0xb000948a850100c2),(21,.c 1 0xa50a01220080 0x2a0000f00c0610040 0xb000908ac10100c2),(33,.dc 0x20a5b95a435063dcc51740c)]),(52,.ds 0x1a606c0c [(33,.ds 0x569334346d [(45,.c 0 0x22000043200a 0x9010242084000040 0x101006020102008a)])]),(33,.ds 0x20a5690d40c851b45d [(45,.ds 0x16c [(42,.c 1 0x24004122008a 0x40204612040 0x2000024502084a),(60,.c 1 0x2220c40200c8 0x20002284612840 0x102002024022080a)]),(38,.dc 0x83ded53932354c521c5c)])]),(13,.ds 0x6994a3acc61a80c [(50,.c 1 0xa004000045120040 0x80000302003020c0 0x3000018245220082),(66,.ds 0x21353d474fd2a448fc29c6f [(33,.c 1 0x102021c1020080 0x22280302000 0x10108341320002),(21,.dc 0x8492b4500e)]),(56,.ds 0x17b56d0d418c52b86d [(45,.s 1 0x80102020c50200c0 0x8000032284302040 0x1010050241320000 [(65,.dc 0x82de75112b3f4ac2906f)]),(30,.c 0 0x22100002044020040 0x91009d8000300000 0x30001482412220c0)]),(33,.ds 0x15a435063146d [(45,.c 1 0x80002020c50200c0 0x80200622a4302040 0x1020000261320002)])]),(52,.ds 0x698c606c0c [(33,.s 1 0x1010200281120048 0xa0040860841100c8 0xb0101c8205010082 [(29,.s 0 0x32802002004a 0x101034a281000000 0xb0100802010300ca [(38,.dc 0x7fde4699544cd0d3fcc60dc0c)]),(41,.s 0 0xc090402600002000a 0xc9110000081100040 0x301002020503008a [(44,.c 0 0x910120000020042 0x4800010400011004a 0x4a010000205030080),(45,.c 1 0x90102002811000c0 0x8000022084130048 0x101002020102000a)])]),(41,.ds 0x14a [(50,.dc 0x7f5ed65cd521433),(66,.dc 0x21469d673ec0e)])]),(33,.ds 0x10f [(31,.s 0 0x439000a802101004a 0x4a000284084030040 0x100020c20122088a [(65,.c 1 0x80000204081020008 0x9000002a0200888 0x100000c201220882)]),(63,.ds 0x1fb6bd2b2bca7 [(24,.ds 0xc5 [(45,.c 0 0x24204102000a 0x8920220020100000 0x92002026122088a)])]),(37,.ds 0x12b34ca7 [(53,.dc 0x829ed79d3d4a8d231c820d00c),(24,.dc 0x5b15c4bd0d410c528c5d)]),(24,.ds 0xc6 [(41,.c 0 0x40904304120030040 0x2012000031004a 0x22430102088a)])]),(24,.ds 0xc6 [(41,.dc 0x7edaf53d2b450fb2bca721033)])]
private def c14_37 : Cert := .ds 0x6f8c6 [(43,.s 0 0x10a00000c1081400 0x30582480300c00 0x1490502441204880 [(29,.ds 0xea [(62,.dc 0x7d9d66f55a3acc5),(12,.dc 0x5915a450eb)]),(22,.s 0 0x4420080040484400 0x1030502080280c00 0x5490100041204880 [(12,.dc 0x1f7791ab5dd642d862)]),(62,.dc 0x1f6759bd6ad5a3ecc52705c)]),(32,.ds 0x1e44f904 [(41,.ds 0x2135dd4a [(10,.dc 0x21440cb21583d),(12,.ds 0x62 [(29,.dc 0x7d4eb)])]),(12,.s 0 0x21400010104505000 0x45000540500010040 0x4805184015140c0 [(29,.c 0 0x21080108401011040 0x4400550420010040 0x5480458101004080)]),(10,.dc 0x851775514540cb21583d)]),(41,.s 1 0x4004220845000c0 0x400844020a5081440 0x480120401511c00 [(53,.s 0 0x1400020400405000 0x1020502004010040 0x4805024054140c0 [(62,.dc 0x7dd645392a450d221034)]),(21,.dc 0x8459252cfd2ccac268760f835),(14,.s 0 0x400841204a0180400 0x1010502485000840 0x1490020001104c80 [(12,.s 1 0x40404500024504000 0x40000020025001880 0x4000004815048c0 [(52,.dc 0x1bf)]),(22,.c 0 0x41014120000480800 0x40084402085080440 0x1490100001004c80)])]),(52,.s 1 0x8040a0050014c0 0x40400412004594040 0x484158481505400 [(29,.c 0 0x5010140420010000 0x8050a481011440 0x5490058001005480)]),(60,.ds 0x1e46ad773d4a3 [(10,.c 0 0x21080000440410440 0x4402024200440 0x1480010064204080),(12,.c 1 0x424410060704000 0x20020010024301880 0x4000004c04148c0)]),(30,.ds 0xf5 [(20,.ds 0x7d577550a3 [(12,.c 1 0x4045100001040c0 0x20080000445111040 0x480058041005880)]),(12,.c 0 0x20400100444415040 0x44024550420210840 0x4480458041604880)]),(12,.c 0 0x20400110484515040 0x440245404a0210840 0x4480458001704880)]
private def c14_38 : Cert := .ds 0x1b5534f5 [(52,.s 0 0x410441c8024090042 0x901014a081101002 0x4500920050150c0 [(35,.s 1 0x84000320841000c0 0x48000002885091440 0x1400178801101400 [(29,.ds 0x14b3ac76 [(16,.ds 0x1e16d94e5112b3f4ec [(39,.dc 0)])]),(14,.ds 0x76 [(41,.ds 0x14b [(66,.dc 0x214)])])]),(47,.s 1 0x404008000041004c0 0x40000122084885042 0x140014a080904402 [(16,.c 1 0x808021101482 0x440062020900000 0x440128081011402),(29,.c 0 0x1050168021000002 0x100094a080001442 0x450800001005480),(24,.c 1 0x109020801040c0 0x60081901442 0x40010102001085402)]),(10,.s 0 0x105014a001800002 0x49004180024000442 0x84500980050044c0 [(16,.dc 0x5514f2fc82),(41,.dc 0x849fb75d9253d2b3a8d32f433)]),(41,.ds 0x6994f4acd3318bf0cc0f [(16,.c 1 0x140020a1101000 0x20080910080 0x1010102001011082),(20,.ds 0x75cbd29c0c [(12,.c 1 0x480000000041040c2 0x49010020005801040 0x1014100001104002)])]),(23,.c 1 0x80040100809840c0 0x48010082081111040 0x101015a001805080)]),(23,.s 0 0x60028141881c00 0x680240ca080090c40 0x684400901410140c0 [(44,.ds 0x5ed6756ca3 [(66,.dc 0x2125914f50cbf19c57)]),(47,.s 1 0x400842080104080 0x40000062040811040 0x404200080c0194c40 [(60,.dc 0x20b79dd14b8fc2fca421834),(24,.s 0 0x60020040891c40 0x420042080184c00 0x4408000411140c0 [(66,.dc 0x84d4e4a8ff),(65,.dc 0x20a5ed574a8ff318bd28c75)])]),(60,.ds 0x1e47594e410bd29c9a [(53,.dc 0x6ad2a),(10,.dc 0x20857)]),(20,.ds 0xa7 [(66,.dc 0x21353d2a)])]),(20,.ds 0x1e456d54318a3 [(14,.ds 0x5ed641d867 [(24,.ds 0x31c0f [(6,.c 0 0x440160040081800 0x4142000104840 0x444822941004080),(65,.c 1 0x4800900104082 0x20004802141081000 0x140841184802)]),(1,.ds 0xc [(11,.c 0 0x2144012a044001800 0x410041c8000104802 0x440820040104082)])]),(12,.ds 0x21759062 [(50,.c 1 0x8004010001100880 0x28000030044111040 0x10000080450108c2),(1,.dc 0x17b1780c)]),(1,.dc 0x17b1780c)]),(60,.ds 0x791ab [(10,.ds 0x4a8eb15c0c [(16,.c 0 0x440022840010402 0x1004000920200402 0x1440830140200080),(14,.ds 0x57c76 [(47,.c 0 0x20040022044000442 0x1000800020200442 0x1440820040004080)])]),(12,.s 0 0x290000a08c4011042 0x1064000920200802 0x84400101c42148c0 [(47,.c 1 0x208000e0204082 0x20020020024211040 0x10000000c4014842)]),(14,.s 0 0x210400a0824080042 0x14048009c0004002 0x204400800c42048c0 [(53,.dc 0x20a755af56d4f4a8f634875),(37,.ds 0x4ad05 [(47,.c 1 0x802044204082 0x20000022024280040 0x21000000040004842)])]),(1,.ds 0xc [(11,.dc 0x17b56c5e)])]),(12,.s 0 0x204401800c4001042 0x400241780a0200842 0x440878941200880 [(63,.c 1 0x24008121200880 0x460020940201000 0x4401680c1000882),(16,.dc 0x1945514e50cc72ac8219c0f),(14,.ds 0x75d545393e3dcae1dc5e [(6,.ds 0 [(42,.dc 0x7557f47d073d8c72ac7517036)])])]),(24,.ds 0xc6 [(43,.dc 0x6d9ab568f63ac9c0f40f),(14,.ds 0x1dc0f [(6,.ds 0xfb2bc33 [(42,.dc 0x1523bc9c)]),(65,.s 1 0x40420e0284002 0x20000842901200080 0x208009c1004c82 [(44,.c 0 0x20440000040080c00 0x20100020284c02 0x440900941004082)])]),(1,.ds 0xc [(53,.dc 0x6ad52),(11,.dc 0x17b5505e)])]),(14,.s 0 0x40464068040080c00 0x2010a0a4284c02 0x4409a29c0004082 [(6,.ds 0xfb2bc33 [(29,.c 0 0x40168160000800 0x94a880000c40 0x440800940004480)]),(65,.s 1 0x4800920204080 0x200001420a0200002 0x2014a980084c82 [(30,.dc 0x209759ac64d1b3d83a)])]),(1,.ds 0xc [(53,.dc 0x6ad52),(11,.dc 0x5ed5b5505e)])]
private def c14_39 : Cert := .s 0 0x1611241e8020081002 0x940014a084100442 0x1405240002a0190c80 [(32,.s 0 0x1100168221481402 0x6d000148104010042 0x684000002050954c0 [(20,.ds 0xd629c9a [(66,.dc 0x84dd753d2a41462),(37,.dc 0x1d64bd0d354c529876)]),(37,.ds 0x12f [(66,.dc 0x4ad0f41854)])]),(21,.s 0 0x1400128040485002 0x690041ca080010042 0x684000802406140c0 [(56,.ds 0x7cdd5719675692f3fcc62ac54 [(60,.dc 0x7f9c257d2b3f88619c57),(14,.c 0 0x201001e8041001000 0x40014a280000440 0x500000241204480)]),(62,.ds 0x7d8b7 [(10,.dc 0x7cd9259d5a5392f314b62ac54),(24,.c 0 0x200001a00c0491042 0x4004102081200042 0x404022241081080)]),(10,.s 0 0x604000a0040410442 0x100414a000200442 0x1400128241600080 [(63,.dc 0x1fb64952),(14,.ds 0x76 [(41,.c 0 0x122000600442 0x141004000201000442 0x1400102201204080)])]),(24,.ds 0x194550fc314ab [(1,.c 0 0x600040a0041481002 0x48004142080294000 0x84001002c1015082)])]),(52,.s 0 0x1110128221081002 0x490041ca084010042 0x484100802050150c0 [(62,.s 1 0x10002285001080 0x10402a0a4180402 0x100a8201111442 [(44,.ds 0x5955c [(22,.dc 0x75da156cb3278831580d)]),(22,.dc 0x6555b2cc9d20c34)]),(20,.ds 0x849fb6495b5512f28c33 [(41,.dc 0x75d4f4acd329c85)]),(10,.dc 0x2137996756d2f2c854),(22,.ds 0xb2 [(19,.c 0 0x1010168000484002 0x90001ca085000042 0x410002281404080)])]),(62,.s 1 0x240002a1180880 0x200200aa084111400 0x1a8201001cc2 [(56,.ds 0x1c558834 [(30,.dc 0x719655713d43cf61743a)]),(22,.c 1 0x41020c5001042 0x200000a22844100c0 0x20008241091c82),(30,.s 1 0x4080061180042 0x200000822041110c0 0x20008241010c82 [(44,.c 0 0x24400180044000042 0x20100021181442 0x4400000241091c80)])]),(30,.s 0 0x2140014a044405002 0x1491241c8020180042 0x140524000260494880 [(10,.s 0 0x41504148060404002 0x290001ca000000442 0x284000802454044c0 [(16,.dc 0x31c85)]),(24,.ds 0xc5 [(16,.dc 0x1ab3acc7)])]),(22,.s 0 0x690001a8004410042 0x100414a281081402 0x484000002050954c0 [(53,.c 0 0x214001e8000405002 0x902014a000010042 0x84000022054140c0),(11,.c 0 0x214001e8000405002 0x4900414a084000042 0x404002281404880)]),(24,.ds 0xc5 [(16,.c 0 0x504160020000402 0x20142081101002 0x400022201011480),(14,.ds 0x77 [(10,.c 0 0x20100122020000442 0x404040c0000004442 0x20400102201004080)])]),(14,.ds 0x77 [(10,.c 0 0x2010012a024000442 0x410040c8200000402 0x214001022040040c0)])]
private def c14_40 : Cert := .ds 0x534c6 [(52,.s 1 0x108000d024840100c0 0x148504820020580000 0x400522c84510442 [(12,.ds 0x851c55e863 [(50,.ds 0x1d665d4b350c72d8a61d835 [(16,.c 0 0x1014000001001002 0x5400020000500002 0x410020001511080)]),(29,.c 1 0x8000d004800140c0 0x104200a1001040 0x9010100c01015002),(14,.s 0 0x1110020801401002 0x1000d00c84100042 0x4105004850050c0 [(66,.c 0 0x10520480001002 0x40400100080504002 0x410c00c01504080)]),(24,.s 0 0x4110520480410040 0x8000900c81111042 0x4410400801001082 [(66,.dc 0x84dd75f51d458c52dca71880c)])]),(14,.c 0 0x41114100420484002 0x1400522084100442 0x410820c01504480),(24,.s 0 0x401145024a0080442 0x10c400020080500442 0x410d22c01500080 [(16,.c 1 0x100014c02001000080 0x100104c20820500402 0x10102c81110402)])]),(60,.s 0 0x1504020820580002 0x1020402984200842 0x8420020100714880 [(34,.s 0 0x9000020504091840 0x1020000120300c02 0x84000004041144c2 [(47,.ds 0x17f [(1,.dc 0x53912348a32788219c5e1580c)])]),(10,.c 0 0x1100020920600402 0x108004c02804010442 0x94000021042140c0),(47,.s 1 0x120800020704080 0x20022084391040 0x11000020a4414042 [(11,.c 0 0x1500020020504002 0x1000802084001042 0x400800000105880)]),(12,.ds 0x67 [(53,.dc 0x52862),(11,.dc 0x11f1700f)])]),(14,.s 0 0x5000200a0584442 0x140024502484200442 0x400d02d05704080 [(11,.c 0 0x40104120420001802 0x400502484504840 0x400820801505082),(12,.ds 0x3ac62 [(56,.dc 0x1c43ec33)])]),(1,.ds 0xc [(53,.c 1 0x8000802005001082 0xc400420004400000 0x4400502401011002),(11,.c 1 0x4c000a1000082 0x404022024501000 0x400520481500802),(12,.s 1 0x400800024700080 0x4420425201000 0x404500481500002 [(32,.s 0 0x400020000501002 0x4c000500404010002 0x400500505510080 [(29,.dc 0x7fdf65d8eb)]),(16,.c 0 0x4120480411002 0x44045000a0300000 0x4400c20001001082)])]),(12,.s 0 0x1401241004a4011040 0x4400520480710040 0x140524820921500080 [(63,.c 0 0x124020921401000 0x8024500580300800 0x400500c01201880),(11,.c 1 0xc008850010c0 0x5044200a4500040 0x400920c01501800)])]
private def c14_41 : Cert := .ds 0x755672d4ab29475 [(55,c14_37),(54,c14_38),(23,.s 0 0x1030028141881c00 0x680244ca080090c40 0x694100903410100c0 [(44,.ds 0x5ed6756ca3 [(66,.dc 0x2135fd6443ca71d457),(62,.ds 0x1f6 [(24,.s 1 0x20880201180c80 0x40108a0140901000 0x4030100341090c40 [(65,.c 1 0x20800141081080 0x20020000300900400 0x20000100241181c00)])]),(14,.ds 0x75 [(33,.dc 0x20a568bf1dc33)])]),(47,.s 1 0x4008000c0104080 0x20000862400910040 0x2042000a4c0094c40 [(52,.s 1 0x10802480104080 0x68081981400 0x4001000a401095440 [(60,.c 0 0x1010020000881400 0x802480190440 0x14100024800140c0)]),(12,.ds 0x6b17a55463 [(24,.c 0 0x4400060440805800 0x60020040480110840 0x644008000410140c0)]),(24,.s 0 0x4420060040884c00 0x20020802480190c40 0x244000024c10140c0 [(66,.dc 0x212538c72f475)])]),(62,.ds 0x7d8a7 [(34,.c 1 0x100801411000c0 0x200000a0400911040 0x20030008541090c00),(24,.ds 0x19756d2f3fcc728c33 [(16,.c 0 0x4010002040811000 0x424020180110400 0x4410020241100480),(65,.dc 0x829ab4a9073ecbe)])]),(34,.ds 0x56d1728c75 [(66,.dc 0x21375d4f448bd29c66)]),(14,.ds 0x75 [(20,.ds 0xa7 [(66,.dc 0x21475d3d43cc51d85d),(33,.ds 0x10f [(43,.dc 0x56d2a)])]),(33,.ds 0x10f [(43,.dc 0x79da756d2a434fe31c76)])]),(20,.ds 0xa7 [(66,.dc 0x21475d474f50f3145d)])]),(33,c14_39),(41,c14_40),(52,.s 1 0x484008900045040c0 0x481045c24a4080040 0x404552c80504402 [(68,.c 0 0x1010148401411002 0x10001ca884100442 0x410090801105480),(16,.s 1 0x4c4a081001482 0x504452880500000 0x400118401511402 [(29,.c 1 0x810821001480 0x4004124a0010000 0x400d48881001402)]),(39,.s 1 0xc0a0840014c2 0x405044020a4584040 0x400008c00505402 [(63,.ds 0x1fc [(46,.c 0 0x10400800081402 0x8100008820500402 0x510408020400080)])]),(12,.s 1 0x80008808050010c2 0x48504090024504040 0x400150c81505002 [(46,.c 0 0x41110000821001002 0x9000480804500042 0x8410080001505080)]),(24,.ds 0xc7 [(42,.c 0 0x110000820484402 0x8400040800100442 0x410840001404080),(44,.dc 0x16547c57)])]),(60,.ds 0x1e4 [(53,.c 0 0x1400002840405002 0x21020400c04010042 0x28400c904444140c0),(10,.s 0 0x1100000860400402 0x28004882d04010440 0x294000124440140c2 [(46,.dc 0x5cd5f418d32ac0c),(21,.ds 0x2b80c [(30,.ds 0x6495f4ad122dcab [(47,.dc 0x20a79dc65fcb220834)])])]),(12,.s 0 0x1400090800505002 0x29004c00c84010042 0x284000105847148c0 [(29,.ds 0x1fd5f5775151a410f63ac5c [(1,.dc 0x1fb7557b56d433a8751980e)]),(56,.c 1 0x400c100c0204080 0x28000490004311040 0x94000001c0114840),(30,.ds 0x514f6 [(20,.c 0 0x1004000c40001842 0x29000c90004110800 0x204004000440150c2)])]),(1,.c 0 0x1404000060484002 0x29000c92484110002 0x204004025c4614880),(30,.c 0 0x1504000860484000 0x29000c92c04110040 0x204004024446148c0)]),(1,.ds 0xc [(53,.c 1 0x8020810040414080 0x20020492405001000 0x800054a441414002),(11,.s 1 0x8004d98001100880 0x28400892044505000 0x4000480c1404882 [(34,.c 0 0x64400080444004800 0x8421101802 0xc400818041005082),(29,.c 0 0x200001420e0005002 0xc400dd0080000002 0x4400408061004880)]),(12,.s 0 0x600041c04c5011002 0x40045484a0700000 0x400018061505082 [(63,.s 0 0x8000108040401002 0x4005484a0300002 0x84004405c1400080 [(50,.dc 0x6493d2dc66)]),(47,.c 1 0x4008000e0304080 0x20000000425711000 0x4001480c5005002),(32,.ds 0x103 [(46,.c 0 0x20000008004515002 0x40400408020000002 0x400400101514080)])]),(30,.ds 0xf5 [(20,.dc 0x1fb7d57756d54318a3),(24,.ds 0xc6 [(43,.ds 0x223568f62c8af2783d [(29,.dc 0x7d9d65dd5b31476)])])]),(24,.ds 0xc6 [(43,.ds 0x5915f4a9123f0b729c9e1583d [(29,.dc 0x12e45857)])])]),(30,.ds 0xf5 [(20,.ds 0x1fb7d57756d54318a3 [(12,.s 0 0x104148c45001800 0x28000dd8000110840 0x284000800451150c0 [(66,.dc 0x8597745cc728c62),(62,.c 0 0x24400180444011040 0x104900c00110040 0x4504008841000880)])]),(12,.ds 0x15f31867 [(16,.ds 0x5913f45084 [(53,.dc 0x1d66bd7d474f631cb61883d)]),(34,.c 0 0x24400080444005800 0x48020018420200840 0x4420818061204080),(44,.ds 0x164 [(53,.dc 0x1f56acb2)])]),(24,.ds 0xc6 [(43,.c 0 0x4520000060484c00 0x20582400280c00 0x4400502441204080)])]),(24,.ds 0xc6 [(43,.ds 0x5dd5b3f0b22bca32786617c3d [(62,.c 1 0x20000081181080 0x1201024a0700800 0x182401281c00)]),(12,.ds 0x59154450fc2dca71983d [(53,.c 0 0x28000110400415040 0x4420540400010040 0xc400c50801404080),(11,.ds 0 [(31,.dc 0x88e137ed453fcb2)])])]),(12,.ds 0x62 [(50,.dc 0x1944f85e),(66,.c 0 0x918800501800 0x40400508480000800 0x400c10580704080),(29,.dc 0x1641983d),(56,.c 1 0x4400c10100204080 0x2c000080184311040 0x84001580801148c0)])]
private def c14_42 : Cert := .ds 0x1e456c57 [(50,.ds 0x6d592534f52d40c [(52,.c 1 0x8004011000904080 0x8040030204502000 0x400012048044c2)]),(45,.s 0 0x1100220060c02400 0x20050602684000440 0x29050010640006080 [(20,.s 0 0x1040022044802002 0x29000410600100042 0x200406206400060c0 [(56,.c 1 0x106020440040c0 0x100432204102040 0x1010010240106000),(52,.dc 0x6997653d474590e1bc33)]),(21,.ds 0x1fb5dcad [(1,.dc 0x1a80e)]),(1,.ds 0x1fb79db65d96d4590e3dc0c [(40,.c 0 0x210100024c4000402 0x402100a0400402 0x1050200040402080),(65,.dc 0x799b75cd1743cf6)])]),(54,.s 1 0x80008120a43040c0 0x90000220c4802042 0x1000090960b04002 [(10,.ds 0x55 [(32,.c 0 0x1040022004802002 0x29000011020000442 0x280400211000064c0),(36,.ds 0x126 [(40,.c 0 0x1010000840002402 0x20040010820200442 0x210500010448000c0)])]),(36,.ds 0x126 [(40,.c 0 0x1050000940002002 0x210000108a0300042 0x200500011c48000c0)])]),(37,.s 0 0x1100020940c06002 0x29000082904300440 0x281008902409044c2 [(29,.s 0 0x210000a0820000402 0x9010002940004042 0x200100b0340006480 [(47,.dc 0x83de65ed4a4bcf61d46e15034)]),(52,.dc 0x7ede6711a65fd0e2f4750cc0c)]),(1,.ds 0xc [(32,.dc 0x12743506),(30,.dc 0x79977495173d8ad1d46e1503d),(52,.c 1 0x108000891020104080 0x8000cb0604502000 0x401684004482)]),(52,.ds 0x6997745d0d3fcba2d83d [(10,.ds 0x49d16 [(46,.dc 0x7fd7357d26)])]),(30,.c 0 0x1100000860c02400 0x28000c90e04100440 0x210004016442060c0)]
private def c14_43 : Cert := .s 0 0x41041204e0c02000 0x22004102684300440 0x26000a80b401024c0 [(1,.s 0 0x40100004c0402402 0x202001030a4300402 0x24210b83144000080 [(50,.s 0 0x4020000502402 0x4210000040200402 0x2210020245502080 [(65,.dc 0x20f739273d8b729c6d),(36,.dc 0x7dd273d8a3)]),(61,.ds 0x1ed43506 [(47,.c 1 0x820060300082 0x200103420702000 0x22001230c0000402),(41,.dc 0x1f37396653d2e499033bca7)]),(41,.s 1 0xa00601302080 0x200123024700000 0x200103685002402 [(32,.c 0 0x200103400402402 0x4000020120100402 0x200123225100080),(67,.c 0 0x10022480602402 0x4000801080100402 0x4010003605200080)]),(33,.ds 0x10d418c5 [(45,.ds 0x1a75b8d5 [(30,.dc 0x5b00e)]),(43,.dc 0x5686d)]),(24,.ds 0xc5 [(45,.c 1 0x10200061300080 0x20200002420702000 0x202100020c1000402),(43,.ds 0x56caf [(29,.c 1 0xe1000082 0x200103420002000 0x2001830c1000402)])])]),(36,.ds 0x7cd5c4951c4590e410ff354c6 [(47,.c 0 0x221000204e4c00440 0x6010801080300440 0x4110021061e02080),(30,.c 0 0x6104080c40800440 0x22000081024700440 0x24000001241d02080),(52,.dc 0x7d9a656d264510d34cc51b433)]),(52,.ds 0x1a65fd6f57d1f434c51b433 [(61,.ds 0x7cdce5992e470ff [(47,.dc 0x7b0fc)]),(57,.ds 0x1cf [(20,.c 1 0xa802011020c0 0x2000a0004900040 0x304020e01002000),(45,.dc 0x7cdce5b1173fcd715037),(10,.c 1 0x4880601002080 0x3048a0024c00040 0x200000e05002440)])]),(57,.ds 0x1cf35ca3 [(61,.c 1 0x4000820160e00080 0x4104000f00302000 0x20000202e0d02400),(24,.s 0 0x2042a0c40c02000 0x24004280980300440 0x202008202c19004c0 [(29,.c 1 0x4000a001c1002080 0x4000020f20000000 0x80ec1002440),(56,.c 1 0x4000a001c1202080 0x4100020300300400 0x802c1102440)]),(10,.c 1 0x4100a20160a00080 0x24000000704602440 0x201040a0a64800440)]),(24,.s 0 0x4b82c80100440 0x41001201e0e00040 0x100aa0a61d02480 [(65,.dc 0x82994)])]
private def c14_44 : Cert := .s 0 0x1042a1920e04080 0x6a004a90b04100040 0x62000541684a060c0 [(53,.s 0 0x220129000c06002 0x2e02045a404000040 0x2a200b83c048040c2 [(60,.ds 0x791b66ad7649d16438ba1b80c [(14,.s 1 0xa830048040c0 0x200404a0604402040 0x21040403e00804002 [(30,.ds 0xf6 [(37,.dc 0x20b4acd32d86f),(36,.s 0 0x1000080c40c02002 0x20060480a04000040 0x210404012448040c2 [(47,.dc 0x17f)])])]),(30,.s 0 0x1000280c40c02002 0x28020283804000040 0x290008132448000c2 [(46,.dc 0x1fd5dd25),(54,.dc 0x1e46d96d57543348ba1b80c)])]),(33,.ds 0x57d2e434c5 [(45,.c 1 0x40002020448040c0 0x20022205402040 0x4020040241804002),(30,.c 0 0x40000c8040c06002 0x282201cb000000040 0x2e2001032458040c2)]),(54,.ds 0x7edb75492e [(24,.s 1 0x60a10041000080 0x220173000806002 0x240183041804042 [(35,.c 0 0x40060841002000 0x20220112800000040 0x282401030410040c0)]),(30,.ds 0xf7 [(65,.c 0 0x20040148040002002 0x22015b000804002 0x240a03840806080)])]),(24,.ds 0xc5 [(43,.dc 0x1cf59d27448f6318bf1dc0f),(45,.s 1 0x20612401000080 0x4020070040806000 0x4000402441804042 [(22,.c 0 0x20020041402002 0x2c220452000000040 0x282002020410040c2)]),(30,.dc 0x59d27448f6)]),(30,.ds 0xf6 [(44,.dc 0x1f66ad64),(36,.ds 0x49d12 [(61,.dc 0x7ddee5ed524951f2fcb61dc0f)])])]),(39,.s 1 0x18000440a0a4a000c0 0x40104025c4406040 0x4110008940a04082 [(47,.s 1 0x80a0a43000c0 0x2000024c4c06042 0xc0300008060b04002 [(65,.ds 0 [(10,.c 1 0x4200802000a04082 0x84100000460602000 0x8030000a060804402),(62,.dc 0x7ddc9)]),(10,.c 1 0x40200802004a040c0 0xc0100000464402040 0x8030000a060a04402)]),(54,.s 0 0x40044008060002402 0x821000a184200442 0x250000940a06080 [(65,.s 0 0x200440021c0000000 0x2040009a0b04002 0x240008840806082 [(10,.c 0 0x44008060002402 0x2020000a100200402 0x20240002840806080)]),(20,.c 0 0xc0054002144800000 0xc8204000800104042 0x250008940006082)]),(20,.s 0 0x60104002e04000002 0xc110000940104042 0x64010008344006080 [(46,.c 0 0x60310008144000002 0x8100408000102042 0x210400940806080),(23,.c 0 0x214002540804000 0x6c004000600100040 0x202100083401060c0),(57,.ds 0x1ce [(66,.dc 0x2176993c4750d418f61d86a)])]),(33,.s 0 0x44114008120204402 0x800000a0c4c00442 0x4010000340e06080 [(65,.c 0 0x4100008060c02402 0x2020400a280000402 0x24200000340206080),(57,.ds 0x1ce [(62,.dc 0x7dda764d033d8d62e8b22bc36)])]),(10,.ds 0x55 [(56,.c 0 0x4110008140004400 0x2820040a004200440 0x2c2100001400060c0),(57,.ds 0 [(66,.dc 0x85172)])]),(57,.ds 0 [(66,.dc 0x851a15c8ff)])]),(60,c14_42),(62,c14_43),(37,.ds 0x6d52f3d4c5 [(66,.s 1 0xa12000b04080 0x50030141702000 0x50002941804402 [(33,.ds 0x12b438c62ecb71dc6e [(41,.c 0 0x10222100e04000 0x40000200100100402 0x10002201306482)])]),(33,.ds 0x1ff4ad0d2e8ab298570f40e [(52,.dc 0x1fb6996f57cd329c540cc0c),(30,.dc 0xf634ca7)]),(52,.ds 0x6dda64b8ba1503d [(1,.c 1 0x188000a90020104080 0xa0008b2005502000 0x2000202005004482)]),(1,.ds 0x56d061500c [(45,.dc 0x1ff5b8ab)]),(10,.dc 0x1062e854)]),(54,.s 0 0x54260941002000 0x6a004280984100440 0x220500100c1b04480 [(29,.s 1 0x50a10161000080 0x200171020002042 0x250181941000442 [(31,.ds 0x83dff7bdce6c5a1498ff1d80e [(24,.c 0 0x202100210a0000042 0x8040890081002042 0x20250201801006080)]),(14,.ds 0x77 [(6,.c 0 0x40260840002440 0x210301820004400 0x2509011410040c0)])]),(44,.ds 0x1644180c [(35,.c 0 0x62040020044002440 0xa010110000304440 0x50120841206080),(47,.ds 0x2128297b538d231ca31b834 [(52,.c 1 0x9000009040c2 0x20005102440 0x42000100005804402)])]),(47,.ds 0x2175ed253f0d728c540dc0c [(57,.c 1 0x200800040b04082 0x60085302400 0x422000000c5804442)]),(1,.s 1 0x8a004290004300080 0x200070140306000 0xa2000801c4004482 [(66,.dc 0x1ce6dda7498c71d83a),(36,.s 0 0x220400e0084002402 0x100101c1300402 0x2a050081145004080 [(50,.c 1 0x8004011000304080 0x2000030045302000 0xa000001045004482)]),(24,.dc 0x7f1c96dd5c418c72b876)]),(36,.ds 0x125 [(40,.ds 0x14335437 [(66,.dc 0x849062aca31bc54)])]),(57,.s 1 0x48200290004a040c0 0x480040e0905002040 0x2204010981a04400 [(30,.c 0 0x420442c0041002400 0x2a200210004300440 0x282400008458060c0),(20,.ds 0x854a4 [(26,.dc 0x14435877)])])]),(52,.s 0 0x3141614a0c04000 0x48004bc0c84100440 0x210a11a00106480 [(46,.ds 0x7b5775b51c31c6f1500c [(20,.ds 0x1ef711765bd25318bd1d46a [(57,.c 1 0x80002808009040c2 0xa0004a0005102040 0x42100400805804002)])]),(61,.ds 0x7bd7b [(35,.c 0 0x2010160080402400 0x22000110a0100400 0x210141800004080),(1,.c 0 0x210141480006402 0x1000048300a0500402 0x2210131220504080)]),(1,.s 0 0x214141480004402 0x480000b0084502402 0x210931201506080 [(29,.c 0 0x10060681002402 0x82001110a0004402 0x8210b81601004080),(45,.c 1 0x148000210000504080 0x148000060605002000 0x10685504402)]),(24,.ds 0xc5 [(40,.ds 0x146 [(36,.c 0 0x40114000c21000400 0x1880d00440 0x10011401c02080)])])]),(57,.s 1 0x200a10820b04082 0x2a0000b0024702440 0x2a2040c0c84804442 [(32,.s 0 0x300030120c04002 0x48000440504002040 0x2200450601006082 [(65,.s 0 0x300010400c06002 0x20100440200100402 0x20200010301904480 [(29,.dc 0x5dd523ac54)]),(20,.c 0 0x40300070400802002 0x4a100400205100040 0x2200430305804082),(10,.ds 0x7f903354540d00c [(66,.dc 0x43d052f86a)])]),(46,.s 0 0x300220860c04402 0x6a000680804200440 0x6a2000800410060c2 [(20,.c 1 0x2002800409040c2 0x4a0005102040 0x300400845804002)]),(33,.ds 0x43cf6 [(43,.c 0 0x2000800c0404400 0x1000000a0b00402 0x300000241806082),(63,.c 0 0x304220060c00002 0x8004240080300400 0x82000202c1102482),(24,.s 0 0x403040200e0800442 0x240080704442 0x200220241d06080 [(65,.dc 0x20f6516c3fcba2c87615c0e)])]),(30,.ds 0xf6 [(35,.c 0 0x48200000864004400 0x22000050800700440 0x2a2000000415060c0),(24,.s 1 0x100104a10021300080 0x200050460b06002 0x100304080041804442 [(22,.dc 0x550b3)])]),(24,.ds 0x7f1cf57147318bf2bc7715834 [(29,.c 0 0x2002f0800006402 0x28000280ca0000440 0x282008104810040c2),(65,.c 0 0x20300010c00e04002 0x104a40880100402 0x200a10001b06480)])]),(30,.s 0 0x6a0041c0404402040 0x104150460b04002 0x6a100880a458040c2 [(45,.s 1 0x100210060f04080 0x450605302000 0x100400265c04442 [(68,.c 0 0x240440806402 0x20000210000700440 0x20000000245c040c2)]),(46,.c 0 0x40100000861002402 0x2a000480804500442 0x2a000081041f06080),(36,.ds 0x2145712644856 [(61,.dc 0x7b192549273d8b61b854)]),(10,.ds 0x56 [(66,.c 0 0x40000000840c04402 0x910c00200402 0x100641e06080)])]),(1,.s 1 0x180004a90120300080 0x430605702000 0xfc0785000082 [(10,.ds 0x55055 [(44,.c 0 0x920201402402 0x6a000190024200002 0x6a000880305004480),(36,.ds 0x571262b876 [(47,.c 0 0x860001002402 0x62000000424400402 0x22000801401604080),(32,.ds 0x104 [(40,.c 0 0x1400402402 0x62000010024000402 0x62000001105000080),(42,.c 0 0x2000040201002402 0x28000001024400402 0x2a000001301404080)])]),(14,.ds 0x76 [(43,.dc 0x570ae),(47,.c 0 0x860001002402 0x62000000424400402 0x22000800401604080)])]),(14,.s 0 0x161080706002 0x1620045406a4000002 0x22000e81704304080 [(24,.dc 0x2218295a31c6f)]),(36,.ds 0x5f15c498ae [(32,.c 0 0x2000460605402002 0x68000051020100002 0x6a000401705000080)])]),(24,.ds 0xc5 [(42,.c 0 0x100241820c06400 0x28000200900300440 0x28100801221d040c0),(44,.s 0 0x681000a0000402440 0x40100110020b04000 0x28000980901a044c0 [(33,.c 0 0x20100120220d00400 0x48000180001002040 0x20000000301306480)]),(10,.c 0 0x100620e21c02400 0x68004a81900000440 0x680004116012060c0)]),(10,.ds 0x57 [(66,.c 0 0xa30b00402400 0x40000700d00000000 0xd11600a04480)])]
private def c14_45 : Cert := .s 0 0x41854149020280802 0x2b00015208411004a 0x2a050a8f9842108c0 [(53,.s 0 0x2022012b000005002 0x2060058044010048 0x2240b878440140c2 [(63,.c 0 0x104016804100100a 0x922014b000000002 0x8240207841000088),(60,.c 1 0xa17000004088 0x200400b0044011048 0x1040007844014042),(24,.ds 0x568c5 [(45,.dc 0x73db66ad544bcf6318750780c)])]),(57,.ds 0x73cfc [(61,.s 1 0x210800160304080 0x407482030000a 0x210070140084c0a [(31,.c 0 0x2050020020280800 0x220001008000400a 0x250814800204882)]),(41,.ds 0x53854 [(52,.s 1 0x40a04081100088 0x480000200a4190040 0x4804000480501044a [(50,.dc 0x1fe6dd9231c861d83e0d01c),(14,.dc 0x850ff350a71dc34)]),(14,.ds 0x14f470fb358c62bc7517c33 [(47,.dc 0x538d2314ae270771700f)]),(24,.ds 0xc5 [(45,.c 1 0x40200001300088 0x200020020390800 0x240000081010c4a)])]),(10,.ds 0x1534f0f631854 [(21,.c 1 0x200a50040214080 0x440dc801200008 0x24000804101444a),(14,.ds 0x57c75 [(47,.dc 0x1ce6dcd231476)])]),(30,.s 0 0x682040c8024090042 0xa5c800300082 0x28240a848450100c8 [(11,.ds 0x17b1dc5c [(1,.c 1 0xa94000104082 0x40044084065100000 0x40058045004802)]),(14,.ds 0x77 [(47,.dc 0x5ecaf)])]),(24,.ds 0xc6 [(21,.ds 0x2ac1e [(14,.ds 0x57c75 [(47,.dc 0x839533ecc52bc770d01b)])]),(14,.ds 0x57c75 [(47,.dc 0x20e3ecc51dc5c0cc0f)])]),(14,.ds 0x57c75 [(47,.c 1 0x2008000801040ca 0x400000400a4300048 0x200008024284802)])]),(10,.s 0 0x40804a8c920000482 0x2204005800401044a 0x22050b879042140c0 [(63,.s 0 0x854169020200000 0x800414200100040a 0x5020d90120048a [(60,.c 0 0x84402086000040a 0x9010002900200402 0x1050225140200088),(30,.c 0 0x84400086100040a 0x800014a800200402 0x4034d041200088)]),(60,.s 1 0x83002020048a 0x20840017024210040 0x200442a190401044a [(30,.dc 0x1935a8f61d855),(14,.c 1 0xa810242040c0 0x8040a600400044a 0x100002192020440a)]),(41,.s 1 0x2044a041040100c0 0x14927120204000 0x2050103804214442 [(3,.c 0 0x42010303004214400 0x2044220020000408 0x50923901204088),(24,.ds 0x855db6c57a478c6214560d40e [(67,.c 0 0x50020101000442 0x806800200442 0x50805901014080)])]),(24,.ds 0x57cc6 [(45,.c 0 0x6004000004101044a 0x810052020200442 0x50242041204088),(30,.s 0 0x4084400006100044a 0x153000214442 0x40987841014088 [(65,.ds 0x20f [(14,.c 0 0x2004014204100000a 0x804944820000402 0x40805841204488)])])]),(30,.ds 0xf7 [(65,.c 1 0x80800a50060004088 0x4157800200008 0x8080010b060204402)])]),(41,.ds 0x14a [(50,.ds 0x7f5ed65cd531c8518833 [(14,.dc 0x31477)]),(66,.ds 0x21459c771880f [(24,.ds 0xc5 [(45,.c 0 0x40010002001001002 0x4002008030080a 0x50222001205880)])]),(12,.ds 0x62 [(29,.ds 0xeb [(3,.s 1 0x2010a0004088 0x1000820981001008 0x1000901921014800 [(61,.c 0 0x2050021000001800 0x20001000a0004008 0x50901980004888),(63,.c 0 0x1050120121000800 0x1000300880001008 0x8050201901001880)]),(14,.ds 0x1e73f0c71d434 [(47,.c 1 0x8010800040c2 0x20000200a1001040 0x3000101001005802)]),(24,.c 0 0x50120181001842 0xb048a0000042 0x8050a05901010880)]),(24,.dc 0x1fb5ecfc31c841d43407c0f),(14,.ds 0x75 [(47,.c 1 0x8000841040ca 0x50021004201040 0x5010108030480a)])]),(24,.ds 0xc51dc33 [(45,.c 0 0x850220021080800 0x20208030004a 0x80500000811148ca)]),(14,.ds 0x75 [(47,.c 1 0x8020841040ca 0x8500230a4280040 0x5010100030480a)])]),(12,.ds 0x67 [(16,.ds 0x1943f0f73acc72080f [(60,.ds 0x1e72ac841881f [(50,.dc 0x791b7649253d8ad21c6606c0c)]),(3,.ds 0 [(29,.dc 0x5fd534f52547d063d8ea31884)])]),(31,.s 0 0x6200008008500104a 0x4a050899000200840 0x5020d88120488a [(60,.ds 0x1e456836 [(29,.c 1 0x8000a15020004080 0x800089088000104a 0x10002050800048ca)]),(29,.s 1 0xa11020004088 0x50098801001808 0x500090a1004842 [(38,.dc 0x51934)])]),(24,.ds 0x57cc5 [(45,.c 1 0x480002100203040c0 0x4800000004100104a 0x5006130480a),(30,.s 0 0x200401c004000104a 0x4954821300002 0x80448058410040c8 [(66,.c 0 0x40040000841001008 0x40000905000104002 0x4011104120488a),(11,.ds 0x5c [(1,.c 0 0x4140061001802 0x280409d0000100800 0x20040005041005082)])]),(14,.ds 0x84e0a6515a3aca71dc6207c0f [(6,.dc 0x3bc33)])]),(30,.ds 0xf7 [(65,.s 0 0x2104034d000001800 0x100015806030480a 0x40a0584000408a [(50,.dc 0x197494f62b45d06c0c)]),(14,.s 0 0x43004140064001042 0x10409c9000300802 0x204020d8442058c0 [(3,.c 0 0x43044148064000800 0x1000bc8800101808 0x2040a81844205080)])]),(14,.ds 0x57c75 [(47,.c 1 0x8010203040c8 0x20050000004001848 0x50149020304802)])]),(30,.s 0 0x6b80414a024090042 0x104015804130000a 0x2a040a868450100c8 [(36,.ds 0x126 [(61,.c 1 0x800810060304088 0x4011820380800 0x80004104008480a),(14,.ds 0x20f49cf635c76170370780e [(24,.ds 0xc5 [(43,.dc 0x56caf)])]),(11,.c 0 0x4180404006000084a 0x290408d1004100800 0x200400018450000ca)]),(14,.s 0 0x4180414806108080a 0x230401c8004300840 0x220402848450040ca [(37,.ds 0x12b [(47,.s 1 0x80006030408a 0x100000a025300800 0xc100000804108480a [(6,.c 0 0x4000a040080840 0x1000808021380800 0x10408000410040c0)]),(20,.c 1 0x2808001040c2 0x20040082045100048 0x4000884108480a)]),(47,.dc 0x5ecad)]),(11,.ds 0x5c [(1,.c 1 0x88004b90001100880 0x48800896064100000 0x41000048065000882)])]),(24,.s 0 0x688041430a0090042 0x50150181300802 0x28050a879010108c0 [(3,.ds 0x1b [(21,.c 1 0x8000b53000214080 0x40d0881200008 0xc8000103081094008),(14,.ds 0x76 [(65,.c 1 0x800043010a0184008 0x842881100088 0xb01901004880)])]),(14,.s 0 0x408141420a1080802 0x200409c5080100042 0x200502039010048c0 [(21,.c 0 0x60844180080080042 0x942881200042 0x20040a85801004080)])]),(14,.s 0 0x6380414a0a4080042 0x10509cd000300802 0x220502039842048c0 [(3,.c 0 0x4101414b020284800 0x23040148084100808 0x22050a83904204080)])]
private def c14_46 : Cert := .s 0 0x6b9001a8000090042 0x100414a281001402 0x6a0000812012154c0 [(45,.s 1 0x1000242201200088 0xc000062040285000 0xd0000002c100444a [(16,.dc 0x1e72cc851985607c0f),(65,.s 0 0x20000202080405402 0x1049000400c108040a 0x100900200241684080 [(60,.c 1 0x2020c0204088 0x20000002200681400 0x10000002c008540a)]),(22,.dc 0x1f176cb7)]),(38,.ds 0x1f3551332c89f [(31,.ds 0xfe [(66,.dc 0x2174f5363f0c52d8ab1d862)]),(30,.c 0 0x49100108040494002 0x27000148200201442 0x2a0000042414154c0)]),(62,.ds 0x1f34f4fc2d81b [(50,.dc 0x20a7d9ec3d8b2210340780e),(37,.c 0 0x201000a8041480402 0x600000a000090448 0x21000022412100c2),(30,.c 0 0xa0900180040490042 0x600010020100144a 0x82900009241281480)]),(3,.s 0 0xe81041a2080494000 0xc2104040201081408 0xa00010b281215480 [(60,.s 0 0x9104001000494000 0x210000a0080001408 0x280000a1200615480 [(37,.c 0 0x1201000a0040490400 0x1000002200280408 0x109100020240004088),(30,.c 0 0x21104080040480008 0x104000200281400 0x9000001240015488)]),(30,.ds 0xf6 [(44,.c 0 0x40100100040494008 0x28000180000211400 0x2a000080241405488),(37,.c 0 0x42100088040484408 0x2a00008a000210400 0x28000000241414088)])]),(30,.ds 0x2123d8b6 [(43,.dc 0x1de7195a318b22ac9e),(65,.dc 0x829de718c62c89f)]),(22,.c 0 0x210001e8201481402 0x4b80414a080010042 0xa0000032812954c0)]
private def c14_47 : Cert := .s 0 0xc1904b84800080080 0x8500057800020040a 0x2a000abec800104ca [(33,c14_46),(36,.s 0 0x439040004c109004a 0x6000cd0c80211440 0x900088184100548a [(65,.ds 0x8720a71194448fe2c89c [(59,.dc 0x1e7778fc1500c),(60,.ds 0 [(31,.c 0 0x20100001800481002 0x110080088000000a 0x21000811000604080)])]),(41,.ds 0x538c7 [(60,.s 0 0x9900020c00490042 0x1004c00880001402 0x80008014006154c0 [(3,.ds 0x1b [(50,.dc 0x1ff6494e2dc8719856)])]),(22,.ds 0xb6 [(1,.c 0 0x2800020080491402 0x4c004c00081000402 0x2004c01001614080)])]),(22,.ds 0xb6 [(60,.dc 0x7f9e451d1c3ecad2183306c0c),(1,.dc 0x7b8b7214661500c),(24,.ds 0xc7 [(43,.dc 0x15c3fc62)])])]),(12,.s 0 0x6a0041a04c0011040 0x500455848120000a 0x4b000a0c8410100ca [(56,.s 1 0x5000e58001200088 0x41004f0040205000 0x11001080c1014048 [(38,.c 0 0x2b0001280c0011040 0x5100558001200000 0xa1000040c10140c0)]),(14,.ds 0x75 [(47,.c 1 0x8004802040c8 0x200000200c1401048 0x148441205002),(22,.ds 0xb6 [(66,.dc 0x212538670780c)])]),(22,.ds 0xb6 [(66,.dc 0x212538670780c)])]),(14,.s 1 0xf024802040c8 0x1809044a48c0080048 0x18190016a440284002 [(24,.s 0 0x20004122480404442 0x100900440041280442 0x100904b86cc1084080 [(66,.c 0 0x2208c040440a 0x40000702c00200400 0xd064c120408a),(3,.ds 0x4ac1e [(50,.dc 0x1943d857)])]),(22,.ds 0xb3 [(50,.c 0 0x23000028040400402 0x400800000044a 0x3004000040204080),(35,.c 0 0x1e28000200c0480440 0x300054a080200448 0x1c1800108840084088),(10,.s 1 0xe4204020408a 0x2100056a000600000 0x300018804000444a [(38,.c 0 0x63000020040400442 0x548000200442 0x4300010c040004080)])]),(10,.ds 0x55 [(42,.dc 0x55035),(60,.c 0 0x190022084000040a 0x20004e86c00000440 0x210004024402040ca)])]),(24,.ds 0x5b0c6 [(43,.c 0 0x900000441480408 0x4000502080280402 0x8001820c100008a),(30,.s 0 0x4090400004048044a 0x2c000552400210402 0x28000906c414100c8 [(45,.c 1 0x800642041200088 0x20100452400690000 0x90001004108044a)]),(22,.ds 0xb5 [(37,.c 0 0x6000002000149040a 0x4c000012000290040 0x8000a028010004ca),(31,.c 0 0x4080002008108004a 0x6c000010000610040 0x28000a0488141008a)])]),(22,.ds 0xb5 [(31,.c 0 0x4180002880048000a 0x2f000010880210042 0x2a000aac0804100c8),(37,.ds 0x12b [(62,.dc 0x865f75293c3dc54),(30,.ds 0xf5 [(65,.c 0 0x2100000004048040a 0x1a000280400 0x1000a1884000008a)])]),(30,.ds 0xf5 [(65,.c 0 0x180410804048000a 0x25000558000200402 0x20000a04840400488)])]),(30,.c 0 0x4390428804008040a 0x2e0007da400210440 0x29000906c400100ca)]
private def c14_48 : Cert := .s 0 0x104960da1401000 0x4004755480004088 0x6a000a859050150c0 [(39,.s 0 0x1000084c041400a 0x168124008024001040 0x280008049c40050ca [(46,.ds 0x829763dc75 [(52,.c 0 0x40110008824001002 0x10040480050004a 0x801000c000515080),(20,.dc 0x848a3)]),(62,.ds 0x7d90f [(31,.c 0 0x1100080a0401042 0x2400000408401004a 0x20010808a04011080),(20,.ds 0x829a645cd228c871883306c0c [(50,.dc 0x19743485)]),(52,.c 1 0x80004000224001048 0x804c004100c8 0x10080ca04001082)]),(20,.ds 0x20a3dca6 [(33,.c 0 0x40114008140004002 0x2800000c00010104a 0x280100003440150c0),(52,.c 0 0x40010008004011042 0x104004c0010404a 0x8114808c00005080)]),(52,.s 0 0x40114008220001002 0x800000848440404a 0x10804e00405088 [(16,.dc 0x21c1b)]),(33,.ds 0x10f [(63,.dc 0x7f9c24dd0d40cfb3a86607c0c)])]),(53,.s 0 0x2b0001c0044411042 0x102055060100000a 0xa000e04e450010c8 [(62,.ds 0x1f757512438f731834 [(36,.c 0 0x220000a0444411048 0x6020001400010042 0x4000821a4140008a),(41,.dc 0x529142100f)]),(41,.s 0 0xb000120404011042 0x1020305000404002 0xa000a05e054140c0 [(46,.dc 0x7f5ed6b973470d5318850cc1b),(3,.s 1 0x2000a00605000088 0x8000121000015008 0xb000101e05014000 [(22,.c 1 0x8000b01000014088 0x2000020205401008 0xb000101a05015000)])]),(14,.ds 0x75 [(47,.dc 0x1af49d12318770cc1b),(36,.ds 0x125 [(35,.dc 0x1af5cd534701b)])]),(36,.s 0 0x21020081804001002 0xb000450c0041004a 0xa0208016014100c0 [(30,.ds 0xf7 [(34,.c 0 0x2300008044501104a 0xa020810400010040 0x102000104100008a)])])]),(60,.s 0 0x1100221820404082 0x29004884d84010042 0x280102116840150c0 [(46,.ds 0x7ed774d9053d4a3 [(3,.c 1 0x8000401000514088 0x201004a0064001008 0x8100221960514000)]),(30,.s 0 0x1104200c4040000a 0x20004a84a04101040 0x290000012440150ca [(29,.s 0 0x2100000044001104a 0xa94c20010040 0x9000a8584000408a [(33,.c 0 0x29000080040011002 0x100000022000004a 0x8000205260014080)]),(40,.c 0 0x20104000c44411040 0x1104010c0010000a 0x10002050404100ca)]),(3,.s 0 0x11140206a0400000 0x4a90d80101008 0x9010a81b00015080 [(65,.c 0 0x201040014a0401000 0x1004810680100008 0x1100a01b20404080),(26,.ds 0xd5 [(14,.s 1 0x100a01080504088 0x20684101008 0x104001f04404000 [(68,.c 0 0x1010020d00405000 0x1000201980100008 0x10201604404080)])])]),(20,.ds 0xa3 [(50,.c 0 0x21010020200001042 0x8004010000104042 0x1014001204014080),(32,.c 0 0x21000020604011042 0x109100011000100002 0x1001000017040140c0)])]),(33,.ds 0x6990e [(32,.ds 0x40c0c [(3,.s 1 0x186000040225000088 0x2c000061000515008 0xa000001305514080 [(44,.c 0 0x100120020514008 0x16e000100204011000 0x22000000305105088)]),(20,.c 0 0x2100120205001042 0x6c000141000110042 0x2a000001305115080)]),(30,.s 0 0x600041c0044011042 0x104145020504008 0x21000012614050c2 [(63,.dc 0x7f9c26496f3a80c),(45,.c 1 0x1002000605040c8 0x20000000205111048 0x100040261405002),(62,.ds 0x1f3 [(20,.dc 0x871f7719373188518833)])]),(1,.ds 0x84e0a64d5a3acb729c620f40c [(62,.ds 0x1f7434b228c66 [(50,.dc 0x1f6498c52dca721c62)])]),(20,.ds 0xa3 [(62,.dc 0x8720f7bd6c57d33494a70f437)])]),(20,.s 0 0x68104141400110040 0x6004550445001008 0x2a000a859451110c0 [(41,.ds 0x14a [(66,.c 0 0x40010420401001000 0x4000010500010400a 0x10f01d01004082),(1,.s 0 0x321000105002 0x14d04501000002 0xa010601405114080 [(62,.c 1 0x80004b04105000080 0x825100101002 0x2000001405110082)]),(14,.dc 0x1c4699775991c28c7618833),(52,.ds 0x1a7 [(61,.dc 0x711a65991c29c62),(26,.dc 0x7d9a65fd765bd334951f354a3)])]),(14,.ds 0x829c76995a348a31d8620cc0f [(66,.c 0 0x40010000d41001000 0x40000d0400010000a 0x1070114100508a),(61,.c 0 0x2114000d40001000 0x2000d4400010000a 0x1054114000508a),(46,.dc 0x1c45dd25471063d8c61d40c)]),(1,.ds 0x6480c [(34,.c 0 0x62010000545011000 0x4e000890000100002 0x4010205141001082),(52,.ds 0x7edf66997b5d95a494d228c82 [(50,.dc 0x35485)])]),(52,.s 0 0x42104a84c00110040 0x460104d0001011048 0x8010a05805101080 [(44,.dc 0x849ed5915d)])]),(52,.ds 0x1a6 [(47,.s 0 0x2110020420411040 0x4600014048001404a 0x1090008100508a [(26,.dc 0x5fd64495163f0d51d86706c0c),(36,.dc 0x8494f498fc2d87619c1b)]),(35,.ds 0x11f [(36,.dc 0x1ec54d25)]),(1,.ds 0xc [(50,.dc 0x7d9ef64d46494d731c7519c3d),(34,.c 0 0x2010020421011000 0x4e000090404010002 0x4010215001005082)])]),(30,.s 0 0x6a104100424410040 0x400455044100100a 0x6a000a848450110c2 [(14,.ds 0x57875 [(47,.c 1 0x1008010204040c8 0x2000000004500104a 0x100141461404002),(36,.dc 0x4951c)]),(36,.ds 0x126 [(61,.dc 0x1ec648b6)])]),(1,.ds 0xc [(50,.dc 0x829fb65d26314b6218761883d),(34,.c 0 0x220002b0404011002 0x4e000281020004000 0xc000835101005082)])]
private def c14_49 : Cert := .ds 0x1e45912529475 [(41,.ds 0x14a [(50,.c 0 0x4014021000004000 0x900400000110004a 0x701000120501408a),(66,.c 0 0x40010420601000000 0x4000010700010400a 0x10f03f01004082),(33,.s 0 0xa900122004090042 0x101010420110000a 0xb0102032050140c0 [(62,.ds 0x7cded5b92f4990d354a621434 [(32,.dc 0x7dd664b907314a321833)]),(32,.dc 0x1ef49905)]),(24,.c 0 0x910522401080042 0xc00010500011404a 0x8010e03d01114080),(52,.s 0 0x5900225800084002 0x1010502c0010004a 0xe010707404014080 [(47,.dc 0x7bda65f56435c87)])]),(33,.ds 0x1fd43c0c [(37,.s 0 0x6010008800419004a 0xc11000a140084000 0x60100003411040ca [(60,.dc 0x7996d56d2a43d053d8a31d433),(45,.dc 0x851f65b52a43cf631ca31d833)]),(24,.s 0 0x40914140201080002 0xc00014004010404a 0xc010284341004080 [(16,.dc 0x16f4cd27435063d885),(65,.dc 0x20f7cd334950f418f629c75),(36,.c 0 0x441140c0140000002 0x90000020118004a 0xc810001341084080)]),(52,.c 0 0x41914148200080002 0x500034d00010404a 0xe010285204014080),(30,.c 0 0x4590414804008400a 0x2b0001c8204110040 0x2600020524401408a)]),(24,.ds 0x5b167570c6 [(52,.c 0 0x40914102401080042 0x4000fd480010004a 0x8010a87c01114080),(30,.s 0 0x4bc6c00100042 0x490051004108004a 0x8900a85841194080 [(66,.c 0 0x40000000c4100000a 0x40000d12000100000 0x70704100408a),(65,.c 0 0x1a0904302440080000 0x8400475100010400a 0x100900805841184082)])]),(30,.ds 0x7d5543d4a3 [(46,.c 0 0x4390028804008000a 0x2a000689004110040 0x2900000584011408a),(36,.ds 0x2177957b57d26471141d81d [(42,.ds 0 [(35,.dc 0x7751a2741b)])])]),(52,.ds 0x7f5a7214770d40c [(61,.c 0 0x4914141000084002 0x200055240010000a 0x6010c07c00004080),(26,.c 0 0x5914149000084002 0x100055a40410000a 0x4010e07c04004080)])]
private def c14_50 : Cert := .s 0 0x21000020000412412 0x1806a94100000006 0x20007ea6504200410 [(63,.s 0 0x201805020060002002 0x9000402600200016 0x3624640202410 [(32,.c 0 0x9000021020400402 0x1001402500000006 0x8801403600002410),(36,.ds 0x1fd639252ac6f [(22,.c 0 0x201007020040402002 0x9800001000000406 0x8000421240602410)]),(22,.ds 0xb6 [(48,.dc 0x7fddd6096e4d90d2ac6a15c25)])]),(29,.s 0 0x1002824120000402 0x1092400014406 0x21003c06700014010 [(45,.c 0 0x1222000016404 0x1000210060000402 0x21000402640014016),(30,.c 0 0x21000002460014002 0x1000895000000406 0x405260006410),(36,.c 0 0x1003030020004002 0x1000c80700012006 0x20000411620016410),(13,.c 0 0x1001022120004002 0x21002890100000404 0x20003402600006412)]),(33,.s 0 0x10032a4000002402 0x1804002140404002 0x20002284344414404 [(36,.ds 0x18f49826 [(43,.c 0 0x1001080040404002 0x1000001000200406 0x801001240006410),(21,.c 0 0x1007001000414002 0x1800020040202006 0x20800021240416410)]),(21,.s 0 0x20006284000414402 0x801022040002406 0x1007224240206000 [(4,.c 0 0x1005002040414002 0x1002284000200406 0x802284240416410)]),(4,.c 0 0x1806206100404002 0x1001080044012006 0x3200340416410)]),(30,.s 1 0x1004c10040200006 0x20000017404610014 0x1000285040400412 [(13,.s 0 0x20000283400404402 0x4e80004200414 0x1004c03040006012 [(40,.c 0 0x21000002444002402 0x300004010000200406 0x301004201040402010)]),(14,.c 0 0x21800000440404006 0x1004c82004200002 0x804a85040004414)]),(36,.ds 0x126 [(41,.c 0 0x1800820100002402 0x4400404200406 0x1004c01500414000),(14,.ds 0x75 [(46,.dc 0x1da5ccd32dc15),(26,.dc 0x7799660925448d32dc7615425)])]),(14,.ds 0x7699534cb72ac75 [(46,.dc 0x5cc15)])]
private def c14_51 : Cert := .s 0 0x22000128224410006 0x400510a501200002 0x22007a86605010404 [(59,.ds 0x1da458f7 [(36,.ds 0x1f563d7b56d252b454 [(4,.s 0 0x4002080140410402 0x2800000605000402 0x6002001745200010 [(47,.dc 0x7ddee775865ed27448d6318af),(48,.dc 0x7cdde6095f43903348c62d4ab)]),(22,.c 0 0x240020a1000600402 0x2001800144010402 0x6801001245210000)]),(4,.c 0 0x2001108445410002 0x4002b88100200402 0x2803a80245000410),(22,.c 0 0x220031a8044410002 0x4000b08100200402 0x2801a00245010400)]),(36,.s 0 0x4003020040002402 0x22004880704010402 0x26000001664212010 [(22,.ds 0x2c817 [(48,.c 0 0x2001000205012406 0x4000880100200402 0x22000881205400014),(24,.ds 0x828c7 [(16,.ds 0x63882 [(41,.dc 0x7cd26314841540d)])])]),(24,.ds 0xc7 [(65,.dc 0x192615263d4ea314ae1b413),(16,.ds 0x6391220817 [(41,.c 0 0x21020010402 0x4004000500200402 0x4801601010004)]),(2,.ds 0x13 [(50,.dc 0x1f765127434c62ac6a1540e)])]),(2,.ds 0x13 [(50,.c 0 0x2004020040012000 0x6000001004210006 0x24000021240002412)])]),(30,.s 0 0x4a8c020400410 0x2200008a604210404 0x26004a04644010012 [(44,.c 0 0x22000180041410006 0x4000104024202002 0x6000804241002414),(24,.ds 0x5b0c6 [(13,.ds 0x1a827 [(29,.dc 0x4bd0e3ac16)]),(4,.dc 0x7dd12434f73b4820940f)]),(13,.c 0 0x6000208440402402 0x22004a8a004000404 0x24000002264200016)]),(13,.ds 0x6a [(29,.ds 0x1ef3b826 [(65,.dc 0x83df66096e4490d418eb31417),(2,.c 0 0x2001108601002006 0x4002b88100000402 0x2002aa0221000414)]),(4,.c 0 0x2001008605002406 0x4002a88100600402 0x2006b82205400014)]),(4,.s 0 0x200100a605010406 0x4006a8c100200402 0x2006a84321400014 [(44,.dc 0x1645693343503358b22b457)])]
private def c14_52 : Cert := .ds 0x1852c82f [(36,.s 0 0x2a005080404010402 0x2820140400422 0x2a0020a1064614000 [(46,.s 0 0x802020140002422 0x2a000480004210402 0x2a002081164414020 [(24,.c 0 0x200024a0001402402 0x800000160200422 0x8800401061016000)]),(59,.s 0 0x803020040004402 0x2000800705000422 0x2a003001645414000 [(43,.c 0 0x800080601400000 0x1400200420 0x801001241004402),(21,.ds 0xab [(47,.dc 0x829ee77d4f448c62c8ad20875)])]),(33,.s 0 0x3021020404402 0x2a000080104210422 0x2a000081225416000 [(50,.c 0 0x2004020205402400 0x28004001000210020 0x2a000001245014402),(30,.dc 0x20a568f7)]),(24,.ds 0x31cb6 [(41,.dc 0x65d4a4586a),(13,.dc 0x83dff62986569173d8c62dc6e)]),(13,.c 0 0x200020a0040402422 0xa005800504000402 0xa001001464206020)]),(30,.s 0 0x200804688621002400 0xb8e000004422 0xa000502645016002 [(65,.ds 0x20e2d46d [(21,.s 0 0x2000420c400404402 0xc0a200200422 0x804a04241006020 [(44,.c 0 0x800904201002402 0x20000100000200022 0x20000800241404400)]),(24,.c 0 0xa04201402420 0x20804702420000020 0x20000d02641004402)]),(22,.ds 0xb5 [(26,.dc 0x3586d),(21,.ds 0x2294c8ab [(47,.dc 0x5f86a)])]),(21,.c 0 0x280028c041002402 0x2004e88200200420 0x8000102641214022)]),(33,.s 0 0x200022ac100400422 0x10880510a020014402 0xa003306305014020 [(13,.s 0 0x800112a000406402 0x6288100200422 0x2a007382204004000 [(29,.c 1 0x1102120004022 0x20a0301002020 0x130a201006402),(24,.c 0 0x200020a0201402402 0x4200100200422 0x8005302201006000)]),(21,.c 0 0x220022a8001400402 0x2804206200200420 0x8001108201214022)]),(24,.s 0 0x6aa4120400402 0x28000102000210422 0x28007f86501012000 [(59,.c 0 0x208020a0001400402 0xe00100200422 0x8801b00501014020),(14,.c 0 0x200024a0001402402 0xa04120200422 0x5f06501006020)]),(14,.ds 0x75 [(46,.dc 0x7697657ced2dc2b)])]
private def c14_53 : Cert := .ds 0x125 [(46,.s 0 0x802020140006406 0x6a000480004210402 0x6a002081162414004 [(64,.ds 0x20231875 [(59,.dc 0x81dfd7b15c2140f)]),(24,.ds 0x31825 [(14,.c 0 0x200020a0140404406 0x40800400021002402 0x401141206014)]),(4,.ds 0x25 [(25,.ds 0xca [(59,.ds 0x7798a [(32,.dc 0x107)])])])]),(34,.ds 0x205448c7 [(41,.c 0 0x800820101002406 0x4a000000426010402 0xa000801501214004),(30,.ds 0xf7 [(47,.ds 0x21677d7b32c17 [(29,.dc 0x20d7b17f3d8821d80e),(14,.ds 0x77 [(24,.dc 0xc6)])]),(14,.s 0 0x32000081400002410 0x2000080027200402 0x30800001043004016 [(66,.dc 0x84cae)])]),(14,.ds 0x75 [(64,.c 0 0x12002880101002404 0x2800080424200400 0x2801505204006),(4,.c 0 0x42800081020004402 0x2002880107200404 0x2801503006012)])]),(30,.ds 0xf732877 [(47,.ds 0x8597b3b413 [(59,.c 0 0x20800040040414002 0x2000840007000402 0x12800001045204410),(24,.ds 0x849263d4ef314b62bc761b427 [(65,.dc 0x20a55cee)])]),(24,.ds 0xc72d817 [(14,.c 0 0x400040c0060404402 0x800000201202406 0x30800001261406010),(33,.c 0 0x10800040041002406 0x68004081000410402 0x28800001261610014)]),(33,.ds 0x7fd0e [(43,.dc 0x1de56ced)])]),(24,.ds 0xc72d817 [(14,.ds 0x75 [(4,.ds 0x1dd6495b54d26434ee1d86d [(21,.ds 0xae [(22,.dc 0xb2)])]),(33,.ds 0x10e [(43,.dc 0x7795f3b4c62d4ab1b813),(22,.ds 0xb5 [(21,.dc 0xab)])])]),(33,.ds 0x10f [(49,.c 0 0x2040001412402 0x48800040220000006 0x50802001221200410),(32,.dc 0x21677d033b4b5)])]),(33,.ds 0x10e [(43,.c 0 0x1022604402 0x10001080000000406 0x10801001200206010),(63,.c 1 0x280807000320200014 0x10000061102602004 0x80800001222400412),(14,.ds 0x75 [(4,.ds 0x27 [(25,.c 0 0x2000001002004402 0x2007000100200404 0x807001200006012),(49,.c 0 0x2001020604402 0x42000040004000406 0x2800001224206014)])])]),(14,.ds 0x75 [(4,.s 1 0x6801024600014 0x1040006206006 0x2001081020404412 [(32,.c 0 0x2001040002006402 0x42800001024000404 0x40001001124404012)])])]
private def c14_54 : Cert := .ds 0xc7 [(45,.s 0 0x8000200440416404 0x70800220020000410 0x38001422041004016 [(42,.c 0 0x28000040040414006 0x800040221202002 0x8800200241006414),(33,.ds 0x14a43c86 [(21,.ds 0xaf [(65,.dc 0x829de4ad0e3d4c62ac751b813)])]),(21,.ds 0xaf [(65,.c 0 0x20001000441402402 0x100800402000200402 0x100801200041006004)])]),(30,.ds 0x3d876 [(43,.dc 0x77d5b43cee2d817),(65,.s 0 0x542420600402 0x20004804200000406 0x20800542641202004 [(14,.ds 0x76 [(46,.dc 0x1734c8ee),(42,.c 0 0x844201402402 0x20000040020200002 0x20800800241004404)])]),(33,.c 0 0x48804140060414002 0x146001200406 0x18000004241416410),(22,.ds 0xb6 [(2,.dc 0x1534c817)])]),(33,.ds 0x10d [(37,.dc 0x82a056295a4b90f414b21d86f),(44,.s 1 0x300800000321202004 0x8002184100614004 0x8800100201016402 [(41,.c 0 0x124001402402 0x40800100320200006 0x48800004221014400),(4,.c 0 0x100100616006 0x48002184001000402 0x802004321204414)]),(14,.s 0 0x200020e4001400402 0x150804040220002012 0x10002004301206414 [(48,.c 0 0x40001080020404002 0x40800084101202004 0x20801004201006412)]),(22,.ds 0xb6 [(2,.ds 0x15 [(4,.c 0 0x40005040001012402 0x480060c4100400004 0x2004301600412)])])]),(22,.ds 0xb6 [(2,.ds 0x17 [(38,.ds 0x133 [(66,.dc 0x849875dd64535362ac7615413),(14,.c 0 0x10000144000404002 0x1540001200006 0x20001420001404410)]),(14,.ds 0x15b1d426 [(46,.c 0 0x40002080100406004 0x40000480001200402 0x30002020101004416)])]),(14,.ds 0x75 [(46,.c 0 0x60002084100404402 0x800400001202402 0x10802024101406010),(4,.c 0 0x3186000604402 0x40004840101000402 0x801902101206010)])]),(14,.ds 0x75 [(46,.c 0 0x2084100204406 0x40800400021002402 0x30000420101206014),(4,.c 0 0x400051c2400004402 0x2800121200406 0x803906501006014)])]
private def c14_55 : Cert := .s 0 0x3a0010e8004012406 0x40806a0c122400402 0x2a002f86506610014 [(60,c14_50),(62,c14_51),(40,.s 0 0x240806204122400402 0x1112404210406 0x30003307506410010 [(61,.ds 0x7bd353d82d [(44,.c 0 0x2002004042400406 0x800110020002402 0x12000100140202034),(13,.c 0 0x2007002540000424 0x12000011022200402 0x10002001142402036)]),(5,.s 1 0x7314120200020 0x20000012464612000 0x2204140402422 [(36,.c 1 0x7010061200002 0x20000011424612400 0x20000001145000422),(24,.c 0 0x20005102400410402 0x2214120200422 0x807306141002020)]),(24,.s 0 0x260804101420010410 0x2314500610004 0x20003205141400412 [(37,.c 0 0x60000202001010402 0x2210160600400 0x10002002141402012),(64,.c 1 0x6310161200004 0x10000015420612000 0x10002005141000406),(13,.c 1 0x20004311020600010 0x3010561202004 0x20002001141400416)]),(30,.dc 0x20f5b5353d86e),(13,.ds 0x6d [(65,.dc 0x83d8549d15),(36,.c 0 0x50001001026002402 0x6010100200406 0x40006001526400010)])]),(5,c14_52),(36,c14_53),(24,c14_54),(30,.ds 0x15f3d8ca [(65,.s 0 0x2000020c202402404 0x10080474a420200400 0x20000542640204006 [(47,.c 0 0x20000108402402402 0x84a000200406 0xa0800900460004004)]),(33,.s 0 0x120002c8202202410 0x4280438a020004402 0x8000102244214016 [(38,.c 0 0x1000014c062404002 0x4a000148004210006 0x4a000000260414410),(22,.c 0 0x48804148040414002 0x20003ca004200406 0x1a000280240416410)]),(14,.ds 0x75 [(46,.c 0 0x52800288062004400 0x2000688004200406 0x800404060406012),(4,.ds 0x27 [(43,.dc 0x7795a32c6f)])])]),(33,.ds 0x10d [(37,.ds 0x12e32c77 [(43,.dc 0x57c76)]),(44,.s 0 0x6a000184006412002 0x2120100200406 0x6a8020a0224010410 [(64,.s 0 0x10002104100406002 0xa800180000000406 0xa002084324604400 [(16,.dc 0x207775032c8ab20856)]),(14,.c 0 0x2184100604006 0x62000100226000402 0x22800020300206414)]),(14,.ds 0x77 [(25,.c 0 0x220032a8000004402 0x2000208302202404 0x805004202006012)])]),(14,.ds 0x75 [(46,.s 0 0x6200008c006402402 0x80800428020200412 0xe28022a0124004014 [(64,.dc 0x2022d416)]),(4,.ds 0x18532827 [(49,.c 0 0x42802008020404400 0x200004a006200406 0x2140402406012)])])]
private def c14_56 : Cert := .ds 0xa3 [(2,.s 0 0x73001168004000002 0x90029d8040104006 0x62002400644004814 [(50,.s 0 0x39000029000104002 0x3004008045000002 0xa000011245104804 [(62,.dc 0x7ddee49cf6358c62945f09416),(4,.dc 0x1fb649434950f3d8a309416)]),(62,.dc 0x835f7629273d8c617c16),(24,.ds 0x498c5 [(4,.c 0 0x400031c0040004002 0x8000d10601000806 0x3401641104810)]),(36,.ds 0x126 [(61,.dc 0x1ec6395249cf629c7604c0f)])]),(4,.s 0 0x243804048205001002 0x90038d8040104002 0x2003502645005810 [(62,.s 0 0x400510b400000802 0x2000988045100002 0x6800001245001810 [(49,.dc 0x18a4bd17)]),(36,.ds 0x125 [(46,.dc 0x8a6137b12634cc7298761880e),(34,.ds 0x116 [(12,.c 0 0x43002080040005002 0x4b000810405100000 0x1445004812)])])]),(33,.s 0 0x2000216b000005802 0xa0010c8045100800 0x53001103245004022 [(50,.c 0 0x33000020205001820 0x1004009000100822 0xe000009245105002),(62,.c 0 0x240021a9000001802 0x80010a200100002 0x6001001245100800),(59,.c 0 0x230031e8045000002 0x11800148200000822 0x1a001001245104820)]),(30,.s 1 0x1c004d91000100820 0x2a000892445101000 0x17000049041001822 [(14,.ds 0x77 [(61,.c 0 0x2800142440001800 0x10004d40400000820 0x12000001040104022),(24,.c 0 0x60800180441001800 0x10004d42400000820 0x10800801041105022),(12,.c 0 0x710001c9004001820 0x1004d48400100800 0x50004401440004022)])]),(14,.c 0 0x230035ea405001800 0x51804948000000820 0x12001c03405104022)]
private def c14_57 : Cert := .ds 0x1253185d [(45,.ds 0x2298856f2dca71f027 [(66,.s 0 0x220080501012 0x400000000c0004006 0x1602441504814 [(40,.c 0 0x400000000c1001006 0x1012480000802 0x1202441501814),(33,.c 0 0x400010200c0005002 0x40000002201000804 0x12002c1504812)]),(29,.s 0 0x34000260080009022 0x80000500e0004006 0x1c00160244100c824 [(60,.ds 0x1e461d2f45d0d3fc7609416 [(30,.dc 0x4a915)]),(4,.ds 0x1825492a4490d31c7619c25 [(63,.c 0 0x200061009002 0x8001242080008004 0x14406c1001812)]),(33,.ds 0x18743415 [(37,.c 0 0x220221008820 0x38000202000008020 0x34000000241004802)])]),(59,.ds 0x1f37690d [(65,.s 0 0x20000240480504002 0x58000500c2008022 0x500060024310c820 [(48,.c 0 0x20800200201408020 0x5000210002108820 0x5801000203004802)]),(14,.ds 0xcb1dc25 [(30,.c 0 0x11000040042004822 0x1800400605000820 0x600645504012)]),(30,.s 0 0x1800240000500830 0xd000450605000820 0x600647508012 [(64,.dc 0x809ff76d754550d3dcc51740c)])]),(14,.ds 0x43477 [(4,.s 0 0x1242480504002 0x400c7001006 0x600241505814 [(60,.dc 0x790fb)]),(30,.dc 0x5cd2a448f619816)]),(30,.ds 0x4a90e3d4d21f45c0b00d [(64,.c 0 0x602400400002 0x18000210200100800 0x10000402245001806)]),(33,.ds 0x10d [(62,.dc 0x7cc15)])]),(15,.ds 0x594b21f025 [(38,.c 0 0x110c0c1008802 0x2a000518604000804 0x220014206e5500012),(39,.ds 0x2294f4a309c15 [(30,.c 0 0x804008060008802 0x800080a004500804 0x20000c00640508012),(33,.c 0 0x7008020508002 0x28800002084008006 0x280000082a4500810)]),(30,.ds 0x8a52d438f7 [(50,.dc 0x8399231cb528c16),(20,.c 0 0x2800002045008006 0x28000991000108002 0x22000501645000814)]),(33,.s 0 0x200031a2000408802 0x1888040000a0108012 0x182805102225000814 [(36,.c 0 0x200020a0201008806 0xa8050000a4008002 0xa001001285500814)]),(20,.c 0 0x2805402405008002 0x280028b0000108006 0x22003521405100810)]),(38,.s 0 0x2100012c000505002 0x55000148202000832 0x12001404685504810 [(29,.ds 0x1fb7d95450cea0bc13 [(65,.c 0 0x21001548481001002 0x500015c200000826 0x14106e1004804),(30,.ds 0x3d465 [(46,.ds 0x5cc15 [(63,.dc 0x7f4c6)]),(34,.s 0 0x1100000c400000830 0x3000018021001804 0x16000004041005036 [(63,.dc 0x7fcc5)])]),(12,.s 0 0x1000178020001002 0x7001544481000022 0x12001438681001810 [(63,.dc 0x1fe5293c),(14,.dc 0x14a4f1363ac761882d)])]),(40,.ds 0x14709817 [(64,.c 0 0x20001004c4401002 0x10000114080100002 0x12000004045001804),(30,.dc 0x1123d465)]),(63,.c 0 0x100154c403400002 0x90001680c0101006 0x10001420641001834),(30,.c 0 0x71000148000504002 0x700014c047001026 0x2000400645505814),(2,.ds 0x80817 [(4,.ds 0x26 [(14,.c 0 0x4100014c002504002 0x3001108085000006 0x2001404685504810)])])]),(20,c14_56),(22,.ds 0xb2 [(4,.s 1 0xc005513000000810 0xe002090045401004 0x300004b045001816 [(47,.s 0 0x24180114a080004002 0x3000848045001006 0x20011030c5405810 [(62,.dc 0x2297d9875912a3fc62)]),(31,.s 0 0x3002088085400002 0x4d800018200001006 0x2800011285001814 [(14,.dc 0x851ec4fd26434fb34cc71d80e)]),(33,.s 0 0x180514a201001006 0x4d0021c8044004002 0x4802001241405814 [(61,.dc 0x7b9db)]),(14,.c 0 0x180210a040005006 0x430055c8005000002 0x2003401045404814)]),(30,.s 0 0x750001c9004000822 0x1800d5a001001006 0x1c800003041405824 [(50,.ds 0x1ef64d0f [(40,.c 0 0x21004001000400820 0x11000010000000826 0x32000001045401002)]),(61,.c 0 0x2800542200001002 0x14000951000000826 0x16000401240404820),(33,.dc 0x4ad0f)]),(14,.ds 0x88477 [(66,.c 0 0x2928201401804 0x40001508080000800 0x1c03281005006),(12,.dc 0x229865875cd0e3fc66),(33,.c 0 0x230021e8205400002 0x1180014b000000826 0x12005001285004820)]),(12,.s 1 0x380004c10284001000 0x340024a1084400820 0x15000959200001822 [(48,.c 0 0x65000089000400022 0x9001818000000802 0x46001001205001820),(24,.dc 0x1443f4c6)]),(33,.c 0 0x750021e9000400022 0xb80514a084000002 0x5e001001285000824)]),(30,.ds 0x8a4f7 [(50,.s 0 0x11004009000000832 0x2f000018200001006 0x32000001247001834 [(14,.c 0 0x1004008040004802 0x3000008207001824 0x32000001245005016)]),(33,.ds 0x4ad0e [(4,.s 0 0x45000148062004002 0x98001c8205001004 0x4800003241005816 [(61,.dc 0x7bddb)]),(14,.dc 0x886121dc66)]),(4,.s 0 0x243800048065001006 0xd0008d9002000802 0x6000503447001814 [(14,.ds 0x7bd263dcd732cc71d86717417 [(43,.c 0 0x800180440005804 0x1000502403000802 0x1800001063004016)])]),(14,.ds 0x88477 [(66,.dc 0x1734a9123d8751985c0580d)])]),(33,.s 0 0x280031ea080004002 0x142804048025001006 0x1b001102287005824 [(62,.s 0 0x240021a9000001802 0x510a085000006 0x848050032a1000810 [(61,.c 0 0x2003120280001006 0x48041000a0000002 0x6000003200001814)]),(4,.ds 0x79025 [(25,.c 0 0x2007188080004002 0xa00000b002000804 0x801101282005812),(36,.dc 0x8852543c62)]),(36,.c 0 0x230020e0205001006 0x51804041022000822 0x1a001001287004824)]),(14,.ds 0x88477 [(66,.c 0 0x3129000004802 0x40000908001001804 0xc03481005016),(4,.ds 0x25 [(25,.ds 0xcb [(2,.dc 0x8a61964817)])])]),(4,.ds 0x25 [(62,.c 0 0x28051084a5000002 0x4002988000001006 0x2003883485001814),(25,.c 0 0x2003508482000002 0x880499a000001006 0xa001c91480001814)])]
private def c14_58 : Cert := .ds 0x2026355b3186a [(65,.s 0 0x1349400106002 0x5000d18140008022 0x2500020314010c024 [(50,.ds 0x64d0d [(40,.dc 0x83de4648f53147c1b42c04c0e),(24,.c 0 0x4000201002000 0x20004001000100024 0x2400000124110c002)]),(33,.c 0 0x100134a201002000 0x20000309100100024 0x2500000124110e002),(24,.c 0 0x124054100a024 0x20000f12100108020 0x24000503041004006)]),(14,.s 0 0x1300156a405002002 0x1006bc8100000026 0x2006e83505104000 [(66,.ds 0x84d7e5b50e3dcc709817 [(37,.dc 0x6397d5b12f435063d8760940f),(34,.ds 0x112 [(41,.dc 0x5fd4e)])]),(30,.s 0 0x11000309000102012 0x300454a605000002 0x2000201645104014 [(43,.c 0 0x1000102440004006 0x1000580201102002 0x10000401241006034),(47,.c 0 0x1000148440006002 0x300090a005100006 0x12000003045004034),(5,.c 0 0x450a601002002 0x2000108044000022 0x2000601245106000)]),(33,.c 0 0x1003369000104002 0x30041ca105000006 0x12000203205106034),(4,.c 0 0x1007148000006002 0x3000dca505000006 0x2007603405104010)]),(30,.s 0 0x1000454a400002012 0xa000998205100006 0x47004402645008034 [(45,.c 0 0x50000242005008024 0xd000210040100022 0x5000402645002016),(36,.c 0 0x3004040445008006 0x5d000891000108022 0x56000401245002034)]),(33,.s 0 0x1500534b000008022 0x49002188105000006 0x1400220130110a034 [(61,.c 0 0x12001160200002006 0x4006102100008022 0x6002001300108034),(41,.c 0 0x4323100002002 0x4d004200100108020 0x45000103205008026)]),(36,.s 0 0x100546040000a012 0xb0008d0005108006 0x56004401405000034 [(49,.c 0 0x3002440405008002 0x5d000051000008026 0x56000401405102030),(32,.c 0 0x53001440505008020 0xd000011100000026 0x6001421405102012)]),(4,.c 0 0x430055ca405000002 0xd002b18100008006 0x600360250510a010),(2,.s 1 0x388006a90100100004 0xa001cf0405102000 0x2002708505000006 [(15,.c 0 0x152040400a002 0x8006a90100108002 0x2006708505000004)])]
private def c14_59 : Cert := .ds 0xa3 [(13,c14_58),(14,.ds 0x4ccc61d415 [(64,.s 0 0x1080010a000001006 0x2004d8c705000002 0x2800603605105004 [(49,.c 0 0x2800508605081002 0x1000010b000000006 0x12002401605104000),(19,.ds 0x4c8f627813 [(37,.c 0 0x200000a205080000 0x10000a88100180000 0x12000200345004002)]),(30,.ds 0xf6 [(37,.c 0 0x200028a205000000 0x12000a88000100000 0x10000000245004002)])]),(5,.s 0 0x802128140081022 0x2005d8a405000002 0x2003607545104020 [(65,.c 0 0x80510a441081002 0x20000d0c300000022 0x20800601241185000),(33,.ds 0x10f [(37,.c 0 0x200028a205080000 0x20022a8100100020 0x2020241184002),(48,.c 0 0x2801288205081000 0x200028c100000020 0x800001201185002)])]),(36,.s 0 0x41803060041081000 0x63004cc0704000000 0x22003401645104002 [(2,.ds 0x13 [(50,.dc 0x828c71d8250580c),(4,.dc 0x21231c760940c)]),(4,.ds 0x21231c760940c [(12,.dc 0x8518a5680e)])]),(4,.s 0 0x100734a500004006 0x430009cc044100002 0x42802200344085014 [(46,.dc 0x849da5dd6d414f631c9a),(24,.c 0 0x7142540004006 0x40800180201081002 0x802a04341185014)]),(30,.s 0 0x6380454a404080002 0x10009cc201101006 0x22000402645005004 [(45,.c 0 0x21000442605001002 0x41800040040180002 0x40800600641084004)]),(33,.c 0 0x180516a001081002 0x630001c8304000006 0x62007206205104000)]),(36,.s 0 0x63003460604018020 0x498008d0041109024 0x36800401645011006 [(50,.s 0 0x3004000045009006 0x2d000010200118002 0x32000001245111034 [(41,.c 0 0x9000021000118002 0x5004000000008022 0xa004001205111004)]),(19,.ds 0x9f [(4,.ds 0x63d1241cd23189d0940c [(62,.dc 0x7dc16)]),(32,.ds 0x54904 [(2,.s 0 0x11001070000080002 0x3000440705000006 0x2a000431605180000 [(62,.c 0 0x20001021000180000 0x4000000100080006 0x26000001605100002)])]),(2,.s 0 0x15003060000080002 0x2000c90605080004 0x3f000441605100002 [(30,.dc 0x202548f6)])]),(32,.ds 0x107 [(59,.s 0 0x11001060100008032 0x3800450605008002 0x2a000401705110030 [(62,.c 0 0x2001000605010002 0x4800020100000002 0x22800021201100010)]),(4,.c 0 0x3001000705019004 0x4d000450100008002 0x2000451201101016)]),(4,.ds 0x859fe5d5264550d0940c [(61,.c 0 0x2803000440001004 0x6000451400008002 0x800801240109016),(62,.c 0 0x3080445011000 0x4800001400010006 0x4003801241100012)])]),(4,.s 0 0x410055ca404010002 0xd002a1c100108002 0x4807746700089010 [(61,.ds 0x7b99259152 [(2,.ds 0x609123d816 [(46,.dc 0x5d49a)]),(30,.dc 0x1544c8f7)]),(24,.ds 0x164550c6 [(2,.ds 0x6517f57d143d8a52687a04c0e [(46,.dc 0x18e5d55b418a30580c),(62,.dc 0x5ed5b)]),(30,.s 0 0x40800080041099002 0xc004552400008002 0x804f46441181010 [(33,.c 0 0x800042201099002 0x4c0000c4040108002 0x4c804300241081010)])]),(30,.ds 0xf7 [(45,.c 0 0x9000002444019006 0x45800450200088002 0x48800200240181014),(38,.dc 0x5d564551153d8d62687a19816),(2,.c 0 0x45004148040088002 0x9000dd8404010006 0x4000400644118010)]),(2,.c 0 0x4500634c100088002 0x9001dd8404010006 0x4003604704118010)]),(24,.s 0 0x54004344500098020 0x80069f0440101004 0x14003626141001026 [(59,.c 0 0x14003360100008022 0x28000d90600110002 0x24802600741018020),(65,.ds 0x83d0f [(30,.s 0 0x4004652400008022 0x20000a04200109024 0x24000410241081006 [(44,.c 0 0x24000100040008022 0x914000180002 0x4000010241089024)])]),(33,.s 0 0x40003160040098002 0x1c0003c4100100022 0x14003224341001024 [(50,.dc 0x1f66514f0b80f),(37,.c 0 0x14002220140008020 0x48000280300190000 0x44002002241098022)])]),(30,.ds 0x8a4f7 [(50,.dc 0x20e6490e19c16),(33,.dc 0x56d2a43816),(2,.c 0 0x63000548404098002 0x1d000bdc000100002 0x36000604444000004)]),(33,.s 0 0x55800168000089022 0x800638e104000006 0x770062c4300118020 [(48,.c 0 0x3001288004019006 0x2d000004100108022 0x6a800288200181004)]),(2,.c 0 0x43005548404090002 0x290029f8000100006 0x36003624504118000)]
private def c14_60 : Cert := .s 0 0x38b400406002 0x550202d8022208020 0x5700014304700c026 [(50,.s 0 0x1100000900260a022 0x3004008205000006 0x1e00000124520c024 [(40,.dc 0x7b547354c51f026),(4,.ds 0x26 [(15,.ds 0x7c [(39,.dc 0x13f438d5)])])]),(46,.ds 0x7b1ae5ccee34c750980d [(24,.s 1 0x8000480041000006 0x18000081020402014 0x201061408032 [(14,.c 0 0x40000080040406004 0x40020480021200002 0x10000601041004036),(21,.dc 0x2072ccaf)]),(63,.c 0 0x9000008042402006 0x11000608000008022 0x18020201060208034),(2,.s 0 0x53000288002002004 0x43000401024600010 0x28906040c016 [(53,.c 0 0x2000288042406004 0x13000688004008002 0x1102000104000c016)])]),(63,.c 0 0x1000148443402002 0x1900034b000008026 0x10020201263208030),(47,.s 0 0x5100014840240a012 0x1020909020204026 0x2020001465606010 [(62,.c 0 0x200010a405402006 0x4000908040000002 0x6020003065200014),(37,.ds 0x12f [(29,.c 0 0x100000206000c002 0x3000808001008002 0x12000008061006030),(53,.c 0 0x2000004240e002 0x302000a005000000 0x1300080804100c032)])]),(33,.s 0 0x120002c8207002004 0x2038b020204002 0x4700010324500c026 [(4,.ds 0x7b1ae3b8d309813 [(24,.ds 0x2137cd53314b22b815 [(15,.dc 0x56c7c)]),(22,.ds 0xb2 [(42,.dc 0x15335415)])]),(22,.ds 0xb2 [(42,.dc 0x16f550750540c),(64,.dc 0x1ec6b92b34cb51d413)])]),(4,.s 0 0x43000148047008006 0x5020319020204002 0x6000201445406014 [(43,.c 0 0x500010004240e002 0x1000182401000006 0x402000346120c010),(37,.ds 0x859f67bd6d4bcd731cb21f86a [(14,.dc 0x2134b8f72b876)])])]
private def c14_61 : Cert := .ds 0x56cc62c86a [(49,.s 0 0x55002049002408022 0x3020058225200006 0x5600050168500a034 [(37,.ds 0x4bd0d [(63,.c 0 0x100200800340a002 0x89020002020008002 0x90020008221202030),(14,.dc 0x213814ae1d82d)]),(63,.c 0 0x1002548483402002 0x19000148200008026 0x100204016a120a030),(14,.ds 0x2132b876 [(5,.dc 0x1ae3b82b),(64,.c 0 0x12000500681002002 0x201090a4200006 0x2022409621404000)])]),(65,.s 0 0x554a483402002 0x20020158220200006 0x250054027c1008024 [(45,.ds 0x7916d [(14,.c 0 0x21000200603402020 0x216420a0200022 0x10014422c3006006),(30,.c 0 0x20020210620408020 0x400064200020a024 0x5020450263002002)]),(47,.s 0 0x500004902260c002 0x2100094a480000026 0x240011034c120e000 [(53,.c 0 0x21020008443402000 0x2194a000000024 0x500114304300e002)]),(36,.s 0 0x5440681002002 0x50200101e2208022 0x2500040134340a020 [(14,.c 0 0x10250404c3002002 0x20024400380200024 0x21000401263404002),(2,.s 0 0x50250405c200a002 0x24410381200004 0x25000401243408002 [(29,.c 0 0x100104142000a002 0x25000410200008006 0x200000013e1000004)])]),(14,.dc 0x829e4448cf1d46f0bc15)]),(30,c14_60),(4,.ds 0x8a4ca1d427 [(66,.s 0 0x40000408201002002 0x111a480204006 0x1f02781406010 [(36,.ds 0x1865ed734951641cfe2bc17 [(33,.c 0 0x40000001000406002 0x40001000181200004 0x1001281004012)])]),(33,.ds 0x8861943caf [(50,.c 0 0x400400100240e002 0xb004008005000004 0x700000920120c012),(36,.c 0 0xd00004100240e002 0x30010c0185008006 0xe0210012a5204010)]),(36,.ds 0x494ad [(32,.c 0 0x500004010240e002 0xb001450405000006 0x600140152500c010)]),(21,.dc 0x2215bcad)]),(33,.ds 0x8850f [(50,.ds 0x7f9f64990d34cc72ac76 [(61,.dc 0x81df564d25438cf2b4750bc16)]),(36,.s 0 0x210211a0406000 0x5d0200c0186008002 0x1500004122260c026 [(61,.dc 0x1ec6ad03),(24,.s 0 0xc0000e100040c002 0x2c0020040320208026 0x2cc0210012a1006000 [(64,.c 0 0x10000000281002006 0x200801a0200002 0x8000081301404004)])]),(21,.s 0 0x8001122080406002 0x60002c8000200006 0x5b00138a28200c024 [(24,.c 0 0x160281402006 0x5c0003c0080008022 0x1400120220120c024)]),(14,.c 0 0x30011ea085400002 0x51020148222002022 0x12001202387006024)]),(36,.ds 0x125 [(32,.ds 0x2218554740c77 [(63,.c 0 0x11000021122408022 0x9000040100008024 0x10001441403002002)]),(21,.ds 0x229886198559651caf1dc17 [(61,.dc 0x193)]),(14,.dc 0x22185477)]),(14,.ds 0x88477 [(66,.dc 0x84d7d2bc15),(21,.c 0 0x11005568481002002 0x3000b88002400022 0x2004682481604004)]),(21,.ds 0xad [(25,.c 0 0xa0011a8000002002 0x451a480200006 0xa004e82482000000),(45,.c 0 0x1800126040040a020 0x45000210000208024 0x4d000402481400002)])]
private def c14_62 : Cert := .ds 0x49503318b21d42b [(64,.ds 0x20256cb5 [(49,.dc 0x221865db6353f4ad27438fc),(33,.s 0 0x1200028c205000004 0x1008242881e0000000 0x20001033c5004006 [(19,.ds 0x819ef569033ecd731cb227017 [(45,.dc 0x81d2b3f4f534cc627813)]),(22,.ds 0xb7 [(31,.dc 0x49cfd)])]),(30,.ds 0xf7 [(50,.dc 0x64c16),(53,.s 0 0x10000b8c000400002 0x202050a405000002 0x2000e86445404004 [(36,.c 0 0x2000080445400004 0x12000c80000000002 0x10020001045004006)])])]),(25,.ds 0x22932c27 [(30,.s 0 0x2200438a400000004 0x820b0c202080010 0x22820080240084016 [(46,.c 0 0x200028c042004002 0x22800688000000004 0x20020401040084012),(36,.c 0 0x22000000440004004 0x2004881002000002 0x820001242084016)]),(33,.s 0 0xa28222a8200080010 0x2000289102000006 0x80825103282084012 [(38,.c 0 0x1128000004006 0x2200010c082000002 0x22020000280084014)]),(2,.c 0 0x27021000084002 0x2024a8c102080004 0x22000789480004016)]),(30,.s 0 0x243804048065080002 0x21000d4a400000036 0x22000707445404010 [(43,.s 0 0x1000582400400012 0x201020000201080026 0x280820502661084010 [(36,.c 0 0x1800080040404002 0x1000400601000026 0x820401661084010)]),(53,.s 0 0x2102014a605000002 0x1000b4d000000036 0x20205241404010 [(46,.c 0 0x21000008040404006 0x3020408005000002 0x2000605045004034),(61,.dc 0x7bd324991743c26)]),(33,.ds 0x5910f [(37,.c 0 0x2200020a044404000 0x43000208001000022 0x1000000261484012)])]),(4,.s 0 0x4180634c120484002 0x3001dca485000006 0x2023606785404010 [(36,.ds 0x125 [(33,.ds 0x10f [(31,.dc 0x1e73f0d3),(48,.dc 0x2147b1dd4990d40cb22740e)])])]),(33,.ds 0x8850f [(50,.dc 0x10e)])]
private def c14_63 : Cert := .ds 0x318b2 [(16,.ds 0x2296594f20827 [(49,.s 0 0x542480410012 0x14820051020000022 0x14002503481000034 [(33,.dc 0x6b58e5912b434fc3b4c609413)]),(36,.ds 0x125 [(32,.c 0 0x10801060601010000 0x4000410500010026 0x4800411221400012),(33,.c 0 0x824000281010004 0x14025060080000022 0x10801021221400016)]),(33,.c 0 0x1142281010006 0x148243441a0000022 0x14000224301400034)]),(4,.s 0 0xc0820140220088012 0xc002b94100400002 0x80827e867a1480010 [(36,.s 0 0x3440481400002 0x4c0008d1000008006 0x1c48254014a1088010 [(32,.ds 0x2217fd0d40c7c [(40,.dc 0x21976d8249512418b527c7f)]),(33,.dc 0x2216590d)]),(2,.ds 0x13 [(62,.dc 0x7dd7b568b2)])]),(33,.ds 0x2216590f [(36,.ds 0x125 [(32,.c 0 0x38001061000408002 0x3c4000000120088022 0x3e8800001221480004)])]),(36,.ds 0x125 [(32,.s 0 0x54800001120088022 0x28000030100408024 0x34001421401400002 [(42,.dc 0x1ff54c15)])])]
private def d14_0_ch0 : List (Nat × Nat × Cert) := [(15,0x2008000,c14_10)]
private def d14_0_ch1 : List (Nat × Nat × Cert) := [(49,0x2000000000000,c14_17)]
private def d14_0_ch2 : List (Nat × Nat × Cert) := [(18,0x10040000,c14_29)]
private def d14_0_ch3 : List (Nat × Nat × Cert) := [(17,0x8020000,c14_36)]
private def d14_0_ch4 : List (Nat × Nat × Cert) := [(58,0x480000000000000,c14_41),(13,0x802000,c14_44)]
private def d14_0_ch5 : List (Nat × Nat × Cert) := [(54,0x240000000000000,c14_45),(21,0x200800,c14_47),(12,0x401000,c14_48),(20,0x100400,c14_49),(14,0x1004000,.s 0 0x4191414b020084002 0x300044868500004a 0x2010f87f05004080 [(53,.s 0 0x10009e8a01000002 0x2202050a404000042 0x23000e07e050040c0 [(3,.s 0 0x2302000a445000000 0x20549000004008 0x3000b81841004080 [(41,.dc 0x7b1e46bd6e5994f4990d31476),(33,.dc 0x7b5ab5bd5c5510d3141e)]),(30,.s 0 0x23000148445000002 0x2054b000004042 0x3020a85841004080 [(33,.dc 0x7915b4a92543c75)])]),(65,.s 0 0x2100430ed00004002 0x1819005480e008000a 0x180904a04b61084080 [(36,.s 0 0x19040404e108000a 0x20004c40780000000 0x2100040124100408a [(35,.dc 0x153470fb)])]),(41,.ds 0x14a [(50,.dc 0x1ed65d0d354c5),(66,.dc 0x21469c0e)]),(30,.ds 0x5912b3d81e [(36,.ds 0x56d25 [(35,.dc 0x1ee79d7355d1c358c61d41b),(47,.dc 0x1e65ed14318750dc0e)])])]),(52,0x10000000000000,.ds 0x695644340c [(36,.ds 0x79125 [(33,.c 0 0x49100210a0080042 0x410040c028000004a 0xf010001204010088),(41,.s 0 0x429040204a009004a 0x7010c00480010040 0xd01002100400008a [(35,.dc 0x2147791a3ecee2781b)])]),(41,.ds 0x14a [(50,.dc 0x7f5ed799a665d0e354850f434),(66,.c 0 0x10122c00000002 0x40000400a8000000a 0x40010b06600000080)])]),(33,0x1200000000,.s 0 0x110016820008000a 0x16a82414a0a4010042 0x2b0002863840100c8 [(36,.c 0 0x459000e006008000a 0x680240c1180000040 0x2f0000012440100ca),(62,.s 0 0x490032806008000a 0x2000438e180000040 0x260000022c40100ca [(53,.c 0 0x20000122044010042 0x402010420000004a 0x20202a8240000080)]),(30,.s 0 0x4190414806008000a 0x2b00014a204010040 0x220002842440100ca [(53,.dc 0x829fe7b9ab4a8d22083607c0c)])]),(41,0x20000000000,.dc 0x2146514a),(30,0x40000000,.c 0 0x6b00010a444010042 0x18592455802008000a 0x1ca924a848600800c0)]
private def d14_0 : D1Cert := .o 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (d14_0_ch0 ++ (d14_0_ch1 ++ (d14_0_ch2 ++ (d14_0_ch3 ++ (d14_0_ch4 ++ d14_0_ch5)))))
private def d14_1_ch0 : List (Nat × Nat × Cert) := [(10,0x400,c14_55),(11,0x800,c14_57),(20,0x101000,c14_59)]
private def d14_1_ch1 : List (Nat × Nat × Cert) := [(13,0x202000,c14_61),(14,0x40004000,c14_62),(24,0x1001000000,c14_63),(22,0x400004,.ds 0xb2 [(4,.s 0 0x2c1824148200080012 0xf00155a084010002 0x82023e86384410010 [(15,.s 0 0xa00218c004008006 0x82451a280000002 0xa820a90304400014 [(48,.dc 0x18656c13)]),(2,.ds 0x13 [(62,.c 0 0x2318c080480002 0x6020008204090004 0x2005b00384010016)])]),(33,.ds 0x8850f [(50,.dc 0x1fe64c16)])]),(4,0x200000010,.c 0 0x4b00114a486018002 0x5006f9c100000002 0xa827a867a4090010)]
private def d14_1 : D1Cert := .o 0 0x230035ea484011002 0x3c9824958020080006 0x3d68256065a6098020 (d14_1_ch0 ++ d14_1_ch1)
private def d14_2 : D1Cert := .o 0 0x4700224c90200c000 0xb001d9a484010000 0x4927706da409c010 [(9,0x200,.s 0 0x200104a4c4010200 0xd00289c902008200 0x70023059c6018010 [(46,.s 0 0x2002408807008200 0x800008c140014200 0xa000601045014010 [(60,.dc 0x1e45cd5a4c9043d8d71d84e)]),(24,.ds 0x31877 [(16,.c 0 0x31425c1010000 0x4000355080000200 0x4002a05b41000010),(33,.c 0 0x80032841c000c000 0x40002c0301000200 0x80011032c1004210)]),(33,.ds 0x10e [(31,.c 0 0x200028900001c200 0xf00228c086000000 0x5002005202004210),(30,.ds 0xf7 [(14,.c 0 0x308046004200 0x30003c8200000000 0x3000007240004210),(38,.dc 0x7f9e4591544c90d3d84b)]),(14,.ds 0x1e634c77 [(25,.c 0 0x2003289000004200 0x200038e102000000 0x103200004210)])]),(14,.dc 0x1ec5fd6c571533ecd21d84e)]),(24,0x1004000,.ds 0x16431c84 [(33,.ds 0x6490d [(56,.ds 0x1c2 [(42,.c 0 0x8002204140014000 0x240301000000 0x8100001241014010),(36,.c 0 0x80030800c001c000 0x4000080301010000 0x81010012c1004010),(30,.dc 0x1c75b12a3dc82)]),(36,.c 0 0x80070801c001c000 0x448040c0301000000 0x88210012e1094010),(30,.dc 0x2134a8f7)]),(30,.s 0 0x240904a04820098010 0x4d2401018000 0xc000e06c41004010 [(53,.ds 0x1ab56952 [(44,.c 0 0x400010004001c000 0x8020990001000000 0x402000484100c010),(36,.c 0 0xc0000c004001c000 0xcd0c01000000 0xc020001c41004010)]),(44,.dc 0x1fb5907d),(36,.ds 0x126 [(47,.c 0 0x4400004044009c000 0x800840401000000 0x4900001061004010),(35,.dc 0x1f347085)])]),(36,.ds 0x64925 [(59,.ds 0x1da [(42,.dc 0x1df)])])]),(33,0x1200000000,.s 0 0x580630e142008000 0x4a0013c8084010000 0xf0230003e6098010 [(56,.ds 0x7092f [(38,.dc 0x55133),(36,.c 0 0xb0030c00c4018000 0x5100041102008000 0xa1010012c4010010)]),(36,.dc 0x1ec7758249cfc)]),(30,0x40000000,.s 0 0x43904288062088000 0xe0007da404010000 0x9000906c46018010 [(53,.c 1 0xfd2400000010 0xa0000d4846018000 0xa02050a444010010)])]
private def orbs_14 : List (Nat × Nat × D1Cert) := [(7,0x6d8000018060180,d14_0),(1,0xf03c0f,d14_1),(4,0x1241004010,d14_2)]
set_option maxHeartbeats 8000000 in
private lemma modes_14_ok : checkModesOk5 l4_14 cands_14 modes_14 badCols_14 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_14_ok : checkVmCompatOk cands_14 0x3ff 0xffc00 0x3ff00000 0x7ffffc0000000 0x380001c0300c00 0x1c0000e00c00003 0xe0000700000300c 0x7f0000f800701c070 0x83600309019000000 0x10c0c0c10200064000 0x23001b020040000190 0x3d5b6d5424aa5a96a5 0x3eadb6a84934ad2b4a compat_14 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_14_ok : checkCandsComplete l4_14 cands_14 = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_14_ok : checkAutsOk5 l4_14 cands_14 auts_14 orbs_14 = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_14_nodup : cands_14.Nodup := by decide
set_option maxHeartbeats 8000000 in
private lemma root_14_ok : chkMode_14 0 (0x3fffffffffffffffff - (0x3fffffffffffffffff &&& foldOrbsD1 orbs_14 0)) 0x3d2925268020082201 0xf002a9c902008025 0x3e5926506da6098260 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch0_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efff6fffffffffc4a d14_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch1_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efff6fffffdff7c4a d14_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch2_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efff4fffffdff7c4a d14_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch3_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efff4ffffedfb7c4a d14_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch4_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efff4ffffe5f97c4a d14_0_ch4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_0_ch5_ok : checkD1OrbsG chkMode_14 compat_14 0 0x40924a8c920080c80 0x2e02045a484010c48 0x2b280b86d8c0100c2 (1 <<< 7) 0x1efb74ffffe5795c4a d14_0_ch5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb14_0_ok : checkD1Cert chkMode_14 compat_14 0 0x3d2925268020082201 0xf002a9c902008025 0x3e5926506da6098260 (1 <<< 7) 0x1efff6fffffffffc4a d14_0 = true := by
  unfold d14_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb14_0_ch0_ok ?_
  rw [show peelOrbsC 0x1efff6fffffffffc4a d14_0_ch0 = 0x1efff6fffffdff7c4a by decide]
  refine checkD1OrbsG_append_of orb14_0_ch1_ok ?_
  rw [show peelOrbsC 0x1efff6fffffdff7c4a d14_0_ch1 = 0x1efff4fffffdff7c4a by decide]
  refine checkD1OrbsG_append_of orb14_0_ch2_ok ?_
  rw [show peelOrbsC 0x1efff4fffffdff7c4a d14_0_ch2 = 0x1efff4ffffedfb7c4a by decide]
  refine checkD1OrbsG_append_of orb14_0_ch3_ok ?_
  rw [show peelOrbsC 0x1efff4ffffedfb7c4a d14_0_ch3 = 0x1efff4ffffe5f97c4a by decide]
  refine checkD1OrbsG_append_of orb14_0_ch4_ok ?_
  rw [show peelOrbsC 0x1efff4ffffe5f97c4a d14_0_ch4 = 0x1efb74ffffe5795c4a by decide]
  exact orb14_0_ch5_ok
set_option maxHeartbeats 12000000 in
private lemma orb14_1_ch0_ok : checkD1OrbsG chkMode_14 compat_14 0 0x230035ea484011002 0x3c9824958020080006 0x3d68256065a6098020 (1 <<< 1) 0x3ff827fff7e779fc34 d14_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb14_1_ch1_ok : checkD1OrbsG chkMode_14 compat_14 0 0x230035ea484011002 0x3c9824958020080006 0x3d68256065a6098020 (1 <<< 1) 0x3ff827fff7e769e034 d14_1_ch1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb14_1_ok : checkD1Cert chkMode_14 compat_14 0 0x3d2925268020082201 0xf002a9c902008025 0x3e5926506da6098260 (1 <<< 1) 0x3ff827fff7e779fc34 d14_1 = true := by
  unfold d14_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb14_1_ch0_ok ?_
  rw [show peelOrbsC 0x3ff827fff7e779fc34 d14_1_ch0 = 0x3ff827fff7e769e034 by decide]
  exact orb14_1_ch1_ok
set_option maxHeartbeats 12000000 in
private lemma orb14_2_ok : checkD1Cert chkMode_14 compat_14 0 0x3d2925268020082201 0xf002a9c902008025 0x3e5926506da6098260 (1 <<< 4) 0x3cf927fdffe709c200 d14_2 = true := by decide
private lemma orbs_14_ok : checkOrbsG5 chkMode_14 compat_14 0 0x3d2925268020082201 0xf002a9c902008025 0x3e5926506da6098260 0x3fffffffffffffffff orbs_14 = true := by
  unfold orbs_14
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3fffffffffffffffff - (1 <<< 7)) &&& compat_14 7 = 0x1efff6fffffffffc4a by decide]; exact orb14_0_ok
  rw [show 0x3fffffffffffffffff - (0x3fffffffffffffffff &&& 0x6d8000018060180) = 0x3ff927ffffe7f9fe7f by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3ff927ffffe7f9fe7f - (1 <<< 1)) &&& compat_14 1 = 0x3ff827fff7e779fc34 by decide]; exact orb14_1_ok
  rw [show 0x3ff927ffffe7f9fe7f - (0x3ff927ffffe7f9fe7f &&& 0xf03c0f) = 0x3ff927ffffe709c270 by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3ff927ffffe709c270 - (1 <<< 4)) &&& compat_14 4 = 0x3cf927fdffe709c200 by decide]; exact orb14_2_ok
  rw [show 0x3ff927ffffe709c270 - (0x3ff927ffffe709c270 &&& 0x1241004010) = 0x3ff927ffeda6098260 by decide]
  rfl
private lemma solve_cls_14 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_14)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False :=
  solve_class_of_orbs5 modes_14_ok vm_14_ok comp_14_ok auts_14_ok cands_14_nodup
    root_14_ok orbs_14_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw2 hd0
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_disj hlin hn4 hno3 (disj_of_D4_ne_zero hd0)
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw2
  have hd_eq := disjOrd_eq_of_masks hcid hL4_eq
  have hne0 : (maskDisjOrd (n45TargetMasks cid) != 0) = true := bne_iff_ne.mpr (by rw [← hd_eq]; exact hd0)
  have hcase : cid = 14 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 2 && maskDisjOrd (n45TargetMasks c) != 0) || c == 14) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hne0, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
    exact h
  subst hcase
  have hL'_lin : ∀ a ∈ mapFam σ L, ∀ b ∈ mapFam σ L, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL'_b4 : ∀ b ∈ mapFam σ L, b.card ≤ 4 := by
    intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [mapBlk_card]; exact hb4 x hx
  have hL'_13 : ((mapFam σ L).filter fun b => 3 ≤ b.card).card ≤ 13 := by
    rw [mapFam_filter_card σ L (3 ≤ ·), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hL3hi
  have hL'_n4 : ((mapFam σ L).filter fun b => b.card = 4).card = 5 := by
    rw [mapFam_filter_card σ L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hn4
  have hL'_no7 := mapFam_no7 σ hno7
  exact False.elim (solve_cls_14 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7)

end
