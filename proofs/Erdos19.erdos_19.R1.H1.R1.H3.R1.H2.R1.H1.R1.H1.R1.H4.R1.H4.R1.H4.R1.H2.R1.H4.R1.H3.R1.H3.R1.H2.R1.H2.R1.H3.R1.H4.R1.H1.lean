import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H4.R1.H1`

Closes `n = 13`, `n_4 = 5`, `¬ ∃ proper 7-coloring` leaf `H3.R1.H4.R1.H1`
(isomorphism classes `['13a']`) via finite orbit-reduced 7-coloring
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
def pop13 (m : Nat) : Nat :=
  (if m.testBit 0 then 1 else 0) + (if m.testBit 1 then 1 else 0) + (if m.testBit 2 then 1 else 0) +
  (if m.testBit 3 then 1 else 0) + (if m.testBit 4 then 1 else 0) + (if m.testBit 5 then 1 else 0) +
  (if m.testBit 6 then 1 else 0) + (if m.testBit 7 then 1 else 0) + (if m.testBit 8 then 1 else 0) +
  (if m.testBit 9 then 1 else 0) + (if m.testBit 10 then 1 else 0) + (if m.testBit 11 then 1 else 0) +
  (if m.testBit 12 then 1 else 0)
def n45StarRem : List Nat := [0x1c01,0x492,0x892,0x1092,0x512,0x912,0x1112,0x612,0xa12,0x1212,0x4a2,0x8a2,0x10a2,0x522,0x922,0x1122,0x622,0xa22,0x1222,0x4c2,0x8c2,0x10c2,0x542,0x942,0x1142,0x642,0xa42,0x1242,0x494,0x894,0x1094,0x514,0x914,0x1114,0x614,0xa14,0x1214,0x4a4,0x8a4,0x10a4,0x524,0x924,0x1124,0x624,0xa24,0x1224,0x4c4,0x8c4,0x10c4,0x544,0x944,0x1144,0x644,0xa44,0x1244,0x498,0x898,0x1098,0x518,0x918,0x1118,0x618,0xa18,0x1218,0x4a8,0x8a8,0x10a8,0x528,0x928,0x1128,0x628,0xa28,0x1228,0x4c8,0x8c8,0x10c8,0x548,0x948,0x1148,0x648,0xa48,0x1248]
def n45StarB3Reps : List Nat := [0x1c01,0x492]
def n45StarB3Table : List (Nat × Nat × List Nat) := [
  (0x1c01,0,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x492,1,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0x892,1,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0x1092,1,[0,1,2,3,4,5,6,7,8,9,12,11,10]),
  (0x512,1,[0,1,2,3,4,5,6,8,7,9,10,11,12]),
  (0x912,1,[0,1,2,3,4,5,6,8,7,9,11,10,12]),
  (0x1112,1,[0,1,2,3,4,5,6,8,7,9,12,11,10]),
  (0x612,1,[0,1,2,3,4,5,6,9,8,7,10,11,12]),
  (0xa12,1,[0,1,2,3,4,5,6,9,8,7,11,10,12]),
  (0x1212,1,[0,1,2,3,4,5,6,9,8,7,12,11,10]),
  (0x4a2,1,[0,1,2,3,5,4,6,7,8,9,10,11,12]),
  (0x8a2,1,[0,1,2,3,5,4,6,7,8,9,11,10,12]),
  (0x10a2,1,[0,1,2,3,5,4,6,7,8,9,12,11,10]),
  (0x522,1,[0,1,2,3,5,4,6,8,7,9,10,11,12]),
  (0x922,1,[0,1,2,3,5,4,6,8,7,9,11,10,12]),
  (0x1122,1,[0,1,2,3,5,4,6,8,7,9,12,11,10]),
  (0x622,1,[0,1,2,3,5,4,6,9,8,7,10,11,12]),
  (0xa22,1,[0,1,2,3,5,4,6,9,8,7,11,10,12]),
  (0x1222,1,[0,1,2,3,5,4,6,9,8,7,12,11,10]),
  (0x4c2,1,[0,1,2,3,6,5,4,7,8,9,10,11,12]),
  (0x8c2,1,[0,1,2,3,6,5,4,7,8,9,11,10,12]),
  (0x10c2,1,[0,1,2,3,6,5,4,7,8,9,12,11,10]),
  (0x542,1,[0,1,2,3,6,5,4,8,7,9,10,11,12]),
  (0x942,1,[0,1,2,3,6,5,4,8,7,9,11,10,12]),
  (0x1142,1,[0,1,2,3,6,5,4,8,7,9,12,11,10]),
  (0x642,1,[0,1,2,3,6,5,4,9,8,7,10,11,12]),
  (0xa42,1,[0,1,2,3,6,5,4,9,8,7,11,10,12]),
  (0x1242,1,[0,1,2,3,6,5,4,9,8,7,12,11,10]),
  (0x494,1,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0x894,1,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0x1094,1,[0,2,1,3,4,5,6,7,8,9,12,11,10]),
  (0x514,1,[0,2,1,3,4,5,6,8,7,9,10,11,12]),
  (0x914,1,[0,2,1,3,4,5,6,8,7,9,11,10,12]),
  (0x1114,1,[0,2,1,3,4,5,6,8,7,9,12,11,10]),
  (0x614,1,[0,2,1,3,4,5,6,9,8,7,10,11,12]),
  (0xa14,1,[0,2,1,3,4,5,6,9,8,7,11,10,12]),
  (0x1214,1,[0,2,1,3,4,5,6,9,8,7,12,11,10]),
  (0x4a4,1,[0,2,1,3,5,4,6,7,8,9,10,11,12]),
  (0x8a4,1,[0,2,1,3,5,4,6,7,8,9,11,10,12]),
  (0x10a4,1,[0,2,1,3,5,4,6,7,8,9,12,11,10]),
  (0x524,1,[0,2,1,3,5,4,6,8,7,9,10,11,12]),
  (0x924,1,[0,2,1,3,5,4,6,8,7,9,11,10,12]),
  (0x1124,1,[0,2,1,3,5,4,6,8,7,9,12,11,10]),
  (0x624,1,[0,2,1,3,5,4,6,9,8,7,10,11,12]),
  (0xa24,1,[0,2,1,3,5,4,6,9,8,7,11,10,12]),
  (0x1224,1,[0,2,1,3,5,4,6,9,8,7,12,11,10]),
  (0x4c4,1,[0,2,1,3,6,5,4,7,8,9,10,11,12]),
  (0x8c4,1,[0,2,1,3,6,5,4,7,8,9,11,10,12]),
  (0x10c4,1,[0,2,1,3,6,5,4,7,8,9,12,11,10]),
  (0x544,1,[0,2,1,3,6,5,4,8,7,9,10,11,12]),
  (0x944,1,[0,2,1,3,6,5,4,8,7,9,11,10,12]),
  (0x1144,1,[0,2,1,3,6,5,4,8,7,9,12,11,10]),
  (0x644,1,[0,2,1,3,6,5,4,9,8,7,10,11,12]),
  (0xa44,1,[0,2,1,3,6,5,4,9,8,7,11,10,12]),
  (0x1244,1,[0,2,1,3,6,5,4,9,8,7,12,11,10]),
  (0x498,1,[0,3,2,1,4,5,6,7,8,9,10,11,12]),
  (0x898,1,[0,3,2,1,4,5,6,7,8,9,11,10,12]),
  (0x1098,1,[0,3,2,1,4,5,6,7,8,9,12,11,10]),
  (0x518,1,[0,3,2,1,4,5,6,8,7,9,10,11,12]),
  (0x918,1,[0,3,2,1,4,5,6,8,7,9,11,10,12]),
  (0x1118,1,[0,3,2,1,4,5,6,8,7,9,12,11,10]),
  (0x618,1,[0,3,2,1,4,5,6,9,8,7,10,11,12]),
  (0xa18,1,[0,3,2,1,4,5,6,9,8,7,11,10,12]),
  (0x1218,1,[0,3,2,1,4,5,6,9,8,7,12,11,10]),
  (0x4a8,1,[0,3,2,1,5,4,6,7,8,9,10,11,12]),
  (0x8a8,1,[0,3,2,1,5,4,6,7,8,9,11,10,12]),
  (0x10a8,1,[0,3,2,1,5,4,6,7,8,9,12,11,10]),
  (0x528,1,[0,3,2,1,5,4,6,8,7,9,10,11,12]),
  (0x928,1,[0,3,2,1,5,4,6,8,7,9,11,10,12]),
  (0x1128,1,[0,3,2,1,5,4,6,8,7,9,12,11,10]),
  (0x628,1,[0,3,2,1,5,4,6,9,8,7,10,11,12]),
  (0xa28,1,[0,3,2,1,5,4,6,9,8,7,11,10,12]),
  (0x1228,1,[0,3,2,1,5,4,6,9,8,7,12,11,10]),
  (0x4c8,1,[0,3,2,1,6,5,4,7,8,9,10,11,12]),
  (0x8c8,1,[0,3,2,1,6,5,4,7,8,9,11,10,12]),
  (0x10c8,1,[0,3,2,1,6,5,4,7,8,9,12,11,10]),
  (0x548,1,[0,3,2,1,6,5,4,8,7,9,10,11,12]),
  (0x948,1,[0,3,2,1,6,5,4,8,7,9,11,10,12]),
  (0x1148,1,[0,3,2,1,6,5,4,8,7,9,12,11,10]),
  (0x648,1,[0,3,2,1,6,5,4,9,8,7,10,11,12]),
  (0xa48,1,[0,3,2,1,6,5,4,9,8,7,11,10,12]),
  (0x1248,1,[0,3,2,1,6,5,4,9,8,7,12,11,10])
]
def n45StarB4ByO3 (o3 : Nat) : List (Nat × Nat × List Nat) := match o3 with
  | 0 => [(0x492,8,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x892,8,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1092,8,[0,1,2,3,4,5,6,7,8,9,11,12,10]),(0x512,8,[0,1,2,3,4,5,6,8,7,9,10,11,12]),(0x912,8,[0,1,2,3,4,5,6,8,7,9,11,10,12]),(0x1112,8,[0,1,2,3,4,5,6,8,7,9,11,12,10]),(0x612,8,[0,1,2,3,4,5,6,8,9,7,10,11,12]),(0xa12,8,[0,1,2,3,4,5,6,8,9,7,11,10,12]),(0x1212,8,[0,1,2,3,4,5,6,8,9,7,11,12,10]),(0x4a2,8,[0,1,2,3,5,4,6,7,8,9,10,11,12]),(0x8a2,8,[0,1,2,3,5,4,6,7,8,9,11,10,12]),(0x10a2,8,[0,1,2,3,5,4,6,7,8,9,11,12,10]),(0x522,8,[0,1,2,3,5,4,6,8,7,9,10,11,12]),(0x922,8,[0,1,2,3,5,4,6,8,7,9,11,10,12]),(0x1122,8,[0,1,2,3,5,4,6,8,7,9,11,12,10]),(0x622,8,[0,1,2,3,5,4,6,8,9,7,10,11,12]),(0xa22,8,[0,1,2,3,5,4,6,8,9,7,11,10,12]),(0x1222,8,[0,1,2,3,5,4,6,8,9,7,11,12,10]),(0x4c2,8,[0,1,2,3,5,6,4,7,8,9,10,11,12]),(0x8c2,8,[0,1,2,3,5,6,4,7,8,9,11,10,12]),(0x10c2,8,[0,1,2,3,5,6,4,7,8,9,11,12,10]),(0x542,8,[0,1,2,3,5,6,4,8,7,9,10,11,12]),(0x942,8,[0,1,2,3,5,6,4,8,7,9,11,10,12]),(0x1142,8,[0,1,2,3,5,6,4,8,7,9,11,12,10]),(0x642,8,[0,1,2,3,5,6,4,8,9,7,10,11,12]),(0xa42,8,[0,1,2,3,5,6,4,8,9,7,11,10,12]),(0x1242,8,[0,1,2,3,5,6,4,8,9,7,11,12,10]),(0x494,8,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x894,8,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1094,8,[0,2,1,3,4,5,6,7,8,9,11,12,10]),(0x514,8,[0,2,1,3,4,5,6,8,7,9,10,11,12]),(0x914,8,[0,2,1,3,4,5,6,8,7,9,11,10,12]),(0x1114,8,[0,2,1,3,4,5,6,8,7,9,11,12,10]),(0x614,8,[0,2,1,3,4,5,6,8,9,7,10,11,12]),(0xa14,8,[0,2,1,3,4,5,6,8,9,7,11,10,12]),(0x1214,8,[0,2,1,3,4,5,6,8,9,7,11,12,10]),(0x4a4,8,[0,2,1,3,5,4,6,7,8,9,10,11,12]),(0x8a4,8,[0,2,1,3,5,4,6,7,8,9,11,10,12]),(0x10a4,8,[0,2,1,3,5,4,6,7,8,9,11,12,10]),(0x524,8,[0,2,1,3,5,4,6,8,7,9,10,11,12]),(0x924,8,[0,2,1,3,5,4,6,8,7,9,11,10,12]),(0x1124,8,[0,2,1,3,5,4,6,8,7,9,11,12,10]),(0x624,8,[0,2,1,3,5,4,6,8,9,7,10,11,12]),(0xa24,8,[0,2,1,3,5,4,6,8,9,7,11,10,12]),(0x1224,8,[0,2,1,3,5,4,6,8,9,7,11,12,10]),(0x4c4,8,[0,2,1,3,5,6,4,7,8,9,10,11,12]),(0x8c4,8,[0,2,1,3,5,6,4,7,8,9,11,10,12]),(0x10c4,8,[0,2,1,3,5,6,4,7,8,9,11,12,10]),(0x544,8,[0,2,1,3,5,6,4,8,7,9,10,11,12]),(0x944,8,[0,2,1,3,5,6,4,8,7,9,11,10,12]),(0x1144,8,[0,2,1,3,5,6,4,8,7,9,11,12,10]),(0x644,8,[0,2,1,3,5,6,4,8,9,7,10,11,12]),(0xa44,8,[0,2,1,3,5,6,4,8,9,7,11,10,12]),(0x1244,8,[0,2,1,3,5,6,4,8,9,7,11,12,10]),(0x498,8,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x898,8,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1098,8,[0,2,3,1,4,5,6,7,8,9,11,12,10]),(0x518,8,[0,2,3,1,4,5,6,8,7,9,10,11,12]),(0x918,8,[0,2,3,1,4,5,6,8,7,9,11,10,12]),(0x1118,8,[0,2,3,1,4,5,6,8,7,9,11,12,10]),(0x618,8,[0,2,3,1,4,5,6,8,9,7,10,11,12]),(0xa18,8,[0,2,3,1,4,5,6,8,9,7,11,10,12]),(0x1218,8,[0,2,3,1,4,5,6,8,9,7,11,12,10]),(0x4a8,8,[0,2,3,1,5,4,6,7,8,9,10,11,12]),(0x8a8,8,[0,2,3,1,5,4,6,7,8,9,11,10,12]),(0x10a8,8,[0,2,3,1,5,4,6,7,8,9,11,12,10]),(0x528,8,[0,2,3,1,5,4,6,8,7,9,10,11,12]),(0x928,8,[0,2,3,1,5,4,6,8,7,9,11,10,12]),(0x1128,8,[0,2,3,1,5,4,6,8,7,9,11,12,10]),(0x628,8,[0,2,3,1,5,4,6,8,9,7,10,11,12]),(0xa28,8,[0,2,3,1,5,4,6,8,9,7,11,10,12]),(0x1228,8,[0,2,3,1,5,4,6,8,9,7,11,12,10]),(0x4c8,8,[0,2,3,1,5,6,4,7,8,9,10,11,12]),(0x8c8,8,[0,2,3,1,5,6,4,7,8,9,11,10,12]),(0x10c8,8,[0,2,3,1,5,6,4,7,8,9,11,12,10]),(0x548,8,[0,2,3,1,5,6,4,8,7,9,10,11,12]),(0x948,8,[0,2,3,1,5,6,4,8,7,9,11,10,12]),(0x1148,8,[0,2,3,1,5,6,4,8,7,9,11,12,10]),(0x648,8,[0,2,3,1,5,6,4,8,9,7,10,11,12]),(0xa48,8,[0,2,3,1,5,6,4,8,9,7,11,10,12]),(0x1248,8,[0,2,3,1,5,6,4,8,9,7,11,12,10])]
  | 1 => [(0x922,13,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1122,13,[0,1,2,3,4,5,6,7,8,9,10,12,11]),(0xa22,13,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x1222,13,[0,1,2,3,4,5,6,7,9,8,10,12,11]),(0x942,13,[0,1,2,3,4,6,5,7,8,9,10,11,12]),(0x1142,13,[0,1,2,3,4,6,5,7,8,9,10,12,11]),(0xa42,13,[0,1,2,3,4,6,5,7,9,8,10,11,12]),(0x1242,13,[0,1,2,3,4,6,5,7,9,8,10,12,11]),(0x914,13,[0,4,5,6,1,2,3,7,8,9,10,11,12]),(0x1114,13,[0,4,5,6,1,2,3,7,8,9,10,12,11]),(0xa14,13,[0,4,5,6,1,2,3,7,9,8,10,11,12]),(0x1214,13,[0,4,5,6,1,2,3,7,9,8,10,12,11]),(0x8a4,13,[0,4,5,6,7,8,9,1,2,3,10,11,12]),(0x10a4,13,[0,4,5,6,7,8,9,1,2,3,10,12,11]),(0x524,15,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x624,15,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x8c4,13,[0,4,5,6,7,9,8,1,2,3,10,11,12]),(0x10c4,13,[0,4,5,6,7,9,8,1,2,3,10,12,11]),(0x544,15,[0,1,2,3,4,6,5,7,8,9,10,11,12]),(0x644,15,[0,1,2,3,4,6,5,7,9,8,10,11,12]),(0x918,13,[0,4,6,5,1,2,3,7,8,9,10,11,12]),(0x1118,13,[0,4,6,5,1,2,3,7,8,9,10,12,11]),(0xa18,13,[0,4,6,5,1,2,3,7,9,8,10,11,12]),(0x1218,13,[0,4,6,5,1,2,3,7,9,8,10,12,11]),(0x8a8,13,[0,4,6,5,7,8,9,1,2,3,10,11,12]),(0x10a8,13,[0,4,6,5,7,8,9,1,2,3,10,12,11]),(0x528,15,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x628,15,[0,1,3,2,4,5,6,7,9,8,10,11,12]),(0x8c8,13,[0,4,6,5,7,9,8,1,2,3,10,11,12]),(0x10c8,13,[0,4,6,5,7,9,8,1,2,3,10,12,11]),(0x548,15,[0,1,3,2,4,6,5,7,8,9,10,11,12]),(0x648,15,[0,1,3,2,4,6,5,7,9,8,10,11,12])]
  | _ => []
end E19N45Classify

namespace E19N45Classify
open Finset E19CertN45 E19K6Bridge
open scoped Classical

def checkN45StarRem : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b => if b <= a then true else
      (List.range 13).all fun c => if c <= b then true else
        (List.range 13).all fun d => if d <= c then true else
          let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
          let ok := ([0x000f, 0x0071, 0x0381] : List Nat).all fun b4 =>
            pop13 (m &&& b4) == 1
          if ok then n45StarRem.contains m else true
set_option maxHeartbeats 2000000 in
lemma checkN45StarRem_ok : checkN45StarRem = true := by decide
def checkN45StarB3Table : Bool :=
  n45StarB3Table.all fun (m3, o3, p) =>
    isPerm13 p &&
    (o3 < n45StarB3Reps.length) &&
    ([0x000f, 0x0071, 0x0381] : List Nat).all (fun bm => ([0x000f, 0x0071, 0x0381] : List Nat).contains (permApplyMask p bm)) &&
    (permApplyMask p m3 == n45StarB3Reps.getD o3 0) &&
    (permApplyMask p 1 == 1) &&
    (o3 == (if (m3 &&& 1) != 0 then 0 else 1))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checkN45StarB3Table_ok : checkN45StarB3Table = true := by decide
def checkN45StarB3Complete : Bool :=
  n45StarRem.all fun m => n45StarB3Table.any fun e => e.1 == m
set_option maxRecDepth 4096 in
lemma checkN45StarB3Complete_ok : checkN45StarB3Complete = true := by decide
def checkN45StarB4Table : Bool :=
  (List.range n45StarB3Reps.length).all fun o3 =>
    let r3 := n45StarB3Reps.getD o3 0
    (n45StarB4ByO3 o3).all fun (m4, cid, p) =>
      isPerm13 p &&
      (cid < 17) &&
      (let tgt := n45TargetMasks cid
       ([0x000f, 0x0071, 0x0381, r3, m4] : List Nat).all fun bm => tgt.contains (permApplyMask p bm))
set_option maxHeartbeats 4000000 in
lemma checkN45StarB4Table_ok : checkN45StarB4Table = true := by decide
def checkN45StarB4Complete : Bool :=
  (List.range n45StarB3Reps.length).all fun o3 =>
    let r3 := n45StarB3Reps.getD o3 0
    let tbl := n45StarB4ByO3 o3
    n45StarRem.all fun m4 =>
      if m4 == r3 || pop13 (m4 &&& r3) != 1 then true
      else if o3 == 1 && (m4 &&& 1) != 0 then true
      else tbl.any fun e => e.1 == m4
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkN45StarB4Complete_ok : checkN45StarB4Complete = true := by decide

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

lemma n45_star_rem_complete_blk (b : Block13) (hc4 : b.card = 4)
    (hinter : ∀ bm ∈ ([0x000f, 0x0071, 0x0381] : List Nat), pop13 (blkMask b &&& bm) = 1) :
    blkMask b ∈ n45StarRem := by
  obtain ⟨a, b', c, d, hab, hbc, hcd, hmask⟩ := blk4_mask_sorted b hc4
  have hchk := checkN45StarRem_ok; unfold checkN45StarRem at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have h1 := hchk a.1 a.2 b'.1 b'.2; rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c.1 c.2; rw [if_neg (by omega)] at h2
  simp only [List.all_eq_true, List.mem_range] at h2
  have h3 := h2 d.1 d.2; rw [if_neg (by omega)] at h3
  have hok_true : ∀ bm ∈ ([0x000f, 0x0071, 0x0381] : List Nat),
      (pop13 ((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& bm) == 1) = true :=
    fun bm hbm => beq_iff_eq.mpr (by rw [← hmask]; exact hinter bm hbm)
  rw [if_pos hok_true, List.contains_iff_mem, ← hmask] at h3; exact h3

lemma exists_perm_of_parts {A B C D : Block13} {v0 : Fin 13}
    (hvA : v0 ∉ A) (hvB : v0 ∉ B) (hvC : v0 ∉ C) (hvD : v0 ∉ D)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hcA : A.card = 3) (hcB : B.card = 3) (hcC : C.card = 3) (hcD : D.card = 3) :
    ∃ σ : Equiv.Perm (Fin 13),
      σ v0 = 0 ∧
      mapBlk σ A = {1, 2, 3} ∧
      mapBlk σ B = {4, 5, 6} ∧
      mapBlk σ C = {7, 8, 9} ∧
      mapBlk σ D = {10, 11, 12} := by
  obtain ⟨a1, a2, a3, ha12, ha13, ha23, rfl⟩ := Finset.card_eq_three.mp hcA
  obtain ⟨b1, b2, b3, hb12, hb13, hb23, rfl⟩ := Finset.card_eq_three.mp hcB
  obtain ⟨c1, c2, c3, hc12, hc13, hc23, rfl⟩ := Finset.card_eq_three.mp hcC
  obtain ⟨d1, d2, d3, hd12, hd13, hd23, rfl⟩ := Finset.card_eq_three.mp hcD
  let g : Fin 13 → Fin 13 := fun i =>
    match i.1 with
    | 0 => v0 | 1 => a1 | 2 => a2 | 3 => a3
    | 4 => b1 | 5 => b2 | 6 => b3
    | 7 => c1 | 8 => c2 | 9 => c3
    | 10 => d1 | 11 => d2 | _ => d3
  have hinj : Function.Injective g := by
    intro i j hij
    have hne : ∀ {x y : Fin 13} {S T : Block13}, Disjoint S T → x ∈ S → y ∈ T → x = y → False :=
      fun h hx hy heq => Finset.disjoint_left.mp h hx (heq ▸ hy)
    have hcls : ∀ k : Fin 13,
        (k = 0 ∧ g k = v0) ∨
        (k ∈ ({1, 2, 3} : Block13) ∧ g k ∈ ({a1, a2, a3} : Block13)) ∨
        (k ∈ ({4, 5, 6} : Block13) ∧ g k ∈ ({b1, b2, b3} : Block13)) ∨
        (k ∈ ({7, 8, 9} : Block13) ∧ g k ∈ ({c1, c2, c3} : Block13)) ∨
        (k ∈ ({10, 11, 12} : Block13) ∧ g k ∈ ({d1, d2, d3} : Block13)) := by
      intro k; fin_cases k <;> simp [g]
    rcases hcls i with ⟨rfl, hi0⟩ | ⟨hi, hiA⟩ | ⟨hi, hiB⟩ | ⟨hi, hiC⟩ | ⟨hi, hiD⟩ <;>
    rcases hcls j with ⟨rfl, hj0⟩ | ⟨hj, hjA⟩ | ⟨hj, hjB⟩ | ⟨hj, hjC⟩ | ⟨hj, hjD⟩
    · rfl
    · exact absurd (hi0.symm.trans hij ▸ hjA) hvA
    · exact absurd (hi0.symm.trans hij ▸ hjB) hvB
    · exact absurd (hi0.symm.trans hij ▸ hjC) hvC
    · exact absurd (hi0.symm.trans hij ▸ hjD) hvD
    · exact absurd (hj0.symm.trans hij.symm ▸ hiA) hvA
    · simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp [g] at hij ⊢
      all_goals first | exact absurd hij ha12 | exact absurd hij.symm ha12 | exact absurd hij ha13 | exact absurd hij.symm ha13 | exact absurd hij ha23 | exact absurd hij.symm ha23
    · exact absurd hij (fun h => hne hAB hiA hjB h)
    · exact absurd hij (fun h => hne hAC hiA hjC h)
    · exact absurd hij (fun h => hne hAD hiA hjD h)
    · exact absurd (hj0.symm.trans hij.symm ▸ hiB) hvB
    · exact absurd hij.symm (fun h => hne hAB hjA hiB h)
    · simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp [g] at hij ⊢
      all_goals first | exact absurd hij hb12 | exact absurd hij.symm hb12 | exact absurd hij hb13 | exact absurd hij.symm hb13 | exact absurd hij hb23 | exact absurd hij.symm hb23
    · exact absurd hij (fun h => hne hBC hiB hjC h)
    · exact absurd hij (fun h => hne hBD hiB hjD h)
    · exact absurd (hj0.symm.trans hij.symm ▸ hiC) hvC
    · exact absurd hij.symm (fun h => hne hAC hjA hiC h)
    · exact absurd hij.symm (fun h => hne hBC hjB hiC h)
    · simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp [g] at hij ⊢
      all_goals first | exact absurd hij hc12 | exact absurd hij.symm hc12 | exact absurd hij hc13 | exact absurd hij.symm hc13 | exact absurd hij hc23 | exact absurd hij.symm hc23
    · exact absurd hij (fun h => hne hCD hiC hjD h)
    · exact absurd (hj0.symm.trans hij.symm ▸ hiD) hvD
    · exact absurd hij.symm (fun h => hne hAD hjA hiD h)
    · exact absurd hij.symm (fun h => hne hBD hjB hiD h)
    · exact absurd hij.symm (fun h => hne hCD hjC hiD h)
    · simp only [mem_insert, mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;> simp [g] at hij ⊢
      all_goals first | exact absurd hij hd12 | exact absurd hij.symm hd12 | exact absurd hij hd13 | exact absurd hij.symm hd13 | exact absurd hij hd23 | exact absurd hij.symm hd23
  let τ : Equiv.Perm (Fin 13) := Equiv.ofBijective g ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let σ : Equiv.Perm (Fin 13) := τ.symm
  have hσg : ∀ i : Fin 13, σ (g i) = i := fun i => τ.symm_apply_apply i
  refine ⟨σ, hσg 0, ?_, ?_, ?_, ?_⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, h⟩ => by rcases hy with rfl | rfl | rfl; exact Or.inl (h ▸ hσg 1); exact Or.inr (Or.inl (h ▸ hσg 2)); exact Or.inr (Or.inr (h ▸ hσg 3)),
           fun hx => by rcases hx with rfl | rfl | rfl; exact ⟨a1, by simp, hσg 1⟩; exact ⟨a2, by simp, hσg 2⟩; exact ⟨a3, by simp, hσg 3⟩⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, h⟩ => by rcases hy with rfl | rfl | rfl; exact Or.inl (h ▸ hσg 4); exact Or.inr (Or.inl (h ▸ hσg 5)); exact Or.inr (Or.inr (h ▸ hσg 6)),
           fun hx => by rcases hx with rfl | rfl | rfl; exact ⟨b1, by simp, hσg 4⟩; exact ⟨b2, by simp, hσg 5⟩; exact ⟨b3, by simp, hσg 6⟩⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, h⟩ => by rcases hy with rfl | rfl | rfl; exact Or.inl (h ▸ hσg 7); exact Or.inr (Or.inl (h ▸ hσg 8)); exact Or.inr (Or.inr (h ▸ hσg 9)),
           fun hx => by rcases hx with rfl | rfl | rfl; exact ⟨c1, by simp, hσg 7⟩; exact ⟨c2, by simp, hσg 8⟩; exact ⟨c3, by simp, hσg 9⟩⟩
  · ext x; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert, mem_singleton]
    exact ⟨fun ⟨y, hy, h⟩ => by rcases hy with rfl | rfl | rfl; exact Or.inl (h ▸ hσg 10); exact Or.inr (Or.inl (h ▸ hσg 11)); exact Or.inr (Or.inr (h ▸ hσg 12)),
           fun hx => by rcases hx with rfl | rfl | rfl; exact ⟨d1, by simp, hσg 10⟩; exact ⟨d2, by simp, hσg 11⟩; exact ⟨d3, by simp, hσg 12⟩⟩

set_option maxHeartbeats 400000 in
lemma n45_classify_star {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hK5 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty)
    (hd3 : ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card) :
    ∃ (σ : Equiv.Perm (Fin 13)) (cid : Nat), cid < 17 ∧
      ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks cid := by
  obtain ⟨v0, hv0_ge3⟩ := hd3
  obtain ⟨S3, hS3_sub, hS3_c⟩ := Finset.exists_subset_card_eq hv0_ge3
  obtain ⟨A0, A1, A2, h01, h02, h12, hS3_eq⟩ := Finset.card_eq_three.mp hS3_c
  have hA0 : A0 ∈ L ∧ A0.card = 4 ∧ v0 ∈ A0 := by
    have := mem_filter.mp (hS3_sub (hS3_eq ▸ mem_insert_self _ _)); exact ⟨this.1, this.2.1, this.2.2⟩
  have hA1 : A1 ∈ L ∧ A1.card = 4 ∧ v0 ∈ A1 := by
    have := mem_filter.mp (hS3_sub (hS3_eq ▸ mem_insert_of_mem (mem_insert_self _ _))); exact ⟨this.1, this.2.1, this.2.2⟩
  have hA2 : A2 ∈ L ∧ A2.card = 4 ∧ v0 ∈ A2 := by
    have := mem_filter.mp (hS3_sub (hS3_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))); exact ⟨this.1, this.2.1, this.2.2⟩
  let P0 := A0.erase v0; let P1 := A1.erase v0; let P2 := A2.erase v0
  have hcP0 : P0.card = 3 := by rw [Finset.card_erase_of_mem hA0.2.2, hA0.2.1]
  have hcP1 : P1.card = 3 := by rw [Finset.card_erase_of_mem hA1.2.2, hA1.2.1]
  have hcP2 : P2.card = 3 := by rw [Finset.card_erase_of_mem hA2.2.2, hA2.2.1]
  have hD : ∀ (X Y : Block13), X ∈ L → Y ∈ L → X ≠ Y → v0 ∈ X → v0 ∈ Y → Disjoint (X.erase v0) (Y.erase v0) := by
    intro X Y hXL hYL hne hvX hvY
    refine Finset.disjoint_left.mpr fun w hwX hwY => ?_
    have hle := hlin X hXL Y hYL hne
    have h1 := Finset.card_le_one.mp hle w (mem_inter.mpr ⟨mem_of_mem_erase hwX, mem_of_mem_erase hwY⟩) v0 (mem_inter.mpr ⟨hvX, hvY⟩)
    exact (mem_erase.mp hwX).1 h1
  have hD01 := hD A0 A1 hA0.1 hA1.1 h01 hA0.2.2 hA1.2.2
  have hD02 := hD A0 A2 hA0.1 hA2.1 h02 hA0.2.2 hA2.2.2
  have hD12 := hD A1 A2 hA1.1 hA2.1 h12 hA1.2.2 hA2.2.2
  let U10 := insert v0 (P0 ∪ P1 ∪ P2)
  have hvU : v0 ∉ P0 ∪ P1 ∪ P2 := by simp [P0, P1, P2]
  have hcU10 : U10.card = 10 := by
    rw [Finset.card_insert_of_notMem hvU,
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
        Finset.card_union_of_disjoint hD01, hcP0, hcP1, hcP2]
  let D := Finset.univ \ U10
  have hcD : D.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcU10]
  have hD0D : Disjoint P0 D := Finset.disjoint_left.mpr fun w hw hD' => (mem_sdiff.mp hD').2 (mem_insert_of_mem (mem_union_left _ (mem_union_left _ hw)))
  have hD1D : Disjoint P1 D := Finset.disjoint_left.mpr fun w hw hD' => (mem_sdiff.mp hD').2 (mem_insert_of_mem (mem_union_left _ (mem_union_right _ hw)))
  have hD2D : Disjoint P2 D := Finset.disjoint_left.mpr fun w hw hD' => (mem_sdiff.mp hD').2 (mem_insert_of_mem (mem_union_right _ hw))
  have hvD : v0 ∉ D := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  obtain ⟨σ1, hσ1_v0, hσ1_P0, hσ1_P1, hσ1_P2, _⟩ :=
    exists_perm_of_parts (Finset.notMem_erase v0 A0) (Finset.notMem_erase v0 A1) (Finset.notMem_erase v0 A2) hvD
      hD01 hD02 hD0D hD12 hD1D hD2D hcP0 hcP1 hcP2 hcD
  have hmap_ins : ∀ (X : Block13) (T : Block13), v0 ∈ X → mapBlk σ1 (X.erase v0) = T → mapBlk σ1 X = insert 0 T := by
    intro X T hvX hT
    rw [← Finset.insert_erase hvX]; ext w
    simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, mem_insert] at hT ⊢
    constructor
    · rintro ⟨u, rfl | hu, rfl⟩
      · exact Or.inl hσ1_v0
      · exact Or.inr (hT ▸ mem_map.mpr ⟨u, hu, rfl⟩)
    · rintro (rfl | hw)
      · exact ⟨v0, Or.inl rfl, hσ1_v0⟩
      · rw [← hT] at hw; obtain ⟨u, hu, rfl⟩ := mem_map.mp hw; exact ⟨u, Or.inr hu, rfl⟩
  have hσ1_A0 : mapBlk σ1 A0 = {0, 1, 2, 3} := hmap_ins A0 {1, 2, 3} hA0.2.2 hσ1_P0
  have hσ1_A1 : mapBlk σ1 A1 = {0, 4, 5, 6} := hmap_ins A1 {4, 5, 6} hA1.2.2 hσ1_P1
  have hσ1_A2 : mapBlk σ1 A2 = {0, 7, 8, 9} := hmap_ins A2 {7, 8, 9} hA2.2.2 hσ1_P2
  let L1 := mapFam σ1 L
  let L14 := L1.filter fun b => b.card = 4
  have hL14_card : L14.card = 5 := by
    dsimp only [L14, L1]; rw [mapFam_filter_card σ1 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ1), hn4]
  have hL1_lin : ∀ a ∈ L1, ∀ b ∈ L1, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL1_K5 : ∀ a ∈ L1, ∀ b ∈ L1, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty := by
    intro a ha b hb ca cb; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter_nonempty]; exact hK5 x hx y hy (by simpa [mapBlk_card] using ca) (by simpa [mapBlk_card] using cb)
  let base3 : Finset Block13 := {{0, 1, 2, 3}, {0, 4, 5, 6}, {0, 7, 8, 9}}
  have hbase3_sub : base3 ⊆ L14 := by
    intro x hx; simp only [base3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨A0, hA0.1, hσ1_A0⟩, by decide⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨A1, hA1.1, hσ1_A1⟩, by decide⟩
    · exact mem_filter.mpr ⟨mem_image.mpr ⟨A2, hA2.1, hσ1_A2⟩, by decide⟩
  have hrem2_c : (L14 \ base3).card = 2 := by
    rw [Finset.card_sdiff_of_subset hbase3_sub, hL14_card]; decide
  obtain ⟨C3, C4, hC34, hrem2_eq⟩ := Finset.card_eq_two.mp hrem2_c
  let sidx : Block13 → Nat := fun b => if (blkMask b &&& 1) != 0 then 0 else 1
  have hmin_ex : ∃ B3 B4 : Block13, B3 ≠ B4 ∧ L14 \ base3 = {B3, B4} ∧ sidx B3 ≤ sidx B4 := by
    by_cases h1 : sidx C3 ≤ sidx C4
    · exact ⟨C3, C4, hC34, hrem2_eq, h1⟩
    · refine ⟨C4, C3, hC34.symm, ?_, by omega⟩
      rw [hrem2_eq]; ext x; simp [or_comm]
  obtain ⟨B3, B4, h34, hremB_eq, hmin34⟩ := hmin_ex
  have hB3_in : B3 ∈ L14 \ base3 := hremB_eq ▸ mem_insert_self _ _
  have hB4_in : B4 ∈ L14 \ base3 := hremB_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hmem_srem : ∀ b ∈ L14 \ base3, blkMask b ∈ n45StarRem := by
    intro b hb
    have hb14 := (mem_sdiff.mp hb).1; have hbnot := (mem_sdiff.mp hb).2
    refine n45_star_rem_complete_blk b (mem_filter.mp hb14).2 ?_
    intro bm hbm
    have hX_ex : ∃ X ∈ base3, blkMask X = bm := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm
      rcases hbm with rfl | rfl | rfl
      · exact ⟨{0, 1, 2, 3}, by simp [base3], by decide⟩
      · exact ⟨{0, 4, 5, 6}, by simp [base3], by decide⟩
      · exact ⟨{0, 7, 8, 9}, by simp [base3], by decide⟩
    obtain ⟨X, hXb, rfl⟩ := hX_ex
    rw [← blkMask_inter, pop13_blkMask]
    have hle := hL1_lin b (mem_filter.mp hb14).1 X (mem_filter.mp (hbase3_sub hXb)).1 (fun h => hbnot (h ▸ hXb))
    have hge := Finset.Nonempty.card_pos (hL1_K5 b (mem_filter.mp hb14).1 X (mem_filter.mp (hbase3_sub hXb)).1 (mem_filter.mp hb14).2 (mem_filter.mp (hbase3_sub hXb)).2)
    omega
  have hB3_found : ∃ o3 p3, (blkMask B3, o3, p3) ∈ n45StarB3Table := by
    have hcomp := checkN45StarB3Complete_ok; unfold checkN45StarB3Complete at hcomp
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcomp
    obtain ⟨⟨m', o3, p3⟩, hmem, hm'eq⟩ := hcomp (blkMask B3) (hmem_srem B3 hB3_in)
    exact ⟨o3, p3, hm'eq ▸ hmem⟩
  obtain ⟨o3, p3, hp3_mem⟩ := hB3_found
  have hp3_ok := List.all_eq_true.mp checkN45StarB3Table_ok (blkMask B3, o3, p3) hp3_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hp3_ok
  obtain ⟨⟨⟨⟨⟨hp3_perm, ho3_lt⟩, hp3_fix3⟩, hp3_B3⟩, hp3_0⟩, ho3_eq⟩ := hp3_ok
  let σ3 : Equiv.Perm (Fin 13) := permOfList p3 hp3_perm
  have hbase3_surj : ∀ bm ∈ ([0x000f, 0x0071, 0x0381] : List Nat), ∃ X ∈ base3, permApplyMask p3 (blkMask X) = bm := by
    have hinj_m : ∀ a b, permApplyMask p3 a = permApplyMask p3 b →
        a ∈ ([0x000f, 0x0071, 0x0381] : List Nat) → b ∈ ([0x000f, 0x0071, 0x0381] : List Nat) → a = b := by
      intro a b hab ha hb
      have getB : ∀ m ∈ ([0x000f, 0x0071, 0x0381] : List Nat), ∃ X ∈ base3, blkMask X = m := by
        intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl
        · exact ⟨{0, 1, 2, 3}, by simp [base3], by decide⟩
        · exact ⟨{0, 4, 5, 6}, by simp [base3], by decide⟩
        · exact ⟨{0, 7, 8, 9}, by simp [base3], by decide⟩
      obtain ⟨Xa, _, rfl⟩ := getB a ha; obtain ⟨Xb, _, rfl⟩ := getB b hb
      rw [← blkMask_mapBlk_permOfList p3 hp3_perm, ← blkMask_mapBlk_permOfList p3 hp3_perm] at hab
      exact congrArg blkMask (mapBlk_inj σ3 (blkMask_inj hab))
    have hsub_i : (([0x000f, 0x0071, 0x0381] : List Nat).toFinset.image (permApplyMask p3)) ⊆
        ([0x000f, 0x0071, 0x0381] : List Nat).toFinset := by
      intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact List.mem_toFinset.mpr (hp3_fix3 x (List.mem_toFinset.mp hx))
    have hcard_i : (([0x000f, 0x0071, 0x0381] : List Nat).toFinset.image (permApplyMask p3)).card =
        ([0x000f, 0x0071, 0x0381] : List Nat).toFinset.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj_m a b hab (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb))
    have heq_i := Finset.eq_of_subset_of_card_le hsub_i (le_of_eq hcard_i.symm)
    intro bm hbm
    obtain ⟨x, hx, hpx⟩ := mem_image.mp (heq_i.symm ▸ List.mem_toFinset.mpr hbm)
    have hx' := List.mem_toFinset.mp hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with rfl | rfl | rfl
    · exact ⟨{0, 1, 2, 3}, by simp [base3], by simpa [show blkMask ({0, 1, 2, 3} : Block13) = 0x000f by decide] using hpx⟩
    · exact ⟨{0, 4, 5, 6}, by simp [base3], by simpa [show blkMask ({0, 4, 5, 6} : Block13) = 0x0071 by decide] using hpx⟩
    · exact ⟨{0, 7, 8, 9}, by simp [base3], by simpa [show blkMask ({0, 7, 8, 9} : Block13) = 0x0381 by decide] using hpx⟩
  let B3' := mapBlk σ3 B3; let B4' := mapBlk σ3 B4
  have hB3'_m : blkMask B3' = n45StarB3Reps.getD o3 0 := by rw [blkMask_mapBlk_permOfList]; exact hp3_B3
  have hm4'_rem : blkMask B4' ∈ n45StarRem := by
    have hbF := (mem_sdiff.mp hB4_in).1; have hbnot := (mem_sdiff.mp hB4_in).2
    refine n45_star_rem_complete_blk B4' (by rw [mapBlk_card]; exact (mem_filter.mp hbF).2) ?_
    intro bm hbm
    obtain ⟨X, hXb, hXeq⟩ := hbase3_surj bm hbm
    rw [← blkMask_mapBlk_permOfList p3 hp3_perm X] at hXeq; subst hXeq
    rw [← blkMask_inter, pop13_blkMask, mapBlk_inter, mapBlk_card]
    have hle := hL1_lin B4 (mem_filter.mp hbF).1 X (mem_filter.mp (hbase3_sub hXb)).1 (fun h => hbnot (h ▸ hXb))
    have hge := Finset.Nonempty.card_pos (hL1_K5 B4 (mem_filter.mp hbF).1 X (mem_filter.mp (hbase3_sub hXb)).1 (mem_filter.mp hbF).2 (mem_filter.mp (hbase3_sub hXb)).2)
    omega
  have hbit0_pres : (blkMask B4' &&& 1) = (blkMask B4 &&& 1) := by
    have h0_eq : mapBlk σ3 {0} = {0} := blkMask_inj (by rw [blkMask_mapBlk_permOfList, show blkMask ({0} : Block13) = 1 by decide]; exact hp3_0)
    have h1 : pop13 (blkMask B4' &&& 1) = pop13 (blkMask B4 &&& 1) := by
      rw [← show blkMask ({0} : Block13) = 1 by decide, ← blkMask_inter, ← blkMask_inter, pop13_blkMask, pop13_blkMask]
      conv_lhs => rw [← h0_eq]
      rw [mapBlk_inter, mapBlk_card]
    have hle1 : ∀ x : Nat, (x &&& 1) ≤ 1 := fun x => Nat.and_le_right
    have hpop1 : ∀ y ≤ 1, pop13 y = y := by intro y hy; interval_cases y <;> decide
    rw [← hpop1 (blkMask B4' &&& 1) (hle1 _), ← hpop1 (blkMask B4 &&& 1) (hle1 _), h1]
  let σ13 := σ3 * σ1
  have hL14_eq5 : L14 = insert B3 (insert B4 base3) := by
    ext x; by_cases hx : x ∈ base3
    · simp [hx, hbase3_sub hx]
    · simp only [mem_insert, hx, or_false]
      exact ⟨fun hx14 => by have : x ∈ L14 \ base3 := mem_sdiff.mpr ⟨hx14, hx⟩; rw [hremB_eq] at this; simpa using this,
             fun h => by rcases h with rfl | rfl; exact (mem_sdiff.mp hB3_in).1; exact (mem_sdiff.mp hB4_in).1⟩
  have hL4_all : ((mapFam σ13 L).filter fun b => b.card = 4).image blkMask =
      ([0x000f, 0x0071, 0x0381, n45StarB3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset := by
    have hsub : ((mapFam σ13 L).filter fun b => b.card = 4).image blkMask ⊆
        ([0x000f, 0x0071, 0x0381, n45StarB3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset := by
      intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
      have ha14 : mapBlk σ1 a ∈ L14 := mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩
      rw [mapBlk_mul_eq σ3 σ1 a, List.mem_toFinset]
      rw [hL14_eq5] at ha14; simp only [mem_insert] at ha14
      rcases ha14 with h | h | hbase
      · rw [h]; change blkMask B3' ∈ _; rw [hB3'_m]; simp
      · rw [h]; change blkMask B4' ∈ _; simp
      · have hXm : blkMask (mapBlk σ1 a) ∈ ([0x000f, 0x0071, 0x0381] : List Nat) := by
          simp only [base3, mem_insert, mem_singleton] at hbase; rcases hbase with h | h | h <;> rw [h] <;> decide
        have h3m : blkMask (mapBlk σ3 (mapBlk σ1 a)) ∈ ([0x000f, 0x0071, 0x0381] : List Nat) := by
          rw [blkMask_mapBlk_permOfList]; exact hp3_fix3 _ hXm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h3m ⊢
        rcases h3m with h | h | h <;> simp [h]
    have hcard_l : (((mapFam σ13 L).filter fun b => b.card = 4).image blkMask).card = 5 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h),
          mapFam_filter_card σ13 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ13), hn4]
    have hcard_r : ([0x000f, 0x0071, 0x0381, n45StarB3Reps.getD o3 0, blkMask B4'] : List Nat).toFinset.card ≤ 5 :=
      List.toFinset_card_le _
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hB4_found : ∃ cid p4, (blkMask B4', cid, p4) ∈ n45StarB4ByO3 o3 := by
    have hcomp := checkN45StarB4Complete_ok; unfold checkN45StarB4Complete at hcomp
    simp only [List.all_eq_true, List.mem_range] at hcomp
    have h1 := hcomp o3 ho3_lt (blkMask B4') hm4'_rem
    have hne43 : blkMask B4' ≠ n45StarB3Reps.getD o3 0 := by
      rw [← hB3'_m]; intro h; exact h34 (mapBlk_inj σ3 (blkMask_inj h)).symm
    have hpop43 : pop13 (blkMask B4' &&& n45StarB3Reps.getD o3 0) = 1 := by
      rw [← hB3'_m, ← blkMask_inter, pop13_blkMask, mapBlk_inter, mapBlk_card]
      have hle := hL1_lin B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 B3 (mem_filter.mp (mem_sdiff.mp hB3_in).1).1 h34.symm
      have hge := Finset.Nonempty.card_pos (hL1_K5 B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 B3 (mem_filter.mp (mem_sdiff.mp hB3_in).1).1 (mem_filter.mp (mem_sdiff.mp hB4_in).1).2 (mem_filter.mp (mem_sdiff.mp hB3_in).1).2)
      omega
    have hnot_sym : ¬ (o3 = 1 ∧ (blkMask B4' &&& 1) ≠ 0) := by
      rintro ⟨ho1, hb41⟩
      rw [hbit0_pres] at hb41
      have hs4 : sidx B4 = 0 := if_pos (bne_iff_ne.mpr hb41)
      have hs3 : sidx B3 = 1 := by dsimp only [sidx]; exact ho3_eq.symm.trans ho1
      omega
    rw [if_neg (by simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, not_or, not_not]; exact ⟨hne43, hpop43⟩)] at h1
    rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]; exact hnot_sym)] at h1
    simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨m4', cid, p4⟩, hmem, hm4'⟩ := h1
    exact ⟨cid, p4, hm4' ▸ hmem⟩
  obtain ⟨cid, p4, hp4_mem⟩ := hB4_found
  have hp4_ok_all := List.all_eq_true.mp checkN45StarB4Table_ok o3 (List.mem_range.mpr ho3_lt)
  have hp4_ok := List.all_eq_true.mp hp4_ok_all (blkMask B4', cid, p4) hp4_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hp4_ok
  obtain ⟨⟨hp4_perm, hcid_lt⟩, hp4_maps⟩ := hp4_ok
  let σ4 : Equiv.Perm (Fin 13) := permOfList p4 hp4_perm
  let σfin : Equiv.Perm (Fin 13) := σ4 * σ13
  refine ⟨σfin, cid, hcid_lt, fun m => ?_⟩
  have hsub_tgt : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask) ⊆ (n45TargetMasks cid).toFinset := by
    intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
    rw [mapBlk_mul_eq σ4 σ13 a, blkMask_mapBlk_permOfList, List.mem_toFinset]
    apply hp4_maps
    exact List.mem_toFinset.mp (hL4_all ▸ mem_image.mpr ⟨mapBlk σ13 a,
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

set_option maxHeartbeats 400000 in
lemma n45_classify_k5_deg2 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hK5 : ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty)
    (hd2 : ∀ v : Fin 13, (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin 13),
      ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ n45TargetMasks 16 := by
  let L4 := L.filter fun b => b.card = 4
  have eB : Fin 5 ≃ L4 := (L4.equivFinOfCardEq hn4).symm
  let B : Fin 5 → Block13 := fun i => (eB i).1
  have hB_mem : ∀ i : Fin 5, B i ∈ L4 := fun i => (eB i).2
  have hB_L : ∀ i : Fin 5, B i ∈ L := fun i => (mem_filter.mp (hB_mem i)).1
  have hB_c4 : ∀ i : Fin 5, (B i).card = 4 := fun i => (mem_filter.mp (hB_mem i)).2
  have hB_inj : Function.Injective B := fun i j hij => eB.injective (Subtype.ext hij)
  have hB_inter : ∀ i j : Fin 5, i ≠ j → (B i ∩ B j).Nonempty := fun i j _ =>
    hK5 (B i) (hB_L i) (B j) (hB_L j) (hB_c4 i) (hB_c4 j)
  let v01 : Fin 13 := (hB_inter 0 1 (by decide)).choose
  let v02 : Fin 13 := (hB_inter 0 2 (by decide)).choose
  let v03 : Fin 13 := (hB_inter 0 3 (by decide)).choose
  let v04 : Fin 13 := (hB_inter 0 4 (by decide)).choose
  let v12 : Fin 13 := (hB_inter 1 2 (by decide)).choose
  let v13 : Fin 13 := (hB_inter 1 3 (by decide)).choose
  let v14 : Fin 13 := (hB_inter 1 4 (by decide)).choose
  let v23 : Fin 13 := (hB_inter 2 3 (by decide)).choose
  let v24 : Fin 13 := (hB_inter 2 4 (by decide)).choose
  let v34 : Fin 13 := (hB_inter 3 4 (by decide)).choose
  have hno3v : ∀ (x : Fin 13) (i j k : Fin 5), i ≠ j → i ≠ k → j ≠ k →
      x ∈ B i → x ∈ B j → x ∈ B k → False := by
    intro x i j k hij hik hjk hi hj hk
    have hsub : ({B i, B j, B k} : Finset Block13) ⊆ L.filter (fun b => b.card = 4 ∧ x ∈ b) := by
      intro b hb; simp only [mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨hB_L i, hB_c4 i, hi⟩
      · exact mem_filter.mpr ⟨hB_L j, hB_c4 j, hj⟩
      · exact mem_filter.mpr ⟨hB_L k, hB_c4 k, hk⟩
    have hc3 : ({B i, B j, B k} : Finset Block13).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair]
      · exact fun h => hjk (hB_inj h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => hij (hB_inj h), fun h => hik (hB_inj h)⟩
    have := le_trans (le_of_eq hc3.symm) (le_trans (Finset.card_le_card hsub) (hd2 x))
    omega
  let pairOf : Fin 10 → Fin 5 × Fin 5 := fun k =>
    match k.1 with
    | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
    | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
    | 7 => (2, 3) | 8 => (2, 4) | _ => (3, 4)
  let pts : Fin 10 → Fin 13 := fun k =>
    match k.1 with
    | 0 => v01 | 1 => v02 | 2 => v03 | 3 => v04
    | 4 => v12 | 5 => v13 | 6 => v14
    | 7 => v23 | 8 => v24 | _ => v34
  have hpts_mem : ∀ k : Fin 10, pts k ∈ B (pairOf k).1 ∧ pts k ∈ B (pairOf k).2 := by
    intro k; fin_cases k
    · exact mem_inter.mp (hB_inter 0 1 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 0 2 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 0 3 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 0 4 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 1 2 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 1 3 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 1 4 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 2 3 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 2 4 (by decide)).choose_spec
    · exact mem_inter.mp (hB_inter 3 4 (by decide)).choose_spec
  have hpts_inj : Function.Injective pts := by
    intro k1 k2 heq
    by_contra hne
    have hlt : ∀ k : Fin 10, (pairOf k).1 < (pairOf k).2 := by intro k; fin_cases k <;> decide
    have hpne : pairOf k1 ≠ pairOf k2 := by
      intro hp; revert hne hp; fin_cases k1 <;> fin_cases k2 <;> decide
    have h1 := hpts_mem k1; have h2 := hpts_mem k2; rw [heq] at h1
    have hex3 : ∃ a b c : Fin 5, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        (a = (pairOf k1).1 ∨ a = (pairOf k1).2 ∨ a = (pairOf k2).1 ∨ a = (pairOf k2).2) ∧
        (b = (pairOf k1).1 ∨ b = (pairOf k1).2 ∨ b = (pairOf k2).1 ∨ b = (pairOf k2).2) ∧
        (c = (pairOf k1).1 ∨ c = (pairOf k1).2 ∨ c = (pairOf k2).1 ∨ c = (pairOf k2).2) := by
      have h1lt := hlt k1; have h2lt := hlt k2
      by_cases ha : (pairOf k2).1 ≠ (pairOf k1).1 ∧ (pairOf k2).1 ≠ (pairOf k1).2
      · exact ⟨(pairOf k1).1, (pairOf k1).2, (pairOf k2).1, ne_of_lt h1lt, ha.1.symm, ha.2.symm,
          Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl))⟩
      · have hb : (pairOf k2).2 ≠ (pairOf k1).1 ∧ (pairOf k2).2 ≠ (pairOf k1).2 := by
          rcases not_and_or.mp ha with h | h <;> rw [not_not] at h
          · constructor
            · intro h'; rw [h, h'] at h2lt; exact lt_irrefl _ h2lt
            · intro h'; exact hpne (Prod.ext h.symm h'.symm)
          · constructor
            · intro h'; exact absurd (lt_trans h1lt (h ▸ h2lt)) (by rw [h']; exact lt_irrefl _)
            · intro h'; rw [h, h'] at h2lt; exact lt_irrefl _ h2lt
        exact ⟨(pairOf k1).1, (pairOf k1).2, (pairOf k2).2, ne_of_lt h1lt, hb.1.symm, hb.2.symm,
          Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inr rfl))⟩
    obtain ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ := hex3
    have hmem_of : ∀ i : Fin 5, (i = (pairOf k1).1 ∨ i = (pairOf k1).2 ∨ i = (pairOf k2).1 ∨ i = (pairOf k2).2) → pts k2 ∈ B i := by
      rintro i (rfl | rfl | rfl | rfl); exact h1.1; exact h1.2; exact h2.1; exact h2.2
    exact hno3v (pts k2) a b c hab hac hbc (hmem_of a ha) (hmem_of b hb) (hmem_of c hc)
  let S10 : Block13 := Finset.univ.image pts
  have hcS10 : S10.card = 10 := by rw [Finset.card_image_of_injective _ hpts_inj, Finset.card_univ, Fintype.card_fin]
  let R3 : Block13 := Finset.univ \ S10
  have hcR3 : R3.card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hcS10]
  obtain ⟨u0, u1, u2, hu01, hu02, hu12, hR3_eq⟩ := Finset.card_eq_three.mp hcR3
  have hu_not : ∀ w ∈ ({u0, u1, u2} : Block13), ∀ k : Fin 10, w ≠ pts k := by
    intro w hw k hwk; have : w ∈ R3 := hR3_eq ▸ hw
    exact (mem_sdiff.mp this).2 (hwk ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩)
  let g : Fin 13 → Fin 13 := fun i =>
    if h : i.1 < 10 then pts ⟨i.1, h⟩
    else if i.1 = 10 then u0 else if i.1 = 11 then u1 else u2
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 < 10 <;> by_cases hj : j.1 < 10
    · simp only [g, dif_pos hi, dif_pos hj] at hij
      exact Fin.ext (congrArg (fun x : Fin 10 => x.1) (hpts_inj hij))
    · exfalso; simp only [g, dif_pos hi, dif_neg hj] at hij
      split_ifs at hij with h10 h11
      · exact hu_not u0 (by simp) ⟨i.1, hi⟩ hij.symm
      · exact hu_not u1 (by simp) ⟨i.1, hi⟩ hij.symm
      · exact hu_not u2 (by simp) ⟨i.1, hi⟩ hij.symm
    · exfalso; simp only [g, dif_neg hi, dif_pos hj] at hij
      split_ifs at hij with h10 h11
      · exact hu_not u0 (by simp) ⟨j.1, hj⟩ hij
      · exact hu_not u1 (by simp) ⟨j.1, hj⟩ hij
      · exact hu_not u2 (by simp) ⟨j.1, hj⟩ hij
    · simp only [g, dif_neg hi, dif_neg hj] at hij
      have hi' : i.1 = 10 ∨ i.1 = 11 ∨ i.1 = 12 := by omega
      have hj' : j.1 = 10 ∨ j.1 = 11 ∨ j.1 = 12 := by omega
      rcases hi' with h1 | h1 | h1 <;> rcases hj' with h2 | h2 | h2 <;> simp [h1, h2] at hij
      · exact Fin.ext (by omega)
      · exact absurd hij hu01
      · exact absurd hij hu02
      · exact absurd hij.symm hu01
      · exact Fin.ext (by omega)
      · exact absurd hij hu12
      · exact absurd hij.symm hu02
      · exact absurd hij.symm hu12
      · exact Fin.ext (by omega)
  let τ : Equiv.Perm (Fin 13) := Equiv.ofBijective g ⟨hg_inj, Finite.injective_iff_surjective.mp hg_inj⟩
  let σ : Equiv.Perm (Fin 13) := τ.symm
  have hσg : ∀ i : Fin 13, σ (g i) = i := fun i => τ.symm_apply_apply i
  have hσp : ∀ k : Fin 10, σ (pts k) = ⟨k.1, by omega⟩ := by
    intro k; have := hσg ⟨k.1, by omega⟩; simpa [g, k.2] using this
  have hB_eq : ∀ (i : Fin 5) (t0 t1 t2 t3 : Fin 13) (k0 k1 k2 k3 : Fin 10),
      ({t0, t1, t2, t3} : Block13).card = 4 →
      t0.1 = k0.1 → t1.1 = k1.1 → t2.1 = k2.1 → t3.1 = k3.1 →
      pts k0 ∈ B i → pts k1 ∈ B i → pts k2 ∈ B i → pts k3 ∈ B i →
      mapBlk σ (B i) = {t0, t1, t2, t3} := by
    intro i t0 t1 t2 t3 k0 k1 k2 k3 hcT ht0 ht1 ht2 ht3 h0 h1 h2 h3
    refine (Finset.eq_of_subset_of_card_le ?_ (by rw [mapBlk_card, hB_c4 i, hcT])).symm
    intro w hw; simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact mem_map.mpr ⟨pts k0, h0, (hσp k0).trans (Fin.ext ht0.symm)⟩
    · exact mem_map.mpr ⟨pts k1, h1, (hσp k1).trans (Fin.ext ht1.symm)⟩
    · exact mem_map.mpr ⟨pts k2, h2, (hσp k2).trans (Fin.ext ht2.symm)⟩
    · exact mem_map.mpr ⟨pts k3, h3, (hσp k3).trans (Fin.ext ht3.symm)⟩
  have hm0 : blkMask (mapBlk σ (B 0)) = 0x00f := by
    rw [hB_eq 0 0 1 2 3 0 1 2 3 (by decide) rfl rfl rfl rfl (hpts_mem 0).1 (hpts_mem 1).1 (hpts_mem 2).1 (hpts_mem 3).1]; decide
  have hm1 : blkMask (mapBlk σ (B 1)) = 0x071 := by
    rw [hB_eq 1 0 4 5 6 0 4 5 6 (by decide) rfl rfl rfl rfl (hpts_mem 0).2 (hpts_mem 4).1 (hpts_mem 5).1 (hpts_mem 6).1]; decide
  have hm2 : blkMask (mapBlk σ (B 2)) = 0x192 := by
    rw [hB_eq 2 1 4 7 8 1 4 7 8 (by decide) rfl rfl rfl rfl (hpts_mem 1).2 (hpts_mem 4).2 (hpts_mem 7).1 (hpts_mem 8).1]; decide
  have hm3 : blkMask (mapBlk σ (B 3)) = 0x2a4 := by
    rw [hB_eq 3 2 5 7 9 2 5 7 9 (by decide) rfl rfl rfl rfl (hpts_mem 2).2 (hpts_mem 5).2 (hpts_mem 7).2 (hpts_mem 9).1]; decide
  have hm4 : blkMask (mapBlk σ (B 4)) = 0x348 := by
    rw [hB_eq 4 3 6 8 9 3 6 8 9 (by decide) rfl rfl rfl rfl (hpts_mem 3).2 (hpts_mem 6).2 (hpts_mem 8).2 (hpts_mem 9).2]; decide
  refine ⟨σ, fun m => ?_⟩
  have hsub : (((mapFam σ L).filter fun b => b.card = 4).image blkMask) ⊆ (n45TargetMasks 16).toFinset := by
    intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
    have ha4 : a ∈ L4 := mem_filter.mpr ⟨ha, by simpa [mapBlk_card] using hbc4⟩
    obtain ⟨idx, ha_eq⟩ : ∃ idx : Fin 5, a = B idx :=
      ⟨eB.symm ⟨a, ha4⟩, congrArg Subtype.val (eB.apply_symm_apply ⟨a, ha4⟩).symm⟩
    rw [ha_eq, List.mem_toFinset]
    fin_cases idx
    · change blkMask (mapBlk σ (B 0)) ∈ _; rw [hm0]; decide
    · change blkMask (mapBlk σ (B 1)) ∈ _; rw [hm1]; decide
    · change blkMask (mapBlk σ (B 2)) ∈ _; rw [hm2]; decide
    · change blkMask (mapBlk σ (B 3)) ∈ _; rw [hm3]; decide
    · change blkMask (mapBlk σ (B 4)) ∈ _; rw [hm4]; decide
  have hcard_l : (((mapFam σ L).filter fun b => b.card = 4).image blkMask).card = 5 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h),
        mapFam_filter_card σ L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ), hn4]
  have hcard_r : (n45TargetMasks 16).toFinset.card = 5 := by decide
  have heq_sets := Finset.eq_of_subset_of_card_le hsub (by omega)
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

lemma K5_of_D4_eq_zero {L : Finset Block13}
    (hd : (((L.filter fun b => b.card = 4).offDiag).filter fun p => Disjoint p.1 p.2).card = 0) :
    ∀ a ∈ L, ∀ b ∈ L, a.card = 4 → b.card = 4 → (a ∩ b).Nonempty := by
  intro a ha b hb ca cb
  by_cases hab : a = b
  · subst hab; rw [Finset.inter_self]; exact Finset.card_pos.mp (by omega)
  · by_contra hne; rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hmem : (a, b) ∈ ((L.filter fun b => b.card = 4).offDiag).filter (fun p => Disjoint p.1 p.2) :=
      mem_filter.mpr ⟨mem_offDiag.mpr ⟨mem_filter.mpr ⟨ha, ca⟩, mem_filter.mpr ⟨hb, cb⟩, hab⟩,
        Finset.disjoint_iff_inter_eq_empty.mpr hne⟩
    have := Finset.card_pos.mpr ⟨(a, b), hmem⟩; omega

end E19N45Classify

section

open Finset E19CertN45 E19K6Bridge E19RootBridgeN45 E19N45Classify
open scoped Classical

private def l4_13a : List Nat := [0xf,0x71,0x381,0x492,0x922]
private def cands_13a : List Nat := [0xc01,0x1401,0x1801,0x242,0x1042,0x1202,0x114,0x214,0x814,0x1014,0xa4,0x224,0x424,0x1024,0xc4,0x144,0x244,0x444,0x844,0x1044,0x884,0x1084,0x504,0x1104,0x604,0xa04,0x1204,0xc04,0x1404,0x1804,0x118,0x218,0x818,0x1018,0xa8,0x228,0x428,0x1028,0xc8,0x148,0x248,0x448,0x848,0x1048,0x888,0x1088,0x508,0x1108,0x608,0xa08,0x1208,0xc08,0x1408,0x1808,0x1110,0xa10,0x1210,0x1810,0x10a0,0x620,0x1220,0x1420,0x8c0,0x10c0,0x540,0x1140,0x640,0xa40,0x1240,0xc40,0x1440,0x1840,0x1880,0x1500,0xe00,0x1600,0x1a00,0x1c00]
private def compat_13a (i : Nat) : Nat := (if i < 39 then (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1bdffff7fffff7fffff8 else 0x15bfdfefffffeffffff8) else (if i < 3 then 0xe7ffddfffffdffffff8 else 0x3fe3fffffefffffeffc7)) else (if i < 6 then (if i < 5 then 0x3f2d7ffff7fffff7ffc7 else 0x27efeefbfffffbffffc7) else (if i < 7 then 0x3fffffbfffffbf3f7c3f else (if i < 8 then 0x3ffffe7fffff78fef43f else 0x3ffffd7ffffed5ebfc3f)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3ffffcbffffdcb57dc3f else 0x3ffffbfffffbffcf83ff) else (if i < 12 then 0x3fffe7fffff7f8fec37f else (if i < 13 then 0x3fffd7ffffefe6bdc3ff else 0x3fffcbffffdfcb57c1ff))) else (if i < 16 then (if i < 15 then 0x3fff3fffffbfffc03bff else 0x3ffcffffff7fff303fbf) else (if i < 17 then 0x3fe3fffffefff8f03777 else (if i < 18 then 0x3f9afffffdffe6b02fff else 0x3f57bffffbffd5e03eff))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then 0x3f2d7ffff7ffcb501def else 0x3effbfffefffd5cbbaff) else (if i < 22 then 0x3eff7bffdfffcb4799ff else (if i < 23 then 0x3dfeffffbfffe63d6fbf else 0x3dfdffbf7fffcb175dbf))) else (if i < 26 then (if i < 25 then 0x33fbf7feffffe0bce77f else 0x2bf7ff7dffffd0eaf67f) else (if i < 27 then 0x27efeefbffffc856d55f else (if i < 28 then 0x1bdffff7ffffc4a9eefe else 0x15bfdfefffffc215cdfd)))) else (if i < 34 then (if i < 31 then (if i < 30 then 0xe7ffddfffffc143dcfb else 0x3fffffbf3f7c3fffffbf) else (if i < 32 then 0x3ffffe78fef43fffff7f else (if i < 33 then 0x3ffffd55ebfc3ffffeff else 0x3ffffc8b57dc3ffffdff))) else (if i < 36 then (if i < 35 then 0x3ffffbffcf83fffffbff else 0x3fffe7f8fec37ffff7ff) else (if i < 37 then 0x3fffd7e6bdc3ffffefff else (if i < 38 then 0x3fffcbcb57c1ffffdfff else 0x3fff3fffc03bffffbfff)))))) else (if i < 58 then (if i < 48 then (if i < 43 then (if i < 41 then (if i < 40 then 0x3ffcffff303fbfff7fff else 0x3fe3fff8f0377ffefff7) else (if i < 42 then 0x3f9affe6b02ffffdffff else 0x3f57bfd5e03efffbffff)) else (if i < 45 then (if i < 44 then 0x3f2d7fcb501dfff7ffef else 0x3effbfd5cbbaffefffff) else (if i < 46 then 0x3eff7bcb4799ffdfffff else (if i < 47 then 0x3dfeffe63d6fbfbfffff else 0x3dfdff8b175dbf7fffff)))) else (if i < 53 then (if i < 50 then (if i < 49 then 0x33fbf7e0bce77effffff else 0x2bf7ff50eaf67dffffff) else (if i < 51 then 0x27efeec856d57bffffdf else (if i < 52 then 0x1bdfffc4a9eef7fffffe else 0x15bfdfc215cdeffffffd))) else (if i < 55 then (if i < 54 then 0xe7ffdc143dcdffffffb else 0x3dfdfcbf7ffdbf7ffdbf) else (if i < 56 then 0x2bf7fc7dfffe7dfffe7f else (if i < 57 then 0x27efec3bfffd7bfffd5f else 0xe7ffc1ffffcdffffcfb))))) else (if i < 68 then (if i < 63 then (if i < 60 then (if i < 59 then 0x3eff4bffdfdbffdfdbff else 0x33fbc7feffe7feffe7ff) else (if i < 61 then 0x27efc2fbffd7fbffd7df else (if i < 62 then 0x15bfc3efffcfefffcffd else 0x3e573fffebbfffebbfff))) else (if i < 65 then (if i < 64 then 0x3e2d3bffd7bfffd7bfef else 0x3d98ffffbd7fffbd7fff) else (if i < 66 then 0x3d2c7fbf777fff777fef else (if i < 67 then 0x3382f7fefcfffefcfff7 else 0x2b43bf7dfafffdfafff7)))) else (if i < 73 then (if i < 70 then (if i < 69 then 0x27216efbf6fffbf6ffc7 else 0x1b12bff7f9fff7f9fffe) else (if i < 71 then 0x15085feff5ffeff5ffed else (if i < 72 then 0xe053ddff3ffdff3ffeb else 0xe7f39dfcfffdfcffffb))) else (if i < 75 then (if i < 74 then 0x15bcdfaf3fffef3ffffd else 0x3d3f774fffff4fffffe) else (if i < 76 then 0x1abc6eaffffeaffffdd else (if i < 77 then 0x267ec59ffffd9ffffdb else 0x1fddc7ffffc7fffff8)))))))
private def modes_13a : List (List Nat) := [[0,1,2,3,4]]
private def badCols_13a : List (List Nat) := [[0x3fffffffffffff,0xffffc00fffc00fffdf,0x1f1fddc7f1ccc7f1ccef,0x2f65efd97257d97257fb,0x37ab7eead4bd6ad4bd7d,0x0,0x0]]
private def auts_13a : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[0,1,2,3,5,4,6,8,7,9,11,10,12],[0,1,3,2,5,4,6,8,7,9,11,10,12],[0,1,2,3,7,8,9,4,5,6,10,11,12],[0,1,3,2,7,8,9,4,5,6,10,11,12],[0,1,2,3,8,7,9,5,4,6,11,10,12],[0,1,3,2,8,7,9,5,4,6,11,10,12],[1,0,2,3,4,7,10,5,8,11,6,9,12],[1,0,3,2,4,7,10,5,8,11,6,9,12]]
private def chkMode_13a (m U b0 b1 b2 : Nat) : Bool := checkColByMode 0x7 0x38 0x3fffffc0 0x3fffffc0000000 0x3c00003c00003c0 0x3c00003c00003c00 0xffc0000fc0000fc018 0x100c400304400304400 0x2030040c08040c08040 0x1c1c19870108870108a8 0x2e652819421019421003 0x35a842aa14012a140105 0x3bd2b774a82234a82236 badCols_13a m U b0 b1 b2
private def c13a_0 : Cert := .s 0 0x28026400888100031 0x202026140100010200 0x2a000384988010011 [(34,.dc 0x2567e5bf6558f458ff21014),(74,.s 0 0x20544000110224 0x1806020000980010004 0x18040043c4880000200 [(4,.c 0 0x1000020700000110414 0x6004040980010004 0x4004404880100610),(10,.ds 0x7d857 [(72,.dc 0x6595e54d351584d),(35,.c 0 0x800020480800000424 0x806000144900000204 0x4020384000010600)])]),(55,.s 0 0x1006020504000110004 0x200020040008010235 0x6004384008000031 [(71,.c 0 0x800004400800100421 0x800000104808000200 0x4304000010621),(35,.ds 0x11f [(5,.ds 0x2a [(72,.dc 0x247),(10,.dc 0x7a51c21456)]),(10,.c 0 0x1020020300808010015 0x200080440000010604 0x28080484808000411)]),(10,.ds 0x57 [(27,.s 0 0xa4400008010424 0x20020140000010214 0x28080784000000410 [(72,.dc 0x247)])])]),(2,.s 0 0x20002500100110034 0x200004040888010204 0x28006384988000010 [(10,.ds 0x56 [(44,.c 0 0x200004400880000424 0x2000180808010014 0x202004100080010600)])]),(10,.ds 0x7e456 [(35,.s 0 0x1820020700800000430 0xa280000c4808000201 0x8000484008010431 [(32,.c 0 0x1828000684808000001 0xa20000000900000630 0x8000284108010431)]),(27,.s 0 0x200260c0188000430 0x18080204c0000000200 0x1828002600180010410 [(44,.dc 0x23e83d955d96257cfd37c84),(38,.dc 0x2418e5eb65d724d4df2104d)])])]
private def c13a_1 : Cert := .s 0 0x1002024980140110000 0x400002cac4408000201 0x400a0012045c8010001 [(49,.s 0 0x4408110225 0x2002000000010414 0x8002284400000611 [(71,.ds 0x8fd8c5f93545cf62184d [(45,.dc 0x5b8f7)]),(62,.c 0 0x2a00048010005 0x10002080400000430 0x10000000440010625),(47,.dc 0x7fd7c4d45613416),(30,.ds 0x1ee6313545cf62184b05c07 [(4,.dc 0x7ad6a458f729c4d05806)])]),(71,.ds 0x8f1954702a [(47,.ds 0x5e966 [(10,.ds 0x948da15c2f [(38,.dc 0x135)]),(5,.ds 0x2f [(74,.dc 0x252)])]),(10,.ds 0x949ef5a96741cda21c560b806 [(38,.ds 0x8fdeb669874d51f40cff2104d [(50,.dc 0x192)])])]),(62,.s 0 0x10028000c08010224 0x4000020880040010415 0x4010005800cc0000601 [(32,.c 0 0x4000000a00408010435 0x6001000900010204 0x4005080c00000631),(45,.c 0 0x4000009000848000035 0x10080000880000604 0x100802000c8010431),(55,.ds 0x1bf [(0,.s 0 0x21800400010431 0x6020800040010200 0x6004080440000431 [(35,.dc 0x11e)]),(30,.ds 0x2017d9ee6e5173d84b0bc27 [(35,.dc 0x11f),(43,.dc 0x15d)])])]),(35,.ds 0x17f5753547014 [(53,.c 0 0x4000000000048110431 0x10020000800010200 0x4018000004840000611),(4,.ds 0x5b427 [(47,.c 0 0x4000008800808100415 0x1002000140900010004 0x5000008104000010611),(10,.c 0 0x4000008000848000415 0x1002000340900010004 0x1000000304040010611)]),(10,.s 0 0x4000000800848000425 0x2008140900010204 0xa000384140010421 [(72,.dc 0x95a477ad9a5f95e40cf71342a)]),(5,.ds 0x2a [(72,.c 0 0x8800848010021 0x40020800c4900000000 0x4000080884040010201)])]),(2,.s 0 0x4900408110034 0x4002009040100010204 0x4008009384400000230 [(31,.c 0 0x4000000a00088110414 0x10008140400010224 0x18000184480100430),(30,.ds 0x3d856 [(44,.dc 0x95a077a58559d5b0a823),(34,.dc 0x25681de966d8245cde12c2f)]),(10,.c 0 0x4000005a00008010414 0x10008140100010224 0x4018001184100000430)]),(4,.s 0 0x5000020b04408110001 0x1002c800180010410 0x4010005204488000601 [(42,.c 0 0x48000c8110411 0x4002080240400010000 0x40000812004c0000611),(30,.s 0 0x1002024100040110000 0x400002c204408000011 0x4002001204440010201 [(10,.c 0 0x4000005000040010401 0x1010028300008010010 0x5010020304040000601)])]),(5,.ds 0x2a [(72,.s 0 0x88000c8010421 0x40020808c4100010000 0x40000810840c0000601 [(34,.dc 0x25691db9571163f4f721c4e)]),(10,.dc 0x7fdeb6695f40cfe2105613406)]),(10,.ds 0x2067fde96f9955a95f21056 [(30,.s 0 0x5000025080040000401 0x202c1c0000010200 0x400a000304040010401 [(27,.s 0 0x24200048010400 0xa0a00c4000010000 0x8081084040000600 [(44,.dc 0x167)])])])]
private def c13a_2 : Cert := .s 0 0x4020022b8c408400001 0x2220088e8140010200 0x40020052045c8010001 [(76,.s 0 0x10000000c08048410400 0x220009860880110210 0x1002800168c8c0100410 [(44,.ds 0x1ff6156257cfd37c07 [(64,.ds 0x1eb3fc4d [(43,.dc 0x2617bd6756d1c3f8da21c06)]),(35,.dc 0x15d)]),(64,.ds 0x81916 [(32,.dc 0x986017ddeb5e9032884f09806),(30,.ds 0x1823dcdf28807 [(35,.ds 0x261805ee57d1c3d8da21857 [(62,.dc 0x1f7)])]),(0,.dc 0x18228807)]),(32,.s 0 0x10028000400808410011 0x2000888100110400 0x280008ac808100611 [(45,.s 0 0x10000000628000410400 0x22000000908010011 0x10020001428808000611 [(20,.c 0 0x10020001408800100011 0x10200000028100400200 0x20000200900410011)]),(34,.ds 0x61516 [(63,.dc 0x8b9f9)]),(48,.ds 0x185 [(38,.dc 0x83d7c4d827)])]),(34,.c 0 0x28001c880c8100011 0x102200088e8400400200 0x100080000004c8410011),(0,.dc 0x9897e5c806)]),(46,c13a_0),(64,c13a_1),(35,.ds 0x8397e5a95d4f93547014 [(4,.s 0 0x1004020300800510004 0x4200028800148010015 0x5204000824848100201 [(42,.c 0 0x4000000800048110415 0x1000000040800410204 0x5000000200840400411),(39,.ds 0x13f [(69,.dc 0x90a2e29c57),(10,.c 0 0x5000020308808400005 0x88000900000614 0x4000080008108010411)]),(10,.ds 0x57 [(27,.dc 0x2427c5be6a91c418db21c56)])]),(20,.ds 0x2518f0a6 [(0,.s 0 0x820000800840110021 0x820020060900400200 0x8020ac4140410001 [(39,.dc 0x8fdff6ad6e4f11f40c4d)]),(5,.ds 0x5b42a [(53,.dc 0x95e0c7fde94dcf62142e)])]),(55,.s 0 0x180002030c808400025 0xa200888e0800000604 0x2008088c008010421 [(63,.dc 0x7f5b96bd7e59cf6368871582a),(30,.ds 0xf6 [(38,.dc 0x20c6e53737c560bc16)])]),(5,.ds 0x5b42a [(53,.dc 0x95e0c7fde94dcf637c851582e),(10,.ds 0x56 [(27,.ds 0xda [(44,.dc 0x167)])])]),(10,.ds 0x56 [(27,.dc 0x831ab5e96756d4d3d8da13416)])]),(2,.s 0 0x4808048510424 0x22000a160100010214 0x2800ab8c140100410 [(31,.s 0 0x4020000a88008110404 0x200008164400410224 0x2800018c480500420 [(4,.dc 0x4f0fe21426)]),(48,.ds 0x839865fd624fcf737c26 [(62,.ds 0 [(32,.dc 0x20f6156a57d1640cda1342e),(34,.c 0 0x808048410024 0x20080080400010014 0x20081808440000200),(55,.c 0 0x208048410424 0x20080880000010014 0x20081808040000620)]),(34,.ds 0x6093c458de2d8a221c2e [(65,.dc 0x825ee61517418f6368b72102a),(47,.dc 0x22f7e5eb6157a40cda2104d)]),(32,.ds 0x8a5fe7ad6a57d03368a715c4d [(5,.dc 0x1ff6157e5bd5e4f93729856)])]),(74,.ds 0x256 [(34,.ds 0x117 [(32,.c 0 0x4000400510034 0x4022000888100010004 0x40200008a8400400210),(20,.dc 0x831fe5f15c4f0b72888509817)]),(20,.c 0 0x4200040510034 0x20008c8100010004 0x8ac040100230)]),(55,.ds 0x66d17 [(62,.dc 0x1bf)]),(34,.ds 0x66d17 [(32,.dc 0x831ff5f15c4f1162d8a221416),(49,.dc 0x8318a5f15c4f0de21c2e09817)])]),(55,.s 0 0x806024180008500020 0xa000288e8040000601 0x6000b08040110401 [(38,.s 0 0x820025800008410430 0x1200028800040110200 0x1820001004040100410 [(0,.dc 0x8fe097ad823d8b72884d0b806)]),(72,.c 0 0x20000888408400431 0x12200088e8040010200 0x1000005000440010431),(4,.s 0 0x24348400410000 0x200008848048000411 0x200001b20440010601 [(20,.c 0 0x25808040110001 0x200028860400410210 0x208440400011),(62,.c 0 0x24a08048410401 0xa8800400010010 0x81028440000601)]),(34,.s 0 0x820024880400010001 0xa200080e8048100220 0x8001008448110021 [(62,.c 0 0x20004888048410021 0x200a8888400000000 0x81020440010201),(22,.ds 0xb2 [(47,.dc 0x8fdff2dca22102e)])]),(48,.ds 0x8fa0e7f5e961962574df21056 [(62,.c 0 0xa08048410421 0x6020880000010000 0x6001008040000621),(20,.c 0 0x820020a80040410001 0xa200000c8000100220 0x8001808040110021)])]),(4,.ds 0x26 [(38,.s 0 0x5200020800048110001 0x2f800180010410 0x42000070040c8000601 [(22,.dc 0x1822dc56)]),(45,.ds 0x16a36856 [(49,.dc 0x1e963d6d3d8b728885),(20,.dc 0x7a5825b4ff3d8b728885)]),(20,.s 0 0x268000c0510000 0x4200028800500010011 0x42000010204c0100201 [(42,.dc 0x2565e9533f4b72884b09806),(39,.c 0 0x4200005008400100201 0x2a008180400010 0x4200002000480410211)]),(10,.dc 0x2427a58f5f93e3d88415c27)]),(20,.ds 0x2882a [(53,.dc 0x2096b13f29c84),(49,.dc 0x2095b55d4fca72102e),(22,.ds 0xb6 [(74,.ds 0x251 [(71,.ds 0x8fdeb6494d40cff2104d [(39,.dc 0x2578f9e92144b)])]),(0,.s 0 0x4888040110021 0x2000acc500400000 0x1224440410201 [(31,.dc 0x5b935458ff)])])]),(5,.ds 0x2a [(53,.ds 0x95e0f7b9ac4f9173688415c07 [(30,.ds 0xf6 [(38,.dc 0x2568b9e96ad874d45613406)])]),(49,.s 0 0x22002000048410020 0x2200028a8000000601 0xa000a8c040010401 [(34,.c 0 0x220002888048400021 0x22000888400010000 0x200000020448010221)]),(10,.ds 0x20e5b55d4f9353fcda21056 [(44,.c 0 0x2000001000c0410421 0x4002000888008010000 0x42000018a80c8000601),(48,.ds 0x23e6195c4f087 [(0,.c 0 0x1000000a08040410421 0x6001840100010200 0x400108c040000621)])])]),(10,.s 0 0x4020024a88008410401 0x20202a960100010200 0x40220031c8180000401 [(38,.c 0 0x2000248000c8410401 0x402202b800100010000 0x422000b0040c0000601),(30,.c 0 0x5828020380048400001 0xa2000f0e0000000600 0x4008007000048010401)])]
private def c13a_3 : Cert := .ds 0x9923c8adee6090b3b0db21814 [(72,.s 0 0x5020009400000010411 0x200002000a08c10040 0x402000a004800c00451 [(64,.s 0 0x4002003000000810140 0x8000208010431 0x2008004000000571 [(55,.c 0 0x1000001004800800061 0x10008000808800410 0x10000004200010461),(35,.dc 0x7ad9a4d91c434da2f88510c06)]),(8,.c 0 0x522000b400800800401 0x20002004800c00130 0x4200008004200410421),(5,.c 0 0x1020002404800c00061 0x422000b000a08800400 0x4000009004000010461)]),(8,.s 0 0x1002000b404800e00004 0x22002000800800531 0x10000000004200410435 [(74,.dc 0x94a3c819e95d9372e8b715823),(71,.dc 0x23c67d8f61cbe2c8af0a806)]),(22,.s 0 0x1402000a000000410434 0x200001000a20310004 0x402000b004820300410 [(71,.c 0 0x400000b000800300401 0x800002004800400020 0x4000008004200410421),(0,.c 0 0x20003000820300401 0x10020002004800400030 0x10000000004200410421)]),(0,.c 0 0x20003404820b00041 0x10830002000800800430 0x10010000004200010461),(6,.s 0 0x800001400820310054 0x422000a000208010404 0x482000b004800000450 [(76,.c 0 0x10022000004800000040 0x20009400808300410 0x2001404200310440),(64,.c 0 0x480000b004820000064 0x810000000828300414 0x10000004200310460),(5,.c 0 0x80200b004820200044 0xa00000400a28100424 0x2000404000110460)]),(35,.ds 0x11c [(76,.dc 0x9860c)])]
private def c13a_4 : Cert := .ds 0x2524d4aa10c27 [(50,.s 0 0x420004c000008c10045 0x2000400140310504 0x4200048404040b00441 [(29,.ds 0xef [(4,.s 0 0x4400020410040 0x4200048000140010411 0x4200044004040400441 [(64,.dc 0x20615837)]),(10,.ds 0x56 [(6,.dc 0x95d9f659723a857)])]),(65,.ds 0 [(57,.ds 0x95e2f7b9cb67cf628807 [(22,.dc 0xa6),(46,.c 0 0x4020000400000310401 0x202000004008010040 0x4022004004000000441)]),(72,.ds 0x247 [(10,.ds 0x56 [(6,.dc 0x37)])])]),(64,.ds 0 [(55,.ds 0 [(72,.ds 0x247 [(4,.dc 0x26),(10,.dc 0x56)]),(71,.ds 0x8fca2 [(21,.dc 0xae)]),(4,.dc 0x2077a59b65cf636cba2a823)]),(71,.ds 0x8fca2 [(21,.dc 0x94a3c7bd9a6553641cdb2a887)]),(4,.ds 0x27 [(21,.dc 0x2526dd9a655373d8df2a826)])]),(55,.ds 0x23b7a423 [(72,.dc 0x2428bd9b655724d8db)]),(4,.ds 0x27 [(21,.ds 0x6c4ae [(6,.dc 0x22f7a5cb669975c8df2a826)])])]),(33,c13a_3),(27,.ds 0xdf [(54,.s 0 0x1000061400808010004 0x8100a2000180210414 0x100c2004988200400 [(76,.c 0 0x1400980200410 0x2040004808000000 0x40004188010410),(5,.ds 0x2a [(48,.c 0 0x100a0000008210424 0x1802021000100010004 0x1810081004000200400),(72,.c 0 0x82400980000420 0x2042004808000000 0xc0004188010400)])]),(65,.ds 0x2428398e5c814 [(6,.ds 0x91a09715bf63cff368af0d82a [(76,.dc 0x266831e9609364710736c85),(57,.dc 0x831ee631874d91c36c85),(46,.ds 0x24283de96390736caa [(5,.dc 0)])]),(10,.ds 0x56 [(35,.dc 0x831aa5d937470f621416)])]),(46,.s 0 0xa0400008010434 0x2022000980a10004 0x182404880a00410 [(6,.ds 0xae0dc27 [(31,.dc 0x7b9774d8fd2bc570d823)])]),(6,.s 0 0x23800808010070 0x120a0800180210400 0x10183004880200450 [(2,.dc 0x1e963d0708c16)]),(10,.ds 0x56 [(72,.c 0 0x3800140810430 0x1010000800888010000 0x10101000049c0000430),(35,.ds 0x47cf6 [(5,.dc 0x6a97a4dd1c2f085)])])]),(54,.s 0 0x5200069400020310405 0x2022000980410114 0x420004a004880400411 [(71,.ds 0x23f [(49,.dc 0x23981d8c2c8af29c8615c2a),(5,.ds 0x2a [(48,.dc 0x8f1372142f),(21,.dc 0x2578f1bf4dd1c3f4b22b486)])]),(5,.s 0 0x10100204008a0710024 0x206b000100010504 0x101004b0048a0300400 [(55,.c 0 0x200068400000410425 0x1002021000820310004 0x1200049004820300401),(0,.c 0 0x1000021400020310421 0x12022000980410100 0x10002004880400421)])]),(65,.s 0 0x10200234008a0310004 0x202128000100010525 0x22010b004880000421 [(57,.ds 0x95cb22bc2a [(30,.ds 0xf7 [(51,.dc 0x831ef66d37470f62b8a621456),(20,.c 0 0x200003000840100021 0x2202004800400000 0x200200004040410021)]),(20,.ds 0x37 [(22,.c 0 0x2000a000800110021 0x22202004800400000 0x209004080410001)]),(6,.ds 0x37 [(10,.ds 0x56 [(35,.dc 0x11f)]),(21,.c 0 0x2000a404800000061 0x22202000800010000 0x2001004080210041)])]),(30,.s 0 0x10200022000040410425 0x1002001000820310104 0x1200101004860300421 [(51,.ds 0x9999a [(22,.ds 0x2dcaa [(29,.dc 0xee),(20,.dc 0xa6)])])]),(6,.ds 0x71437 [(10,.ds 0x56 [(35,.dc 0x262825c715c3605806)])]),(22,.c 0 0x1020012a000000410425 0x10020010009a0310104 0x12001090048a0300421)]),(69,.s 0 0x12000214000e0310404 0x2022000900c10144 0x2000020048c0e00440 [(47,.ds 0x5f027 [(2,.s 0 0x2800800410054 0x2001000180310504 0x3004880700450 [(55,.dc 0x22b7a5825f0aa2882f09c16),(5,.dc 0x18f5f0a20a816)]),(5,.ds 0x2a82e [(31,.c 0 0x1002000804000410140 0x200800020110420 0x2000004080300560)])]),(5,.ds 0x2a82e [(31,.dc 0x8bde972d363f4be2d8570d82f)]),(4,.ds 0x27 [(23,.ds 0x11e2f857 [(30,.ds 0xf7 [(49,.dc 0x18a)])])])]),(0,.s 0 0x21c00060310071 0x1802020800980410100 0x18000000048c0400071 [(49,.ds 0x24263cbf15837 [(71,.c 0 0x2800040c10061 0x12000c00000310500 0x10100404040300461)]),(23,.ds 0x909872fc56 [(71,.dc 0x1824d91c3dcbc21457)]),(10,.ds 0x56 [(6,.ds 0x37 [(31,.c 0 0x11000020804020010061 0x810200c00000010410 0x10200404080000461)])])]),(6,.ds 0x36 [(29,.ds 0x25767d8f615724d8fd3a82e [(35,.c 0 0x4000000c04820000040 0x10108000920000430 0x4010100004000010460)]),(31,.c 0 0x4002020804000010044 0x10028400000110434 0x12000404080300460)]),(22,.ds 0x608b6 [(29,.c 0 0x400000b800140010430 0x8008a0410000 0x1000049c0400430)])]
private def c13a_5 : Cert := .ds 0x9494d4590f3fcdf2d8aa0d807 [(50,.ds 0x19709814 [(44,.c 0 0x800004000048400055 0x802200120000010104 0x2000100040210051),(30,.c 0 0x820004000048410005 0x4820280020400000110 0x4000080000440210015),(62,.dc 0x2517ddef72d92368b22b406),(65,.dc 0x2517bdcb648da2c8ad05806)]),(44,.s 0 0x4000000900248410025 0x822000000880010114 0x4820000820ac8200011 [(6,.ds 0x37 [(31,.c 0 0x14000000800008000075 0x10002200120000010004 0x2000100080210071),(65,.ds 0x20e [(33,.dc 0x825ee5990b2a836)])])]),(5,.s 0 0x208002c8410021 0x802220800d00010104 0x800200020ec0200005 [(49,.dc 0x20c7a5cb6317e52cb721837),(6,.ds 0x1f77bdcb4791642cff0d816 [(71,.c 0 0x4800000800c08000061 0x800000020b00010000 0x780210061)]),(62,.ds 0x1f6 [(0,.dc 0x20f72407)])]),(4,.ds 0x26 [(2,.ds 0x14 [(47,.dc 0x1ef6fd8f5e94b41cfd368ad),(62,.ds 0 [(55,.dc 0x1be)])]),(62,.ds 0x1f7 [(27,.ds 0xde [(6,.dc 0x37)]),(0,.dc 0x6a8b22b406)])]),(65,.ds 0x20f [(33,.c 0 0x14020002000c08200005 0x10004000020000400144 0x24000000e08410041),(30,.ds 0x1f647d173d814 [(22,.ds 0x98a51825ee72daa52cb22b417 [(56,.dc 0x1c7)])]),(62,.ds 0x7d814 [(34,.ds 0x117 [(31,.dc 0xfe)])])]),(62,.ds 0x1f6 [(2,.ds 0x14 [(47,.dc 0x7c5ef6fd8f5e94b41cfd368ad),(34,.ds 0x1f17a5c541cdb [(55,.dc 0x1be)])]),(34,.ds 0x2667c5e972dc5 [(55,.dc 0x1bf6ad1742cf6368b22b406)])])]
private def c13a_6 : Cert := .ds 0x14f2c843 [(54,.s 0 0x10800024300428410024 0x10802020020120300504 0x8000320480310400 [(72,.ds 0x2466518c5351c45c2f09c07 [(31,.c 0 0x1000000000400410431 0x4000040020008010100 0x4000040000488000431),(55,.c 0 0x1000004000c00400431 0x44020808000000 0x40000408010431)]),(49,.dc 0x1e96d98a5b4db2b42f08c06),(55,.s 0 0xa4000408410434 0x6020120020110004 0xe080300400300410 [(71,.c 0 0x40100c08410021 0x800000020000310400 0x44220c08300401),(35,.ds 0x1f96e5b6470ec21406 [(21,.dc 0x1e96dd625351e36c8408c16),(53,.dc 0x7fde95351f2dca221023),(4,.dc 0x1e96dd6a5894d47ceb36c84)]),(0,.dc 0x7a5b96dc06)]),(74,.ds 0x7fdf75351f3fcb72b4a2 [(4,.s 0 0x4000064200400410404 0x9a0110114 0x4000040020ca0300400 [(44,.c 0 0x120820600404 0x2000000820010114 0x2004020080210400)]),(10,.dc 0x1f96d9975b562538b221456)]),(35,.dc 0x7f96d5891e3788509806),(4,.ds 0x7a5b65a94d3fc23 [(0,.dc 0x6a9955894f3f406)]),(0,.ds 0x6 [(44,.c 0 0x10000044100000400421 0x10002004020020010100 0x2040000080210401)])]),(21,c13a_5),(63,.s 0 0x2022900108110020 0x220820c20c10140 0x2106100f80c00040 [(76,.ds 0x2627f5e9438fe3d8b215807 [(20,.c 0 0x10000000800c00c10041 0x20008003c0110000 0x2000020cc0900041),(27,.ds 0xde [(32,.c 0 0x800c08810040 0x10002000000100010400 0x10000000020c00800440),(44,.ds 0x2677f9625351e42cf736cba [(10,.dc 0x57)]),(10,.c 0 0x10000000820808800040 0x2000000ac0800400 0x100000000202c0010440)]),(44,.c 0 0x8000900800c10041 0x20008002c0010500 0x8000020ac0000441)]),(30,.ds 0x629623d8ba2c8a615c2f05007 [(27,.ds 0xdf [(35,.c 0 0x848800424 0x2220100800810000 0x2100120040010404),(10,.dc 0x7fde91582e)]),(35,.ds 0x2fc2a [(10,.c 0 0x100860c00425 0x2220000820810100 0x320020040010405)])]),(2,.ds 0x14 [(47,.ds 0x1eb63d7a5351640cff0d82e [(10,.ds 0x949fd7a5c6538fd15837 [(44,.dc 0x167)])]),(10,.s 0 0x100120000c10424 0x2006000900010144 0x106020a80000460 [(27,.ds 0x192368bf [(44,.dc 0x167)])])]),(0,.ds 0x7 [(10,.c 0 0x8022900800c10041 0x220820120010520 0x8104000b80000461),(22,.dc 0x7fde96fd8f5891e459073fc06)]),(10,.ds 0x41cb215c36 [(23,.dc 0x7bdae6498c59d1c418bc21c56),(35,.s 0 0x380020828400420 0x2020100920000140 0x3a0120200010440 [(47,.dc 0x17a2dc2f)])])]),(27,.s 0 0x11800020800048010064 0x202a2820180010410 0x118200862003c0000454 [(44,.s 0 0x10020200120800800424 0x20000800848810010 0x100003048202c0010404 [(71,.ds 0x23c2e82e [(6,.dc 0x8f97c53d1e210570d82a)]),(6,.s 0 0x4900008010070 0x10002200020000010404 0x10000300120280000474 [(35,.dc 0x1c76fd1c21414)])]),(56,.s 0 0x820020a00408010414 0x2022000900810044 0x820002020c00800450 [(72,.ds 0x1c5479073dcbe15c27 [(6,.dc 0x83c36),(49,.dc 0x83d8a5f9173d8df2e856)]),(30,.c 0 0x820022200840800404 0x20002000c08810010 0x800100020440010404)]),(34,.ds 0x116 [(72,.s 0 0x20006800408800070 0x10200020200c0800000 0x10000000006c0010070 [(32,.dc 0x9060f7ad7c535032f8840a827)]),(30,.c 0 0x10800026000048000034 0x820280020400800004 0x20080000448810030),(23,.c 0 0x22000408810034 0x100022a0020100010004 0x10000284020688000030)]),(35,.ds 0x831b96b97a5a91c3dcbc2142f [(62,.ds 0 [(55,.dc 0x7d9aa53cf636c2e08c17)])]),(23,.s 0 0x100002a2020000810404 0x20200001c8010014 0x100022842203c0000400 [(5,.c 0 0x2020008800424 0x18042220003c0800000 0x18040002200c0010404)])]),(30,.s 0 0x10806022100040d00004 0x10800020020420000535 0x6000200440110431 [(72,.c 0 0x4020006000c00c00421 0x1020002000840810110 0x5000100020440010401),(50,.ds 0x95e0f7c5e972dbf6548605806 [(20,.c 0 0x4020004000040900011 0x820200020400c00004 0x4800200000440410015)]),(74,.ds 0x95e0f [(5,.dc 0x1f17a5cb6a96a470bf1582e),(35,.ds 0x11c [(53,.dc 0x6a8bc)])]),(35,.ds 0x9851c [(53,.dc 0x20c6a8bc),(65,.dc 0x20c0a817)]),(65,.c 0 0x10000122100400400425 0x10006200020060100104 0x6100200440110421)]),(65,.s 0 0x1002022100180110004 0x10000320020420010524 0x10002106200780000420 [(35,.s 0 0x11000220020820400404 0x6100100920100120 0x4300320200110424 [(0,.ds 0x266719620dc07 [(20,.c 0 0x10000000200000410061 0x20220000b00110000 0x20100220800100041),(62,.s 0 0x10020020000800400061 0x20280020920000500 0x280200300010461 [(56,.dc 0x1c6)])]),(6,.dc 0x7d9ee72d6653d0b3a8570d814)]),(62,.c 0 0x14000024200400410065 0x202a2020120010504 0x4020182200780000441),(0,.s 0 0x1020022300400400061 0x203060200a0100500 0x104000680110461 [(76,.ds 0x2675b517438fe2dca215837 [(32,.c 0 0x10000000200400410041 0x20000000100110400 0x20000220400100441)]),(32,.c 0 0x1000100000420110421 0x2004200100410040 0x104220400400461)]),(6,.ds 0x36 [(32,.dc 0x989eb53d1640cea29c2e),(31,.ds 0xfd [(45,.dc 0x26694a0f7a56a29c2e)])]),(22,.ds 0xb2 [(20,.c 0 0x10000324000400510024 0x2022020180010004 0x10002302200780400000)])]),(6,.s 0 0x20900c00110065 0x20a28201a0010000 0x2086200f80000045 [(56,.ds 0x2527157a5a96709814 [(20,.dc 0x2567ad6e5351f40c27),(10,.ds 0x2577ad7c5894d40c5709c16 [(29,.ds 0xea [(44,.dc 0x166),(45,.dc 0x16e)])])]),(62,.ds 0x262949e972d8a15c27 [(5,.ds 0x18f [(74,.dc 0x17a5a8fd0bc14)])]),(74,.ds 0x95826 [(2,.s 0 0x4000000b00400010064 0x4000380110414 0x4120680100460 [(35,.c 0 0x900800110070 0x2000820100010404 0x220a00000454)]),(35,.ds 0x95e3e7ad7f5bd4d43d03 [(29,.dc 0x1e95b54e4710d3b08515c23),(10,.c 0 0x5800020b00800000040 0x800200020900000430 0x1000020100300010470)]),(10,.dc 0x2527b97a5a9663f4570bc27)]),(10,.s 0 0x11800026100800000064 0x2060208a0000411 0x11800020200280010455 [(32,.c 0 0x4a00820000075 0x2000020920000404 0x20000010471),(47,.ds 0x18a5f0fd2102f [(35,.c 0 0x11800000800820000405 0x800200120800000074 0x900000010471)])]),(4,.ds 0x26 [(2,.c 0 0x6820800100044 0x2300d00010010 0x320680010044)])]),(62,.s 0 0xa2800180c10410 0x220820c20010105 0x84200f80000415 [(76,.dc 0x988bf),(56,.c 0 0x4000002000c20c00405 0x20a00920010114 0x4000120a20400010401),(74,.dc 0x9497a5a8fd2fcb70b814),(5,.c 0 0x20a00c00000425 0x2820209a0c00104 0x82000780c10421)]),(74,.ds 0x1c7 [(57,.c 0 0x4000000900400c00430 0x204820880900000 0x4000004200c80110410),(34,.c 0 0x4000020800400c10034 0x2020020120110104 0x1040206a0500030),(4,.s 0 0x4000020b00200c10004 0x10000200009a0110114 0x5000100a20aa0100000 [(50,.dc 0x2517ad9553ca615826),(10,.dc 0x2426a96a2fc56)])]),(34,.s 0 0x24800400110035 0x20a20201a0010104 0x2182000780000031 [(23,.ds 0x654ba [(20,.ds 0x1ab6494d42d032f0860a816 [(4,.dc 0x2647a5cb6e594630ba29c27)])]),(22,.ds 0xb6 [(0,.ds 0x26272daa6558a5f0fd2c847 [(20,.c 0 0x10800124800400100021 0x108002a2020180400010 0x182000780410031)])])]),(4,.ds 0x9806 [(29,.c 0 0x106100aa0400401 0xa00920010010 0x104a20280010401),(72,.c 0 0x1000106000a80c00401 0x2800900810110 0x104820280010401),(2,.c 0 0x2120800d00404 0xa00900010114 0x104a20280110400)]),(0,.s 0 0x106100880900421 0x11800222020820c00100 0x11800324200280410401 [(32,.c 0 0x4800820c00421 0x2100020920900000 0x100a20000110401),(47,.ds 0x17a [(44,.dc 0x9863c7bdc97057e3fcb2),(5,.dc 0x1cb3fc2e)])])]
private def c13a_7 : Cert := .ds 0x63807 [(34,.s 0 0x660c8400410001 0x118000004c8120000110 0x118000414004a0210001 [(20,.dc 0x98a3c81d3f29c2f),(5,.ds 0x1af5c82a [(49,.dc 0x9063981deb6315d4fcaf),(64,.dc 0x8f207)]),(64,.dc 0x8f207)]),(39,.s 0 0x10000026008020400431 0x10002041008920100100 0x41200800110431 [(44,.c 0 0x10800004008820600421 0x802000100820010110 0x2001108080210401),(31,.c 0 0x11800020008020300421 0x10802020000080400110 0x208080410431),(21,.c 0 0x10800066000800410001 0x800000008900000130 0x41008000210021)]),(5,.ds 0x15c2f [(31,.dc 0x7ad67571543f8ea15806),(35,.s 0 0x800040100820410021 0x812000440920300400 0x10040680000310401 [(53,.dc 0x6c5ac5c91f2dcae2888415843),(8,.dc 0x8e55c5511e21443)]),(22,.dc 0x7ad8f59d5c551033a8560b806),(64,.dc 0x7ad8f59d5c551033a8560b806)]),(10,.ds 0x57 [(35,.s 0 0x11800020080820400411 0x812000440920000100 0x10000680000010511 [(44,.dc 0x26758843)]),(22,.c 0 0x11800060300020410001 0x108000020c0120000510 0x47040180010401),(64,.s 0 0x27000080010411 0x6060140100010100 0x40403c0080000411 [(71,.dc 0x81db66558f6156a588fd),(29,.dc 0x2077c5b16518f571533a885)])]),(64,.s 0 0x8000250c08a0300001 0x8020621c0100000100 0x46300880010001 [(62,.c 0 0x10000067000020210001 0x10010026000980000110 0x10040280880010001),(4,.dc 0x19455c26)]),(22,.s 0 0x10800006080820400011 0x1802020300920010100 0x1000021380080210011 [(42,.c 0 0x10000010408a0300011 0x10002004040000400100 0x10000004200880410011),(20,.c 0 0x10000027000880100001 0x10802022080100400010 0x800000280880410011)])]
private def c13a_8 : Cert := .s 0 0x11802021540120300004 0x108100260808a8400114 0x12006340980410000 [(51,.ds 0x19a4f8a6 [(72,.s 0 0x1010008088880400020 0x2080088400000510 0x1010080000c80410410 [(50,.dc 0x906016f9b767d92458b215826)]),(63,.ds 0x1fe7ad3c478fe2d8a715c2a [(55,.c 0 0x10004008820500424 0x48000c20010004 0x18040008400110400),(34,.c 0 0x10010004008400500024 0x10000048008020010104 0x18048000480410000)]),(34,.ds 0x7a5b66553f458fd2bca72182a [(62,.c 0 0x10010084008420400124 0x48088020010014 0x100c8000480210100),(22,.dc 0x23e6dd9f6493c2d8ad28887)]),(55,.ds 0x6f99b6493f470b22bca715c2a [(43,.dc 0x2067adbf6695f2dcae29856)]),(5,.c 0 0x810000208820500424 0x800048080820010104 0x10048008080310420),(10,.c 0 0x10810004208820400404 0x800048080820010114 0x10010048008080010400)]),(74,.s 0 0x18000201c08a0400024 0x120204c8100300500 0x18100006088a0310404 [(63,.ds 0x2067f59654cef2d88411c14 [(34,.dc 0x192458fd),(10,.ds 0x2c856 [(35,.dc 0x1764f91f)])]),(62,.s 0 0x4000024480420200410 0x12024080980400104 0x4010000200c80410414 [(39,.s 0 0x40000042088a0600004 0x2000008520000534 0x4000c80410430 [(53,.c 0 0x4000020008000610420 0x60000c00010110 0x4000040008c80200400)]),(5,.dc 0x15d3bcb22bc840a814)]),(50,.s 0 0x1800000400420310414 0x12000140100410004 0x810004100400400410 [(8,.ds 0x43 [(39,.dc 0x5893f2c8af),(42,.dc 0x819172c8ae11c27)]),(39,.dc 0x5893f3bcb22bca7)]),(34,.s 0 0x1010020400420310124 0x8020200c0100410014 0x810000080480400130 [(39,.dc 0x8f93f2d8430bc26)]),(4,.ds 0x90826 [(29,.dc 0x54cec),(2,.c 0 0x10000708000710404 0x2000040900010114 0x10000408880300510)])]),(63,.s 0 0x10002026140100410024 0x100a0408028010504 0x1a083548180000400 [(20,.c 0 0x10200066000c00410005 0x10000448100110024 0x218041408c80100021),(35,.s 0 0x10010020508820400424 0x202040040928000005 0x10210040408008010421 [(8,.c 0 0x8020140800400021 0x10012020448000000504 0x10018000408800010405)]),(34,.ds 0x991eb54d1640cec3688611c06 [(49,.dc 0x22e7e5b663d724f0de21443)]),(0,.s 0 0x26100000410421 0x12080448100010100 0x18085408080000521 [(76,.dc 0x805b65513c21c43),(29,.dc 0x7e5b96d9953b08615c2f)])]),(55,.s 0 0x100a0408028310404 0x2020140400410034 0x10084788400600430 [(71,.ds 0x23f47c2a [(44,.c 0 0x40100808410021 0x810000408000210400 0x10045408808200401),(48,.c 0 0x40200408410401 0x810000008000110020 0x10041008400300421),(0,.c 0 0x44400c00400421 0x810004008800300000 0x10040208400310401)]),(72,.ds 0x242608df [(35,.c 0 0x200040448000400421 0x10100000c8808000010 0x1210040000800010401),(0,.c 0 0x10000004c8400400431 0x20400c8000010000 0x45000400010431)]),(48,.ds 0x182 [(27,.ds 0xdf [(44,.c 0 0x40100000010424 0x10000088008010014 0x10041008000200400)]),(0,.ds 0x7 [(44,.c 0 0x40100000410421 0x10000088020210010 0x10041008020200401),(22,.dc 0x6fcaa0b806)])]),(0,.s 0 0x40100c20410021 0x100204c8820300400 0x10044608400310401 [(62,.dc 0x6fdac6491e21423),(4,.ds 0x6a823 [(42,.c 0 0x40400420310401 0x2000040800410010 0x44200c00400411)])]),(35,.ds 0x7ddef6ad5b470ec2c8a72142a [(4,.c 0 0x10020708820700404 0x204040040828000014 0x214040448000310400)])]),(0,c13a_7),(34,.s 0 0x11010020400420710024 0x20220c0108010114 0x10012007040580400020 [(71,.c 0 0x46000408410020 0x12002408100300100 0x10041408480310000),(39,.c 0 0x10000026000408410034 0x1002000008120310104 0x10000010084a8700030)]),(39,.s 0 0x11000024108028410024 0x100020030089a0000114 0x1000023300880210010 [(20,.c 0 0x10800027000880400024 0x802020008100100014 0x2003208880110000),(71,.c 0 0x6208808400420 0x2042100900010100 0x41108080210420),(10,.ds 0x57 [(35,.c 0 0x11000020308820400424 0x200040000928000114 0x10200040008008010420)])]),(5,.ds 0x247639872c8af29c2a [(64,.ds 0 [(48,.c 0 0x1810021000020300424 0x8020201c0108000104 0x12000340100110420),(10,.ds 0x8e5eb6d95d40cef3688415817 [(44,.c 0 0x8100001008a0000424 0x802000080828000104 0x12000000080010400)])]),(10,.ds 0x57 [(72,.c 0 0x20c0808400420 0x1002002400900010100 0x10000014c0080010400),(35,.dc 0x6bd1c)])]),(10,.ds 0x57 [(35,.dc 0x989af470b2),(22,.dc 0x61cb2)])]
private def c13a_9 : Cert := .ds 0x639825f1723a8b60d807 [(51,.ds 0x1e97159b [(34,.ds 0x81d173d8b7 [(39,.dc 0x1f97bd9a458eb2d82a)]),(64,.ds 0x207 [(30,.c 0 0x4000860000420 0xa008000820000000 0x8008000040010400)])]),(74,.s 0 0xc08060010420 0x2000840d00410040 0x104408ec0400460 [(44,.ds 0x81dc765d7e5891c3fcec2142a [(6,.s 0 0x900020010060 0x12000c08000010400 0x10104508280000460 [(35,.dc 0x11f)])]),(64,.ds 0x206 [(30,.dc 0x256805fd705923bc2a)])]),(69,.ds 0 [(55,.s 0 0x4100c20410020 0x200000c08a60000400 0x8001d08440010400 [(6,.s 0 0x200001800c20010040 0x2000c08000010420 0x200004408e00000460 [(44,.dc 0x167)])]),(44,.s 0 0xd08040410420 0x200004000820010040 0x208005c088c0000440 [(33,.c 0 0x8000108820400060 0x200001408220000400 0x8001400800410440),(56,.c 0 0x8001100820400040 0x2000c08060000400 0x8001c08840010440)]),(34,.s 0 0x200106800400410020 0xc08360010000 0x2081014084e0000020 [(6,.dc 0x7e5eb7158243436)])]),(44,.ds 0x7a5c56197f5dceb2c82a [(64,.ds 0x7adc165d87470ff3d8ec21406 [(47,.c 0 0x900800010041 0x10100800020010420 0x18101000880000461)]),(0,.ds 0x6 [(48,.c 0 0x1808060010421 0x2000900000410040 0x100108240400461)])]),(34,.ds 0x117 [(30,.dc 0x7f592629853d8ec2c8870b806),(39,.c 0 0x6008420400061 0x2000008320010000 0xa001000480010061)])]
private def c13a_10 : Cert := .ds 0x959fe679855fcfd378b205006 [(29,c13a_9),(33,.s 0 0x10002000408000510124 0x20000a140208810044 0x200b148000900140 [(0,.s 0 0x2100c00c10041 0x10010000408200010420 0x10018001408c00800461 [(8,.ds 0x7f9544f117434ba21443 [(46,.c 0 0x10000002400c00800421 0x2002140800800100 0x140600010401),(48,.dc 0x986017fdeb61d161582e)]),(20,.ds 0x988a7 [(42,.dc 0x985eb5c95343cb72882a)]),(42,.dc 0x2625c95343c2a)]),(64,.ds 0x261959fd7ad0e368a215843 [(34,.c 0 0x2040408900064 0x400a00b040000800100 0x4008009000600010044),(35,.c 0 0x8140808900060 0x10012000000800000504 0x10010008140200810444)]),(35,.s 0 0x10000000540800c00064 0x202008008808100104 0x2000148200d10140 [(10,.s 0 0x10000008408808000424 0x2000140800c00144 0x10000000548200c10460 [(69,.dc 0x22f588b2)])]),(34,.s 0 0x1000000b440400c00044 0x202002048208900100 0x10002000008400510144 [(5,.ds 0x2a [(48,.c 0 0x1048000d00044 0x202000008408000124 0x200000040608c10060)])]),(10,.ds 0x99a567f5e96f99a2dc56 [(8,.c 0 0x10000002548000c00424 0xa00b040000800100 0x10008009408200010404)])]),(8,.s 0 0x2ad08040810404 0x10012120000400410124 0x10010105c084c0400420 [(42,.s 0 0x10000000040400c10025 0x2000c40040800500 0x5c004c0010405 [(35,.ds 0x2077157e5c91f3d817 [(10,.ds 0x157470bf2dc8515814 [(56,.dc 0x1c6),(64,.dc 0x206)])]),(56,.dc 0x2567f57e5c9173d88715817),(64,.dc 0x2075f9173d817)]),(35,.ds 0x1aa5dd1c21406 [(69,.c 0 0x10000000508840c00424 0x2020800800810100 0x10008020c08040010404),(23,.dc 0x2f016)]),(69,.dc 0x2668bd7c2c816),(0,.c 0 0x26900400c10001 0x2024c08040000520 0x80014084c0010421)]),(69,.ds 0x22e7f57c45836 [(50,.ds 0x196 [(34,.dc 0x7e5ef72d955c8be)]),(2,.ds 0 [(47,.dc 0x2296fd8f2d8a20a816)])]),(35,.ds 0x47085 [(53,.dc 0x81de971dab3d8da2f036),(6,.ds 0xd82a [(27,.c 0 0x2000940808000044 0x10010300408900000424 0x10012100548000010460)]),(5,.ds 0x2a [(23,.dc 0xbc28817)])]),(6,.ds 0x36 [(27,.ds 0x2077f5925f166458da0a817 [(49,.ds 0x18e [(34,.dc 0x805fe5e9724f11737c850bc14)])]),(5,.s 0 0x4000000900400110061 0x10228c48100010404 0x4018201408480000445 [(49,.dc 0x7adc9628a70bc16)]),(34,.s 0 0x20c00400110045 0x400a02b040100010000 0x400810f000480000045 [(39,.c 0 0x4000007000400010045 0x2028008100110004 0x400a000008480100041)])]),(5,.ds 0 [(47,.ds 0x17c [(2,.c 0 0xa840108110404 0x12000100400410024 0x1000b140580400420),(34,.ds 0x117 [(20,.ds 0x2dca2 [(49,.dc 0x18e)])])]),(34,.ds 0x1fd458da2f82a [(51,.dc 0x668b6),(49,.c 0 0x2408048900021 0x12202000400c00004 0x10200008448410005)])]),(34,.ds 0x949fd66916 [(50,.ds 0x95992368be [(51,.dc 0x7b99b4f9173d8bf2dca2)]),(22,.ds 0xb6 [(0,.dc 0x6a8b2)])])]
private def c13a_11 : Cert := .s 0 0x1000021700420710044 0x4022028040108010005 0x402000c300688400041 [(49,.ds 0x6396d45c43 [(10,.s 0 0x200102000000410425 0x6000000068010144 0x206100200240000461 [(57,.c 0 0x220002200048400061 0x20202400000000400 0x200000400040010461),(72,.dc 0x24283de97158f5c8f615c36),(46,.dc 0x83df17a5c563d725b8570d82a)]),(30,.dc 0x831cf630f6378b72142e05c06),(62,.c 0 0x20002400420200045 0x20302000008400120 0x100200608410065),(69,.dc 0x20c73d8c458850b817),(5,.c 0 0x1020002000420300061 0x20202400008400104 0x200600600410065)]),(8,.s 0 0x4020029000c00210005 0x10002020400040010524 0x10020004600e40000421 [(44,.c 0 0x220104100a00400421 0x22000400840010104 0x2001054002c0210405),(72,.s 0 0x1200108440000410420 0x2000000240010101 0x20010d0402c0000421 [(35,.c 0 0x4220000400a40400421 0x22108040800000100 0x4200108040240010401),(34,.ds 0x116 [(51,.dc 0x2467159a45d0d3f8f62dc2a),(42,.dc 0x71d5445d0e3d8860bc06)])]),(31,.c 0 0x14020020400400410425 0x200028240000010104 0x4020000200480200501),(42,.ds 0x98a5182592550b22bc850a816 [(48,.dc 0x99dc745cf62dcaa1582f),(56,.c 0 0x4000000400040410405 0x22000040c00010104 0x4020000200c40200501)]),(22,.s 0 0x14000029000000610424 0x22020000c00010105 0x402000d200e00200401 [(30,.ds 0xf6 [(51,.ds 0x831e971d9f6491c2b48615c16 [(34,.dc 0x2097ad9a2dc84)]),(48,.dc 0x99e0e6a9855a9163dcad0bc06)])])]),(69,.ds 0x8b857 [(44,.ds 0x1673d82e [(35,.s 0 0x200000100860600424 0x10002300400820000004 0x10200300400240210400 [(6,.ds 0x15c36 [(21,.dc 0xaf)])]),(22,.c 0 0x10200104100200400424 0x10002200000060010004 0x2021050002c0210400),(10,.ds 0x56 [(6,.c 0 0x10002000500020010044 0x200300000200010424 0x202105100080000460)])]),(30,.ds 0x5b51f45cf61582e [(22,.ds 0x1855a8b2 [(29,.dc 0x831ef6491c458f73ac87),(21,.dc 0x648ad),(20,.ds 0xa7 [(34,.dc 0x2092dca2)])])]),(35,.c 0 0x11020000400820700044 0x220320000b00000420 0x10200100200000410464),(5,.ds 0x16d3fc2e [(22,.dc 0x20c7a5cb6ad0b2dc8515817)]),(22,.c 0 0x10200210000a0310404 0x100023a0000500410004 0x10020385200680500400)]),(30,.ds 0x5b4f61582e [(44,.ds 0x2566156247cb22b82a [(29,.dc 0x831ef470eb21c06)]),(34,.ds 0x7d917 [(51,.s 0 0x1024008000040300000 0x10020300000420400020 0x11004100000440510020 [(2,.dc 0x2097b99b648ad288840a814),(50,.dc 0x242825ee73d9b654ea28884)]),(22,.ds 0x1852c8a6 [(29,.dc 0x1f16fd923b0860a806),(21,.dc 0x648ad)])]),(62,.ds 0x1f6 [(35,.s 0 0x10006020000860400004 0x108000828000425 0x6100200040010421 [(57,.dc 0x1cb67cda2bc2a),(21,.dc 0x7ddef715ac478f72b8840a806)]),(22,.ds 0x649855a8b22b457 [(29,.dc 0x946097ddef7199e3dceb15806)]),(10,.ds 0x57 [(27,.dc 0x61cda)])]),(35,.ds 0x9191c3b0da2c8ae2988515c2a [(53,.dc 0x251825c547cb72888415806)]),(22,.ds 0x6156a2c8a6 [(29,.dc 0x9599261d6d3b0850a806),(21,.dc 0x648ad)])]),(62,.ds 0x7d82e [(45,.ds 0x16d [(31,.ds 0x7c5e972d9e5a8eb368b215c06 [(76,.dc 0x9899b5b8db),(46,.ds 0x5d807 [(6,.dc 0x5c96e)])]),(35,.ds 0x11e [(5,.s 0 0x4008000828400060 0x2200400920000404 0x4200600000410444 [(0,.dc 0x7)]),(10,.ds 0x57 [(27,.dc 0xda)])]),(10,.ds 0x57 [(27,.dc 0x99e097b9cb71d855dd6a3682f)])]),(35,.ds 0x11e [(5,.s 0 0x6000000828400064 0x228000920200405 0x6008000200210441 [(46,.ds 0x172 [(27,.dc 0xdb)])]),(10,.ds 0x57 [(27,.dc 0x267825cf715bf5dcda)])]),(34,.ds 0x117 [(51,.dc 0x266825f77bdcb7159a458eb)]),(10,.ds 0x57 [(27,.dc 0x99e0973dc5649865dcda0a817)])]),(35,.s 0 0x1000020500820700404 0x4022008040928000005 0x4020008600208310401 [(5,.ds 0x2e [(21,.c 0 0x4020008400808200005 0x220140b00400064 0x4020000140008410061),(6,.s 0 0x28140828100064 0x2200400920000404 0x228740200010440 [(72,.dc 0x95a0c6fd9a54c06),(0,.dc 0x6fdac5895347806)])]),(6,.ds 0x6b972598aa28836 [(10,.ds 0x57 [(27,.dc 0x99e46825cf71dbf5dcda)])])]),(10,.ds 0x57 [(27,.s 0 0x10000104600008010424 0x2220140300010044 0x10002101540080000460 [(72,.dc 0x919eb715875dd53434570d82a)]),(5,.ds 0x2e [(45,.dc 0x9599e61d6d3fcec2c8850a806)])]),(5,.ds 0x2e [(45,.ds 0x16d [(31,.dc 0x256678ff3b0b229c850a806)])])]
private def c13a_12 : Cert := .ds 0x2c843 [(57,.ds 0x8b8ae [(48,.s 0 0x200001800040310420 0x2000900400c10040 0x200000380440c00460 [(39,.c 0 0x1100400f00070 0x200200008000800400 0x200308400410470),(4,.c 0 0x200000b00400c10040 0x2000800040110410 0x200001200440300450)]),(34,.ds 0x458af0d82e [(31,.c 0 0xc88400500070 0x202000888080a00000 0x200000000480e10050),(4,.ds 0x27 [(39,.dc 0x1ef648be2b423),(21,.dc 0x22f6518c5fd722d8aa21426)])]),(6,.s 0 0x2002d00000110060 0x200000880080210410 0x202006300080200440 [(35,.dc 0x8b9e973d775893f478ad),(39,.dc 0x1924f085)]),(4,.ds 0x27 [(39,.dc 0x7bd944708515823)])]),(76,.ds 0x26729826 [(6,.ds 0x8b9e9609162a8a20d823 [(31,.dc 0x5b95b3f4ad),(44,.ds 0 [(48,.dc 0x8a5ee5995b),(21,.dc 0x9862b7bd7259d5c4f10b21426)])]),(21,.ds 0xae [(34,.c 0 0x10000000c88240410000 0x200000888500000110 0x2000010006c0210000),(4,.ds 0x22e7a423 [(48,.dc 0x2648bd855f93c438f62b486)])]),(34,.ds 0x182458b6 [(31,.c 0 0x10000000c08400d00000 0x10002000088000010110 0x2000000480c10000),(20,.dc 0x1765713c45cf62dc85)])]),(55,.s 0 0x21c08060b10404 0x200020100400410074 0x4f88640500470 [(72,.s 0 0x1000005c80c00c00040 0x200004880240000430 0xc40c10470 [(39,.dc 0x22f65d3c43423)]),(35,.ds 0x11f [(44,.ds 0x1624710b3b085 [(43,.c 0 0x200000100800c10064 0x400060210404 0x200000480840a00440),(21,.dc 0x17f5dd664fcf72d8360b826)]),(5,.dc 0x17c0b817)])]),(21,.ds 0x182599162d8aa0d82e09817 [(31,.dc 0x7bd7a5c95b3f4ad08c14),(35,.ds 0 [(5,.dc 0x588af0a816),(44,.ds 0x7bd7256d1c21414 [(47,.dc 0x7ad7a59d1e2b484)])])]),(34,.ds 0x247615163f4ef0d82e09817 [(33,.dc 0x1822d814),(43,.ds 0x1822d814 [(31,.dc 0x2428bde95c95b3a8be2882f)]),(20,.dc 0x5fc14)]),(6,.ds 0x36 [(31,.s 0 0x1000020500020110074 0x200020888000010404 0x988080000470 [(45,.dc 0x22e5dd6e0bc23)]),(29,.c 0 0x7500820000070 0x2006888900000400 0xb88200010470),(4,.dc 0x9098e5fca209814)]),(4,.ds 0x27 [(39,.ds 0x1874f8ff [(35,.c 0 0x1000120308220500404 0x200000008920800114 0x200100000a00910400)])])]
private def c13a_13 : Cert := .ds 0x949f6608b62a843 [(29,.ds 0x819f17a59b6598e5c8ea08c07 [(55,.ds 0x1be65516 [(35,.c 0 0xc88820400421 0x6008000860000050 0x6000a88240010441),(6,.dc 0x4f91715837)]),(56,.s 0 0x4000001c08060010401 0x2002000900410050 0x4000002a88840400451 [(51,.s 0 0x10100000420410000 0x8808040010410 0x10100a88440400400 [(6,.dc 0x5f13e47d1715837),(35,.c 0 0xa88820400400 0x6008000860000010 0x6000888040010400)]),(34,.ds 0x117 [(49,.s 0 0x2800400410041 0xc88060010010 0x100408460000041 [(64,.dc 0x206)]),(64,.dc 0x81d7c0d826)]),(64,.dc 0x7ddef6315e470f721423)]),(74,.ds 0x257 [(34,.ds 0x1954582e [(31,.dc 0x94a075e97756cfd3bc36),(6,.dc 0x95a0765d5c4f0850d82f)]),(6,.ds 0x95a07655775b95e3f436 [(35,.c 0 0x6000400820000060 0x4000000888920000410 0x4006000a88200010440)]),(5,.c 0 0x4000000c08860400420 0x10000080ba0000000 0x4010000a081c0010400)]),(34,.ds 0x45c37 [(30,.dc 0x2076518c3d8b721806),(39,.c 0 0x6008420400071 0x8008320010000 0x9000480010071)]),(6,.ds 0x36 [(31,.dc 0x2075b95e3f406),(64,.dc 0x81d9a6558a41ceb09806)])]),(27,.s 0 0x10000023c08040a10420 0x102a0880108010010 0x100103844083c0000420 [(45,.s 0 0x3200808010054 0x10000200408140010424 0x100001034088c0000470 [(55,.dc 0x7d9eb4f0be21427),(64,.c 0 0x6002000848800060 0x3000980800414 0x60012000c0010444),(23,.c 0 0x10000103408800800424 0x2000009c8000014 0x100001006080c8010430)]),(35,.ds 0x47c17 [(32,.ds 0x20641837 [(39,.c 0 0x808810044 0x10000100008100010434 0x10000100008800a00460),(46,.dc 0x98972479072f8af15c360a814),(76,.dc 0x2622fcad)]),(55,.ds 0x2066f837 [(30,.dc 0x7ddb96b91c3dc850bc14),(5,.c 0 0x4000800808810060 0x10020c88200010404 0x14000408800a00444)]),(6,.ds 0x81837 [(57,.dc 0x1ce2b42a)])]),(2,.ds 0x14 [(47,.c 0 0x800408010074 0x12082000100210404 0x10083000580200470),(6,.ds 0x18f5c91615c36 [(39,.ds 0x6293f [(32,.dc 0x4f10336885)])]),(34,.ds 0x117 [(32,.dc 0x1c65dd5d4fd1640cde)])]),(34,.ds 0x117 [(32,.s 0 0x4800408810040 0x10010100408100010030 0x10010101408400a00060 [(43,.c 0 0x4001400000a10040 0x2000000508010020 0x4000080408800060)]),(6,.dc 0x5dd3f45836)]),(6,.s 0 0x6800008010070 0x100103a0c88200010400 0x10010383408080200450 [(32,.dc 0x57903)])]),(2,.ds 0x14 [(47,.s 0 0x4010082800000210404 0x2000000500410174 0x10083000480600470 [(35,.dc 0x2017d9b967d1e2d8ad15c36),(51,.c 0 0x8800000410064 0x10180800400010510 0x10180000480600444)]),(6,.ds 0x36 [(31,.c 0 0x4000008600400010064 0x10000088000210414 0x4010000208480200440),(34,.dc 0x2077c5e971dbf4590b0b826),(4,.c 0 0x4000003200800010044 0x10088408100210414 0x10187408a00200440)]),(34,.ds 0x45cf62dc27 [(46,.c 0 0x4480400010024 0x4000086080100a00110 0x4000182000680a10004),(39,.dc 0x7dde97153c458fd21823)]),(4,.c 0 0x400000b408040a00414 0x6004008980400104 0x4004600ac0410410)]),(0,.ds 0x7 [(46,.ds 0x5c9172f827 [(49,.dc 0x1f173d77458ba0d82e09806),(6,.ds 0x36 [(31,.c 0 0x10000020600000010061 0x220080400010410 0x200200480200441)])]),(6,.ds 0x7dd1f458ff0d82e09806 [(39,.s 0 0x200c00210051 0x10000320008300010420 0x10000105008c80000471 [(49,.dc 0x6296d),(55,.dc 0x6fd926096d470af2142e)]),(10,.ds 0x15837 [(31,.dc 0x3f82a)])]),(34,.ds 0x45c27 [(30,.c 0 0x23000040a10021 0x100102a0080400410110 0x10010384000440400021),(39,.c 0 0x23008000a10021 0x100002a0000500410110 0x10000384008680400021)]),(4,.c 0 0x26a00a40c10001 0x10010382008900800510 0x100103818082c0210401)]),(6,.s 0 0x400000b800400210070 0x100103a0c08100010400 0x10010184688600000470 [(31,.dc 0x959cf6b1725b95b3f4ad0a823),(35,.ds 0x11e [(5,.dc 0x95e017d9eb725b96b1722bc2a)])]),(34,.ds 0x45cf62dc27 [(46,.c 0 0x10000224480400010020 0x40000a6080100a00110 0x4000382000680a10000),(39,.c 0 0x1400002b000400e10020 0x2a0008100010110 0x10000384008680400020)]),(4,.ds 0x27 [(39,.c 0 0x140003ab008000a10400 0x20000980410110 0x10000384208a80400400)])]
private def c13a_14 : Cert := .ds 0x43 [(42,.ds 0x252609572d8aa [(46,.ds 0x251909c75c82605006 [(34,.dc 0x1c5458fd2fc2e),(23,.c 0 0x4000104000880800405 0x2000440800000134 0x104600280010531)]),(30,.s 0 0x1000001040040a00405 0x10010104040000c00130 0x10010104200040410425 [(34,.c 0 0x4000004040400c00031 0x1002000040040810104 0x5000001000440210015),(35,.c 0 0x4000000000840a00435 0x2100040800400104 0x100240040410431),(74,.c 0 0x4000004040040c00430 0x1002000040000810104 0x5000000200040210414)]),(34,.ds 0x905c5458fd2dc06 [(4,.ds 0x26 [(2,.c 0 0x4000000800400810114 0x10104040200410004 0x10105000680600110)])]),(0,.ds 0x905c709806 [(22,.c 0 0x11000004a00a00410001 0x104040800000530 0x101a40280210421)]),(4,.ds 0x24171c26 [(2,.dc 0x81de97195647cff2dc5608c17)])]),(74,.ds 0x2522d8aa [(34,.ds 0x91e067a5c556d163f42e08c17 [(71,.dc 0x8e6077ad764f9173d8b7)]),(44,.ds 0x5982e09817 [(31,.c 0 0x4000000908000c10404 0x810000480000010134 0x4010000c08080200520),(71,.c 0 0x4000004c08840a00400 0x12104100800400120 0x10100508240610420),(35,.c 0 0x4000000c08840a00404 0x10100180800400134 0x10100508240610420)]),(4,.ds 0x27 [(39,.c 0 0x4000000008800e00404 0x1000020200800010114 0x5000124208280210400)])]),(21,.ds 0x1822d8aa [(44,.s 0 0x800000d00840410024 0x802004080a00000105 0x5c802c0210001 [(39,.dc 0x8fd9561d3e47d0d2b88409c06),(4,.dc 0x1956097259d0d2dcaa09c06)]),(4,.ds 0x458fd09817 [(0,.ds 0x6 [(22,.c 0 0x26808240410001 0x2000808c00000110 0x1000ec0210011)])]),(34,.ds 0x116 [(31,.c 0 0x8c88400010025 0x12020888000400100 0x10020000480610005),(0,.ds 0x7 [(46,.c 0 0x10000126400400200021 0x10800026080000000100 0x800100000600010021)])]),(0,.c 0 0x10800026800a40410001 0x810100488800000120 0x10101c082c0210021)]),(34,.s 0 0x1001012b800400c10020 0x1000020c88040010114 0x110101044086c0400024 [(71,.ds 0x1eb7142f [(0,.ds 0x7 [(46,.dc 0x631722f0860a806)])]),(0,.ds 0x7 [(46,.dc 0x262715af631722f0860a806),(72,.c 0 0x3888040810001 0x2000888400400130 0x1040006c0410031)])]),(4,.ds 0x27 [(39,.ds 0x13e3fc07 [(48,.c 0 0x10000100108200c00405 0x11000020208000010114 0x1000121200200010401),(35,.c 0 0x11000020008800c00405 0x108100800800110 0x108308200010405),(22,.c 0 0x1000002a108000400405 0x11000000208000010114 0x100010c200280010401)]),(22,.c 0 0x1000020b00840410005 0x200b000800000514 0xf8002c0010411),(0,.c 0 0x1000022b00a00810001 0x2002400840800510 0x5c002c0010411)]),(0,.ds 0x2c807 [(46,.c 0 0x2480800800421 0x2022300800810100 0x124380280010401)]),(22,.ds 0xb2 [(51,.c 0 0x8808040010420 0x1802000000880410104 0x1800004a88ac0400404)])]
private def c13a_15 : Cert := .ds 0x949822d8aa [(44,.ds 0x1670dc27 [(30,.c 0 0x4800000100840600025 0x802000080808010014 0x4002005000040210001),(46,.ds 0x172 [(74,.c 0 0x4000000100800200064 0x800200480800010014 0x304500280010060),(0,.c 0 0x4400800200061 0x802004180800010010 0x2000100280010061),(27,.c 0 0x800000500800200064 0x802000080808010014 0x2004100280010060)]),(39,.s 0 0x14000001108000600074 0x10800204008888000005 0x4100a88410071 [(56,.dc 0x1c659d3e470de2dc3708c06)]),(27,.c 0 0x800000100800010074 0x2004880208010004 0x800005880a88200050),(0,.c 0 0x4980200010021 0x802000000800410050 0x800005880a80600051)]),(27,.s 0 0x24c08048010024 0x802020040d00010054 0x800001408cc0200070 [(33,.c 0 0x800003048c00200044 0x10010000448008000030 0x10810000400e00010064),(49,.ds 0x18a5f95d378aa [(46,.c 0 0x800002400400000064 0x2002080008010010 0x802000000400210044),(5,.dc 0x5f017)]),(43,.c 0 0x400c00010064 0x20000801c8010004 0x2001000dc0200040)]),(0,.ds 0x9807 [(46,.c 0 0x6400c00200071 0x8020260c0900010000 0x2000000780010071),(6,.ds 0x45836 [(31,.dc 0x23b7bd5b55cfd2b42a08c06)]),(34,.ds 0x116 [(31,.c 0 0x808400400031 0x8020208c8000010000 0x2000000480210031)])]),(4,.dc 0x1163f43609817),(34,.ds 0x45836 [(31,.dc 0x99a3b81de973dab56cfd0b817)]),(6,.ds 0x36 [(31,.c 0 0x14000008800000010060 0x810220cc8000010004 0x14010200408080200044)])]
private def c13a_16 : Cert := .ds 0xdf [(46,.ds 0x17645c27 [(31,.s 0 0x20600008010434 0x2020140400810044 0x500480800470 [(43,.ds 0x1ef5895b36cba [(34,.dc 0x172458be0d82a)])]),(35,.s 0 0x2000540900800020 0x11800020080808800054 0x11802020340300010044 [(10,.ds 0x57 [(72,.dc 0x909070d82f),(6,.dc 0x2618f1070d814)])]),(6,.s 0 0x2022540000010064 0x1a0000408010414 0x21863c0600000440 [(32,.dc 0x1eb5dd1640cda0b826)]),(10,.dc 0x90639719be15814)]),(34,.ds 0x609173d827 [(39,.ds 0x4f8fd [(71,.dc 0x7a5c54fd1642c36),(6,.s 0 0x10000007008400000070 0x11000220008008010004 0x1000320000680010074 [(32,.dc 0x9099541c14)])]),(6,.ds 0x36 [(31,.c 0 0x800408010074 0x8020200c0000010004 0x2000000480000070)])]),(4,.ds 0xff0d827 [(39,.s 0 0x11000124308088000004 0x10000003008900800054 0x107000a88810040 [(57,.c 0 0x2300800810040 0x200008008010410 0x207008880800440),(10,.ds 0x2666f9ac6553e3f4db21056 [(32,.c 0 0x1000005200808800044 0x10000100008100800410 0x11000101008800010444)])]),(10,.ds 0x56 [(72,.dc 0x6498c61d7a470f6368bc21457),(35,.ds 0x47cf6 [(6,.c 0 0xb00808000054 0x2020040b00000404 0x20100200010450)]),(6,.dc 0x6498f61d7a5b9663f4da15c14)])]),(6,.ds 0x36 [(31,.c 0 0x2000b00008010044 0x100200c8000010424 0x12000108080000460),(10,.ds 0x9063981dc76fd8e3682a [(44,.dc 0x2678f9e973cdb),(2,.dc 0x805c16e5925fc14)])]),(10,.ds 0x56 [(72,.ds 0x905c66f982 [(35,.c 0 0x1000000008840800420 0x20008c0b08800000 0x888248010420)]),(35,.dc 0x23c6b97e5791c21414)])]
private def c13a_17 : Cert := .s 0 0x180002b9008a0810004 0x2020c48140110420 0x1800005688ae0100424 [(9,c13a_2),(38,c13a_4),(41,c13a_6),(54,c13a_8),(63,c13a_10),(65,c13a_11),(69,c13a_12),(62,c13a_13),(8,c13a_14),(21,c13a_15),(27,c13a_16),(74,.ds 0x94a415e9162d83609814 [(29,.ds 0x95d7f5c9663a82e [(31,.dc 0x25181d7c5713c3fc85),(35,.dc 0x2565dd625791c3b0b22142a)]),(44,.ds 0x166 [(31,.dc 0x23b81de973d5b3f42e08c17),(71,.s 0 0x800000d08840c00400 0x812104000800000020 0x10104c08240010420 [(6,.c 0 0x800000900800010060 0x12000c08000010400 0x810104408a00000440)]),(35,.ds 0x9597e5895e4f91c2c88515827 [(6,.c 0 0x4000000900800000064 0x10300488800000414 0x10300508200010460)])]),(31,.ds 0xfd [(43,.dc 0x9597257cbe2c82a),(45,.ds 0x16a [(23,.dc 0x23f5d96d4f0ff298851582e)])]),(56,.ds 0 [(72,.dc 0x2579097c5c95c4f0be21427)])]),(6,.ds 0x36 [(31,.s 0 0x10800028c00020100075 0x10802020340420010004 0x8300480010071 [(43,.ds 0x2617b96656cea210570bc07 [(51,.dc 0x99e4281de973c2e)]),(39,.c 0 0x28108420000075 0x20000080a0100404 0x200480110471),(10,.dc 0x9859f5b4fe214560dc2f09c16)]),(29,.s 0 0x7500c20000070 0x20068c8900000401 0xb88600010471 [(51,.c 0 0x800c20010040 0x10108808000010430 0x10104288e00000460)]),(34,.ds 0x2669099f60972458a209c07 [(49,.c 0 0xc08400110025 0x802002888000000050 0x2102000600010045),(39,.c 0 0x25000400110065 0x20a8008100010014 0x2180008600000061)]),(4,.s 0 0x1002023d40000110040 0x28808100010415 0x2006348200000445 [(35,.c 0 0x1000028300800000055 0x2000c48900100404 0x8c08200110451)]),(0,.ds 0x7 [(46,.s 0 0x18000041c0800100041 0x108003204c0100000420 0x10000104600a00010461 [(49,.dc 0x2418e5eb7258a574a72102e)]),(20,.c 0 0x800024888000100021 0x8020230c0900000040 0x3a08a00010041)])]),(4,.ds 0x27 [(39,.ds 0x1874f8ff [(35,.c 0 0x1000100108820900401 0x10000228000920c00014 0x10000320208200410405),(34,.ds 0x609173f4a605007 [(22,.ds 0xb7 [(0,.c 0 0x11000001008420110001 0x100002a2008300400010 0x186000480410011)])]),(0,.ds 0x2c806 [(72,.dc 0x2477a5c66153f438fd15823),(29,.c 0 0x100308220400401 0x70081a0000010 0x107000280010401)]),(22,.c 0 0x10000253080a0500404 0x200a008120000014 0x2007000280110400)]),(34,.s 0 0x11010223440420500004 0x2a840340010011 0x100103048006c0410005 [(23,.c 0 0x2b000400810015 0x1002020440140110004 0x10000044006c0100011)]),(22,.ds 0xb2 [(51,.c 0 0x1000000a00860500404 0x2008000820010014 0x20048002c0110400),(0,.dc 0x29807)]),(0,.ds 0x29807 [(46,.c 0 0x1000002400820900411 0x2022340900810000 0x24300280010411)])]),(22,.ds 0xb2 [(51,.s 0 0x100000048882c0500420 0x1800208888820000004 0x1800200200ae0110404 [(56,.ds 0x24271917 [(30,.ds 0x8f1ee7056a57d1c3b0a715c14 [(34,.dc 0x1e971d5c3a8b728816)])]),(34,.dc 0x24645d0d)]),(34,.s 0 0x10000126888400400021 0x18020018c81a0000004 0x18001010006a0010025 [(30,.c 0 0x1000003040060110005 0x10800322040400400020 0x10000104080440410025),(20,.ds 0xa7 [(71,.dc 0x8e5bf63d822dca2),(2,.dc 0x7058f2d8a20a816)])]),(0,.ds 0x7 [(20,.ds 0xa6 [(71,.c 0 0x800006a00a00410001 0x802000008940100020 0x1a082c0110021)])])]),(0,.ds 0x7 [(46,.s 0 0x1000002600c20910001 0x8020220c0900800400 0x800024280680010401 [(44,.c 0 0x104100aa0800421 0x10800280480820800000 0x10000384400280010401),(5,.c 0 0x400c20900421 0x20a20c09a0800000 0x2082200780010401)]),(34,.ds 0x18245cf6 [(39,.ds 0x13e3f4a6 [(71,.c 0 0x105008400100021 0x2082008180800000 0x182000680810021)]),(20,.ds 0xa6 [(71,.c 0 0x6800240910021 0x802002000500800000 0x8000018006c0010001)])]),(20,.c 0 0x800024888040100021 0x8020230c0980800000 0x3a08ac0810001)]),(34,.ds 0x60916 [(31,.ds 0x904fd [(43,.dc 0x7bd9b5c8ff2f8a20a814)]),(72,.dc 0x91c2e)])]
private def c13a_18 : Cert := .s 0 0x20000801802800a10200 0x843400013170 0x905001e80a00370 [(45,.ds 0x9a60779db65dd6a498b229c36 [(30,.s 0 0x20020000200040c10000 0x21800040800903100 0x20001801000840110300 [(36,.c 0 0x20000000040040902430 0x1100041000c02300 0x1100200040510430),(10,.ds 0x470570bc27 [(60,.c 0 0x20001000040040c00400 0x1001040000000310 0x20000001200040010600),(59,.dc 0x83d6d550851584b10c2a),(8,.dc 0x20f61d6d5511f2145610c2a)]),(5,.ds 0x4702f [(59,.c 0 0x800040040d02020 0x20000000040000802300 0x20000800200040110000)]),(4,.dc 0x1541b023)]),(65,.s 0 0x20000000400080110420 0x801041800013340 0x20000801201880000740 [(56,.c 0 0x20801201800400140 0x20100440000103400 0x901401800110540),(60,.c 0 0x1001440000510040 0x20080001080011700 0x21080240080401440),(22,.dc 0xb229c4b)]),(55,.ds 0x6fc57 [(60,.ds 0x26b805e46e58755085 [(12,.dc 0x9bd825c96d28823)]),(5,.s 0 0x1440000d02420 0x20000840041800802240 0x841601800110640 [(12,.dc 0x61d7228866)]),(20,.dc 0x16d551232f0b7288851b023),(4,.dc 0x9ae016e5725b5542f0851b067)]),(10,.c 0 0x1841441800c00260 0x11100040080000510 0x10941201880810640),(4,.ds 0 [(60,.dc 0x6155648c23),(64,.c 0 0x20000801040800802340 0x10000041080903010 0x10801200880110340)])]),(54,.s 0 0x20000000003c00010110 0x10480442000213400 0x10485401c80202510 [(60,.s 0 0x20001001440400300400 0x9080041080401110 0x20008080000480411410 [(64,.dc 0x9bdfd6e5b6615173f48719823)]),(20,.ds 0x26e7f5922dca21ac2a [(36,.dc 0x15448c861b023),(4,.ds 0x609544bd173f8851b023 [(46,.ds 0x172 [(50,.dc 0x197)])])]),(22,.s 0 0x404042000612420 0x20000000003c00010110 0x8401041c80202510 [(55,.ds 0x1bf [(35,.dc 0x1ff47085)])]),(5,.ds 0x7f42e [(35,.ds 0x2696d9725591c2146610c2a [(63,.dc 0x26a7e5b95dd531ac5611c2f)])]),(63,.ds 0x1fd [(50,.dc 0x819ff49c6b15847)])]),(60,.ds 0x26e609723f8f62a8a21584d [(23,.ds 0x6fcba [(46,.dc 0x7fd54458ff2f08519c43),(20,.dc 0x1fd6155442cfd2f086),(63,.dc 0x9bdfd791b9551234388719843)]),(22,.ds 0x83dff6fd852c8ad [(33,.c 0 0x1001040000700400 0x20001000041400000110 0x20000001000600310400),(20,.c 0 0x20001000840040110000 0x1000041400400210 0x200000010004c0410010),(34,.dc 0x7f44b)]),(65,.c 0 0x1001441400300340 0x200010000402c0001400 0x16c0011740),(63,.ds 0x1ff [(34,.c 0 0x1000c40400100340 0x20001000040240011000 0x200080010004c0010340),(55,.ds 0x1bf [(6,.c 0 0x9001c41000100040 0x20001000040000001400 0x8001001200011440)])]),(55,.ds 0x1bf [(6,.c 0 0x1001441400300050 0x20001000840000001400 0x801600011450)])]),(46,.ds 0x5dca7 [(10,.ds 0x15c36 [(8,.c 0 0x104440280800420 0x28800042800800110 0x28904000a80010410)]),(34,.ds 0x45836 [(21,.dc 0x765bf2bc460b826),(59,.c 0 0x8800400000110170 0x20080040400812200 0x28984000680800150)]),(6,.ds 0x26e83dff77d7247caa28836 [(5,.dc 0x825f9765d76fd1e2bc2a)]),(65,.ds 0 [(58,.c 0 0x20800440800101020 0x20020000000800010300 0x20000904040280011000)])]),(30,.ds 0x498f729c57 [(34,.s 0 0x20020005000040910000 0x20000040400803130 0x20000000000440210330 [(22,.dc 0x825c76fd85550b71b0430a823),(63,.c 0 0x804040040903020 0x20000000040400812300 0x20008801000440011000),(59,.dc 0x20981dc76fd541b0430a823)]),(63,.ds 0 [(8,.s 0 0x20000004040040c02420 0x8801043800802100 0x20008801000840010400 [(12,.dc 0x7f58555d1c21867)]),(22,.c 0 0x20000004002040410420 0x801043800112200 0x20008801001840100400),(64,.c 0 0x20000004002040110420 0x801043800813200 0x20008801001840800600)]),(65,.s 0 0x20000004002040410420 0x800043800113100 0x20000801001840300700 [(56,.dc 0x9a60f759c561cae),(58,.dc 0x83d87)]),(22,.s 0 0x20000004002040410420 0x800043800112310 0x20000801001840300510 [(58,.dc 0x71587)]),(8,.ds 0x46 [(21,.c 0 0x20000004002840010020 0x800043800001110 0x20000801040040211000),(23,.s 0 0x20000000040040001430 0x801043800800100 0x801001840811430 [(50,.dc 0x19555d2321023),(58,.dc 0x26e715232f08618c470a823)])])]),(10,.s 0 0x30080802080c10400 0x8801843800010350 0x38985001a80000550 [(5,.ds 0x2a [(23,.dc 0x1544acbc21443)])]),(65,.ds 0 [(58,.s 0 0x20805001800100340 0x20020100040000401020 0x900041a00411360 [(31,.dc 0x9a5d754cff18c2a)]),(22,.c 0 0x20084003400410120 0x801042800312200 0x20981001e80300100),(20,.dc 0x9bd92498a20d82a)]),(63,.ds 0 [(22,.dc 0x1262dca612c46),(20,.s 0 0x10184802400110020 0x800843800813240 0x18981001c80800240 [(33,.dc 0x9ba017fdb961d1e434bc21436)]),(64,.dc 0x20749836)]),(22,.ds 0x498b72984b [(8,.ds 0x46 [(21,.dc 0x26e7658255d23458aa10c23)])]),(20,.ds 0x26e77d8747d162fca213c2a [(4,.dc 0x26a4991e2f8a713836)])]
private def c13a_19 : Cert := .s 0 0x20004a03c08410010 0x8420c0010605 0x8420010001cc0000417 [(48,.ds 0x7f5862980f [(58,.ds 0x2625fcdf19c2a0500d [(0,.c 0 0x10000000800040110021 0x10000400040000401010 0x401840040410201)]),(34,.c 0 0x1000840048110007 0x10011000040400401030 0x10010001000440410227),(60,.ds 0 [(12,.c 0 0x1000840040110007 0x11000240000001010 0x10001200040010207),(55,.ds 0x8c6097f9e46096d378b628885 [(47,.ds 0x5fc0d [(2,.dc 0x16)])])]),(12,.ds 0x2367f985288631342a [(45,.c 0 0x10000000200040010007 0x10000000040000101030 0x1000040110237)]),(5,.dc 0x2315b42a)]),(60,.s 0 0x4020090c00400110414 0x8000240008411204 0x4428080200488401412 [(0,.ds 0x6fc06 [(36,.dc 0x8c6097f5e76e56d55d233f8f6),(30,.ds 0x231825e46e56d3d885 [(34,.dc 0x81df9551172186313423)])]),(36,.c 0 0x4001000a400c8100410 0x11000041000400204 0x100000000c0510416),(30,.s 0 0x200048411414 0x11000040000110204 0x411010000040101412 [(34,.ds 0x25783e017f9e16fd17378a2 [(22,.dc 0x2568c6097e5e46e4b721417)])])]),(59,.ds 0x778a6 [(46,.c 0 0x10000404202408110025 0x10000080440000000614 0x400480602480010413),(58,.c 0 0x100000040000c8410035 0x20800840000110204 0x4208108000c8100013),(63,.c 0 0x48020c8110427 0x10010080842400410200 0x100100900004c0400407),(34,.c 0 0x14800048110035 0x10010080040400410204 0x104100800004c8400033),(5,.c 0 0x8020c8110427 0x10080a42000410200 0x4100902000c0400407)]),(46,.ds 0x99dfe65d723f8de288670bc06 [(34,.c 0 0x4400400110027 0x28004040088001210 0x8428000000488011017),(45,.s 0 0x14000000400808000035 0x40880100606 0x4000000200088110413 [(75,.dc 0x20e6fd1e3f8a221067),(12,.c 0 0x20000400880110035 0x240000011204 0x420000200880001013)]),(2,.dc 0x1f964977470da21c661582a)]),(58,.ds 0x2982a [(76,.ds 0x988df [(12,.c 0 0x10000010800040110003 0x10420000040880001010 0x4200000008c0010213)]),(64,.s 0 0xc000004800848100005 0x41800001234 0x4000010801048011033 [(31,.dc 0x1a23f484)]),(12,.dc 0xa219c06)]),(12,.s 0 0x18010000802c00010220 0x8420c0011007 0x10014200cc0000207 [(4,.ds 0x26128827 [(1,.dc 0x6496a29c0d),(2,.dc 0x81da26491f45cfe3d86612c26)]),(74,.ds 0xa2 [(70,.dc 0x2376491f45cfe3d86612c16)]),(20,.ds 0xa2 [(76,.c 0 0x20010a02c00110001 0x280000408c0001200 0x4080002024c0011003)])]),(5,.s 0 0x10000042c08500020 0x410c0000607 0x10010202cc0410407 [(47,.ds 0x95d7f0580d [(31,.ds 0xfe [(34,.c 0 0x800408110027 0x10000840000410200 0x418000000480400007)])]),(74,.ds 0 [(70,.c 0 0x4000000000c0510424 0x43c00010204 0x400000203cc0100400)])]),(63,.s 0 0x48400c8100407 0x10000043c00400200 0x10010002cc0410407 [(75,.s 0 0x8000000802048510400 0x843c00010204 0x8008000001cc0100404 [(0,.ds 0x7 [(36,.dc 0x25a55d233f8b728806)])]),(76,.ds 0x267 [(37,.dc 0x1534b084),(35,.dc 0x261805ff54c84)])]),(64,.ds 0 [(74,.c 0 0x4000004a028c0100410 0x4043c00000204 0x100014c0110416),(20,.c 0 0x80000148020c0110007 0x843c00010210 0x201cc0000017)]),(20,.ds 0xa6 [(34,.c 0 0x20014800040110007 0x20080040400400210 0x4000800004c0410017)])]
private def c13a_20 : Cert := .ds 0x123 [(27,.s 0 0x484a00088212404 0x40041000810054 0x84004c0040080a02442 [(33,.s 0 0x18001000040008802060 0x41000802416 0x18001000000200010466 [(21,.c 0 0x10000000001000200074 0x18001000040208000004 0x8001000041000010072),(58,.c 0 0x18000000040000810064 0x20000001208010014 0x420000041000800052),(64,.ds 0 [(63,.dc 0x98a5a81de44990b36cbe0a80d)])]),(65,.ds 0x26797de7715b9558fd3dc2f [(1,.c 0 0x21004240008000060 0x204000010c0202400 0x14000400c0212462)]),(63,.ds 0x259819fd [(5,.c 0 0x40801008810060 0x8400c0012406 0x80400010c0800446),(30,.c 0 0x8000004040040802404 0x8080041008802000 0x8080001040010406),(1,.c 0 0x44801008810040 0x80040080012402 0x80c0001080800442)]),(5,.ds 0x1b93d82a [(47,.dc 0x23175d563f4af1bc570d82e),(45,.c 0 0x40201008810044 0x40040012424 0x400010c0800462)]),(30,.dc 0x550f72f0871b017)]),(54,.ds 0x1b7 [(2,.s 0 0x8001404040000112024 0x410080001080010514 0x419480240080202400 [(28,.dc 0x95e017fde1745b65bcfd39456),(22,.ds 0xb6 [(13,.dc 0x8d56f3f4b7)])]),(10,.s 0 0x4000044200000410401 0x8001000041020010120 0xc401040040090000423 [(4,.ds 0x23 [(29,.c 0 0x8001004040080000411 0x11080241020400000 0x10080200080410413)]),(63,.dc 0x98a5d94607791543fc8615c2a)]),(45,.s 0 0x8401080040090102022 0x10011000041020402100 0x10410080200090410002 [(0,.ds 0x1bf09806 [(28,.dc 0x16e3f4e521823),(70,.dc 0x8d56e3f486)]),(4,.c 0 0x1040040020112000 0x11080241000402110 0x100c0200090410002)]),(31,.c 0 0x10001040040000412021 0x110000410a0302110 0x84100400000b0310003)]),(65,.s 0 0x18021004040080102420 0x1000041060002147 0x200002002c0110447 [(56,.ds 0x825d67156e3a8e22d8aa21c36 [(10,.c 0 0x50410047 0x100041020010500 0x100240040000447),(20,.c 0 0x200040410047 0x20000041010112000 0x20100001040100047)]),(21,.s 0 0x40040410007 0x18001004041000000160 0x180010040000c0210067 [(33,.dc 0x9925d55d0e2dcaa0500d)]),(28,.ds 0x266825e6658ff388570d82e [(58,.c 0 0x10000004000040010065 0x20000041010110100 0x200000012c0100145),(20,.c 0 0x1004200040010065 0x20000041010110004 0x210000012c0100061)]),(22,.ds 0xb2 [(75,.dc 0x825d655cf62dca22106e05006)])]),(31,.ds 0xfd [(75,.ds 0x2597f416 [(58,.c 0 0x8000000800020110005 0x41020c00154 0x840080c10041),(10,.s 0 0xa00000010415 0x41020c10144 0x8000040080c00451 [(64,.dc 0x81dfe5b5543fcba214570d817)]),(6,.c 0 0x8000000a00020110005 0x41020002054 0x8000a01080210051)]),(10,.s 0 0x4000000a00000010435 0x41020c10144 0x400000040090c00473 [(63,.ds 0x2577fd56388ba2c807 [(47,.ds 0x17c [(2,.dc 0x7e57a)])])]),(2,.s 0 0x4000000a00000410074 0x41010a12104 0x408000040090e02070 [(20,.dc 0x16e54d2738cba29c6b0bc27)]),(6,.c 0 0x4008400a00020310041 0x841010012030 0x4408400201080000073)]),(6,.ds 0x36 [(56,.s 0 0x4008000200020310045 0x400041000012414 0x4408400240010002443 [(47,.dc 0x5e8eb2bc26)]),(10,.s 0 0x18009004041000000070 0x1000040030000407 0x8000201200010457 [(74,.s 0 0x4008004a00000010054 0x41020010424 0x4408000040010000472 [(33,.dc 0x946077e5e65590f3a8e20b823)]),(47,.c 0 0x800030010407 0x8001000841000010070 0x8409000040000000467)]),(2,.s 0 0xc001004800000010064 0x41010112014 0x8009004201000300070 [(58,.c 0 0x8000004040000110064 0x4000000801200010014 0x4400000840210000040),(33,.c 0 0xc009000040000102070 0x1000041200012004 0x4008000001010210054)]),(64,.ds 0x201 [(63,.dc 0x26196a567f9e4648eb0a806),(74,.dc 0x95de16517c54d2638c851ac26)])]),(30,.ds 0x3dc17 [(10,.ds 0x1e42e856 [(22,.c 0 0x14000004200060400405 0x18001100041020000134 0xc001100040040010423),(45,.s 0 0x40070800407 0x18001100041000000130 0x18001100200040010427 [(74,.c 0 0x4000000240040800430 0x41020810106 0x400000000050010436)])]),(45,.s 0 0x240040c12005 0x11100041020902120 0x8411100000050110027 [(4,.ds 0x23 [(29,.dc 0x791c53bc0e)])])]),(10,.ds 0x1e42e856 [(2,.s 0 0xc000000840000800404 0x11104001000400134 0x8011104240200410420 [(28,.dc 0x251819c66496a55d0e39484)]),(22,.c 0 0x14000004a00220400401 0x18001100041020000130 0xc001100840200010423)]),(2,.ds 0x17 [(45,.dc 0x16a2c8a6),(33,.ds 0x10e [(60,.c 0 0x4000000040010e10004 0x11000001000110114 0x11000040210d00000),(5,.dc 0x81d5643cbe2dcae2106e0a814)]),(47,.c 0 0x840010312004 0x11100001000410134 0x8411100040010602020)])]
private def c13a_21 : Cert := .ds 0x6dd17 [(37,.s 0 0x1440020311424 0x8000002088010115 0x8408000040098001433 [(76,.s 0 0x10000000402008510110 0x42010011403 0x8001000088300513 [(70,.ds 0x236 [(27,.dc 0x37c56)]),(64,.s 0 0x10010001002000310400 0x8000042008011110 0x10018000000098000512 [(0,.dc 0x26281dfd614e32b4a709806)])]),(22,.ds 0xb6 [(55,.ds 0x1bf [(0,.dc 0x1534b0b709806),(10,.c 0 0x40042000410420 0x801002020010014 0x8000841040020000406)]),(10,.c 0 0x2020410025 0x8400000040020000516 0x8008001042080010403)]),(55,.ds 0x6fcdb [(0,.s 0 0x41402020110401 0x42010011030 0x8040000000200431 [(75,.dc 0x25d7fcaa),(59,.dc 0x77db755ceb0a826)]),(64,.ds 0x819be55d2e19c570bc23 [(63,.dc 0x1f977db96dd2b1582e)])]),(64,.s 0 0x10000002028110120 0x42010011407 0x18001000080200527 [(75,.c 0 0x8000000002020110005 0x40040028001514 0x8040042080211401),(4,.c 0 0x4000001000020310415 0x840042008011104 0x4000840040090001413)])]),(35,.s 0 0x10000040400820410025 0x8400010040830103106 0x8408050200000310103 [(27,.ds 0x36857 [(76,.c 0 0x10010400600008202400 0x10408000040800000010 0x418410400800212412),(4,.c 0 0x10480600808202404 0x8000000040800000014 0x8010490440000212402),(46,.c 0 0x8400000000808000426 0x8480440800202004 0x8408480600000210402)]),(10,.ds 0x986568cda555ce72145610c23 [(63,.c 0 0x10000040400000410425 0x10000040820010104 0x8010050000830000503)]),(4,.s 0 0x8000010040830501004 0x10480400820202114 0x10480440010613002 [(76,.ds 0x2016d9a55c96f394aa21c07 [(13,.c 0 0x40800102003 0x10010000440000402110 0x10010010600800410003),(22,.dc 0x2646c56d55d1e2dc8503806)]),(45,.ds 0x16d [(1,.dc 0x1be5c96e5511f3a86c),(0,.c 0 0x40200820410001 0x440830103110 0x8000040400000110111)]),(0,.s 0 0x40440000412001 0x40820103110 0x8000050000830110101 [(21,.dc 0x157478b72a88419c43)])]),(64,.c 0 0x18008000000820300025 0x10010480240030003104 0x18490200800210103)]),(45,.ds 0x97a076fdb1558fd2106311c14 [(76,.s 0 0x10010000600008410400 0x1040000113110 0x10410001400090100512 [(0,.ds 0x2628de075c96d3f8e309806 [(48,.c 0 0x41040000102401 0x400000040010403110 0x40200010411401)])]),(22,.ds 0x9758654cfe2c8a61ac560a826 [(29,.ds 0x97de75a9573f4eb0b806 [(48,.dc 0x231791b96dd8755085),(55,.dc 0x975e45b954218570a827)]),(60,.c 0 0x1001040000100407 0x401080040080400110 0x80200080410407),(0,.c 0 0x8000001040000102421 0x400080040080402110 0x80200080410421)]),(13,.s 0 0x10080600000110124 0x40088012015 0x8410080200088000113 [(48,.dc 0x6082f)]),(0,.ds 0x8dde45b5533fce32145609806 [(75,.dc 0x969773f8ec),(8,.ds 0 [(31,.dc 0x3f82a)])]),(10,.ds 0x56 [(60,.dc 0x257805e16d843)])]),(12,.ds 0x63 [(2,.s 0 0x8400084000400110134 0x4000041040000011004 0x44080c1000480200110 [(52,.dc 0x251819e7759b1689570bc23),(46,.dc 0x25179dd76c577)]),(8,.ds 0x46 [(76,.c 0 0x10000011400400010003 0x10400040040000001110 0x8040040480211003),(31,.ds 0xfd [(75,.dc 0x25e805fd),(52,.dc 0x688ad)])]),(31,.c 0 0x10001040440400010021 0x110000400a0301010 0x84100500004a0310003)]),(10,.s 0 0x41440020010404 0x10011004000008410134 0x18411054040010400422 [(0,.s 0 0x10000040400000410421 0x408080040010010110 0x4080c5000080000511 [(52,.c 0 0x10009000040000400031 0x110800400a0000500 0x18090000080010411),(29,.s 0 0x1400020010431 0x11004040000410000 0x419004000080400431 [(75,.dc 0x25d805ff6fdb63fc27),(55,.ds 0x2337e5b6550850bc23 [(59,.dc 0x1df)])]),(64,.ds 0x25a [(59,.dc 0x77db9)])]),(55,.ds 0 [(59,.c 0 0x10084400028400424 0x408000040030000014 0x418090400000010412)]),(31,.ds 0x25a689773f4eb [(4,.dc 0x262976066c5a55c9573f8ea)])]),(59,.ds 0 [(2,.s 0 0x10480400080710004 0x40408012134 0x410490000498400130 [(63,.dc 0x7f5a265d163f4e3),(50,.c 0 0x10484040408502000 0x400000440000012114 0x10480400410610004)]),(58,.s 0 0x10010484440000400020 0x4000000400a8100110 0x410490400080510012 [(28,.dc 0x99e076fd773f4e52888608c06),(0,.ds 0x23381d773f8ef2c84708c06 [(55,.dc 0x1d76fd963a8b72882e)])]),(55,.ds 0x1be [(5,.ds 0x3ac2a [(21,.dc 0x2c8ae)]),(50,.ds 0x64976 [(21,.dc 0x2c8ae),(29,.ds 0xeb [(4,.dc 0x26)])])]),(31,.c 0 0x10000040440400412021 0x100000400a8302110 0x4100500004b0310003)]),(2,.ds 0x1e43f816 [(50,.c 0 0x44040408112000 0x410000440000402114 0x10040400410610004),(5,.c 0 0x4000040400408410024 0x400010040010112104 0x4408051000488300100)]),(31,.c 0 0x10001040440400412021 0x110000400a8302110 0x84100500004b0310003)]
private def c13a_22 : Cert := .s 0 0x10020000c00828d00120 0x8420000840050803042 0x8400010200a68110142 [(21,.s 0 0x8000000440800200064 0x4000000800a48001015 0xc000010840240010063 [(70,.c 0 0x4000000c00248410025 0x400000040800011144 0x4400000800a48200141),(22,.ds 0x2d843 [(75,.dc 0x25f5f957438f62c8ad21806),(65,.c 0 0x10000000000840410027 0x10040800200100 0x100040240210007)]),(65,.ds 0x8315337c46 [(2,.dc 0x251825c755d0d3d8db19c43)]),(8,.c 0 0x4000000800a40210005 0x440800001134 0x8000010c00240010133)]),(10,.s 0 0x10010100400838c00420 0x8400000040820800152 0x18010110640200010462 [(47,.s 0 0x4000000800828400425 0x408000040830000154 0x4408000800000010553 [(75,.ds 0x9797a558db2dc43 [(0,.c 0 0x8000800800410051 0x840020010500 0x8008000040800000451)])]),(2,.ds 0x97a578c6017fd563dcdb2e814 [(46,.ds 0x1f95c8bf [(28,.dc 0x944e311c27)])]),(30,.ds 0x95a31805fe71cf6378570bc06 [(76,.c 0 0x40050c00403 0x428000040808000110 0x428010200840010413),(1,.dc 0x5a80d)]),(0,.s 0 0x8000400820c00071 0x430080040830800400 0x438090200200010451 [(8,.dc 0x233839775511e388ba10c2f)])]),(56,.s 0 0x4000000a40828c00044 0x420000000830103114 0x420010040000d10152 [(46,.s 0 0x428000400820900150 0x20100040818803001 0x408100200008010151 [(1,.dc 0x25775dc15bc0d),(2,.ds 0x14 [(23,.dc 0x2337e5562f86710c23),(65,.dc 0x825d6)])]),(63,.dc 0x959fe5fd533d8e237cba2c806),(0,.s 0 0x10800860900051 0x400240830813000 0x500200040010051 [(22,.dc 0x1d671d6d55cb72146e10c23),(8,.c 0 0x20400800840800001 0x420000040810003110 0x410240050013001)]),(58,.ds 0x1d636cba [(30,.dc 0x959533d8e2378b2)]),(30,.ds 0x5b5533d8e22f0b20580e [(74,.ds 0xe3 [(22,.dc 0x2565a8260500d)])])]),(0,.ds 0x20609c07 [(70,.dc 0x8c5d7),(75,.ds 0x25a [(22,.c 0 0xa40240412001 0x20000040820102110 0x8020000800a40110011),(46,.dc 0x97d1c3a8a711c3609806)])]),(2,.ds 0x9817 [(70,.c 0 0x440800d02064 0x400000840048803100 0xa00a48411044),(75,.ds 0x25a [(22,.c 0 0xa00240410004 0x20000040800112114 0x8020000800a40100110),(46,.c 0 0x8000000040800902044 0x480440008803110 0x480600a00010144),(64,.dc 0x7f8a2)]),(64,.dc 0x949fe5e8df2e8a7210360bc14)]),(4,.ds 0x26 [(29,.c 0 0x4000000400860400050 0xa40a20011000 0xc000010a00240010052),(64,.dc 0x252)]),(64,.c 0 0x8008400200820900160 0x4000000840a78803000 0x4008410a00248010142)]
private def c13a_23 : Cert := .ds 0x63 [(31,.s 0 0x20010e02020b00140 0x20000840400811007 0x408010202480010147 [(58,.ds 0x25e95e3683d7f2fc840500e [(76,.c 0 0x410c40000900041 0x420000040080801110 0x20400000080011043),(5,.ds 0x2a [(29,.dc 0x95a31825d669d773b08703406)]),(4,.ds 0x27 [(23,.c 0 0x8000010040080800007 0x10000440000901110 0x10000400080110107),(47,.ds 0x17a [(29,.dc 0xee)])])]),(5,.ds 0x2312b42a [(29,.c 0 0x10a02400010061 0x10000442020011000 0x4100004004a0000063),(74,.ds 0x2578257e2fc840dc14 [(1,.c 0 0xe02400900160 0x10000840080a01000 0x10000202480210142)])]),(4,.s 0 0x10c40400900047 0x100000400a0a01010 0x100002004a0210047 [(37,.ds 0x4b8aa05c0d [(8,.dc 0x20611807)]),(8,.dc 0x1e75dd6a3f4ad21847),(74,.dc 0x95a016957c54cea2a82605c0f)]),(64,.s 0 0x10a00420810007 0x11000042020901100 0x19000002480310107 [(6,.s 0 0x14000010a02020100044 0x10000000040420011007 0x4008000202480210043 [(75,.dc 0x25a5fd16)])]),(74,.ds 0 [(60,.ds 0x1e6 [(45,.dc 0x25783de12fc840500d),(52,.dc 0x825a23b0ad)])])]),(65,.s 0 0x18001105402420300020 0x1004042040001047 0x18000110200640010067 [(58,.ds 0x98a5a83192619763b8a61182a [(56,.c 0 0x20001400060100047 0x20110040000001100 0x100040040011047)]),(8,.ds 0x46 [(76,.dc 0x9912e),(56,.ds 0x1a35592b2b48419843 [(34,.dc 0x715542a88619c1603806)])])]),(30,.ds 0x3dc17 [(45,.s 0 0x4000001000040810035 0x80240000011104 0x8400080200040000133 [(29,.dc 0x95cea),(20,.ds 0xa6 [(0,.dc 0x25a8dde66e56d2f0a221427)])]),(37,.s 0 0x4008001002060a10011 0x8000000042000111120 0xc408000000040100133 [(2,.dc 0x25d94a3181df97152f0b814)]),(8,.s 0 0x4008401000040a10005 0x40400011134 0x8408410000440000133 [(50,.c 0 0x4000000040400a10007 0x408000040040001110 0x8004000440011007)]),(34,.ds 0x116 [(50,.dc 0x23781d9545cf62181603806),(60,.c 0 0x4008001000060310015 0x80040400811004 0x4408090000440800013)])]),(8,.ds 0x46 [(76,.ds 0x26175916 [(63,.dc 0x805fd6880e)]),(56,.ds 0x1d670516 [(63,.c 0 0x4000000802400810007 0x11442000011100 0x8011400400000107),(2,.ds 0x2525dd6e4b817 [(47,.dc 0x8da0175d855e9532b48409814)]),(74,.dc 0x95e36805d75f15321426)]),(2,.s 0 0x4011401002000a10104 0x8000000040400011024 0x8011414202600000120 [(47,.c 0 0x4000000800400010134 0x8400000040000011004 0x8408001000400200130),(46,.ds 0x176 [(37,.dc 0x9752f0b826),(4,.dc 0x96427)]),(4,.dc 0x96427)]),(34,.ds 0x116 [(50,.c 0 0x4000004000400a00011 0x10004440000001100 0x4010000400400010113),(60,.c 0 0x4008001c00000a00011 0x400000840400801102 0x4408010000600010113)])]),(2,.s 0 0xc001104800000900024 0x8401440000201004 0x8009515600200310020 [(37,.s 0 0x4000001402000310044 0x8000100040000011034 0xc008100042000000060 [(23,.c 0 0x4000001400000910034 0x10000042000011004 0x8010100402000100030)]),(34,.s 0 0x4000001400400b10044 0x8001100040000011034 0xc001114040600800060 [(47,.dc 0x7f5855e8ad),(63,.dc 0x96a5181dc5689925dd53)]),(4,.s 0 0x401440000310044 0x4000080800000811014 0x4000494a40200800040 [(64,.ds 0 [(75,.dc 0x975d16e56f43cbe)])]),(6,.ds 0x257715a2609725bca221036 [(47,.dc 0x187)])]),(34,.s 0 0x1c00420b10041 0x10011104840000011020 0x18411114000400800063 [(33,.ds 0x25f95a318055442cbc21426 [(63,.dc 0x96a5181d7754d0d3b00e)]),(4,.dc 0x26197e56805c16515721423)]),(6,.ds 0x36 [(56,.dc 0x256805fe759c1),(64,.ds 0x97a5780485 [(63,.c 0 0x4008005802020100041 0x8001004842200001020 0xc009010040000010063)])])]
private def c13a_24 : Cert := .ds 0 [(58,.s 0 0x810c40000900150 0x40078810007 0x9040002c0010157 [(22,.s 0 0x10020804000020500134 0x10000000840260010005 0x420810800240110113 [(56,.c 0 0x10800060110007 0x400400040020400114 0x500040040410003),(31,.c 0 0x100004108000a0100005 0x10400000040020400134 0x400040080410023)]),(70,.s 0 0x10000800440000810064 0x400000000068110104 0x9040402e8900040 [(47,.dc 0x991df5f9573b0da288860dc06),(0,.c 0 0x10000404400040110021 0x10000804040020800140 0xd000402c0810041)]),(76,.s 0 0x10000800c40000810040 0x20010800208110110 0x20800040098900152 [(30,.c 0 0x400040048910001 0x10010000040000800110 0x10010410000050010003),(0,.c 0 0x20410c00080900001 0x20800040010800150 0xc00000280010151)]),(65,.ds 0x20e [(5,.ds 0x20c695563fc8510c2a [(28,.dc 0x83ddf54cfd3d8a72104705806)]),(6,.dc 0x831df55c860dc1603806)]),(5,.s 0 0x800440000910064 0x2e8010105 0x8100402d0800043 [(47,.dc 0x5f017)])]),(30,.s 0 0x10000804040060f02020 0x40408802517 0x810200460310407 [(28,.s 0 0x4002040110425 0x10010180042410010000 0x10010180200440000405 [(4,.ds 0x26 [(2,.dc 0x715955bd2f388a611c14),(8,.dc 0x989c55bc47)]),(8,.dc 0x989c55bc47)]),(37,.ds 0x12b [(4,.s 0 0x2060310407 0x800042008810110 0x800040040800407 [(22,.ds 0x2c8ad [(29,.dc 0xee),(20,.dc 0xa6)])]),(56,.s 0 0x40060b00407 0x10100042008c00100 0x10100000040410407 [(70,.ds 0x778ee2e8b22b8a615c07 [(2,.dc 0)])]),(64,.c 0 0x2048110427 0x800042020810100 0x8800040040a00407)]),(56,.ds 0x1c75a80d [(2,.ds 0x81c16 [(21,.dc 0x2dcaa),(20,.dc 0x2337656d2dca2)]),(64,.dc 0x2077656d3a8aa2885603806)]),(64,.ds 0 [(63,.dc 0x985fe3aca2)])]),(31,.ds 0x458fd [(52,.s 0 0x810040000910044 0x428010535 0x8800040480a00471 [(13,.c 0 0x10000000040400402065 0x10000040088102110 0x10010000480110045),(22,.c 0 0x400a0300405 0x10000000040400400130 0x10000010000480410425),(76,.dc 0x20f)]),(10,.ds 0x56 [(22,.c 0 0x100000008020a0010407 0x400000842000410130 0x240080400427),(2,.ds 0xa816 [(6,.c 0 0xa02008010070 0x10000442000010404 0x410000400090000474)]),(6,.s 0 0x10000800c42000010060 0x8020b8010403 0x8800240080000443 [(4,.ds 0x27 [(1,.dc 0xd)])])]),(2,.ds 0x16 [(6,.s 0 0x800c02000110064 0x20000842418012010 0x28800000488200054 [(45,.dc 0x8256f09814)]),(5,.ds 0x2a [(21,.dc 0x17a55d2b2bc840b814)])]),(6,.ds 0x36 [(64,.c 0 0x802428110071 0x8800a42010212000 0x8800200480200073)])]),(10,.ds 0x56 [(22,.ds 0x9923365d563b0b221414 [(55,.c 0 0x4a02220400025 0x400080040020000414 0x400090a02200010413)]),(2,.ds 0x649760a816 [(56,.ds 0x5e96a55d2b2fc840dc14 [(4,.dc 0x805de705a25dd562f8570d827)]),(55,.s 0 0x10084e00008010404 0x10042200810044 0x410080440010800440 [(4,.dc 0x201779b95dd562f8570d827),(5,.dc 0x8c607779b95dd562f8570d82f)]),(6,.c 0 0x842018010060 0x410000c02000010414 0x10014640200000464)]),(6,.s 0 0x4a02008010071 0x10010180442000010400 0x10410190400010000473 [(33,.c 0 0x10000000440000000423 0x8800040038000050 0x8800000200010453),(29,.ds 0x805fe779b965d7c5c8ea0bc07 [(45,.c 0 0x100440020000421 0x800240000000050 0x900200000010463)])]),(55,.ds 0x1be [(50,.dc 0x8c6017fddf6e4eb38c8509c06),(5,.dc 0x3ac2a)])]),(2,.s 0 0x800400000310154 0x10100040410412024 0x10914200600400170 [(47,.dc 0x17a368ad),(37,.s 0 0x440000d10064 0x28800002008010114 0x28800040010e00050 [(70,.dc 0x714af)]),(23,.c 0 0x10180400400110024 0x800040008810114 0x10994240600800000),(27,.dc 0x2017f8df)]),(34,.ds 0x116 [(50,.s 0 0x4000408c00051 0x10000440030902100 0x10000400420110153 [(21,.c 0 0x400400410043 0x800040008210110 0x804040400200043),(70,.ds 0x2352f884 [(55,.ds 0x6f9975c8ea37cb628807 [(6,.dc 0x37)])]),(55,.dc 0x1bf550eb2dca2)]),(6,.ds 0x36 [(56,.c 0 0x20000c00428310001 0x8800840010012050 0x428810000408000053),(64,.s 0 0x800428110071 0x8800840000212000 0x8810000410200073 [(33,.ds 0x434e3 [(1,.dc 0xe)])]),(55,.dc 0x8c5df38c8509806)]),(55,.ds 0x1be [(5,.ds 0x3ac2a [(21,.c 0 0xc00400410023 0x800840008210000 0x810040600200003)])])]),(55,.ds 0x1be [(50,.s 0 0x804000028f00000 0x8000040010802051 0x8800000020310053 [(46,.c 0 0x4440020b02041 0x800040018802010 0x804000000010053)]),(6,.s 0 0x8800400020100070 0xa42238002001 0x8810a02208010053 [(21,.dc 0x77d544ad0b36caa0b806)]),(5,.ds 0x3ac2a [(21,.dc 0x2c8ae)])]),(6,.ds 0x36 [(56,.c 0 0x28000c02028310011 0x800a42010012040 0x428810200008000053),(64,.s 0 0x8800000028100070 0x4a42230002001 0x8814a02200010053 [(21,.c 0 0x4802008010063 0x800842000210010 0x810040200200043)])])]
private def c13a_25 : Cert := .ds 0 [(58,.ds 0x75cf7 [(31,.c 0 0x20000400080110025 0x400040028410144 0x20410040090400043),(33,.ds 0x42c36 [(8,.c 0 0x10020000400000400027 0x8020001040010000100 0x8000001000200010107),(2,.dc 0x20f7455621014)]),(2,.c 0 0x404000048410064 0x11440010110104 0x8000511400040100140),(6,.dc 0x99e5f759c765ce3214360bc06)]),(31,.ds 0x1173f436 [(75,.c 0 0x200004400a0302401 0x42408402144 0x20000200480410445),(52,.c 0 0x10001000040400402065 0x10000400a8302500 0x10000480310445),(2,.ds 0x790ad0a816 [(10,.c 0 0x1000202008410144 0x440010010424 0x1000402080000560)]),(10,.c 0 0x10001000440080400423 0x1000242038000140 0x202080010543)]),(10,.s 0 0x18000100442000410420 0x2068010147 0x8000114240240000447 [(28,.ds 0x2666095338c2e [(60,.c 0 0x1000040050000045 0x1001440000000500 0x1600240010445),(8,.ds 0x12f11c14 [(0,.dc 0x26183dc161d2c438f60a806),(30,.dc 0x1c55bcf6)])]),(60,.c 0 0x1000040048400047 0x1001440020000500 0x11600240010447),(48,.c 0 0x20001000060000407 0x20000042008400160 0x240240410467)]),(2,.s 0 0x8001101400000310024 0x42410012144 0x8001114202600000160 [(27,.ds 0x97e0e79dc1458f73782f [(37,.dc 0x20971d544acf636c850d816)]),(22,.ds 0xb6 [(75,.dc 0x5512b3d8b72146c10c17),(30,.c 0 0x1001040040312004 0x1110042400402120 0x104200440410024)]),(30,.ds 0xf6 [(56,.dc 0x715a25bcae)])]),(34,.ds 0x117 [(33,.dc 0x99de4438b7218370bc06),(30,.c 0 0x8001015040040112003 0x10001100040428402120 0x10000100000450610023),(6,.c 0 0x1001440420302041 0x18001104040018002020 0x18000114000400010063)]),(30,.ds 0x4acf7 [(45,.s 0 0x10000000200068410003 0x18001100040030102020 0x8001101000040110023 [(8,.ds 0x47 [(56,.dc 0x71587)])])]),(6,.c 0 0x4020001602228300001 0x8021004040010002060 0xc001014202208010063)]
private def c13a_26 : Cert := .ds 0xfd [(52,.s 0 0x10040000d10044 0x428010535 0x8000040480e00471 [(13,.c 0 0x10000000040400402065 0x10000040088102110 0x10010000480110045),(76,.dc 0x75c23),(74,.ds 0x257 [(5,.c 0 0x420c00164 0x100000400a0300404 0x10010000480310560)])]),(75,.ds 0x965fd45816 [(58,.dc 0x976015f1573f8bf2dc840dc06),(10,.ds 0x56 [(22,.dc 0x5f16d55d2c3f8b721006),(6,.dc 0x97e015f16d55d2c3f8840dc06)]),(6,.ds 0x36 [(64,.c 0 0x802428110051 0x10000842080012004 0x18000200480200055)])]),(10,.s 0 0x8020b8010407 0x400000842000c10150 0x8000240080c00447 [(5,.ds 0x2315c8eb36c2a [(28,.c 0 0x4008000e00000010045 0x42000010524 0x4008000240090000461),(74,.ds 0 [(64,.dc 0x9497a558ff2e8570d82e05c0f),(70,.ds 0x233 [(29,.dc 0x235558fd)])])]),(46,.s 0 0x10000000440020010404 0x4000000202008010155 0x4400000242090000443 [(23,.c 0 0x10000000440080800407 0x401000042008800110 0x1000202088010407),(63,.dc 0x945e7)]),(74,.ds 0x79cba [(64,.ds 0x206 [(1,.c 0 0x8000a02020810140 0x4000000842000010410 0x4008000200080000552)])])]),(2,.s 0 0xc40010b12004 0x2408410174 0x408000040490e02070 [(45,.c 0 0x4000000200008c10044 0x440010112134 0x400000400080d00170),(74,.c 0 0x4000000802400e10044 0xc42010112130 0x408000400480500174)]),(34,.ds 0x116 [(6,.c 0 0xc00420310071 0x4008000840018012000 0x4408000000488000073),(60,.ds 0x1e4 [(23,.dc 0x95e017fde121806)])]),(6,.c 0 0xc02020310071 0x4008400a42018012000 0x4408400200088000073)]
private def c13a_27 : Cert := .ds 0x56 [(22,.s 0 0x4802040400427 0x408084842000000110 0x408090200240010517 [(74,.c 0 0x802060010406 0x401100842000410130 0x1114240240400426),(48,.ds 0x187 [(29,.c 0 0x1802060010403 0x1100842000410030 0x1100240240400423),(55,.c 0 0x1000040040400427 0x1000a42200010010 0x1a02240010407),(70,.dc 0x2336157f5bd544bd0f21c43)]),(29,.s 0 0x4a02240410401 0x8001100042020010020 0x8401110840240000423 [(4,.dc 0x25d791c15fd544bd0f21c26)])]),(60,.ds 0x791762e816 [(30,.c 0 0x1000040070800407 0x4009001040008000110 0x4008011200040010407),(6,.c 0 0x1010c40000000407 0x4009001040038000050 0x4008001200200010457)]),(2,.s 0 0xc000001c02040010404 0x408000842010010150 0x408014600240000554 [(5,.ds 0x8c5873682a [(23,.dc 0x2575512b36cbc21443),(74,.c 0 0x10402000010164 0x4000000840250010404 0x4008010a02240000540)]),(23,.c 0 0xc000101040000810404 0x8000402048010114 0x8008114640240000410),(27,.ds 0x1863dcda [(75,.c 0 0x8000000a40008010044 0x402240010414 0x8008000440040000450)])]),(30,.ds 0xf7 [(45,.c 0 0x4000001040040800431 0x8400000040038000102 0x8400000200050010433),(37,.c 0 0x4000001002040810431 0x8000000042038010102 0x8408000040050000433)]),(6,.s 0 0x104802028010421 0x4008001842000010050 0xc408115000010000473 [(33,.c 0 0x4008001400020010051 0x40208010420 0xc408000040010000473),(45,.c 0 0x4000001600020010041 0x40008010430 0xc400000240010000463),(46,.dc 0x98a517e5c75c95736c570d823)])]
private def c13a_28 : Cert := .ds 0x458f7 [(50,.s 0 0x4000004000428c00045 0x440030102114 0x4000000400400910153 [(21,.ds 0xf72bc26 [(8,.c 0 0x4000000440040600001 0x40400010116 0x4000004000440210007)]),(63,.ds 0x207 [(30,.c 0 0x4040048912007 0x10000040420c02100 0x10000000450410007)]),(30,.ds 0xf7 [(8,.c 0 0x4040040c12005 0x4000000040400802110 0x4000000000450010007)])]),(60,.ds 0x79016 [(23,.ds 0xba [(46,.dc 0x8cde7434df2f08503806),(20,.c 0 0x11040040910007 0x4000080040600800010 0x4408080000440010017)]),(6,.ds 0x36 [(64,.s 0 0x1001000420300047 0x4009000040018000010 0x4008010000608010057 [(47,.c 0 0x4001000840408100051 0x1000040030010006 0x4008001000400210057)])])]),(2,.ds 0x16 [(6,.s 0 0x1400400310074 0x4000000840218012004 0xc400010800608000070 [(63,.dc 0x25e7f5a26157a)]),(56,.ds 0x1c1 [(63,.s 0 0x11400410d10004 0x4000000840048012004 0x4008000800458c00000 [(8,.c 0 0x4000000c40040812004 0x10040410402100 0x8001400450410004)]),(74,.dc 0x8ce0771da25e9173d8b72b486)]),(5,.ds 0x2a [(21,.c 0 0x4000000c40248400020 0x10040400010104 0x4000001800648210004),(48,.c 0 0x800258d10004 0x10000040400012124 0x10001800648100120)])]),(6,.ds 0x36 [(56,.c 0 0x1c00420310043 0x4008000840018012010 0x4408010000408000053),(64,.ds 0x26195e0154ce337c841ac26 [(63,.ds 0x7fd7c [(33,.c 0 0x8000000040400102063 0x4008001040038002000 0x4008001000600010043)])])])]
private def c13a_29 : Cert := .s 0 0x10011105440020f02020 0xa42208812111 0x18411114a02210410023 [(77,c13a_18),(9,c13a_19),(36,c13a_20),(54,c13a_21),(35,c13a_22),(12,c13a_23),(59,c13a_24),(65,c13a_25),(31,c13a_26),(10,c13a_27),(34,c13a_28),(6,.ds 0x36 [(56,.s 0 0x408001400020300054 0x4000000a42038002005 0x4408010a02008010053 [(58,.c 0 0x4000001c00028110005 0x400400040000010054 0x4000410840018000043)]),(2,.s 0 0x408000400000310054 0x4000000a42218012004 0xc408015a02208000050 [(5,.dc 0x7f5a62b42a),(55,.ds 0 [(60,.ds 0x2317fde66096d43427 [(47,.dc 0x1855e8ad)])])]),(64,.ds 0x201 [(74,.s 0 0x4000000842000210042 0x802030112030 0x14240200100072 [(63,.c 0 0x4008004040000100060 0x842230002000 0x4008010802200010042)]),(63,.c 0 0x8001004040000102063 0x1010842238012000 0x8011802200010043)])]),(30,.ds 0x3dc17 [(37,.ds 0x12b [(4,.c 0 0x4000001000060310015 0x42008c10104 0xc000000040050c00013)]),(45,.ds 0x16a [(29,.c 0 0xc000001000060000003 0x401000040020400030 0x1000240040410023),(20,.ds 0x2612c8a6 [(48,.ds 0x2336140f [(28,.c 0 0x1000040110035 0x1000040010010004 0x1000200040000031)])]),(48,.ds 0x2316140f [(28,.dc 0x261805c161d6d3d8e221406)])])]),(2,.ds 0x16 [(50,.c 0 0x4040018b12004 0x410000400000410114 0x10000440010e02000),(60,.ds 0x1e4 [(23,.c 0 0x4001001040000810004 0x10000400008110114 0x11010640200100000)]),(56,.s 0 0x4010101400000e10004 0x842018112104 0x10110e02008500100 [(58,.c 0 0x10c40010d10004 0x4000401000008010114 0x4400401040010c00000),(4,.dc 0x20170426)]),(5,.ds 0x2a [(21,.c 0 0x90c00008410124 0x4000000042200010004 0x4000091c02200200100),(48,.ds 0x233614da [(28,.c 0 0x802000110124 0x8401040010010004 0x8401a02200100100)])])])]
private def c13a_30 : Cert := .s 0 0x10011104c02000610020 0x800000803d00011054 0x18c11114001c00400066 [(77,.ds 0x26f57535 [(36,.s 0 0x24040889000200040 0x31104888100400030 0x15144001000410060 [(38,.c 0 0x20000004804000410060 0x20040801100010010 0x20020040005000200040)]),(39,.c 0 0x20000004002c00410060 0x180000a100011010 0x20001800008c00200040),(65,.dc 0x1f6)]),(43,.s 0 0x14000800480000410064 0x200040000d08011005 0x4200840080c08200041 [(36,.ds 0x986577d9b657126368af2140d [(2,.dc 0x95a2e81df15752341c84),(64,.ds 0 [(75,.dc 0x2077c55d48d0721006)])]),(1,.s 0 0x14011100480000600020 0x200000080d08001000 0x10211100400c08410022 [(6,.ds 0x37 [(27,.dc 0x986017d9e1779c15c91e0d82f)])]),(64,.ds 0x25a [(62,.ds 0x1f777cde0dc06 [(34,.c 0 0x14000040000400010065 0x10000080108211004 0x4010140000500200041)])])]),(65,.s 0 0x403c00210044 0x201104000108011025 0x8201104007c08000063 [(76,.ds 0x99e29839de695374b1172dc37 [(27,.dc 0x264825f67652e21436),(0,.c 0 0x10020000404c00400041 0x20010003900011000 0x10007400210041)]),(52,.c 0 0x20000004c08400065 0x4020800000900201000 0x4000810004400210045),(22,.ds 0xb6 [(36,.c 0 0x4000004000000610025 0x20000001100010004 0xc020000005000200003),(62,.c 0 0x4002c00410027 0x4020800002100010000 0x4020800000c00200007)]),(62,.ds 0x1f6 [(34,.dc 0x1e665917)])]),(74,.ds 0 [(39,.s 0 0xbc00200044 0x405104008100400034 0x5114003c00410062 [(71,.c 0 0x801004003c00400060 0x400100000a100201000 0x4800010009c00210042),(12,.c 0 0x4001004002c00200060 0x40100400a900001014 0x10008400011066)]),(38,.ds 0x135 [(52,.c 0 0x4800040004800400064 0x800010000900011014 0x4000050004000210040),(70,.ds 0x233 [(12,.dc 0x71d7a4dd2e478ad19c360bc14)])]),(62,.ds 0x1f6 [(64,.c 0 0x4000000803c00210044 0x11004802100011030 0x11014001c00000066)])]),(59,.s 0 0x10010004c0a000610020 0x200140802508010011 0x610150408408200003 [(2,.s 0 0x200004c0a008200004 0x410100008500400034 0x210114802408410020 [(38,.c 0 0x804806008410064 0x410000c02100210010 0x10810404000200044),(6,.ds 0x1a26497a5dd3f458ad21036 [(27,.ds 0xda [(52,.dc 0x1a6)])])]),(38,.ds 0x137 [(69,.c 0 0x10000004c06000600060 0x804802100000010 0x10000810004000410062),(6,.c 0 0x4c06008200021 0xc00804802100000050 0x800810004008010063)]),(6,.s 0 0x200004c02400200061 0x1041010480a100000010 0x10210110008400010063 [(27,.ds 0x998df [(64,.dc 0x2676999245cda2b4840a80e)])])]),(27,.s 0 0x10810004c08008200004 0x10c00000003d00000054 0x1001040bc00210042 [(5,.ds 0x2a [(47,.c 0 0x804408010066 0x804000801900010000 0x804000005c00200046),(38,.s 0 0x800040404808000024 0x800010003900010006 0x40004108210002 [(6,.c 0 0x800000403800200044 0x800000004108000024 0x10007808010062)])]),(38,.ds 0x985b74dd1c [(37,.c 0 0x10800000002008010044 0x410000402100210010 0x18810000404000200046),(36,.dc 0x25e805362b4870d80e)]),(54,.ds 0x1b7 [(37,.dc 0x26296a076c5774fd2e378af)])]),(39,.s 0 0x10000004008000610025 0x3d00011054 0x840001000bc00200043 [(71,.ds 0x8fd2c [(54,.dc 0x239791b747087)]),(54,.dc 0x1e44b11c21c17)]),(0,.ds 0x2396dc07 [(36,.c 0 0x10000044804000410061 0xc10000801100010010 0x410040004100200041),(38,.ds 0x137 [(35,.c 0 0x800040c00800210001 0x800000004900401070 0x8400050804000410061)])]),(38,.ds 0x135 [(52,.c 0 0x10800040004800400064 0x800010000900011014 0x50004000210040),(70,.ds 0x231 [(54,.dc 0x8cde765d2f498b719814)])])]
private def c13a_31 : Cert := .ds 0x8e63556d173f4db0dc0d [(52,.s 0 0x4200050000008010005 0x800000104400411074 0x4200040104488600061 [(65,.s 0 0x10005000104000410064 0x4200010000408010105 0x4205000104488600041 [(12,.dc 0x2568a60f7c5e159d1619c06)]),(76,.s 0 0x10000010004400410040 0x4840100008011110 0x10004840104480601040 [(0,.s 0 0x1000000000c000410001 0x10100400010150 0x10c480200051 [(12,.ds 0x985f76dda24f1374588618c23 [(8,.dc 0x47)]),(64,.dc 0x985f777db6689160d823)]),(39,.c 0 0x10000000108400400140 0x10200000008088201010 0x200010000480210140)]),(64,.s 0 0x4840104008011024 0x4000010000400010155 0x4004840104480201051 [(71,.ds 0x23f [(74,.c 0 0x10004400010140 0x811000100000011020 0x11000104480200160),(0,.dc 0x77d62458670d806)])]),(39,.s 0 0x108008411024 0x4200050000400010145 0x4200040008488201041 [(71,.ds 0 [(60,.ds 0x1e6 [(12,.dc 0x67)])]),(4,.ds 0x27 [(69,.c 0 0x10100400410044 0x1800008000011114 0x1800108480600140),(54,.c 0 0x1010008400010005 0x5000108008401110 0x4000100480611005)])]),(8,.c 0 0x4000040104400410025 0x800810000000011114 0x4800840004480201011)]),(65,.s 0 0x10000020406000410067 0x20220028003408010100 0x20000005480200147 [(74,.c 0 0x20402400210144 0x5020105000411024 0x5000106480400162),(44,.ds 0x26177d62 [(12,.c 0 0x201000400000210065 0x20000102000011104 0x221000100080001063),(46,.dc 0x9a62e799674acaa10c2e0500d)]),(12,.ds 0x45867 [(8,.ds 0x46 [(0,.dc 0x2644acff2a88510c2e),(2,.dc 0x19a4ac14)])])]),(36,.s 0 0x10800020901000410064 0x2440002088c008010111 0x3480000000d088200045 [(75,.s 0 0x800002098c008010001 0x800020801000410154 0x80000008c088600045 [(64,.ds 0x23b6dd7e4dc4605007 [(62,.dc 0x1f710c06)])]),(1,.ds 0x94a3b7995f48cb62a8470b80d [(44,.ds 0x166 [(76,.dc 0x81d6256d2636cb22bc43),(64,.dc 0x8e60779db659d5b498db10c2f)]),(64,.dc 0x2617d9e16d95b4982f)]),(62,.s 0 0x30005020000000410064 0x4000020889008010115 0x4005000888088600061 [(54,.c 0 0x24000020008008410025 0x404060081000010114 0x24004040009080200001)]),(54,.c 0 0x3480002010c008400025 0x10c00060081000010114 0x2400004000d088210001)]),(64,.s 0 0x24004868906008010040 0x800020882400011017 0x4840104480200047 [(75,.ds 0x25e [(8,.ds 0x25a19843 [(71,.dc 0x97d624586311c06),(51,.dc 0x97a077c5b1458aa18c46)]),(54,.dc 0x966077c5aa5891637806)]),(5,.ds 0x9bc2a [(74,.ds 0x946066c5624dd1611837 [(62,.dc 0x94a077c5ab2a8360b80d)]),(8,.c 0 0x20000008906400010027 0x810020882000011100 0x20010000004480200107)]),(8,.ds 0x19843 [(71,.c 0 0x8906400010003 0x811000802000011100 0x11000004480200103)])]),(2,.ds 0x12f11814 [(47,.c 0 0x4400000800408010154 0x204008104000411024 0x404000104480601170),(44,.s 0 0x8001800100008410064 0x48a000210104 0x8401800508080200040 [(4,.dc 0x5892c36cad18c4608c17),(12,.dc 0x25a5892e18c46)]),(22,.c 0 0x4000008000400610034 0x800180008e000010104 0x840180000c480400030)]),(44,.s 0 0x18001800d02000410060 0x2400000088a008010111 0x2c001800108088200041 [(1,.s 0 0xc0a008210100 0x801000182000411070 0x1000908088400162 [(76,.c 0 0x10000000d02000410042 0x80088a008011110 0x800108080200142),(69,.dc 0x1de)]),(12,.ds 0x63 [(54,.s 0 0x4200040102000010021 0x80100048a000011110 0x4201040408080200101 [(70,.dc 0x8d5e16dd7259d3e4acae19c43)]),(8,.c 0 0xc200000902000210001 0x1000c8a000011130 0x4601000408080200121)]),(54,.ds 0x233 [(71,.c 0 0x800040100000410021 0x80100040a008000100 0x1040408080210001)])]),(22,.s 0 0x14200028802000610021 0x880102088e000010110 0xc60100800c080200103 [(77,.dc 0x9b936458ad10c2f),(34,.ds 0x117 [(60,.c 0 0x4000048808400210001 0xc00020888000400110 0x800060000480410003),(39,.ds 0x13e [(69,.dc 0x8a5de),(51,.dc 0x2398ddb666d3c458ad2180f)])])]),(54,.ds 0x8ecdf [(8,.ds 0x46 [(76,.dc 0x99e338b93f4dd2e4586710c06)])]),(8,.ds 0x43 [(12,.ds 0x9663378466 [(71,.dc 0x9463b79d3f4586311c06)])])]
private def c13a_32 : Cert := .ds 0x8f1ab56d1c42c850500d [(47,.s 0 0xc804000904808000064 0xe00008000800200115 0x8204008104000210063 [(77,.c 0 0x20000000800800010140 0x4000904000411030 0x4000104800600160),(22,.ds 0xb6 [(75,.c 0 0x100800610005 0x88800000010114 0x8000080804800200101)]),(12,.ds 0x63 [(70,.c 0 0x8900800010065 0x404100804000011100 0x4100004800201045),(8,.ds 0x976296697f4d4aa21c66 [(76,.dc 0x8b9f75f9674dc8519c06)])])]),(54,.s 0 0x4a00048400808200005 0xc04000184800401134 0x4204058104008411023 [(77,.dc 0x81df66fd664fd362c8af1982a),(53,.ds 0x8a6067c5be6c5aa5d93e37cae [(74,.dc 0x945f7),(0,.ds 0x2c807 [(75,.c 0 0x20400800610001 0x100a0008000011110 0x801008000c800200101),(12,.s 0 0x40c800200021 0x4000a0000800001110 0x40008000c000010131 [(64,.dc 0x207)])]),(75,.dc 0x25f36cb218c47)]),(75,.ds 0x96a29819f16f9b15d93e36cae [(51,.dc 0x9763b81d9a4d91f2a88418c46),(0,.c 0 0x100800610001 0x810080488000011110 0x801008040c800200101)]),(39,.ds 0x99e297c5bf6c59a4f8da2b82a [(44,.ds 0x162 [(27,.dc 0x2648fe376f93c47cdb)])])]),(4,.s 0 0x24200008400840200045 0x800000000c808001116 0x2c20001000c240010143 [(53,.s 0 0x20000840410003 0x10080408808201010 0x801018040c040210003 [(74,.ds 0x959c12b88511c0d [(6,.dc 0x95e017d9ac5c937478aa21036),(38,.dc 0x252805af5d8b72a88619c43)]),(8,.dc 0x1c16b1724f91f2b88411c0d),(6,.dc 0x1ac478aa21036)]),(22,.ds 0x26f679623dcb22b843 [(38,.c 0 0x200008000a40200005 0x180004800400114 0x200190004240410003),(62,.c 0 0x24000008008840200007 0x10000080000800400110 0x30000090008240410007)]),(44,.ds 0x167 [(8,.ds 0x43 [(39,.c 0 0x18000000108800200005 0x10000100008200001114 0x110000a00211003),(12,.ds 0x67 [(75,.dc 0x259),(1,.dc 0xd)])]),(39,.dc 0x2524f11e)]),(62,.ds 0x1f74f837 [(8,.ds 0x43 [(12,.ds 0x10f19c0d [(75,.dc 0x259)])])])]),(22,.s 0 0x4a20008100800600021 0x20820030080a40010004 0x2c600008000040210007 [(38,.ds 0x2628c5c54d40f [(8,.ds 0x43 [(53,.dc 0x96633705af3d80d),(33,.dc 0x2699653743485)])]),(39,.s 0 0x10800020100800600025 0x30a000a8008000000106 0x90008a00210103 [(74,.dc 0x2568cdaf68d3e4710f10c0d),(70,.dc 0x986337ddb96a99a4f0b710c2f)]),(62,.ds 0x262 [(55,.dc 0x26e97e31825f72b4860500f),(8,.ds 0x43 [(53,.dc 0x966578cdaa3d8af2142e),(33,.dc 0x2598cd0d2140f)])]),(8,.ds 0x966336a9a54348510c0f [(5,.c 0 0x820008100840010027 0xc20030080a00400100 0x20000240610007)])]),(6,.ds 0x37 [(27,.ds 0x1af59cdb [(62,.c 0 0x4020000800210044 0x10000120488208010024 0x18004110408800000062)]),(44,.ds 0x166 [(76,.dc 0x9922983d674f11e4343603806),(39,.c 0 0xc200000108000200025 0x20c00000008a00001044 0x24e00010000800210043)]),(62,.ds 0x1f6 [(76,.dc 0x2648de0f81df14f11e0d806),(39,.c 0 0x24000008008800200045 0x8004120008200001020 0x28004110000800010067)])]),(44,.ds 0x166 [(76,.s 0 0x220000100840200001 0x20000488a08001100 0x200010408040210103 [(70,.dc 0x2335c9674f90d378aa19c43)]),(39,.ds 0x269965be588db2bc2a [(8,.dc 0x96a568e62971d0f2b86710c06)]),(8,.ds 0x43 [(33,.ds 0x10d [(1,.dc 0x94629832065d96243cae19c2a),(12,.ds 0x66 [(75,.dc 0x259)])]),(12,.ds 0x66 [(75,.dc 0x9762983d673d88619c06)])])]),(62,.ds 0x7d93f [(76,.dc 0x991f74f11e434db19c4303806),(8,.c 0 0x24020008000840210007 0x30020488a00001120 0x20410010408040010127)]),(8,.ds 0x46 [(76,.c 0 0x20008408840200003 0x10020010084800001100 0x1000000000c240011003),(56,.s 0 0x24820008400840200001 0xc2000008c800001104 0x2400001000c040011007 [(53,.dc 0x94a31715ab5dd352186311c0e)])])]
private def c13a_33 : Cert := .ds 0x1b75fc14 [(37,.s 0 0x4000848400040210044 0x102008411134 0xc000940104040401070 [(39,.ds 0x94a358add9719be6c53e19837 [(8,.dc 0x8a5df705664fcb60b826)]),(65,.ds 0x1f7 [(69,.ds 0x22b [(8,.dc 0x22e7642e)])]),(62,.ds 0x1f6 [(74,.dc 0x8cdf7705b74b8f72c8ad0a823)]),(55,.dc 0x22b)]),(22,.ds 0x7d9662d843 [(75,.s 0 0x8000000104400410004 0x20088889000010114 0x802008098c400200100 [(30,.dc 0x2598b9625753545cf62b827),(33,.c 0 0x20088009400200114 0x20000010c200400004 0x20080105400410110)]),(39,.s 0 0x4000800108000610024 0x600080001400010114 0x4000894009600200110 [(51,.c 0 0x188008400600004 0x401004008000000134 0x1184000600410020),(60,.c 0 0x4000080009400200104 0x401000108000400014 0x1090101600410100)]),(59,.ds 0x1f777d16 [(69,.ds 0x229 [(65,.c 0 0x200000100040610024 0x180004400010104 0x200194004640200000),(55,.ds 0x1be [(5,.dc 0x8adde6e4b22b42a),(44,.dc 0x167)])])]),(34,.ds 0x2527dd16 [(60,.c 0 0x4205048800240200000 0x1000080400400114 0x204050800640410004)])]),(59,.ds 0x7ddde36c43 [(56,.s 0 0x18408040210004 0x430000180408010114 0x43010010c440200000 [(47,.c 0 0x400000800408010144 0x4808104000010014 0x404800104400200140),(69,.dc 0x22e825c76953c4dcaa21436),(6,.c 0 0x4808508000200044 0x10008c408000014 0x4910104400010040)]),(44,.ds 0x59836 [(39,.dc 0x8b9df659674f085),(5,.dc 0x1b668d5b43cdf2b42a)]),(5,.ds 0xdc2f [(47,.dc 0x7d97e4d517),(54,.dc 0x8b9df56d3c4dd162142e),(34,.c 0 0x204008408040200064 0x430080088408000104 0x634090000640010060)]),(6,.ds 0x8a60f7d9bf4fc36 [(34,.ds 0x2368ae077c5d945826 [(47,.dc 0x8c62e805f777db966c23)])]),(34,.c 0 0x808c08040210004 0x430080080408010114 0x430894808640000000)]),(6,.ds 0x1f659836 [(39,.c 0 0x8400008100408010064 0x4000080009000211014 0xc400094108600200040),(56,.ds 0x8d62983dc1 [(34,.dc 0x95a318ba097ddc569d5b458db)]),(34,.ds 0x117 [(47,.dc 0x25d949f779d7c458db0bc16)])]),(44,.ds 0x166 [(39,.ds 0x2524fc47 [(69,.dc 0x2296fdb1),(54,.c 0 0x44100008011024 0x4000080009000210114 0x44000d0108000201000)]),(8,.ds 0x43 [(12,.s 0 0x8020040900000011024 0x400000400040210114 0x20054c80240201000 [(74,.c 0 0xc00040211004 0x411100180000010134 0x11114900240001020)])])]),(34,.s 0 0x430088408400200104 0x4200040888048001014 0x46300d0800640010100 [(50,.c 0 0x4000008408040210004 0x430080000408011114 0x4430084008440000100),(5,.ds 0x231826016e42e [(62,.ds 0x1f7 [(74,.c 0 0x4000c08040201020 0x410010888400000104 0x14000000640011024)])])]),(8,.ds 0x43 [(62,.ds 0x1f6 [(39,.c 0 0x48001000011024 0x4400000008000210114 0x4000054009200201000),(12,.c 0 0x4008c00240211004 0x411100080000010134 0x8015114800240001020)]),(12,.ds 0x66 [(75,.dc 0x9762983db65f95b4fd35438f6),(60,.c 0 0x20008c08040201004 0x442004088c000000110 0x4000050004240011004)])]),(62,.ds 0x1f6 [(39,.c 0 0x48001008011024 0x4400080008000210014 0x40000d4009200201000)])]
private def c13a_34 : Cert := .s 0 0x4000028806400210142 0x10011120c0a008011030 0x1001110448c600000162 [(65,.s 0 0x1000102c406000600060 0x200a4003608001100 0x10021080005400410162 [(74,.ds 0x94966 [(30,.s 0 0x4024000040201000 0x1124107000400120 0x5100104040411022 [(34,.c 0 0x4000004000040610020 0x20020000400011100 0x4020000000440200102)]),(46,.c 0 0x20406400210142 0x5020102000011020 0x5104104600000162)]),(44,.s 0 0x10001104500000601020 0x10201804003208000140 0x900101000411162 [(30,.c 0 0x201004102040600020 0x21804003008001100 0x220800001040211002)]),(59,.ds 0x22b [(56,.dc 0x22e825f671d373d8b721043),(30,.dc 0x99e2e825f64dcf62dc43)]),(30,.s 0 0x1020502c000040200020 0x10000124007008401100 0x205100004048411022 [(34,.ds 0x117 [(12,.dc 0x22983df1785c16fc66)])])]),(36,.s 0 0x4204064880040200040 0x801124885008400030 0x205140004048410062 [(33,.c 0 0x10804000104008400062 0x14800080009000200110 0x400408010c200210042),(39,.c 0 0x10801024100008400060 0x148000a0009000200110 0x4001080108000610042),(8,.ds 0x59c43 [(71,.dc 0x8e6074d486)]),(44,.dc 0x2578bde6705b7598f72d82e)]),(54,.ds 0x1be [(71,.s 0 0x100c40e008200120 0x811004102400401000 0x1000010c408410122 [(55,.dc 0x1bf5dd664fd16368b62bc2a)]),(44,.c 0 0x1001108440a000600020 0x1804182008001110 0x10880108000211002),(22,.s 0 0x1400100c000400600030 0x100010a408e000000100 0x8000c400410132 [(59,.c 0 0x100000a4086400400120 0x82808a000200010 0x88000c400210102)]),(59,.c 0 0x21002c402400200020 0x100000a408e008000110 0x1021008000c400010022)]),(30,.s 0 0x804824182040401020 0x420002c082008200110 0x4a04808000040211002 [(60,.ds 0x94a29669674dd172dcaa [(55,.dc 0x23c8b9e656c63)]),(38,.dc 0x1924d4da21026),(34,.ds 0x26794a296fd9a56d172dcaa [(5,.ds 0x2f [(55,.dc 0x22b6e55c)])])]),(22,.s 0 0x1400102c88a200200000 0x1000110010c400400130 0x124986600410022 [(55,.c 0 0x28902400610030 0xa000a080e000010002 0x8418c600400032),(59,.ds 0 [(69,.c 0 0x10000024906400410022 0x82088a000210110 0x90010c600200002)])]),(44,.ds 0x166 [(55,.c 0 0x800804902000000070 0x84c8a208201000 0x800880408000210052),(8,.s 0 0x14011104c8a000200020 0x804982000001110 0x10011900508000011022 [(33,.c 0 0x14001000108000201030 0x10211000408200000100 0x10000500000011132)]),(59,.c 0 0xd88000200070 0x1021010488a208000000 0x10010104100000010072)]),(59,.ds 0 [(69,.c 0 0x24c80400200170 0x20082488e200000000 0x80000c400010172),(55,.dc 0x1bf56cda2bc2a)]),(55,.dc 0x23b785bf56cda2bc2a)]
private def c13a_35 : Cert := .ds 0x166 [(76,.s 0 0x10020000188008401010 0x1000005080b240010101 0x20040880248211011 [(46,.c 0 0x10000000400000200051 0x10020840182008001100 0x20840100200011051),(6,.s 0 0x800100000210050 0x200000803208011001 0x600810982208000051 [(65,.c 0 0x10200000100000000041 0x10000010003208011000 0x200010003000210041),(39,.c 0 0x1000000010a000000041 0x10000800009008201010 0x810003200210041)]),(59,.c 0 0x10000040808248410001 0x1002081018a000000110 0x20840900240210011)]),(54,.s 0 0x1008050a000610020 0x20e00000082008010011 0x28210094408008200001 [(36,.ds 0x25f8d62979d975752311c2f [(77,.c 0 0x1044101000410020 0x20001004088000000110 0x20000040009000210000),(27,.dc 0x25a),(0,.dc 0x8c6016e5b65713c2b4860a806)]),(60,.ds 0x23579c63 [(77,.c 0 0x1040508000201000 0x11080088000400110 0x100c0100000411000),(8,.c 0 0x4800000408000600001 0xc00040180000001110 0x4000050108000211001)]),(12,.ds 0x8d6296515c21c63 [(8,.s 0 0x502000211030 0x2440001008a000010101 0x2c000004108000001031 [(71,.c 0 0xc000000102000210021 0x81000040a000011100 0x4010014408000200101),(64,.c 0 0x2c000044000000010001 0x14182000001130 0x40100000211031)])]),(8,.ds 0x43 [(71,.dc 0x23c81da35dd3f4acaf21806)])]),(39,.s 0 0x4001000008200210001 0x101010b000400170 0x8000104100200410071 [(27,.c 0 0x8001800102000210040 0x80010000b008010030 0x8001914108208000060),(59,.c 0 0x10a000610021 0x20e00800002000010150 0x814008200200151),(12,.ds 0x67 [(55,.c 0 0x800100410a000000061 0x80008000201010 0x1094002200210041),(6,.c 0 0x400100400a000200041 0x8000100108000001030 0x8001114102200010061)]),(55,.c 0 0x201000102000410061 0x800080009000210010 0x20109400a200200041)]),(59,.ds 0x8e633819be5d9622c8ae10c2a [(56,.c 0 0x20200000c02040210041 0x10100982008410110 0x20610110100040400041),(6,.c 0 0xc02008210031 0x20a00800902000010040 0x814180208000071)]),(22,.c 0 0x4000000902040610021 0x20e20080803000010110 0x4020094081240200111),(6,.ds 0x36 [(56,.ds 0x8d5c1 [(65,.ds 0x8a60f [(77,.dc 0x26b49c67)])])]),(8,.ds 0x43 [(71,.c 0 0x4000000902040210021 0x810000c03000011100 0x4010014400240200101),(12,.ds 0x66 [(75,.dc 0x9762e59d5b438f619c06),(60,.dc 0x233839e1)])])]
private def c13a_36 : Cert := .ds 0x6dd17 [(77,.s 0 0x80403400210110 0x20011004002000410020 0x11084085400400130 [(39,.c 0 0x108400a400400120 0x20001000009000011010 0x20000080002400210100),(12,.c 0 0x20001004006400000120 0x11084482000201010 0x10080404400210120)]),(59,.ds 0x9863377846 [(5,.ds 0x239765be68d9b578b22b42a [(64,.dc 0x8199a56d37),(70,.dc 0x1bf6c59a378b710c06)]),(22,.s 0 0x1020002c002000410001 0xc00080086400010110 0x200088004400200101 [(52,.dc 0x2678e5b66953c2dcaa21443),(39,.dc 0x8e6378adb64f12b21827)]),(62,.c 0 0x1000002c402400210001 0x100100a4088008000110 0x41009000a400010001)]),(22,.s 0 0x14000064006400410021 0x4000b8083000010110 0x44000c0084400200111 [(75,.ds 0x8b93f4dc23 [(71,.c 0 0x48008400210001 0x80000000b000400100 0x8800040004400410001)]),(60,.ds 0 [(71,.dc 0x95de46793c4dd1721843),(39,.c 0 0x4001028008000600001 0x401080009400000110 0x4000098001400210001)]),(39,.ds 0x13f [(70,.dc 0x1b14f917),(4,.c 0 0x1400002c008000600001 0x8000b400000110 0x4000098003400210001)])]),(62,.ds 0x1f6 [(76,.c 0 0x1000000840a400200001 0x10004040089008001110 0x4050003400011001),(39,.dc 0x976528ddf16fdb13784709c06),(8,.c 0 0x4000068402400210001 0x404020083000011130 0xc004054001400001021)]),(8,.ds 0x46 [(76,.dc 0x98635)])]
private def c13a_37 : Cert := .s 0 0x18001128c0e000210020 0x24a00020803048011011 0x3c20111408c248000021 [(32,c13a_30),(31,c13a_31),(35,c13a_32),(2,c13a_33),(1,c13a_34),(44,c13a_35),(54,c13a_36),(59,.s 0 0x104200a4c82400400130 0x2020002c88a048200001 0x420090008640210111 [(64,.s 0 0x1001012c802400200020 0x20000024882048000151 0x30010110000640010061 [(38,.c 0 0x8802048210031 0x20800820806000010140 0x814004248000171),(55,.c 0 0x20802040210071 0x200100a8802408010000 0x10094080640000071)]),(56,.s 0 0x20200028c02048210001 0x400020886400410150 0x20200100004448400041 [(52,.c 0 0x820000004408400041 0x820800008040200110 0x81000c440210041),(39,.c 0 0x12000a008410001 0x20600028002400010150 0x400100008400200151),(65,.ds 0 [(62,.ds 0x1f7 [(34,.ds 0x116 [(30,.dc 0xf7)])])])]),(38,.ds 0x82536 [(70,.c 0 0x10000024c02240410021 0x82c806008000140 0x800004240210141),(4,.c 0 0x20200028c02040210041 0x100000a0806008410110 0x30200094004240400041),(6,.dc 0x1bf0d806)]),(6,.ds 0x36 [(65,.ds 0x2096fc06 [(62,.ds 0x2677d99545caa2102e [(0,.c 0 0x10000004400400200061 0x10004834002200000000 0x4800000400010061)])]),(55,.c 0 0x20200028802408010061 0x4000a0c8a000210010 0x20200094408600200041)])]),(22,.s 0 0x1420002c882000600021 0x20c200a4883400000110 0x4220098001600210111 [(39,.ds 0x8ad3e [(51,.dc 0x1be67d924f12e458af11823)]),(38,.s 0 0x1420100c000000600021 0x10001034803200010110 0xc200138806200210001 [(77,.c 0 0x20000004802240010000 0x1104807000400130 0x1100004240610020),(55,.c 0 0x200028802240210001 0x801020807000410030 0x8201014004240400021),(30,.dc 0x26267d924b0f6)]),(30,.ds 0xf6 [(51,.c 0 0x800500c002040200020 0x10001184082400400110 0x18004180000440410020)])]),(34,.ds 0x117 [(30,.s 0 0x24200028000048210001 0xc300a0000400011110 0x20630094080448000101 [(5,.c 0 0x24200028000408010021 0x804030080040011100 0x24a04000000440201001),(62,.dc 0x2646515b36c85)]),(8,.s 0 0x430028c00400210100 0x18801120808000011030 0x18431114088600000120 [(0,.c 0 0x10000020c08000210021 0xc30020880400011110 0x430014008600200101),(62,.ds 0x26f96657785c1 [(5,.c 0 0x4030008808400200120 0x24030c88200001000 0x14010400400010120)])]),(6,.ds 0x37 [(27,.ds 0x8fcdb [(62,.ds 0x99df6 [(39,.c 0 0x10400004008408000070 0x100000b0008200200000 0x400080000400210050)])]),(62,.ds 0x1f6 [(76,.c 0 0x10000008408400200041 0x10004010888200001010 0x4010800600010041),(39,.c 0 0x4000028000400210071 0x204000b0008000011000 0x84008600001071)])]),(62,.ds 0x1f6 [(76,.c 0 0x20008c08400210001 0x24000888208001010 0x404010000600010001),(39,.c 0 0x4000028000408210031 0x204000b0008000011000 0x84008608001031)])]),(6,.ds 0x37 [(27,.dc 0x8fdf749cdb),(62,.ds 0x1f6 [(76,.dc 0x2647dd7f5793c4b8850d806),(39,.c 0 0x2400003800a000210001 0x8005000003000011070 0xc005104008200200061)])]),(8,.ds 0x43 [(71,.c 0 0x4000008c02240210001 0x80000080f000011120 0xc00001400c240000121),(62,.ds 0x7d93f [(76,.dc 0x98635839f74f90f19c06),(12,.ds 0x66 [(75,.dc 0x975f756d3e43cf619c06),(60,.c 0 0x24000028c08040210001 0x430020880000011110 0x24430010008240000101)])]),(12,.ds 0x66 [(75,.dc 0x25d8b95b4fd37438f619c06),(60,.c 0 0x24200028c00040210001 0x102088c000011110 0x2420101000c240000101)])]),(62,.ds 0x7d93f [(76,.dc 0x2618d60f438f6)])]
private def c13a_38 : Cert := .s 0 0x24000028003c08010144 0x20c08150111404 0x8000c0bc40100540 [(52,.ds 0x2577f9de694ea28807 [(22,.c 0 0x200100100c20400405 0x8960100104 0x200110008440110401),(34,.dc 0x959ff77d3c2146710c06),(44,.c 0 0x4000000108060000405 0x8800000828001144 0x4008810008840010541)]),(29,.ds 0x17c5c8ea03c07 [(51,.ds 0x66cb6 [(12,.dc 0x12c19c0e),(59,.ds 0x7e5c54f92f45cf62dc560dc0e [(64,.dc 0x81dc74b0570d80d)])]),(22,.ds 0x2518b9f9715624b1233acb2 [(32,.ds 0x41c06 [(39,.dc 0x7193c4bd2747d033b0851580d)])]),(59,.ds 0x1de5992c [(34,.dc 0x4f9173d837)]),(74,.ds 0x257 [(44,.ds 0x5992c48c0e [(35,.dc 0x959fe5fd775891c3d8ec2140d)]),(1,.ds 0x4b00e [(36,.dc 0x1fe5fc0d)])]),(44,.ds 0x1664b123 [(35,.dc 0x7f97f5dd62470f63b08503406)])]),(0,.ds 0x1622c806 [(36,.ds 0x12338843 [(32,.ds 0x17e4f92715837 [(20,.dc 0x7f97c4f12341ce72dca221436)])]),(8,.ds 0x38843 [(12,.ds 0x67 [(46,.dc 0x5c967)]),(59,.c 0 0x20c0a040410401 0x10120902400010100 0x10100108450000401)]),(59,.ds 0x2077e5c55f12c3d8e2 [(34,.dc 0x2017f5df705723dce3)])]),(22,.s 0 0x20903c00410100 0x2020002880a040010406 0x100009c40000506 [(32,.ds 0x9bd03 [(69,.ds 0x2297f5c129c16 [(59,.dc 0x8b9f97197f4f12f214560500d)]),(20,.dc 0x26e4f12f49d1f29c860580e)]),(20,.dc 0x13e49d1f45cf62980e)]),(44,.ds 0x1fe7797c5892c394db05c0d [(77,.ds 0x26b [(12,.ds 0x67 [(46,.dc 0x26971d1c21463)])]),(74,.s 0 0xd0a050010404 0x803800011142 0x100408840000546 [(64,.c 0 0x4008000100850000044 0x803800001504 0x4008000800040011442)])]),(1,.ds 0x1fe7792c2140d [(34,.ds 0x7f5ab2100e [(59,.c 0 0x8800c08040100040 0x28008508000100 0x8800000448010142)])]),(59,.ds 0x1de [(37,.ds 0x12c [(2,.dc 0x1fe66ce528817)]),(34,.ds 0x17e4f9173d8a611c37 [(46,.dc 0x9ba2e7e5d971d16394a210c36)])])]
private def c13a_39 : Cert := .s 0 0x4000420602420110045 0xc20020080018011414 0x4c20400286400000453 [(77,.s 0 0x402c00110150 0x20020800102100011000 0x20800384d00001150 [(10,.ds 0x77857 [(44,.dc 0x825c75dd62)]),(58,.ds 0x75827 [(35,.c 0 0x20020000480800100040 0x24100184100001110 0x20004100104800011040)])]),(44,.s 0 0x800100500830000404 0x4a00400082828001055 0x4200500402000010443 [(70,.ds 0 [(8,.ds 0x2518cdd67152c47c8410c17 [(12,.dc 0x1d171d7259d1c2146705806)]),(59,.dc 0x8d5d671d774b8eb210570d806)]),(8,.ds 0x43 [(12,.c 0 0x800000400800010007 0x820000182800001114 0x20100100000011013)])]),(8,.ds 0x8cce519c43 [(35,.ds 0x8f20c6bd5b4708608c17 [(74,.dc 0x25275dae5dd6a21c6615816)]),(59,.ds 0x1df [(10,.ds 0x12c15816 [(45,.c 0 0x200100400000010405 0x404000000010010116 0x204100200010000403)])])]),(32,.ds 0x103 [(27,.ds 0xde [(35,.s 0 0x820400600808000400 0xc20000004900000056 0x400404000010446 [(43,.dc 0x15f0500d)]),(59,.ds 0x8cddf [(10,.dc 0x23c8ddde56d364ad0736c85),(6,.c 0 0x820800484000000044 0xc20400282508000010 0xc00206408010046)]),(6,.s 0 0x820000284408000044 0xc20400480100000410 0x400404400010446 [(37,.dc 0x2398c6097d9c74d52e21014)])]),(35,.s 0 0xc20000480820100414 0x4200400200930001045 0x4e20400280000010453 [(38,.c 0 0x400820110047 0xc20000000110011410 0x820100004800001457)]),(59,.ds 0x8cddf [(10,.ds 0x8e62e765c65bd2f394560dc23 [(65,.ds 0x209 [(62,.dc 0x1f7)])])])]),(59,.ds 0x1df [(70,.dc 0x233765c75dd6d368a7),(10,.ds 0x20e4ace515837 [(45,.dc 0x8f16f3ace321426)])]),(35,.ds 0x15b47ce5 [(10,.ds 0x20e15837 [(45,.c 0 0x4020000200838000041 0xc20000400800000414 0x4000000600000010447)])])]
private def c13a_40 : Cert := .ds 0x83d03 [(0,.s 0 0x20420302c00400041 0x20800001930101100 0xc10003420110141 [(10,.ds 0x3d856 [(37,.c 0 0x102050410041 0x20000002120010500 0x20100004140000441),(6,.ds 0x6bd6d4d92341ceb38857 [(59,.dc 0x839f76ad674dd033a88415837)]),(38,.c 0 0x870400401 0x30001920010100 0x120004140010401)]),(38,.ds 0x209715ab4d52c47cf638884 [(52,.dc 0x765c74dd1c3a8b72888519c43)]),(30,.ds 0xf6 [(37,.c 0 0x60110001 0x4000102010411100 0x4100100050401001),(34,.ds 0x20f765c56b1a245cec28886 [(22,.dc 0x20e6a9a3458f73bca721043)])])]),(29,.ds 0xea [(51,.ds 0x1d666d35 [(10,.ds 0x825f7765c54bcf62dc560dc0e [(45,.c 0 0x20800200840400040 0x20008000820000400 0x808000040010442)]),(12,.c 0 0x4008000860000042 0x400202c20011000 0x4500206440010042),(30,.c 0 0x20800000860400000 0x20408202c00010000 0xc00206460010002)]),(58,.s 0 0x20000000960010002 0x24010105800400040 0x4100104140410042 [(59,.c 0 0x200400000060400040 0x4100104120000000 0x204510104040010042),(12,.dc 0x95a2e759c169503214630d80d)]),(10,.s 0 0x300140410402 0x204000003820010040 0x204100006940000442 [(52,.c 0 0x4020800104800400040 0x20000000960000400 0x4000810004140010440)]),(74,.s 0 0x300c20410000 0x4010003040010042 0x4100004c60000042 [(12,.c 0 0x4000002860000042 0x100106d00001000 0x4110304440010042),(32,.dc 0x71da54dd2e499033b0850d80d)]),(30,.c 0 0x20800300840401000 0x20010007c20000000 0x800004460011002)]),(2,.ds 0x14 [(37,.s 0 0x20000100110411404 0x4200008002008010144 0x4220108004100001440 [(20,.c 0 0x2000510044 0x200008000150011004 0x100006150401040),(30,.c 0 0x200008000048010404 0x4000106010411104 0x204100104050401400)]),(10,.s 0 0x200108000818400404 0x4010105800000144 0x204108304000010440 [(32,.c 0 0x4800201808410044 0x20010000110010404 0x24900005900000440),(30,.s 0 0x4000000000058410404 0x20818001800010104 0x4020800204840000500 [(44,.dc 0x22e59d1c21443)])]),(58,.s 0 0x20818001800110104 0x4000100018411044 0x24900105800500140 [(32,.dc 0x831c76953740cda288850d816),(30,.c 0 0x4800100050411004 0x20018001808110104 0x24900004848101100)]),(30,.s 0 0x300058411004 0x20818001800110104 0x20800004858101100 [(34,.ds 0x252779a566917394df29863 [(22,.dc 0x831a32dc8510c17)]),(74,.dc 0x825f771d6d4dd1c2dca221443)])]),(10,.ds 0x48d0715c43 [(35,.s 0 0x24020000000858400400 0x20028004900000142 0x24000010204040010542 [(44,.dc 0x588db)]),(59,.s 0 0x20102150410402 0x20200038202008010140 0x110204140000542 [(62,.ds 0x1f76b9a36796a3dce33680f [(8,.dc 0x26e39c43)])]),(30,.c 0 0x24000020200048410400 0x20038103000010100 0x24020008104050000402)]),(58,.ds 0x1f6718e3 [(6,.ds 0x1f1759c16ace5 [(44,.dc 0x95a2e8316748d1c38885),(38,.dc 0x945d1715ac6993538c0e)]),(30,.s 0 0x4820100050411000 0x20038001808110100 0x24900004848101100 [(77,.dc 0x9ad27),(1,.c 0 0x24828100840100000 0x20100005808401100 0x4900004048511002)])]),(30,.s 0 0x24200020302048410000 0x20838003800110100 0x24220800004858100102 [(34,.s 0 0x24000808000048110000 0x20020000400011100 0x20810000450100102 [(22,.dc 0x9a651831f671daa688b721443)]),(12,.c 0 0x24028100840100002 0x20110006800001100 0x4100204040111002)])]
private def c13a_41 : Cert := .ds 0x4fd23 [(0,.ds 0x759622c806 [(10,.c 0 0x120108030400401 0x400020003920000150 0x11020b800010441),(35,.s 0 0x800400108830400001 0xc00020000920101110 0x400410208000110111 [(6,.dc 0x1ac47ce328837)]),(32,.ds 0x8fdf74f12e49d033a8a221837 [(22,.dc 0x2398cdf1765c75b4ec29c85)])]),(2,.s 0 0x408308100410004 0xbc08001154 0x400418003d10010140 [(20,.ds 0x1232dca2 [(45,.ds 0x8c5c65b52640ce321427 [(59,.dc 0x2338bdc767cb60d826),(74,.dc 0x8cc66)]),(59,.dc 0x1df66d3f4b91640cb621036),(74,.c 0 0x3c10410044 0x100008100111014 0x40011000bc00100040)]),(10,.s 0 0x200108008018400404 0x40400000b900000154 0x204118203800010440 [(44,.c 0 0x800101810410154 0x420000000a008010404 0x4400810009800000550)]),(59,.c 0 0x20040000a418400044 0x400108108100000114 0x200518302400010040),(74,.c 0 0x303c00410144 0x4000400008100011014 0x440041000bc10000140)]),(10,.s 0 0x400002030a000410400 0x20200808003808010150 0x4400810009810000552 [(71,.ds 0x23f [(8,.c 0 0x800000008810400402 0x800118103800000100 0x108308000010402),(32,.dc 0x40cda)]),(29,.c 0 0x400030b820400040 0x600108008120000410 0x204118003800010442),(32,.dc 0x9ba2940cda)]),(32,.ds 0x75903 [(36,.c 0 0x4000400208038400040 0x4100009120100010 0x4004500201000110042),(71,.dc 0x2578f12e470e328885),(35,.dc 0x8dd3c3b0e321427)]),(35,.s 0 0x800020308828500100 0x24c00018000810000050 0x4000008008028110152 [(12,.c 0 0x20400038008820000142 0x804100108020101010 0x404100300800110142),(58,.ds 0x1d7 [(4,.c 0 0x8838400150 0x20004138108020100000 0x4100100800110152)])]),(58,.ds 0x1d6 [(44,.c 0 0x800101010410150 0x20800100008028011000 0x400910009008001152)])]
private def c13a_42 : Cert := .ds 0x14 [(37,.ds 0x1f64bd03 [(10,.ds 0x7dd674dd2b418f6158430dc26 [(22,.dc 0x95e368bdf1765c567d624d4b2)]),(30,.c 0 0x4000808000048110014 0x4000106010411104 0x404800104050501010),(59,.dc 0x1de66cb2)]),(47,.ds 0x1f67199b5e91740ca219837 [(10,.ds 0x8da067c5c14d52341856 [(22,.c 0 0x4200000900800400404 0x400008001900010114 0x4200108805000010400),(44,.c 0 0x800101810010144 0x4000000800008010414 0x4400800801800000540)]),(59,.c 0 0x200408800008110044 0x410100100500410114 0x210508104410400040),(74,.ds 0x251 [(64,.c 0 0x4000000801c00010144 0x4100100100111014 0x4100105c10100140)])]),(10,.s 0 0x400000000158410414 0x818001800010144 0x400800284940000550 [(44,.c 0 0x800101810410144 0x4000000000048010414 0x4400810081840000540),(74,.ds 0x949f72dc43 [(28,.dc 0x2577d926479033dc570d823)]),(62,.ds 0 [(64,.ds 0x81827 [(30,.ds 0x81c26 [(59,.dc 0x765c5)])])])]),(32,.ds 0x7dd03 [(43,.dc 0x1d6574e3),(58,.ds 0x1d6 [(38,.s 0 0x800001808410054 0x400010000110111004 0x400910005800100050 [(74,.dc 0x2076991f38823)])])]),(58,.ds 0x1f6718db19837 [(20,.ds 0 [(6,.c 0 0x4000800084800100044 0x408001800011014 0x4400c18084010010040),(30,.ds 0xf7 [(36,.c 0 0x400000000050510014 0x4000400001000010004 0x4400400084040100010),(35,.s 0 0x4400008000840100014 0x100004810401004 0x400110004040510010 [(43,.dc 0x15b)])])]),(30,.ds 0x3dc43 [(36,.dc 0x5752339cda),(35,.c 0 0x4000008000858001004 0x404100184800400114 0x4110104050411000)])]),(62,.ds 0x81837 [(30,.s 0 0x4004808000040011004 0x400000000c18410114 0x4810280c58401000 [(36,.dc 0x2355a923)])]),(30,.ds 0xf7 [(36,.c 0 0x400000100050510014 0x4000000001008010104 0x4400000284048100010),(35,.c 0 0x4000008000848100004 0x400000184810401114 0x10304050511000),(8,.dc 0x19c43)])]
private def c13a_43 : Cert := .s 0 0x24000028b06408410040 0x800820883820111110 0x400810305c30500142 [(63,c13a_38),(46,c13a_39),(65,c13a_40),(39,c13a_41),(0,.ds 0x1622c806 [(10,.s 0 0x20b82010410041 0x400020801160010510 0x400100286140000451 [(52,.c 0 0x800000000860400401 0x804800104920000150 0x4810104040010441),(35,.s 0 0x800000900870400401 0xc00020280920000150 0x20a80040010441 [(38,.dc 0x8fdac5f13547cea2dc84),(64,.ds 0 [(62,.dc 0x7ddac5f16d5751f3a884)])]),(64,.ds 0x207 [(30,.c 0 0x20102050010411 0x804820003020010100 0x804800284040000411),(4,.ds 0x23 [(29,.dc 0x16a4b026)])])]),(32,.ds 0x23f7ddd6571033a8a221837 [(22,.ds 0x2398cdf1715353bca7 [(52,.dc 0x765a7470ec)]),(38,.dc 0x1d1718e321027)]),(58,.ds 0x758f6 [(62,.ds 0 [(64,.ds 0x207765c5688e2 [(36,.dc 0x1c1575233a843)])]),(38,.ds 0x135 [(52,.ds 0x1a2 [(22,.c 0 0x400000860100001 0x100004800400110 0x510004040410001)]),(70,.dc 0x23171523)])]),(62,.ds 0 [(30,.ds 0x5a8f6 [(34,.dc 0x8cdf73dcec3888519c43),(64,.dc 0x7dd6d57523478f73a8e219c43)]),(64,.dc 0x1f75b51e3a8e219c43)]),(30,.ds 0x5a8f6 [(34,.ds 0x8e63381dd971d173a8b728843 [(12,.dc 0x8f201705a3571163dc8519c26)]),(38,.ds 0x8c5c54d4e2 [(52,.ds 0x1a2 [(22,.dc 0x239764eb2dca210c26)])])])]),(2,c13a_42),(62,.ds 0x1d6 [(32,.ds 0x103 [(43,.ds 0x574e3 [(10,.ds 0x1580e [(22,.dc 0x9ba56570b22140d),(6,.dc 0x95df67795f4991e3a8e215c0d),(64,.dc 0x95e0657d23471063a8e22140d)]),(1,.c 0 0x4800081828000040 0x10100080500401000 0x14900001c00410042),(64,.dc 0x959f73a8e2)]),(10,.s 0 0x410000a02108410400 0x20000800803830010050 0x410810001900000452 [(74,.c 0 0x4000000a02800410050 0x10000003120010400 0x410010000910400452)]),(64,.dc 0x959f73a8e2)]),(30,.ds 0x3d856 [(34,.c 0 0x24000028000078001000 0x410120080420400110 0x10110000450411002),(45,.ds 0x9ba565a8b2 [(51,.ds 0x66c66 [(64,.ds 0x207 [(59,.dc 0x1de)])]),(64,.ds 0x81d23 [(59,.dc 0x26a765c75b4ea388db10c0e)])]),(22,.ds 0x958b2 [(77,.dc 0x9a5f771443),(51,.dc 0x8cd9e470f721443)]),(64,.s 0 0x20004820082078001000 0x4000428083000000510 0x4004c18000040011402 [(35,.c 0 0x24000428000820000400 0x4000080858001110 0x4004418000050011402)])]),(10,.ds 0x1f7579233acb7158430dc26 [(45,.ds 0x26e959f16796a2c827 [(64,.ds 0x26b94a0649c47 [(51,.c 0 0x800200830000140 0x10008000800000410 0x10800200000010542)])]),(59,.dc 0x2077c5d971cb615c36)]),(64,.ds 0x206 [(6,.ds 0x37 [(29,.s 0 0x4004808001820000040 0x400282420001010 0x4c10203c00010042 [(47,.dc 0x1f777dd65fd2347116)])])])]),(30,.ds 0xf7 [(36,.s 0 0x20c00020080078100402 0x800120185000400110 0x400100304040510402 [(74,.c 0 0x4000420300040410400 0xc00000081020110110 0x4000400005070100502)]),(35,.s 0 0x24800008000868100402 0xc00000184830401110 0x10304050511402 [(53,.c 0 0x400020000058510402 0x10020000800011110 0x410100004840100502),(58,.ds 0x7580d [(20,.ds 0x23b745c7 [(28,.dc 0x95dd67059f4d4e528886)])])]),(10,.ds 0x23f15c43 [(29,.dc 0x95a3368d9e5a9624d4b215826),(59,.c 0 0x800020102050410410 0x20000828286008010100 0xc00810284040000512)]),(58,.s 0 0x24800428000068000000 0xc00020184030401110 0x410104050411002 [(20,.dc 0x23b779d171ce529884),(59,.dc 0x23e779d171cee39484)]),(8,.dc 0x23f19c43)]),(32,.ds 0x103 [(43,.ds 0x7595c38c85 [(10,.ds 0x56 [(22,.dc 0x26e958b2),(6,.dc 0x2563a837)])]),(71,.s 0 0x10100a02008510400 0x800000803d10011040 0x810100005c00100442 [(52,.c 0 0x800010000c00510040 0x10400000108011400 0x810500004d00400440),(58,.dc 0x1df)]),(58,.ds 0x1d6 [(38,.ds 0x26e8d9d1715a64d4e22c80e [(74,.ds 0x251 [(64,.dc 0x959d6705a25e8e52880d)])])]),(10,.ds 0x26e9596a2c856 [(6,.s 0 0x24000800803808010050 0x400000802130010402 0x400800205900000452 [(52,.dc 0x25181dc568cea)]),(38,.ds 0x8cd35 [(52,.dc 0x2518ba06765c64dd1c3b085)])])]),(58,.ds 0x71866 [(6,.ds 0x37 [(29,.ds 0x959de71d9b59d5e48cea19c36 [(35,.c 0 0x4000000904820000040 0x408080820011010 0x400418104000010042)]),(20,.ds 0x29863 [(38,.c 0 0x24800828801800010050 0x400030800010111002 0xc00910005800100052)])])]),(10,.s 0 0x24800028882008010410 0x20b07020410140 0xc00010384010400452 [(35,.s 0 0x24800028800828000400 0xc00000184820000152 0x30b04000010442 [(28,.c 0 0x20b00800010140 0x4800008880000010410 0x4000008004810000540),(22,.dc 0x16f2dc0d)]),(59,.ds 0x1df [(22,.c 0 0x20000038b02000410400 0xc00800882020010110 0x20800818004020000402)])])]
private def c13a_44 : Cert := .s 0 0x18804044001020100064 0x34c0000000c128000015 0x2400404020d008010041 [(43,.ds 0x15f38c0d [(77,.ds 0x26a570a715c2f [(22,.dc 0x9a5f7759b7575272c8841582a)]),(22,.dc 0x959f175db15792341cb715806),(10,.ds 0x57 [(27,.dc 0x9865d36884)])]),(28,.s 0 0x10800004801000110064 0x4000400808110010401 0x1480040020d000000445 [(4,.ds 0x17a09814 [(76,.ds 0x9897c [(20,.dc 0x991d16d97a4f13649c8509c06),(64,.dc 0x81d6e4d92341ce508c06)]),(64,.dc 0x25681d6e4d92341ce508c06)]),(64,.ds 0x745b7 [(62,.dc 0x989f65fc14)])]),(1,.s 0 0x10810004a08028100420 0x10804040001120000050 0x14040009000110462 [(22,.ds 0xb2 [(47,.c 0 0x14000400800000410420 0x801120110010 0x4000400005020100402),(38,.dc 0x2628fdb64d4ef2102a)]),(38,.c 0 0x10000004800028110060 0x810400801100010410 0x10010404004100000462)]),(47,.ds 0x5e82e [(75,.ds 0x9763f7dd353b8da2dc840dc16 [(0,.ds 0x23c49cec21806 [(10,.c 0 0x800000410051 0x10000801120010400 0x8010000004100000451),(22,.dc 0x8e5f17597c48d073a884)]),(10,.c 0 0x800008410054 0x10000001120010404 0x8010000004100400450)]),(22,.s 0 0x10000000001020510024 0x4400000800100010415 0x4000000805020100401 [(77,.dc 0x7ddd65f12729c56),(58,.dc 0x2518f1f75f9273b0a721806)]),(10,.ds 0x36857 [(38,.dc 0x9ba528c53648d070bc2705806)])]),(22,.ds 0x2c8a6 [(75,.c 0 0x8000400008000110405 0x800000001120410014 0x40020c100400411),(10,.c 0 0x34000004008000410421 0xc00000001120010014 0x2480000020d020000405)]),(10,.ds 0x98a3b8da067c5b14f12341856 [(6,.ds 0x37 [(27,.dc 0x264964da)])])]
private def c13a_45 : Cert := .ds 0x23 [(28,.s 0 0x200004e02000110045 0x10400000500010414 0x210404206410000441 [(35,.ds 0x6d91e [(45,.dc 0x26294a296c5775b4e329c26),(62,.dc 0x98a526c57c5dc16)]),(62,.c 0 0x4000400802410010041 0x10010000c02100010414 0x14010404600400000445),(54,.dc 0x98a5675997458a7)]),(20,.ds 0xa2 [(22,.c 0 0x200054800c00110005 0x400202100410014 0x200440206c00400003),(54,.s 0 0x30000014400400110007 0x10010404202100001010 0x28010400206400010007 [(35,.dc 0x269986598b9b6478840500d)])]),(10,.s 0 0x4200040a00828400405 0x4014002920000054 0x4204054802000010443 [(46,.s 0 0x18000004402920000402 0x24000004006808000051 0x2c000000204100010443 [(2,.c 0 0x4004202808010044 0x400100010414 0x8004000406800000440)]),(64,.s 0 0x30010004802028010400 0x4000000a06100010051 0x1c010014204000000443 [(2,.c 0 0x4014a02800010044 0x10000000108010414 0x8014000006900000440),(35,.c 0 0x24000040800828000401 0x8004000004900000052 0xc004050a04000010443)]),(38,.dc 0x945a5651374b0ea2dc17)]),(62,.ds 0 [(58,.s 0 0x10010404c00028400004 0x10004040000920001054 0x14450400800410042 [(0,.c 0 0x10000400c00000410041 0x10000800920011010 0x8010414000820000041)]),(64,.c 0 0x24000000a02c08010047 0x10010000002120011010 0x38010014000c20000047)]),(54,.s 0 0x3c000040004c28000005 0x4202920401014 0x4000054206408410003 [(46,.c 0 0x14200404602c28000001 0x20000004002900011014 0x2c200400204408010007)])]
private def c13a_46 : Cert := .s 0 0x800004e82828400025 0x3c800000004d30001044 0x3c000014a86408010043 [(36,c13a_44),(39,.s 0 0x34800004008028100425 0x10800400202520011014 0x2c40041020a410010403 [(69,.s 0 0x18000004008820500426 0x200400002d30001044 0x820041020a400110442 [(4,.ds 0x23 [(28,.s 0 0x1020000000ac10000044 0x10000004008100100414 0x200004202c00110440 [(58,.dc 0x7591f)])])]),(35,.ds 0x26647007 [(22,.ds 0xb2 [(20,.c 0 0x38000000008800100027 0x10c00400008100400014 0x20000410200900410003)]),(6,.s 0 0x10804000000828100066 0x14800400008130001405 0x4004410208800010443 [(4,.ds 0x23 [(28,.dc 0x7c53c09806)])])]),(22,.dc 0x96a332dc85),(6,.ds 0x26f8e5d65b93c4b9160d807 [(10,.dc 0x9aa5f8cd973a8e2214570bc06)])]),(59,.s 0 0x10400004c82100400430 0x20200404a82438000041 0x600410200500010453 [(2,.ds 0x16d4dcb728817 [(58,.c 0 0x4844804008110044 0x400000400110410034 0x4850484000400070),(64,.c 0 0x806418010044 0x10000802100110430 0x10014284400100464),(69,.c 0 0x200000602400410064 0x14880100110414 0x200014a86410100440)]),(20,.s 0 0x10404e82400500020 0x400844886100000050 0x10c50204400410042 [(28,.ds 0x8b8e3 [(4,.c 0 0x200400e02400110041 0x10010004000100010010 0x10210404206410000041),(0,.ds 0x6 [(64,.ds 0x201 [(71,.dc 0x23c)])])]),(69,.c 0 0x10000014c86400500060 0x200404282100000010 0x10200400204400410062),(0,.s 0 0x414a02400110041 0x10410000402100410030 0x10010400684400400061 [(71,.dc 0x1d76d9a55f16d4d82a)])]),(38,.ds 0x6dd37 [(69,.dc 0x229779d16d93641c570d827),(64,.ds 0x819d6 [(4,.dc 0x9aa61805df40cea388da08c06)]),(58,.s 0 0x10800014c00028410020 0x10c00400000120000051 0x410c04010010043 [(77,.dc 0x9b9945f172)])]),(64,.ds 0x26a99a0640cea388da0b823 [(54,.c 0 0x20800400282428010001 0x10810004080100000430 0x10010414202410010423)]),(54,.ds 0 [(71,.dc 0x8f1d665d2f4590337c06)])]),(4,c13a_45),(10,.ds 0x57 [(38,.s 0 0x10410004802100410420 0x20000000802828010045 0x8410000004910000447 [(52,.c 0 0x4800040004828400065 0x10800000000920000404 0x14000050004000010441),(71,.ds 0x8ecda [(46,.dc 0x8fd774790315c3603806)]),(46,.c 0 0x10000004402800010065 0x28400000000138010406 0x8400004006900000443)]),(62,.ds 0x233 [(64,.c 0 0x3c000000802800010047 0x10000802138010420 0x10014280900000467),(6,.ds 0x36 [(47,.dc 0x17a3682e),(27,.dc 0x2595dcda)])]),(54,.ds 0x233 [(64,.dc 0x26a96a5181da23882f)]),(6,.ds 0x36 [(27,.c 0 0x10800000c02800010064 0x8000000802108010402 0x8800014280900000446),(47,.dc 0x5e82e)])]),(58,.ds 0 [(70,.ds 0x262946337ddb7 [(20,.c 0 0x40c00800110061 0x10400000804100411004 0x10000044004800401045),(12,.dc 0x1f619807)]),(62,.s 0 0x10004044c80800400060 0x20000004880100011005 0x28004050000810010047 [(27,.dc 0x65d7f57cdf21014),(29,.ds 0x1b73a8b6 [(5,.dc 0x2567dd7f5791c3b0b221406),(74,.dc 0x959f76d91f2dc85)]),(74,.dc 0x2576dd955fd5d38c840500e)]),(20,.ds 0xa2 [(22,.s 0 0x414800100510004 0xa00040080800010005 0x200440004900400003 [(5,.c 0 0x800040800800110025 0x800410080900400004 0x440804100410003)]),(54,.ds 0x1b6 [(50,.dc 0x2566553621c0f),(43,.c 0 0x200040400800110025 0x10400080100011004 0x210440000910000003)])]),(54,.ds 0x98a5a94606759925d8df2d807 [(43,.c 0 0x30000000400820410025 0x10400080928001004 0x28010400000110010003)])]),(20,.ds 0xa2 [(22,.s 0 0x18800000802000510024 0x20400000802d00010003 0x30800014280c00400007 [(38,.c 0 0xc000044802800100021 0x10000000006900400004 0x14000050804000410007)]),(54,.ds 0 [(70,.dc 0x264959b665d6d4d92f47d16),(64,.c 0 0x38800004084400000027 0x810000082910101000 0x20010010206c00110007)])]),(62,.ds 0 [(70,.dc 0x26295a3365d7f458df19c36),(64,.s 0 0x1c000004a82000010061 0x10000800d30011004 0x4010010282c20000047 [(77,.dc 0x9b96d5752c47916),(27,.dc 0x99a5e5e96a5712c458da2142e)])]),(54,.ds 0 [(70,.dc 0x2626dd955b51637c86),(64,.s 0 0x1c800040004c28000025 0x800014282930001004 0x4000054286408010003 [(77,.dc 0x9be066c5925b55d4d52e47884)])])]
private def c13a_47 : Cert := .ds 0xb7 [(5,.s 0 0x480008008c820400024 0x20a004280008e0000005 0x420049008c2c0010001 [(47,.s 0 0x8000008008a0410024 0x20204808804000010000 0xc048000048a0000006 [(0,.c 0 0x800820110021 0x4004800008a0400000 0x480804080410001),(20,.dc 0x23f8ddde5f93547cff29814)]),(70,.s 0 0x4840000240510020 0x2800c000010005 0x40484000c2c0100005 [(29,.ds 0xeb [(35,.c 0 0x4000400008860400021 0x4048004820000000 0x400444000c240010001),(51,.dc 0x2367dddf6dd3c434fe3b085)]),(35,.s 0 0x4000400008800400025 0x4068000a40100004 0x4004440008240110001 [(38,.dc 0x94635745b64dd0e3d8b728886)])]),(1,.ds 0xd [(33,.c 0 0x804000000a20500020 0xa0080800c820000000 0x480000c200410002),(20,.ds 0x95e2977dd657d3f4dcfe2d8a2 [(30,.dc 0x251779d16fcf62c8a6)])]),(20,.ds 0x2512d8a2 [(39,.ds 0x8fe2977dd64f11f3f817 [(0,.dc 0x8edd9)])])]),(39,.ds 0x9463b6a93c [(55,.ds 0x9ba338b9df6dd9e6490d2c885 [(1,.c 0 0x804864000a20500000 0x800088008820000010 0x48c0008200110002),(75,.c 0 0x8800400008820100005 0x8000a8000820400014 0x480008200410011)]),(59,.c 0 0x100004240080a0400005 0x4848008220100014 0x4c50000280110003),(20,.dc 0x26b96a3f6ada266d9228827)]),(38,.ds 0x9463368935 [(55,.ds 0 [(69,.ds 0x8ad9228827 [(59,.dc 0x8a5de6fdaa695372c8a621423)]),(59,.s 0 0x844800240510004 0x20800428000020010005 0xc48804240100003 [(52,.c 0 0x10000060110005 0x800480000020400010 0x480004040410005),(4,.c 0 0x20000024004020400007 0x848800260100014 0x20000840804240110003)]),(20,.dc 0x26b8ddaa68d9b6491c2c827)]),(59,.s 0 0x10000844800240510004 0x20800028000020010015 0x848804240100013 [(52,.c 0 0x10000410000060110005 0x10a000000000a0400014 0x4000040c0410011),(70,.ds 0x1df759b76a97f43cfe29c06 [(51,.c 0 0x10000844800240510004 0x8004020010004 0x4008408042e0100000)]),(31,.c 0 0x10000428800020110005 0x30a000200000a0400014 0x408004080410013)]),(20,.dc 0x26b98a376a9a366d922c827)]),(55,.s 0 0x4864800a60500004 0x20e00008080820000015 0x20204858800240110003 [(75,.ds 0x25e6dd0d [(47,.dc 0x23c66d7f)])]),(59,.s 0 0x10804864800260500004 0x30e00028080020000015 0x20204858800240110003 [(31,.c 0 0x30200038800020100005 0x10c004200800a0400014 0x20200408000080410003)]),(20,.ds 0x944a2 [(77,.dc 0x9ad9257027),(51,.c 0 0x44800a40500004 0xc00408080800010014 0x4488002c0110002)])]
private def c13a_48 : Cert := .s 0 0x3ca0000c000820000065 0x800030880a28011014 0x24600038800290010043 [(59,.s 0 0x10800820080020010054 0x2020403c800208110004 0xc04814880290100052 [(0,.s 0 0x10000034804020100061 0x10c104a00800a0000010 0x10480004280010061 [(28,.c 0 0x10000024804000010061 0x804820880200110010 0x4800004290100041)]),(5,.ds 0x2a [(29,.dc 0x22f7d9a367d7c56d3642c2f),(38,.dc 0x23c4d8da28887)]),(38,.ds 0x26f99da26497a4dcef28817 [(33,.c 0 0x20200408000038010044 0xc00800000200110014 0x200c08004200100042)])]),(62,.s 0 0x1c00042c880000000061 0x4024880898001012 0x4004418000a90010043 [(77,.dc 0x9bdf67459256d1e3f484),(29,.s 0 0x8800020010071 0x4004880a80011000 0x840401c000880000073 [(64,.ds 0 [(74,.dc 0x81df669992434fd3bc2a08c0e)])]),(2,.c 0 0xc00400c000808000064 0x10880a00011014 0x8404014800290010060)]),(20,.ds 0xa2 [(76,.c 0 0x200418800000110041 0x400000080a80011010 0x600408004890000053),(38,.s 0 0x2420001c800000110045 0xc00020000a80011014 0x2ce00008004890000053 [(5,.ds 0x9be31759ac68d7c0a817 [(12,.ds 0 [(52,.dc 0x1a7)])])])]),(38,.ds 0x135 [(70,.c 0 0x2c800800010061 0x10000020804228011004 0x104000040048a0000045),(31,.s 0 0x18000030804000010064 0x24a00008000008011015 0x3c200008004098000063 [(29,.dc 0x976568a5a56697c3fcef0a806)])])]
private def c13a_49 : Cert := .s 0 0x34800068800268010005 0x108040240808a0101014 0x8404054800ad0110003 [(8,.ds 0x2dc43 [(39,.ds 0x2516a93c [(71,.ds 0x96a3f759b16799219c2a [(33,.c 0 0x800008000810400021 0x8800800008a00001100 0x8000808008000010123),(35,.dc 0x25d8f13f470b2)]),(59,.s 0 0x10000034008200410024 0x600408008000000115 0x200438000290010003 [(77,.dc 0x9b90d)]),(5,.ds 0x959f1759b16b13e43c8419c2a [(77,.dc 0x26f7d9d16d93c438b221466),(35,.ds 0 [(33,.dc 0x946337ddd14710d39c850580e),(12,.dc 0x946337ddd16ddaa6891c2142e)])]),(12,.ds 0x67 [(35,.c 0 0x3c000418008000000005 0x10400020008a00001114 0x4400408000800010113)])]),(5,.ds 0x2a [(77,.dc 0x9bdf67795d4d4b221066),(74,.ds 0x95a3368d3539cb22100f [(71,.dc 0x94937470fd394b7218670bc0d),(12,.dc 0x25181df61980d)]),(12,.dc 0x8cdaa68937470fd19c2f),(59,.dc 0x2398ce2e81df175da34d484),(38,.dc 0x23368d35)]),(59,.ds 0x77da24dcfd [(50,.dc 0x9ba336dd9e649353dcb2),(22,.s 0 0x10a00428000000400005 0x30c000200800c0000116 0x206004180002c0010003 [(47,.dc 0x2678e6335f1373f48405c0d),(38,.ds 0x26e8ce2f75da64d48603407 [(33,.dc 0x22977dd143c06)])])]),(12,.ds 0x67 [(35,.ds 0x4dd1c [(53,.dc 0x96a336dd35478f72100e),(76,.ds 0x262 [(51,.dc 0x2678cdf621466)])]),(38,.ds 0x8cd35 [(52,.dc 0x2628fda321027)])]),(38,.dc 0x9463381daa68935)]),(22,c13a_47),(39,.s 0 0x1c20040c008020100065 0x304000000088b8001016 0x24600418000a90010043 [(53,.c 0 0x200060000808110061 0x40004a0008000011010 0x46004c0008890000043),(55,.s 0 0x8000044008220110025 0x20a04808008828000044 0xc04850000a10010043 [(4,.ds 0x27 [(12,.dc 0x9ba2e6dda24790f214670d823),(62,.dc 0x9a9b7689964790f388850d823)]),(12,.s 0 0x28400004008820100026 0xa00048008020001045 0x20600058000a00010043 [(62,.dc 0x8d5f76791f42c8603406)])]),(54,.dc 0x8ecde)]),(6,c13a_48),(5,.s 0 0x20800008000828110025 0x804870880a60001004 0x204048488000d0011003 [(74,.ds 0 [(38,.s 0 0x60800240111020 0xc100208008a0010004 0x10040004af0001006 [(52,.c 0 0x8000000008e0100024 0x4800040004820001004 0x40000500040c0010000)]),(64,.dc 0x2566d97e3fcf639c85)]),(55,.ds 0 [(69,.dc 0x779bf6d97e4dcf639c851980f),(38,.dc 0x26b6d99b5f937438f6)]),(38,.dc 0x26b6d99b5f937438f6)]),(55,.s 0 0x804874800a60100004 0x20800008080828011015 0x28404848000250110003 [(69,.c 0 0x8200074800240110000 0x820880820011014 0x200840004a70000006),(38,.ds 0x135 [(70,.c 0 0x40c800828110005 0x860000a60001004 0xc48004040010001)])]),(59,.s 0 0x10804874800260100004 0x30800008080028010015 0x204048480002d0110003 [(38,.ds 0x135 [(70,.dc 0x233765d76c5ac3f8da28806),(31,.c 0 0x30800030800020110007 0x10a104280000a8000014 0x20210400004090010003)])]),(38,.ds 0x135 [(52,.dc 0x94607688db),(70,.c 0 0x44800a68110001 0x1000002c004800001004 0x104000408042c0011005)])]
private def c13a_50 : Cert := .s 0 0x34000038a0a028010004 0x1880000008c420001174 0x8000030a06490010162 [(0,.s 0 0x1001002080a020510120 0x800020a86400011051 0x41000020c4b0100141 [(52,.ds 0x6882f [(10,.c 0 0x1000000000c020400061 0x100000080a0000510 0x10010004080010441),(22,.c 0 0x1000000000c420100021 0x100000000080a0400110 0x10004480410001),(76,.ds 0x261805de [(62,.ds 0x1f619843 [(39,.dc 0x99df17653f458670d806)])])]),(10,.ds 0x56 [(29,.ds 0x3a82e [(22,.dc 0x2375b55d4d4ff3ac2a09c06)]),(8,.c 0 0x20a02080410401 0x1041000088a000010130 0x1801000000c090000421)])]),(20,.s 0 0x2001003880a000110020 0x800020a86400411050 0x41000020c490500062 [(76,.ds 0x805de [(69,.dc 0x999df5e96a4fd36458b629c36)]),(69,.s 0 0x30800400510074 0x20002008e000011004 0x8c490401072 [(45,.dc 0x25a8a5df5b8630a823)]),(2,.ds 0x17 [(45,.dc 0x81d6e4fcb629c360a814)])]),(22,.ds 0x8e6332dc43 [(75,.s 0 0x8000020a0a000410400 0x20886420010114 0x800000000c4a0000404 [(51,.ds 0x9663f66d5e4d846 [(10,.dc 0x6696d575353fceb2dc4309c16)])]),(59,.ds 0 [(69,.ds 0x8bcb215c2a [(38,.c 0 0x10000020800080410430 0x830802020010104 0x8000040a0000416)]),(10,.c 0 0x28a00000410430 0x3000001088e020010104 0x3040000800c0a0000436)]),(10,.s 0 0x10c00020a080a0000414 0x1000401008e020400124 0xc04000004080410432 [(51,.c 0 0x8a02000410420 0x1040000088e020010114 0x1000000800c0a0000426)])]),(62,.ds 0x235 [(10,.ds 0x9660715c43 [(6,.s 0 0x10010030a08000010424 0x24000008080008010054 0x34410008008090000462 [(29,.c 0 0x4000008a08020000070 0x41001008a0a0000400 0x410008000080010472),(37,.dc 0x26a4ac27)])]),(64,.ds 0x96607 [(6,.ds 0x2675f15e3bc840d817 [(5,.ds 0x26b959de6b1a34b02a [(12,.ds 0x269945f66ada656d2e [(45,.dc 0x16f)])])])])]),(59,.ds 0x1df [(34,.c 0 0x20200038800400010060 0x10010000888028010114 0x106100000084b0000066),(5,.ds 0x26b57c2a [(10,.s 0 0x1002880a008010424 0x20800020a86020010140 0x41000028c090000546 [(52,.c 0 0x800004028010144 0x10010008000010424 0x1080000c080000560),(69,.c 0 0x820a86000010160 0x2080a030010406 0x80028c080000546)])]),(10,.s 0 0x306100080080a0000404 0x10000030a8a028010114 0x610030a06090010402 [(6,.s 0 0x1001002080a028010404 0x838a86000010040 0x1041080028c090000446 [(4,.ds 0x23 [(52,.c 0 0x1000000000c028000044 0x10210000008080000414 0x210010004080010440)])])])]),(10,.ds 0x57 [(8,.ds 0x23c4fc43 [(38,.c 0 0x38800020800080010424 0x4000038802000010110 0x24800008004090000416)]),(38,.s 0 0x14000020806000010060 0x20800028802088010414 0x28c00010004090000466 [(29,.dc 0x25181cea)]),(6,.s 0 0x18000038802000010060 0x81002088a000010414 0x410018008090000446 [(29,.c 0 0x4000008a08020000070 0x21001008a0a0000400 0x210008000080010472),(27,.dc 0x2395b8db),(45,.dc 0x26795a398c59b5b8e20bc14)])])]
private def c13a_51 : Cert := .s 0 0x10000024202420410024 0x24200020080068000515 0x2c600010202450010403 [(51,.s 0 0x10000004002040411424 0x10008002020110110 0x8410000000070101506 [(43,.s 0 0x10000008000060001424 0x10000080080430400104 0x80000450411402 [(20,.dc 0x26197607779b9394a621063),(64,.dc 0x20739857)]),(45,.ds 0x9996a0b814 [(55,.c 0 0x800008200020400434 0x8804800000070101004 0x8004808000040110432)]),(34,.ds 0x1bf45cee29814 [(12,.dc 0x9865a8fa017d9b93bca2)]),(55,.ds 0x1bf2dca2 [(29,.c 0 0xc002000410430 0x4800002060011000 0x8004808000040001412)])]),(20,.s 0 0x24200024002040110021 0x800020082400411014 0x2c600010000450400007 [(45,.ds 0x5bc14 [(59,.c 0 0x10a00000200000400025 0x20800800000050100014 0x200800200040110013)]),(59,.c 0 0x24082400410027 0x20e00820082040100010 0x810000450110017)]),(12,.s 0 0x3c800024000060000025 0x108000a0282420001114 0x24000090202440010103 [(62,.ds 0x207 [(70,.c 0 0x24200420010005 0x4000002060001120 0x404000000440011025)])]),(55,.s 0 0x20200024000048010425 0x100a0282400410014 0x28610090202450400403 [(29,.dc 0x2598ccec2c885)]),(64,.ds 0x23c [(59,.c 0 0x20000020002078010407 0x10010020082400010130 0x10010014200440000427),(62,.s 0 0x34000020000060010415 0x10000002418010104 0x4010014282440000511 [(1,.dc 0x6b1925bd5b3b08510c2a08c0d),(5,.dc 0x6b15b4ace210c2f)])])]
private def c13a_52 : Cert := .s 0 0x3021041c48000800000 0x1000049700020348 0x20200408854008003c8 [(30,.s 0 0x5001003040040800008 0x210000c0000020411 0x1020000084040000699 [(25,.ds 0x92a416895d49d173285603806 [(23,.ds 0xbf [(4,.dc 0x68d3748ccf2e88d0980f),(48,.dc 0x13733cba)]),(48,.c 0 0x1020001080042000419 0x20200000c4402000202 0x200000000444002041b),(9,.ds 0 [(43,.dc 0x4f)])]),(52,.c 0 0x1080002040400800419 0x81012040040820100 0x1000004440020699),(8,.s 0 0x200100204004080040b 0x10010010c1000000110 0x100000100104002040b [(65,.dc 0x90a1c79d8c6093548d163dc8f),(38,.dc 0x94a496093548c8f),(34,.dc 0x25293e4187d8245cbf)]),(34,.ds 0x117 [(43,.dc 0x24756d163dc8f03806),(1,.dc 0x9061e6fc0e)]),(36,.s 0 0x100100004004000040b 0x4081002041000800210 0x408000200004082060b [(43,.dc 0x9464a91e196295d2e88f12c3d),(38,.s 0 0x3001002000040820000 0x100000100000041b 0x100000000404002068b [(65,.dc 0x242871e76308f1581e03806)]),(7,.ds 0x94a46628ba238570f41f03c07 [(67,.dc 0x21983c0d)])]),(1,.dc 0x241879bf1580e)]),(49,.s 0 0x202100288c000000140 0x20040888600820209 0x10500044008003cb [(46,.s 0 0x102000240040080040b 0x20002080200820150 0x844000007db [(54,.dc 0x6d80d)]),(36,.ds 0x127 [(4,.s 0 0x100200c0008002c1 0x2001040809000000510 0x20000408042000206c1 [(1,.ds 0xe [(9,.dc 0x4f)])]),(0,.c 0 0x2021042808000800401 0x1000009200020348 0x200408850000007c9),(10,.s 0 0x3020042800000800408 0x200020050008003c2 0x20000408042000205ca [(43,.ds 0x15f [(1,.dc 0xe)]),(39,.c 0 0x2001002009000800348 0x1040008200020400 0x400012000007ca)])]),(4,.ds 0xba15c27 [(9,.dc 0x1e46898f5e9354585609806),(54,.c 0 0x1010008400000403 0x1042008000020110 0x42004400020483)]),(10,.ds 0x2e857 [(9,.dc 0x69c4d03c06)])]),(52,.s 0 0x105004c002800241 0x4081080048500020400 0x40800c00044808006c1 [(8,.c 0 0x1080000000400800419 0x8101004c000800100 0x100004c480020419),(65,.ds 0x25191a1983db94d44d07807 [(31,.c 0 0x5020000004402000241 0xa0010040002000408 0x4080010004480020649)]),(3,.ds 0x1e [(38,.ds 0x135 [(31,.dc 0x6dd372fc5613c37)])]),(4,.ds 0x27 [(67,.dc 0x90a196951641cff)])]),(31,.ds 0x3f40d [(43,.c 0 0x5000040480002800041 0x208000008140200070a 0x608004000048082044b),(38,.c 0 0x5020040c04002800241 0x20a000080100200051a 0x608004000408082064b),(4,.c 0 0x6001040c48002800241 0x81000049400000512 0x4080040000480820643),(25,.c 0 0x1020040c08402800249 0x2020000849002000402 0x200004004048082064b),(0,.c 0 0x1001040448400800049 0x2021000849000000700 0x2020040800480820449),(10,.ds 0x56 [(23,.dc 0x94a418797748cba234430780e)])]),(25,.s 0 0x1001001c49002000040 0x100004870002040b 0x100000108540000044b [(23,.c 0 0x100104840080040b 0x1000449302020010 0x48540200041b),(9,.ds 0x4d [(43,.c 0 0x200000048040200040b 0x1000001081100020000 0x100000100140000060b),(4,.dc 0x24a9058749d161582703806)]),(4,.dc 0x9c0d)]),(4,.ds 0x9c0d [(9,.ds 0x1584d [(0,.dc 0x92406),(1,.dc 0x2529061e6f9875e9774580e)]),(0,.ds 0x92406 [(10,.ds 0x56 [(23,.c 0 0x108000144c000800081 0x80080041100800510 0x8000c300020481)])]),(10,.ds 0x56 [(23,.c 0 0x4081081448000800400 0x1000049300020110 0x80080404300020482)])]),(1,.s 0 0x1001001441400000348 0x210808c8300020400 0x2008088d4000007ca [(23,.c 0 0x408100104840080040a 0x1080449300020100 0x8008048540000058a)]),(0,.ds 0x92406 [(10,.ds 0x56 [(23,.ds 0xbf [(8,.c 0 0x1080001440000800409 0x800000cd000800100 0x8c200020409)])])]),(10,.ds 0x56 [(23,.dc 0x2529061e6fd772e81e)])]
private def c13a_53 : Cert := .s 0 0x240010002480c2000403 0x801201449120020004 0x208002014010e0000687 [(8,.s 0 0x6021043048000800000 0x2000100004904000051f 0x2202004020004082040f [(46,.ds 0x25663972 [(31,.ds 0xff [(3,.c 0 0x2402000020000080040f 0x821000440000800100 0x2000100040008002050f)])]),(31,.c 0 0x2400100024800000040f 0x2021040049000800110 0x2202004000008082040f)]),(55,.c 0 0x2000100144806010040f 0x805040049000800250 0x2000404020004082064f),(49,.s 0 0x280004200002080024d 0x800200408060120404 0x406080401006c9 [(77,.c 0 0x1002408040900418 0x200050000090000002c0 0x40006010401206d8),(65,.c 0 0x2000240006010040f 0x202020010000202c0 0x2010400006cf),(1,.ds 0x4980f [(46,.c 0 0x800000600020100418 0x800242000020820240 0x424000009006da),(4,.c 0 0x50020080008000c2 0x1000009060100610 0x40002000401204d2)]),(4,.c 0 0x10020080008000c5 0x1200409060100610 0x6000401204d5),(36,.c 0 0x20010020080008000c5 0x1240009060100608 0x402000401204cd)]),(67,.ds 0 [(23,.dc 0x72d6d2e8a709c16),(6,.c 0 0x20001001408020100047 0x21200009180000410 0x20020000200180020457),(65,.dc 0x87e0c785cb6096d3a8a213c16),(20,.c 0 0x20001001408080100087 0x1200009140000210 0x200000002001c0020097),(4,.c 0 0x20001001408080000087 0x1200009160000610 0x200000002001c0020497)]),(23,.s 0 0x24001001048080800087 0x1200448140120418 0x200000006000c010049f [(25,.ds 0x49cf633c56 [(3,.ds 0x1e [(31,.dc 0x23b7856a4fd233f4ca2f08d)])]),(36,.dc 0x49cf61583d)]),(6,.ds 0xfd0d81e [(20,.ds 0x72ca709c16 [(71,.dc 0x9464a5c96e2880d)]),(4,.ds 0x23423 [(10,.ds 0x57 [(29,.c 0 0x4000001448020000041 0x2000000049180000412 0x6000000200180020443),(36,.dc 0x12341c16)])]),(62,.ds 0 [(65,.s 0 0x4020001600022000041 0x2002020000010202040c 0x2400020020008000044f [(36,.c 0 0x2402000020000200004f 0x202000011a0000400 0x2000000000018002044f)]),(10,.s 0 0x4000000608022000045 0x2200020000810002040e 0x2600000120008000044b [(36,.c 0 0x2400000020800200004f 0x20002000091a0000400 0x2200000000018002044f)])]),(10,.ds 0x48ceb23457 [(32,.ds 0 [(29,.dc 0x9464f83d825c96d41cea),(36,.dc 0x93e3b831e141c16)])])]),(20,.s 0 0x2200100044804010000f 0x821201048180020010 0x208200012000c000009f [(9,.ds 0x26948d062344b [(0,.dc 0x93e398258241c26),(2,.dc 0x20909817)]),(36,.dc 0x23b8252341cfe3dc8d0f81f)]),(62,.ds 0 [(65,.dc 0x20c785cb3f44f07816),(4,.ds 0x16d2344f08c16 [(7,.ds 0x3e [(30,.dc 0x72d8248ceb0fc27),(10,.s 0 0x4001001408020000411 0x20001200008100020006 0x24000000200000000497 [(36,.dc 0x127)])])]),(3,.dc 0x1cb3f44f07816)]),(4,.ds 0x2344f08c16 [(7,.ds 0x3e [(30,.dc 0x2699588b0f42605c0d),(10,.ds 0x9aa5672d6d22c3d09817 [(1,.dc 0x949c95a80d)])])]),(3,.ds 0x1e [(31,.dc 0x1cb48cfd3ac8d12c16)])]
private def c13a_54 : Cert := .s 0 0x2820011c81022b00200 0x2082000008050000041f 0x20000001001420a2060f [(63,.s 0 0x2001010c08022100045 0x8004000952082020c 0x810400014008002cb [(77,.c 0 0x81040c09402800248 0x1001008100120400 0x880410014009006c8),(48,.s 0 0x2081041808020900008 0x1000008500020407 0x208004080040080068f [(6,.c 0 0x100000842200004f 0x2001000808100120400 0x200800180040010044f),(25,.dc 0xce2e81f)]),(10,.ds 0x7f5e1330560dc1e0580e [(74,.ds 0x257 [(36,.dc 0x94a4f6d9262e857138360500f)])])]),(54,.s 0 0x500148c022300000 0x20800000088502020404 0x20805010004400000486 [(0,.ds 0x1f109c06 [(36,.dc 0x8e5e46dd5d4d52733c560981e),(3,.dc 0x23979db65753f4dd161581e)]),(36,.s 0 0x24000000089022300008 0x80040088102020400 0x8004000502030048a [(71,.dc 0x23f6d9272a856),(2,.dc 0x15d49ccf2a85609814),(4,.dc 0x95a19791b149cea33ca715827)]),(4,.s 0 0x4080051400422100400 0x2000000000c122000096 0x2408004000c400020486 [(21,.c 0 0x4001001408402200010 0x2000100000c100020004 0x24000010004402000096)]),(3,.c 0 0x2000100140842030040e 0x400104000c102020000 0x2400005008440200048e)]),(38,.ds 0x1370fc37 [(74,.ds 0x25783d3522c3d09c1e0500d [(6,.ds 0x3b036 [(21,.c 0 0x2001010c00100200008 0x801000005000000056 0x410022004e)])]),(67,.ds 0x21c [(65,.c 0 0x20020001400020300407 0xa0010001100020040 0x200800100050000006c7),(10,.s 0 0x22080010800000800407 0x80001c01100820010 0x1405000000697 [(29,.ds 0xef0980d [(6,.dc 0xea15c36)]),(6,.dc 0x26e5c837)])]),(3,.ds 0x1e [(48,.s 0 0x2020001800022b0040a 0x21000800102020041 0x20010000040001006cb [(2,.dc 0x24a785875e8af29c570d816)]),(10,.s 0 0x2202001080000280040b 0x820000c01120820004 0x2080000040502000068f [(6,.c 0 0x22020010c04002000047 0x820000001120000408 0x2000000000410002044f)])]),(10,.ds 0x23e838ec2f056 [(9,.c 0 0x22000010c00002000407 0x820001001100020010 0x20820001005000000617),(36,.c 0 0x200200008040228000c7 0x2820000801102000410 0x220000000041000204c7)])]),(39,.ds 0x2397913c [(74,.c 0 0x6000010008020b0040e 0x8000000095200200d4 0x28000100014001006da),(7,.s 0 0x20001001008420a00405 0x1000009100120018 0x2000001000140010049f [(73,.dc 0x8fd872882607817)]),(6,.ds 0x37 [(10,.c 0 0x2000100000802200040f 0x801000009100020050 0x2080001100100000045f)])]),(67,.s 0 0xa0001c81420b00240 0x20020000880100020405 0x200800100014008006c7 [(73,.c 0 0x1001080020300411 0x10000015000200c4 0x814000006d5),(4,.s 0 0x80011c01020b00200 0x200800000005000000d7 0x20000001001420a202c7 [(10,.c 0 0x20080011c000008000c7 0x80000801120800610 0x200000000001000204d7)])]),(74,.ds 0x25783d5f22c3d09c1e0500d [(6,.ds 0x1163b036 [(21,.ds 0xad [(1,.dc 0x20c5fd5c2a826)])]),(34,.ds 0x116 [(21,.c 0 0x6820000c80000200008 0x820000080500020014 0x2000010c0040002008e)])]),(6,.ds 0x37 [(10,.s 0 0x20020011c80002000047 0x820000881122000418 0x2000000000010002045f [(73,.dc 0x93cea08c1e)])]),(7,.c 0 0x20020001c00420b0040f 0x821000801100820010 0x2000101008050002048f)]
private def c13a_55 : Cert := .s 0 0x40290914c8002100010 0x200100014d400000202 0x6028080184482020012 [(49,.ds 0x9be4a7e58e5e85605c07 [(43,.c 0 0x2200000240004010040f 0x2001400020200 0x2000000008144000060f),(30,.c 0 0x2202001200040010040f 0x21002001040020010 0x2000100000444002060f),(3,.dc 0x9ba0c79d8c4fd160781603806)]),(53,.s 0 0x25020408042100000 0x20a000000940200060a 0x20850004004c012040a [(38,.s 0 0x2021001401002100010 0x10200000c0020403 0x200010050c0000613 [(3,.ds 0x1f [(31,.c 0 0x200002040000210040b 0x1020005000000200 0x100000408002040b)])]),(48,.c 0 0x2001000008402100419 0x85020008040020002 0x8400100044000061b),(4,.ds 0x2579261909c07 [(1,.s 0 0x4080000408402100200 0x20009000020010 0x4080020000480020202 [(55,.dc 0x1bf6a97645cf62985612c26),(30,.c 0 0x4080000000042100410 0x80020001400020200 0x1440100612),(10,.dc 0x95e1f6b13e2345613c0e)])]),(0,.ds 0x7 [(67,.c 0 0x20010004080c0100401 0x81020009400020000 0x800000014c0000601),(73,.ds 0x249 [(63,.c 0 0x2001000008042100409 0x1020009400020200 0x14c0000609)])])]),(47,.s 0 0x885000944002100000 0x2088000004140000060f 0x2000500010448002040f [(4,.ds 0x865e4615163fc8e13423 [(62,.dc 0x2527c5be),(38,.c 0 0x20000001800082100407 0x1000801002020010 0x20001000004080020607)]),(48,.c 0 0x2088000080040210040f 0x885000144000020000 0x2000500114440000060f)]),(77,.ds 0x9bcf715c1f [(38,.s 0 0x200010004000c2100400 0x21001001000020010 0x200200010050c0000610 [(3,.dc 0x825e76093748cfd3308d12c1e)]),(44,.c 0 0x20020000488042000418 0x21000189002020200 0x90015000c0020418),(34,.ds 0 [(30,.ds 0x9ba0c785bf571533d8cc09c1e [(67,.dc 0x26f872097e5e656c8e13423),(63,.dc 0x1f9790cf)])])]),(2,.ds 0x92417 [(44,.ds 0x177588f715c1f [(48,.c 0 0x208000010804000040c 0x28080088002020014 0xa8081080042000618),(52,.ds 0x25187a097e5a6 [(4,.dc 0x25687de16fda73d8cf15814)])]),(30,.ds 0xf715c1f [(38,.c 0 0x200101000004210040c 0x21001001000020010 0x2000100504000061c),(34,.s 0 0x1011000040120004 0x4020080040402000214 0x4029080080442020010 [(3,.c 0 0x20000100c040210000c 0x50000c0040020000 0x500100044000020c)])]),(3,.ds 0x15c1f [(38,.dc 0x82536)]),(10,.ds 0x57 [(38,.dc 0x251929e76e5863f8ca15814)])]),(0,.ds 0x83dff6fd5f3d8cf1582707806 [(38,.ds 0x26 [(65,.dc 0x21c825e76e4cc)]),(44,.s 0 0x2001000108040000419 0x81090409002020000 0x80091401042000619 [(43,.c 0 0x1480042000409 0x1000181002000200 0x10001000c0020409),(31,.dc 0x24f48cfd2344b)]),(34,.ds 0x92985458ca22c4e [(30,.s 0 0x820011080040100019 0x28a00800c0402000200 0x2080080000442020019 [(63,.dc 0x1e4)])]),(73,.ds 0x249 [(71,.dc 0x8fdb961cca)])]),(30,.s 0 0x288001008004210040a 0x8050001c5000000200 0x8500014404002040a [(4,.ds 0x865e45513545c8f13423 [(62,.c 0 0x4000011000040000410 0x2000080001402000202 0x6000080000442020412),(48,.dc 0x24f615372988b0980f)]),(34,.dc 0x61554458f722c4d),(48,.dc 0x18522c4d)]),(10,.s 0 0x200101144800000040a 0x40290800c9002000210 0x602808008008202041a [(38,.c 0 0x2001010401002000208 0x821001000080020410 0x82000100508000061a),(44,.ds 0x69962 [(46,.c 0 0x8100040000200040a 0x801000180000000210 0x8000010008002060a),(48,.c 0 0x208000010800200040a 0x801000088002020010 0x208100100000002060a)])]),(3,.ds 0x1f [(38,.dc 0x82536)])]
private def c13a_56 : Cert := .s 0 0x1011449022100140 0x2081260848200820008 0x20800518010808001ca [(49,.s 0 0x2001002c08040900400 0x2000120000060002004f 0x20000010c084401004cf [(54,.c 0 0x2000100040842010040f 0x1012009000020100 0x2000800200040002048f),(29,.ds 0xee [(47,.c 0 0x280040000040b 0x80020010200000c0 0x80000004000204cb),(36,.dc 0x1fd7853c49cec0fc1e03806),(10,.dc 0x93d8f5c93c3a8570d81e03406)]),(8,.c 0 0x2200100200040080040f 0x1010c09040000100 0x20000000c0864002040f),(36,.c 0 0x220010020080008000c7 0x1200809240100408 0x200000008002401204cf)]),(77,.s 0 0x81040c48042100408 0x10000496000201c0 0x880418014c00005c8 [(55,.ds 0x9a9f96dd764f8bf2981f [(44,.dc 0x26b61d624f10d2341e)]),(44,.ds 0x588ba [(46,.ds 0x21c79d763303d [(54,.dc 0x21e7917259cca23c43)]),(25,.dc 0x26f7857c498f7330be15c36)]),(23,.ds 0x26e865825dd1633cba29c3d [(30,.dc 0x21c785172f0a2)])]),(30,.s 0 0x101104004010040f 0x1220041422020100 0x800000146200058f [(44,.ds 0x24a7fda5615622e83f [(29,.c 0 0x400000100006000040b 0x1010101020020000 0x900010004002048b)]),(73,.ds 0 [(74,.dc 0x929f979dac48d163dceb23c43)]),(23,.ds 0x1a72e8a7 [(34,.ds 0 [(52,.c 0 0x8001004040290000d 0x81200040040820100 0x100000044002008d),(20,.dc 0xa605c07)])])]),(2,.ds 0x6897a45c16 [(8,.s 0 0x4008001c09000800004 0x208005000840000050c 0x2088041401680020408 [(42,.c 0 0x2001010c4040000040c 0x4001041041000800100 0x400004100068082040c),(44,.c 0 0x2081040908000800408 0x1011409000000104 0x80041c0028002040c)]),(44,.ds 0x167 [(67,.c 0 0x10001090008000c4 0x1010c08200020400 0x8011c010800004c4),(10,.ds 0x24a15837 [(36,.ds 0x1234348d [(7,.dc 0x3f)])])]),(10,.dc 0x92a1e6d9872f85707817)]),(44,.ds 0x167 [(47,.s 0 0x81000900002020000 0x802008010220001c3 0x10010000800200c3 [(3,.ds 0x1f [(7,.c 0 0x1000900000000409 0x1201001020020000 0x20180102000048b),(10,.dc 0x79d8259c8d1581e03806)]),(10,.ds 0x57 [(7,.dc 0x1e7609673a88f1583d03806),(6,.dc 0x1e7609672345603806)])]),(67,.s 0 0x10101090008001c0 0x1200008200020403 0x80110010800005c3 [(46,.ds 0x1763b83d [(6,.dc 0x87de15dcec03806)]),(29,.ds 0x1863b83d [(52,.dc 0x7f9a73ac8d0f806),(6,.dc 0x92a1f7858549cec1583703806)])]),(0,.s 0 0x2000040108022800049 0x290409222020180 0x80d14010800001c9 [(10,.ds 0x56 [(6,.ds 0x7e5e66e5234348d15c1f [(48,.dc 0x187)])])]),(10,.ds 0x56 [(8,.c 0 0x200100010800080040a 0x9011409000000100 0x800140028002040a),(6,.c 0 0x200101050800200004a 0x1201009020000400 0x110028002044a),(36,.dc 0x929ce6d96249d0e3bccf2e81e)])]),(0,.s 0 0x1040c48022900009 0x12200496000201c0 0x80418014808001c9 [(52,.ds 0x1a2458ef33ca70f436 [(10,.ds 0x56 [(6,.dc 0x87dc969cea32857),(23,.dc 0x69cba)])]),(10,.ds 0x56 [(23,.dc 0x17733cba)])]),(34,.c 0 0x81041048420800048 0x2001230c48202120100 0x2080050c004821001ca),(10,.ds 0x57 [(23,.dc 0x60976338ba)])]
private def c13a_57 : Cert := .s 0 0x4021043848000a00401 0x200101014d400000102 0x2020040904680020403 [(43,.s 0 0x4001003480040a00000 0x2000000008140000050f 0x200010004004c002040f [(44,.c 0 0x2200100010004080040f 0x1001481000200100 0x200000014010c022040f)]),(53,.ds 0x925b16b82307807 [(46,.ds 0x95a1f785b66b1722f85707c06 [(38,.c 0 0x80000400000a00419 0x81020004000820100 0x100000408000051b)]),(65,.ds 0x209 [(67,.c 0 0x800010000c0200403 0xa0020001400020100 0x200000054c0000503),(62,.dc 0x20f785ac49cf603806),(30,.dc 0x79dac4d5163dc8f03806)]),(30,.dc 0x79dac4d5163dc8f03806)]),(77,.s 0 0x2100394c000a00000 0x20020000809400000518 0x20001000144680020408 [(30,.ds 0xf7 [(34,.dc 0x9ba1c83de1550f609c1e)]),(46,.dc 0x18c5c8bc)]),(46,.s 0 0x885000544000200000 0x88000004040000051f 0x500010468002040f [(49,.c 0 0x20002400400a0040f 0x821002004000800110 0x100000460002050f),(23,.ds 0xbc [(71,.ds 0x239 [(74,.dc 0x2528f1e15d9674dcba1581e)])])]),(30,.ds 0xf607816 [(65,.ds 0x872097dde755c0e [(34,.dc 0x83df178554)]),(4,.ds 0x23 [(52,.ds 0x21c785a2630bc [(74,.ds 0x958ae [(2,.dc 0x14)]),(21,.ds 0xae [(2,.dc 0x14)])])])]),(2,.s 0 0x400500314c000a00004 0x1000940000051c 0x5000144680020418 [(47,.c 0 0x408000380040020040c 0x84000945000000110 0x400014448002040c),(67,.dc 0x20f)]),(4,.ds 0x23 [(52,.dc 0x256871e16dda26313e2fcae)]),(3,.ds 0x1e [(65,.dc 0x2097dd16)])]
private def c13a_58 : Cert := .s 0 0x4081093448000900000 0x2000122004860002040d 0x2408008200048080048f [(43,.s 0 0x5002580042900000 0x2000020008040202040f 0x200050014004c010040f [(7,.ds 0x1e46195d4983d [(30,.ds 0xf7 [(34,.c 0 0x2008000300004090000f 0x4080202000400820000 0x2400000008044000008f)])]),(36,.c 0 0x2008000210004090040f 0x4080282081002800000 0x240000800800c202040f)]),(44,.s 0 0x1011509000800000 0x20801200008240020404 0x208000114010c0000486 [(0,.c 0 0x1000108040800419 0x1290409202020080 0x914010c2000499),(25,.ds 0x239614ce07c0f [(4,.dc 0x1a53fc26)]),(4,.dc 0x1a53fc26),(3,.ds 0x1e [(48,.dc 0x26e725873d8560580e)])]),(25,.ds 0x186498ca [(30,.ds 0x4d4f7 [(34,.c 0 0x2080000004004080000f 0x800220040402020010 0x2000001100044200001f),(4,.c 0 0x20000010040042800407 0x221041000820010 0x20000001005040000417)]),(38,.ds 0x135 [(4,.c 0 0x20000010400082800407 0x221001200820010 0x20000001005080000417),(31,.c 0 0x2000003040000200040f 0x800220005000800004 0x2000000000408082040b)]),(4,.c 0 0x20000010448002800407 0x220041600820010 0x20000001009480000417)]),(38,.s 0 0x208010030000c0800404 0x1230401200120008 0x208000104050c010048e [(0,.ds 0x9806 [(71,.c 0 0x11400240900409 0x800082001080820000 0x820042c0020489)]),(4,.ds 0x27 [(52,.dc 0x25287de16fca609814)])]),(36,.ds 0x498f7 [(49,.c 0 0x2000100200804080040f 0x1200009200120010 0x2000000000104010049f),(74,.dc 0x25249cf62e8a71582707816),(4,.c 0 0x20080000048040900407 0x802a0041200820010 0x200000800090c0000497)]),(30,.s 0 0x4880003040040900018 0x20880220040400020407 0x2000001000044010049f [(55,.c 0 0x2000001100004090040f 0x8000a0040400800010 0x2000008000044002041f)]),(4,.c 0 0x20080013448000900407 0x40802a2040600820010 0x24000080008480000497)]
private def c13a_59 : Cert := .s 0 0x208000010c006030040d 0x48802a20c0002020000 0x2408008200404200048f [(44,.s 0 0x2021000180042020000 0x2082020008102200040f 0x2000101100004002040f [(4,.ds 0x3b023 [(57,.c 0 0x6080000100042000411 0x80201001002220000 0x4000011001040200493),(21,.c 0 0x24000001000042200005 0x1000101002020010 0x20001010100040020087),(7,.c 0 0x24000001000060000407 0x1000101020020014 0x20001010100040020483)]),(7,.c 0 0x2402000108004020040d 0x821200181020020000 0x2000101010004002048f),(21,.c 0 0x2408000100004220000f 0x881200101002020000 0x2000101018004002000f)]),(52,.ds 0x8720f69427 [(38,.ds 0x87da23b0ca2bc5709814 [(65,.c 0 0x8000200006230040d 0x81202004002020000 0x101000404000048d)]),(34,.ds 0x117 [(49,.dc 0x8fd8c)])]),(4,.ds 0x8718c45c27 [(36,.ds 0x127 [(74,.dc 0x959e409817),(73,.ds 0x24a [(29,.dc 0x249865e463d2323c23),(21,.dc 0x926197918a)])]),(73,.ds 0x24a [(29,.dc 0x95a4f4dc26),(21,.dc 0x94a49865e46283f),(48,.dc 0x249865e4)])]),(34,.s 0 0x40000030c004020000f 0x228202a00c0422000080 0x202008000044202008f [(67,.dc 0x26e87e0c3a8a222c3d),(20,.c 0 0x248000030c040000000f 0x8012200c0040120000 0x2000100000044010008f)]),(65,.ds 0x251871f779db9631574dccc [(36,.ds 0x8660c48ceb2340e [(53,.dc 0x21f825e44d527328ae22c0d),(7,.s 0 0x81002040060320000 0x2008020204100000040d 0x2000100000404002048f [(62,.c 0 0x2400000200006020040f 0x20200001020020004 0x2002000000104000048b)])])]),(73,.ds 0x24f [(74,.dc 0x94a498fde4575273bcae29817),(36,.ds 0x9263b865e457d3748ceb2343f [(53,.dc 0x7ddb94d527328ae22c3d),(49,.c 0 0x2000002000040300409 0x800202001020020004 0x80020008506020048d)])]),(36,.ds 0x127 [(49,.dc 0x18a3bca7),(74,.dc 0x2523bca7)])]
private def c13a_60 : Cert := .ds 0x2097d92308c14 [(43,.s 0 0x8004140140030004c 0x4000080080002020004 0x40800c00814820000c8 [(49,.dc 0x24a62977574af29c57),(44,.ds 0x166 [(67,.c 0 0x10001010000000c4 0x1001480000200400 0x14010802204c4),(36,.s 0 0x4000080080002200084 0x1000101000000044 0x10801800820200c0 [(10,.ds 0x32856 [(7,.dc 0x785625752722c3d),(3,.dc 0x1e15895c07816)]),(3,.c 0 0x200100010100000004c 0x1080080002020080 0x800810822000cc)]),(73,.dc 0x25279db959d5c330560dc16),(10,.dc 0x251791b961d5d3fcca15c17)]),(10,.ds 0x57 [(25,.dc 0x24a614ca),(73,.dc 0x94a4f574ff)]),(73,.dc 0x21979016)]),(47,.s 0 0x5000944002100044 0x140002001c 0x5001145480200058 [(49,.c 0 0x200140020005c 0x800000120404 0x8054001004d8),(7,.ds 0x3f [(10,.c 0 0x408000180000000040c 0x4000145000000094 0x84000944000020488),(3,.c 0 0x180140030000c 0x5000944000020000 0x500014540000008c)]),(10,.c 0 0x180000200040c 0x5000945002000050 0x500014408002044c)]),(25,.ds 0x6152745d0b328ad22c3709c1f [(10,.c 0 0x1140800200040c 0x500014d002000050 0x500014428002044c)]),(7,.ds 0x9464f8660f45c3f [(49,.s 0 0x240900030001c 0x2020040008600020404 0x2020040405400100498 [(52,.ds 0x1a5 [(38,.dc 0x20979db14dc56)])]),(10,.s 0 0x4021011448000000410 0x100004920002000c 0x402000000500000049c [(44,.dc 0x695865dd62)]),(21,.ds 0xaa [(52,.ds 0x68c27 [(3,.c 0 0x100004840020000c 0x500014c000020000 0x401010440000008c)]),(3,.c 0 0x100144940020000c 0x200500014c200020000 0x200400010540000008c)]),(3,.c 0 0x200100014940010000c 0x5011448200020000 0x401140540000008c)]),(34,.c 0 0x101144840010004c 0x4021082048200020010 0x402008200048020005c),(3,.s 0 0x400000340800030040c 0x501014d000000044 0x5000544280320448 [(55,.dc 0x1b65c90e2a8a2)])]
private def c13a_61 : Cert := .s 0 0x4001011cc8200100401 0x20801222148020020000 0x4000022984200020483 [(65,.s 0 0x85003544020300000 0x20080222040600020409 0x2000501010440000048b [(36,.s 0 0x24080002041020300008 0xa0222040200020401 0x2000000502030048b [(44,.c 0 0x2408000000000020040b 0xa0200101020000080 0x2002000010020002048b)])]),(34,.ds 0x6ada545caa [(49,.s 0 0x2080000200042020000b 0x801200408220120000 0x2000101048840010008b [(47,.dc 0x9ae3b7858f5f0ea2888f0980d),(4,.dc 0x1e463d724f0ea28827)]),(4,.c 0 0x4001001448420300011 0x2085060848200020000 0x6084050800400000093),(3,.dc 0x9be4f8e5b65750b3a88b07c0f)]),(36,.ds 0x48caa [(77,.ds 0x26a574a608c1e [(21,.ds 0x9a61e7d9b66292642c8b09c1f [(47,.dc 0x871f779d7c55d370981e)])]),(4,.ds 0x3a823 [(57,.s 0 0x2081002940000120000 0x4080002049000200411 0x400100010c000220483 [(62,.c 0 0x6000002808000000411 0x200809000220000 0x4000000001000200493)])]),(3,.s 0 0x2001002141020300008 0x40012208c8200020401 0x400000088d02030048b [(54,.ds 0 [(71,.c 0 0x100000800030040b 0x801002109000020000 0x210400002048b)])])]),(4,.ds 0x26 [(47,.ds 0x17a [(21,.c 0 0x4080003800000200083 0x85000944000000010 0x5000144000020083),(48,.dc 0x269871f779dc95f1573a88b)]),(33,.dc 0x9b90b3a8aa22c27),(21,.dc 0x26e6ada54d8aa22c27)]),(21,.ds 0xaa [(52,.dc 0x94a396d9a56293722c1e),(3,.ds 0x949e76ad8a5701e [(46,.ds 0x9ba3f7dde4725775750b22c0e [(44,.dc 0x9463c79dcb5c95c)])])]),(3,.ds 0x1e [(43,.ds 0x5740e [(74,.dc 0x9464e7dde75dd623b08b)]),(74,.c 0 0x2001010c4800010040a 0x80522014c020000080 0x400010420012048a)])]
private def c13a_62 : Cert := .s 0 0x21011dcc002100040 0x248a02a2888022200400 0x4081082144280220440 [(72,c13a_52),(45,c13a_53),(32,c13a_54),(9,c13a_55),(63,c13a_56),(8,c13a_57),(23,c13a_58),(30,c13a_59),(2,c13a_60),(7,c13a_61),(1,.ds 0x945f62a80f [(4,.s 0 0x4000083c08022300410 0x522094c202020040 0x4005082144080000452 [(34,.c 0 0x80043c48020300040 0x40002a0808602020010 0x40800c2040482000052),(36,.ds 0x94526 [(49,.dc 0x7c5e16dd8a5fd353b0a715c36),(10,.ds 0x1e45e923434fe3acca2340f [(53,.dc 0x949f16fd35498ff22c570d80d)])])]),(34,.ds 0x117 [(49,.dc 0x18a5d8a60dc1f),(3,.c 0 0x1041448420300048 0x40212a08c8202020000 0x40200c088048200004a)]),(36,.ds 0x123 [(53,.s 0 0x81040009002000048 0x1020008080320400 0x8004000508030044a [(62,.dc 0x1f63f41f)]),(3,.ds 0x18a29c1f [(55,.ds 0x1b9 [(54,.ds 0x79db659d544d4a623c560780d [(62,.dc 0x7dde44988b)])])])]),(3,.ds 0x1f [(49,.ds 0x628a7 [(46,.c 0 0x42400020300048 0x820202080200020400 0x82004008400000044a)]),(55,.c 0 0x1041548020300048 0x210a08c8200020400 0x200c098400000044a)])]),(4,.ds 0x86427 [(34,.s 0 0x4001001048420300051 0x12b0c48002020000 0x4000090c00682000051 [(49,.dc 0x9ada263d7a5c8eb2bc8d),(77,.dc 0x9b97223423)]),(36,.ds 0x48caa [(53,.dc 0x6b13f328af08c06),(77,.dc 0x9a61f7d9e46d97a550ca2bc23),(0,.ds 0x6 [(42,.dc 0x24f725b96dd573a823),(44,.ds 0x162 [(21,.dc 0x24a87dc92bc23)])])]),(21,.ds 0xaa [(52,.s 0 0x4080012008002200001 0x85002144002000050 0x400500014c080220041 [(54,.ds 0 [(55,.dc 0x791b75513c)])]),(0,.ds 0x6 [(42,.dc 0x24f791c96e5b65fd5433c23),(44,.c 0 0x1000108000000051 0x2081080c08202020000 0x2080081c00082200051)])]),(0,.ds 0x6 [(42,.c 0 0x1000040022100051 0x2001090c40200020400 0x2000091c00080000451),(44,.s 0 0x2000000108022000051 0x80290c08222020400 0x80091c00080000451 [(54,.c 0 0x10004080a2000411 0x1040108000020000 0x51100080000411)])])]),(34,.ds 0x117 [(49,.dc 0x24a785b65e91607806),(21,.ds 0xaa [(52,.c 0 0x1050048402000049 0x885200048000020000 0x884040000480200049),(0,.dc 0x2197dde76e5b655d1607806),(3,.dc 0x83de45fd5f5511633c1e)]),(0,.dc 0x2197dde76e5b655d1607806),(3,.dc 0x83de45fd5f5511633c1e)]),(36,.ds 0x9a9aa48cea [(20,.s 0 0x2820040880000100049 0x8212000cd000000000 0x104004c280020049 [(53,.c 0 0x400104000c000100041 0x81020009000020008 0x4080040005080000049),(49,.c 0 0x2021002888000000041 0x20040889200120008 0x1040005000100049),(77,.dc 0x9ae1e825e457d26)]),(0,.s 0 0x20022988002200409 0x8252008cd022000040 0x5000044280220449 [(55,.ds 0 [(54,.dc 0x7c5e46fd5f5513f)])]),(3,.s 0 0x24020222888002200408 0x8210009cd022000040 0x20001220144280020448 [(55,.ds 0x1f7 [(54,.ds 0x26a6d9aa550ea [(21,.dc 0x8e5f1791bf5995d4d5272bc8b)])])])]),(0,.s 0 0x20011c88002300409 0x8252209cc022000040 0x5000144280220449 [(49,.c 0 0x2004288c000200041 0x2820210c88020100408 0x2000050404200120449),(55,.ds 0 [(54,.ds 0x1b6 [(21,.dc 0x791b756d53)])])]),(3,.ds 0x1f [(49,.dc 0x1a7629772a8a7),(55,.ds 0x7d9b9 [(54,.c 0 0x20001011408020300408 0x8050601cc000000000 0x20004050104000020408)]),(74,.dc 0x251929f6)])]
private def c13a_63 : Cert := .ds 0x9adeb [(73,.s 0 0x2000000149c24102804 0x2004a244022869 0x1001c6000026d [(50,.c 0 0x200000014804010284d 0x80049420002e00 0x8400044002044d),(10,.ds 0x77857 [(6,.ds 0x36 [(29,.ds 0xec [(42,.dc 0x156)])])]),(59,.dc 0x1de45cf6)]),(59,.s 0 0x800c48064902000 0x2000002004240082240f 0x2000081480864010040f [(9,.ds 0x1ac689945f1534b0a22344b [(44,.c 0 0x20000000c0804000042f 0x80090a000020200 0x2000081410004000060f),(5,.dc 0x9b9d96fda523c560a81603406)]),(54,.c 0 0x2000000040842410242f 0x86014a024022000 0x2000085414040000040f),(44,.c 0 0x2000000010006480206f 0x80c0a220822400 0x20000094c0804000044f),(6,.ds 0x17a5593c3b0d428836 [(5,.ds 0x2a [(47,.c 0 0x20000000040400100067 0x80840020002400 0x20000080800400020447)])]),(5,.ds 0x2a [(29,.dc 0x765bf4f12f438eb23c5603406)])]),(30,.s 0 0x28000004040044102c2f 0x20043c24822a00 0x20008001001c6080060f [(52,.dc 0x1f969562),(44,.dc 0x1f97ad9561d62470d22346b)]),(2,.ds 0x18554c6b0a814 [(26,.s 0 0x10d0800410040c 0x4000be00020044 0x8051c01c00100448 [(42,.dc 0x1a261d7a5c954458d428816)]),(10,.s 0 0x8000000d0800000042c 0x4000ba00820244 0x55c01800800648 [(61,.dc 0x1eb61d534348d),(42,.c 0 0x50c0180080024c 0x42a00020424 0x8000045041000800668)]),(44,.c 0 0x8000010d0800000082c 0x204100b800802a44 0x55c01a00820248),(3,.c 0 0x50c01c00900a4c 0x200004aa00022804 0x8002045049400802248)]),(44,.ds 0x5981e [(36,.c 0 0x28000000908004000c2b 0x40809020802a40 0x2000004400120082044b),(35,.s 0 0x8000000d08824800420 0x20002050000820800249 0x40c08200020649 [(13,.ds 0x6e [(47,.dc 0x26e5fc6b0d81e03806),(1,.dc 0x6d9725993f1ac360780f)]),(1,.c 0 0x40100824800268 0xc08a20820400 0x40c0800000064a)]),(5,.s 0 0xd08020802c20 0x20002010002220822042 0x20002011c08000000e42 [(54,.c 0 0x20000000408020000c23 0x204010a020022000 0x20000051100000020c03),(0,.c 0 0x108020802261 0x10c0a220022c00 0x8011c00000800e41)]),(0,.s 0 0x8000040108024802249 0x10c0a220022c00 0x8051c00000800e49 [(50,.dc 0x1f97ad954fcbc2346b)]),(10,.s 0 0x8000080d08024800400 0x2000201000222482004a 0x2000a091c0800000044a [(50,.c 0 0x44500020800248 0x20000004008000020402 0x2000804010800080064a),(9,.c 0 0x2800001090800000040a 0x8001c0a000020000 0x2000801140000000060a)])]),(10,.s 0 0x31c48224000408 0x204004b804800241 0x74800a00820649 [(75,.dc 0x25d6d9ab49d0b22c06),(77,.ds 0x9a9875d90d [(5,.c 0 0x41049800800260 0x80c4a200020400 0x80c1c01800800640)]),(1,.ds 0x6ad274340e [(47,.ds 0x1875e8eb [(5,.c 0 0x1801820000240 0x840000020420 0x1041800000662)]),(5,.dc 0x61d563b02a)]),(5,.c 0 0x61c00820800241 0x203084b000000420 0x40048a00820661)]),(5,.ds 0x2a [(29,.ds 0x1233ac06 [(48,.dc 0x6dd2b3a82e),(61,.dc 0x1ef5f1574348d)]),(48,.ds 0x61406 [(1,.dc 0x6ad865e92b45d0b22c2f)]),(0,.dc 0x48c06)]),(0,.ds 0x48c06 [(3,.ds 0x1e [(35,.c 0 0x50c00820900249 0x2020048a20822000 0x8002040048004002249)])]),(3,.ds 0x1e [(35,.s 0 0x40c00820900248 0x20048a24822000 0x800005004800400224a [(77,.dc 0x9ad0d2f88d),(61,.dc 0x7bcd5)])])]
private def c13a_64 : Cert := .ds 0x15713c14 [(75,.s 0 0x8000020142c00120800 0x20041040000e0d 0x206c4002040d [(58,.ds 0x25e831f65c966559364708d [(53,.c 0 0x8020000000840100809 0x24020401800020800 0x4000405040000209)]),(62,.ds 0x975f66ad765a92b4991c22c4e [(34,.c 0 0x2040004000080d 0x200a0000400000a00 0x2008000044002000d)]),(46,.dc 0x6ad774ac8b13806)]),(1,.s 0 0x20485202c00120800 0x20000441800000a28 0x48060740002002a [(44,.ds 0x589233dc57 [(48,.c 0 0x20000100040000c2a 0x20000002000020800 0x100004000060a),(50,.dc 0x20975dbf654f6234560780e)]),(53,.ds 0x1aa48cf729c57 [(48,.c 0 0x20400000040100c28 0x200a0004400020802 0x48100444000060a)]),(10,.c 0 0x4640040000428 0x4801043800020200 0x480140584000062a),(30,.ds 0xf7 [(36,.c 0 0x2000400004010082a 0x24000045000000a00 0x400024404002000a)])]),(10,.ds 0x11c15806 [(36,.dc 0x825ac649233d88d12c2a07816),(5,.ds 0x2a [(48,.dc 0x20c6a9855a9623d84d0bc16),(30,.dc 0x2097bdaa6896a4d4f61342e)]),(30,.dc 0x20c689924d4f607816),(3,.dc 0x831a207816)]),(5,.ds 0x2a [(48,.ds 0x61406 [(45,.dc 0x825ef609533d88d12c2e),(30,.ds 0x825ef759623d84d [(34,.dc 0x117)])]),(30,.s 0 0x20140040120824 0x20020041c00000a01 0x20000204c40020005 [(37,.dc 0x825f777d2b22c5f13406),(52,.ds 0x209759a554d3747014 [(62,.dc 0x1f7),(59,.dc 0x1df)]),(59,.dc 0x20c75dbf6ad6f54c8f13406),(62,.dc 0x831f76a96a471163dc8d0bc06)]),(0,.dc 0x6b1a35512323406)]),(0,.ds 0x20c4704e07806 [(36,.dc 0x209759ac5895448cf62344b),(30,.ds 0x3d84f [(34,.c 0 0x35040040100809 0x200a0040400000a00 0x20080000440020009)])]),(30,.s 0 0x24834200840100800 0x20000003c0002080c 0x480000544010020c [(44,.c 0 0x40010084000080c 0x2811003800000a04 0xc05000040020208),(48,.c 0 0x2000100004010080c 0x204a0242400020800 0x48020644002020c),(42,.c 0 0x241400084010080c 0x80043c00000a04 0x2480203440020008)]),(3,.dc 0x20c6891c07816)]
private def c13a_65 : Cert := .s 0 0x20001441c24302800 0x8004820146004022840 0x8024814305e00000040 [(77,.s 0 0x4001546804302200 0x20000000003c00000068 0x4004345604022268 [(10,.s 0 0x20000004040044000428 0x4801043a00020240 0x20004801205840000648 [(44,.dc 0x26b651765892c4710d2342e),(46,.dc 0x9ad945c9574dd2c4710d2342e)]),(58,.ds 0x831de3dc5c [(26,.s 0 0x20020001400840100048 0x24800140a00020000 0x20004800144044000048 [(36,.dc 0x5893748d0d35c8d)]),(36,.c 0 0x20020000100040100868 0x24000045000000a00 0x20004004044240020048)]),(11,.ds 0x5c [(37,.c 0 0x20000001400040300848 0x4000142000020820 0x20004000144040000268),(30,.ds 0x9b9675513748cf612c1e [(62,.dc 0x831f16fd926156f2b48f1342a)])]),(59,.ds 0x1de5dcf7348a71b036 [(34,.ds 0x172350a2 [(30,.c 0 0x20020004000040100028 0x20080040400022200 0x20000080000444220008)])]),(30,.ds 0xf7 [(34,.c 0 0x20000004040044102028 0x20080040404022000 0x20020081000440200208),(36,.c 0 0x20000000000044302008 0x4000145004002220 0x20004004344040020028)])]),(9,c13a_64),(10,.s 0 0x800002010006400042f 0x4821003820020044 0x4815201a4000044b [(61,.ds 0x1ef6ad7259d574dd1c [(48,.ds 0x6082e [(26,.dc 0x35016)])]),(42,.ds 0x55016 [(46,.dc 0x97d7255d1c42c14),(29,.ds 0xef [(6,.ds 0x779824991e3a8570d81f03c07 [(75,.dc 0x25d),(5,.dc 0x2e)])])]),(46,.dc 0x97dab5c9674dd1c42c16),(38,.dc 0x6ada2649824d50b3502e05c0d)]),(1,.ds 0xf [(59,.s 0 0x480640424302000 0x20042244022068 0x48020444000006a [(44,.c 0 0x10006400206a 0x480402220222000 0x48440004020004a),(50,.c 0 0x20400400060300048 0x20080044400002002 0x48400444002004a),(62,.ds 0x1f7 [(3,.dc 0x1df6e4d20d81e)])]),(30,.ds 0x20c55d1c3d8d72982f0780e [(34,.dc 0x82585550f7348a7),(13,.ds 0x6f [(5,.c 0 0x20300840020020 0x4001041800102000 0x4001005040120022),(36,.dc 0x2096a96a589232346c)]),(36,.ds 0x1233488d [(53,.dc 0x4d52729c8b0b80d)])]),(5,.ds 0x10b2b42a [(29,.c 0 0x20001504c20000842 0x24000043800000820 0x4000344600020062),(48,.dc 0x825d65b9572a8360bc0d)]),(3,.ds 0x8316655d1c42cd71bc360780e [(36,.s 0 0x4241024302808 0x4020144204022840 0x400010502030004a [(58,.dc 0x8319555cea354a20d80f)])])]),(2,.s 0 0x8004011501804100824 0x2400042c0000284c 0x4415603600120048 [(59,.s 0 0x40040004030202c 0x4800146000020044 0x4c14344240202048 [(34,.ds 0x765be54d163dcaa2386b0bc1f [(26,.c 0 0x1044004410004c 0x20080040604020000 0x2008000044000004c),(62,.ds 0 [(3,.dc 0x77db922c1e)])]),(26,.ds 0xd2 [(20,.dc 0x20f745a25513542cd40d816)])]),(38,.s 0 0x2411400840102804 0x3a0002086c 0x8002400005044002068 [(50,.dc 0x7bd925d8ae),(21,.c 0 0x140084020086c 0x8002010007800000804 0x8000000004240020068)]),(21,.s 0 0x1500c0020082c 0x8006010003840000844 0x8004004100640020068 [(42,.ds 0x157 [(30,.dc 0x975855511f45cf623c17)])]),(30,.ds 0xf7 [(37,.dc 0x7dd855512b3d8d42888b07816),(34,.c 0 0x404004410282c 0x20080040404022800 0x2009100044000000c)])]),(5,.ds 0x2f [(59,.s 0 0x4800544020102060 0x20020002620022001 0x24800344400200041 [(52,.ds 0x825d7695623dcaf [(34,.c 0 0x20000000060300061 0x20080040400022000 0x90000440020061)]),(30,.ds 0x825d75bd62551353d8ee2b8a6 [(62,.dc 0x3b0ad)])]),(30,.ds 0xf7 [(44,.c 0 0x400100840202821 0x2011003820000800 0x401000060222001),(38,.ds 0x4d407 [(52,.c 0 0x400000860302021 0x10000820020800 0x410004040202801)]),(0,.ds 0x6 [(36,.dc 0x825d66b1233d8eb2b88d1b82a)])]),(0,.ds 0x6 [(36,.dc 0x825d66b1232346e)])]),(30,.ds 0xf7 [(44,.c 0 0x8000400100844202809 0x2811003820000800 0xc05000060222009),(38,.c 0 0x8020015000840302809 0x20820003820020800 0x800005064202009),(0,.s 0 0x401040064302809 0x200a0043404022800 0x20494201440000009 [(35,.c 0 0x8020010000840300009 0x24020040824002000 0x4000240044222009)]),(3,.ds 0x9660f7c5d9759bf49d173d81e [(35,.c 0 0x2400000864202008 0x8004030040800100000 0x8006410200040122008)])]),(0,.ds 0x6 [(36,.s 0 0x8000400140004302809 0x24241024000840 0x424200200222049 [(38,.dc 0x9753543cea2a88f1b036),(62,.dc 0x97df76a96d)]),(3,.ds 0x825ef759a342c8d0d81e [(35,.c 0 0x20000600820300049 0x24020144a04022000 0x8004010344004002049)])]),(3,.ds 0x20c55d1c35c6f0d81e [(59,.dc 0x2097590b3506c),(75,.ds 0 [(13,.dc 0x976095b9665513549d1f42c6c)])])]
private def c13a_66 : Cert := .ds 0x2276ad6d4ad0d3dc8b15c07 [(47,.s 0 0x801841820302a00 0x20000000044400022847 0x20100801005c20200247 [(10,.s 0 0x100000800820000405 0x4801001820020244 0x104801005000000643 [(77,.ds 0x26a8957c5591f [(38,.dc 0x9be24779865e9264785713836),(44,.dc 0x26f77986589264785713836)]),(44,.ds 0x2255f962 [(1,.dc 0x885de6fd865fd264785713836)]),(42,.ds 0x2255511f0580e [(29,.ds 0xef [(6,.dc 0x17c558ea15c36)])])]),(44,.ds 0x167 [(77,.c 0 0x100000900000002840 0x20000801001800202a00 0x100801101800220240),(2,.dc 0x17c588af1bc4f0d816),(0,.c 0 0x100000900000000841 0x801801820202a00 0x100801001800220041)]),(62,.ds 0x1f66097c3a8aa [(13,.c 0 0x20000001000c00002047 0x80801000022000 0x20100080800c00020047)])]),(73,.s 0 0x2000801149820302a00 0x2004e600022845 0x100801005c20200245 [(45,.c 0 0x100000008060100c05 0x104801041800002240 0x4801209840020c45),(10,.s 0 0x2100000108060000405 0x482100ba20020044 0x104801005840000641 [(42,.dc 0x92625550ea13c16)]),(62,.s 0 0x4821001820000a44 0x42000a240222805 0x104c00009840202241 [(34,.ds 0x6ad3c45cf62a84f [(13,.dc 0x1b017)])]),(30,.ds 0xf7 [(34,.c 0 0x100021000060300805 0x20000a0040400002a04 0x2100080000440020001),(38,.s 0 0x100401000060302001 0x100820002800020804 0xc00004840202a05 [(36,.c 0 0x420000060302805 0x20000a0005000000a04 0x2000480004040022001)])])]),(77,.ds 0x26a5dd0b2b4a7 [(38,.ds 0x1de61935 [(21,.dc 0x9be24609722a85f)]),(44,.ds 0x1de61566 [(35,.dc 0x895d74fd1c2bc6f),(36,.s 0 0x480108000a02c00 0x100000009040000a40 0x100480000240222440 [(54,.dc 0x9be244f85f)])]),(48,.ds 0x7d986 [(34,.s 0 0x100001048400302840 0x20004040048000802a00 0x104040000600820240 [(30,.c 0 0x4001000040b02800 0x80040400022a00 0x104080000440120000)])]),(59,.ds 0x7d9de [(34,.s 0 0x20100080000400800000 0x100000448040302200 0x80408640b20000 [(6,.c 0 0x20000000448400302040 0x4800048200022000 0x20104800000400000040)])]),(62,.ds 0x1f6 [(34,.ds 0x9be257c5be6c5722a837 [(9,.dc 0x9a9bf5d93e45cf623c4b)])])]),(44,.ds 0x1de5990b [(36,.s 0 0x100000108040800c07 0x100480001020202200 0x480008240222c07 [(6,.dc 0x8853c1b05c15c36)]),(35,.ds 0x47014 [(13,.dc 0x885bf5dd624fcf61bc06),(39,.s 0 0x480108820200404 0x2050000820800245 0x4c0008200a20641 [(1,.c 0 0x40100820800240 0x480008a00220400 0x4c0108000200642)])]),(2,.dc 0x895a24fcaf1bc14)]),(1,.ds 0x2217d9de75dbf5bd3545d0b [(10,.s 0 0x100000448060800400 0x486104ba00020240 0x104841405840000642 [(45,.c 0 0x104841401820800240 0x100000048040000402 0x4840209840820642)]),(30,.ds 0xf62e8a6 [(35,.c 0 0x100000200860b00000 0x4020040820822200 0x104000044040102202),(36,.ds 0x226745b96bd2323c4b [(62,.dc 0x891aa5a8eb2fcaf2346f1780e)]),(9,.dc 0x899f1765ac4bca223c4b)])]),(38,.ds 0x1de4d50b [(52,.s 0 0x490000820b02400 0x100000000860820041 0x100480004040202641 [(11,.c 0 0x50004000900a45 0x60220804 0x100040004060a00241),(2,.c 0 0x850004800900244 0x400000840222404 0x100c40004040a02640)]),(2,.ds 0x14 [(13,.dc 0x2216fd3748d1c434f62346f)])]),(2,.s 0 0x48140a400320804 0x6840049800802a44 0x4cd0203e00820240 [(10,.c 0 0x4851249800800240 0x44a240020404 0x104841401840800644),(30,.ds 0x7bd1c3dcba29c4b [(36,.c 0 0x40040b02804 0x480241000822200 0x100480200040020804)])]),(59,.ds 0x7d9de [(34,.ds 0x117 [(30,.dc 0x899f1765bf68cf62f08f13406)])]),(62,.ds 0x1f6 [(34,.ds 0x117 [(30,.c 0 0x100020000060a00801 0xa0000400022a00 0x100091000440020001)])])]
private def c13a_67 : Cert := .ds 0x13513416 [(44,.s 0 0x800805183804000070 0x408a060002e05 0x800801009a40020c55 [(21,.c 0 0x10804020082d 0x80080100ba00020854 0x800805081840200059),(58,.c 0 0x40010804400086d 0x800801089820000a14 0xc05001a60020249),(3,.ds 0x1f [(11,.c 0 0x18804000084d 0x80000408b220020800 0x500224002024d),(39,.ds 0x6553c [(37,.c 0 0x10802400024d 0x200008000a020020404 0x2000081000000000649)])])]),(10,.s 0 0x8000242c8040000405 0x8000000c3200020078 0xd04400067d [(29,.s 0 0x5008060000439 0x480000ba20020040 0x4800285840000479 [(42,.dc 0x65587550ea)]),(35,.ds 0x6f95e470f705007 [(42,.dc 0x1b955cf615c360b82607806)]),(48,.ds 0x6ad82 [(45,.c 0 0x4804400042d 0x804001048000000250 0x400120004002064d),(62,.dc 0x6fd854f0d215c360a81e)]),(59,.ds 0x24e8e5be4f0f705c07 [(4,.c 0 0x2400a044000405 0x4820046000000250 0x480024c240020645),(5,.c 0 0x8000000c8040000425 0x8048200c2200020240 0x480020c040000645)]),(62,.c 0 0x400804400043d 0x402000b200020244 0x4000281040000659)]),(58,.s 0 0x4040c8040100869 0x8048210c9a00020800 0x804c01005844000249 [(29,.s 0 0x20048010c8800000800 0xc9060000879 0x4805000a40020079 [(38,.ds 0x4d91c [(48,.c 0 0x1000060000879 0x2000000000200020800 0x2000000004040000079)])]),(4,.ds 0x27 [(62,.dc 0x929d16544f09814),(2,.ds 0x14 [(42,.dc 0x24a74595434d42344f08c16)])]),(2,.ds 0x17 [(62,.dc 0x15d434d213c14)])]),(62,.s 0 0x4801009824202a40 0x2000a04002280d 0x4805281a4000024d [(5,.ds 0x2f [(34,.ds 0x117 [(2,.c 0 0x800008040002864 0x80088600022800 0x881000440220244),(30,.c 0 0x21080060200821 0x20000a0080400002a00 0x2000080000440020021)]),(2,.dc 0x13f4710b2bc6f0a814)]),(34,.ds 0x117 [(30,.ds 0x1823d8d4 [(9,.c 0 0x25000400000a0d 0x4820080040000814 0x4800000440020209),(4,.c 0 0x21000064202805 0x20000a0000400000814 0x2000084000444022001)]),(4,.ds 0x27 [(2,.dc 0x1f777d874588d1ac4b09814)])]),(4,.ds 0x27 [(2,.c 0 0x8044200854 0x480100b800002a04 0x4805201a40020250)])]),(59,.s 0 0x80080004c024200204 0x80002000224002007d 0x8042cc040000279 [(13,.c 0 0x404840010206d 0x800820048240022010 0x80080028444000005d),(34,.c 0 0x40c8400100079 0x8008200c8260020004 0x80080000046420027d),(20,.ds 0xa2 [(26,.c 0 0x48044100059 0x80082004a204020004 0x80080028404000005d)])]),(5,.s 0 0x800000049c00100864 0x2104a220222a00 0x800001285c20202244 [(30,.s 0 0x800021000060300825 0x800020042c00022a04 0x286c40020021 [(36,.dc 0x15f55d3748ceb2b88d1b82a)]),(0,.c 0 0x2cc000102861 0x80002004be20022800 0x800001285c20200241)]),(30,.s 0 0x104006430280d 0x800020043c04022810 0x800004281c4000001d [(9,.ds 0x8f1924d44f [(4,.ds 0x26 [(2,.ds 0x14 [(42,.dc 0x157)])])]),(38,.c 0 0x100086030280d 0x800024003800020814 0x24006044022009)]),(3,.c 0 0x100c824302a05 0x8000200c3c0000084c 0x420f604022249),(0,.dc 0x16d5752313806)]
private def c13a_68 : Cert := .s 0 0x4005dc6004b02200 0x2000000488b040000c10 0x2000400034c244822e00 [(34,.s 0 0x41448404b02a48 0x20004800848044002800 0x4844800640820248 [(43,.ds 0x9b9b7574bc22c5f [(9,.c 0 0x20000000480040100828 0x80080400020a00 0x81400440120028),(5,.ds 0x2a [(21,.c 0 0x1480040200860 0x20000080080400000800 0x80000440020060),(48,.ds 0x1872fc5c [(30,.dc 0x26b6095c45cf62342e)])])]),(5,.ds 0x26e6dd8542cad29c8b1342a [(23,.dc 0x2697d9de6fd17438f62fca2)]),(4,.ds 0x27 [(47,.dc 0x26e7c5d96fd855e8ad22c4d),(62,.ds 0x26f7c5d96f9b10dc23 [(9,.dc 0x26e6fd3e45cf612c27)])])]),(35,.ds 0x56d1c [(47,.s 0 0x20000000800800100408 0x4000144800020060 0x20004000144004200668 [(13,.dc 0x9ac8d1bc360b826),(4,.ds 0x269759be2b88d13c23 [(26,.ds 0xd7 [(6,.dc 0x9b9b95f11e34836)])])]),(54,.s 0 0x20000480408800202400 0x1c0800100038 0x480708000322438 [(38,.c 0 0x20000000400800100438 0x480000800222000 0x480404004302438),(26,.c 0 0x5c8004100418 0x200040400c8800000000 0x4040600800120418)]),(6,.s 0 0x20000000448804202040 0x48200122438 0x20000000284800100478 [(44,.c 0 0x100804200078 0x480408800022400 0x480588200002478),(62,.c 0 0x20000000000804000068 0x480488800202410 0x20000480608200222448)]),(5,.ds 0x2a [(21,.c 0 0x20000000408840200000 0x4000140a00020020 0x200040001cc040000020)]),(3,.ds 0x1f [(39,.c 0 0x20000000108004102408 0x4000008a04822200 0x20004000200800a00608)])]),(54,.s 0 0x48144a004322800 0x20000000049004002838 0x484283000020038 [(38,.ds 0x135 [(10,.c 0 0x20000004400004000438 0x845003004020000 0x841405000000438),(50,.dc 0x77dd16e5b75d9374988d0981e)]),(10,.ds 0x9b9bf5dd624acd222c560a81e [(48,.dc 0x26b6156f5712f23c26)]),(44,.ds 0x167 [(36,.dc 0x1d16e5b7498d223c2e0981e)])]),(6,.ds 0xd82e [(13,.s 0 0x200048009cc000000040 0xc89000102038 0x4804745200120078 [(48,.c 0 0x1888000100078 0x200040009cc000002000 0x4000344200022078)]),(26,.s 0 0x801c49004100050 0x2000000004a204020408 0x20000801285000000458 [(44,.ds 0x1855f162570d2 [(46,.dc 0x26a765d76fd775995d3501e)]),(62,.ds 0x1f6 [(4,.c 0 0x4801802004000040 0x480c0b000000410 0x4c81608200020440)])]),(59,.ds 0x26b7782f09c1f [(39,.dc 0x1f1765d76fc2e0981e)]),(3,.c 0 0x20000001c88000300c08 0x40009cf000000840 0x20004004344200020448)]),(5,.ds 0x2a [(21,.s 0 0x48009c8040000820 0x804cb200020800 0x4881c01040200000 [(38,.dc 0x9b9df6e5875f1724d4af)]),(48,.ds 0x18658953 [(38,.c 0 0x1800040900c20 0x480802200022800 0x480004040102620)]),(59,.dc 0x7786b)]),(59,.ds 0x1de [(13,.c 0 0x20000000c88040100018 0x48009cc000002000 0x4804744240120018),(26,.ds 0x26b5dd625793e348a709c1f [(62,.c 0 0x20000000408044000418 0x480080a204020000 0x4800e80040000418)]),(3,.c 0 0x20000000c88040300408 0x48009ce200820200 0x4804744040b00608)]),(3,.c 0 0x20000001c88040300c08 0x40009cf004802a00 0x20004004344244822608)]
private def c13a_69 : Cert := .ds 0x77935 [(52,.s 0 0x800490000800120804 0x800000000860202c0d 0x480004044220609 [(23,.c 0 0x800010000840100c3d 0x800800000800820804 0x800004040800439),(6,.ds 0x370bc27 [(21,.dc 0x1bf69caa22c360b82607806),(10,.dc 0x6fda73a8d222c360b82607806)]),(4,.dc 0x75dbf3d8ec22c6f1785609806),(5,.ds 0x2f [(21,.dc 0x1bf3d88b0b806)])]),(5,.s 0 0x800001400820b02a24 0x800060802a40020c05 0x41804260a02603 [(36,.ds 0x126 [(13,.dc 0x8f86c0d816),(6,.c 0 0x20804000000867 0x800020801020300c00 0x4200320447)]),(59,.ds 0x1de [(13,.dc 0x8f86c0d816),(6,.c 0 0xc06000100067 0x8004a0802020200400 0x480004200220447)]),(6,.ds 0x1af615363b0ad17c3603806 [(13,.dc 0x23f6b1875f11f4348d1ac16)])]),(10,.s 0 0x80002480086000040f 0x800080403a20020014 0x8040504400061b [(23,.ds 0x1ab608ba [(50,.c 0 0x40004080040f 0x802800005000800010 0x280400404002040f)]),(48,.ds 0x1b96ddac618f70dc2607c07 [(1,.ds 0xf [(54,.dc 0x6ad873a8d20780d)])]),(54,.dc 0x6d9ab3480d),(6,.c 0 0x4c0002400040f 0x800824803a00020050 0x880080000580000045f)]),(30,.s 0 0x880000500084010081d 0x800020002824a22a04 0x4064a0221b [(59,.dc 0x77cf73b0d22f8ae29c6e13827),(36,.ds 0x127 [(13,.dc 0x1b827)])]),(2,.ds 0x35414 [(13,.c 0 0xc0180010005c 0x80004a00022004 0x8000085005000002058),(3,.dc 0x77d945f12b47d0b22c5f07817)]),(0,.ds 0x48c06 [(59,.s 0 0x4c00020b02009 0x800824802200020050 0x800800004004a02259 [(54,.dc 0x8f1d975dbf649773b0af1bc26)]),(3,.ds 0x1e [(35,.dc 0x8f11c3546b)])]),(3,.ds 0x1e [(35,.dc 0x8f1ab5e91c42cec35caf22c6f),(59,.c 0 0x44800024902248 0x4a0402224a22000 0x4c040400020024a)])]
private def c13a_70 : Cert := .s 0 0x8800000d08864000c24 0x800000002820a2220d 0x14c88240a02e09 [(36,.s 0 0x8000000988024802c20 0x80000000106480205f 0x4888240020c4f [(9,.dc 0x5f15c4f0f61704f0781603806),(21,.c 0 0x800000098804000086f 0x800080889000200810 0x8400024022004f),(54,.dc 0x6dd5b4f1273481603806)]),(48,.s 0 0x40100064802069 0x88a224822c00 0x41888040200e49 [(2,.ds 0x16 [(54,.c 0 0x240010a00400282c 0x80088000020c14 0x2481082000202418),(4,.dc 0x5e9663dcba09817)]),(4,.ds 0x26 [(54,.c 0 0x1008024200c11 0x4010a004022800 0x40100000020413),(1,.dc 0x17a598f72e80f)]),(71,.ds 0x23e6dd3c3dcd22e85c07c07 [(1,.ds 0x23c6d9864fcbe2bc6f1380d [(47,.dc 0x23975dbf6157c2b44d0780e),(3,.dc 0x8fd825993c350ba2a86c17c1e)]),(5,.ds 0 [(23,.dc 0x13f2f05e)])]),(1,.ds 0xe [(54,.c 0 0x1008024202c28 0x4018a004022800 0x4010000002042a)])]),(54,.ds 0x1b65dc06 [(1,.s 0 0x800000580024200838 0x80048008a000022c00 0x48010800000243a [(50,.c 0 0x408020202c0a 0x800840108000002810 0x84410000002040a),(35,.c 0 0x10082400042a 0x800480488820202010 0x48040800022240a)]),(4,.dc 0x7add76fdb168d3f23426),(59,.dc 0x23975dbf4f01e),(39,.dc 0x4fcef1701e)]),(59,.s 0 0x480d8a004a00400 0x88206000224f 0x48440824022044f [(52,.ds 0x1a33b0bc1b02a [(9,.c 0 0x10804000043d 0x480008000020204 0x490000040020439),(4,.c 0 0x108064800055 0x480008020222404 0x490000040202451)]),(5,.ds 0x2a [(23,.dc 0x15b4acbc)]),(4,.ds 0x27 [(2,.c 0 0x804900004802050 0x40a244822404 0x800508040200654),(1,.s 0 0x4c0a224222000 0x800108024802250 0x804902200820242 [(30,.c 0 0x102044802402 0x800002020202210 0x804000060220602),(10,.c 0 0x804908024800240 0x40a224020410 0x800500000800652)])])]),(1,.s 0 0x4980024a00078 0x4c8a240022c00 0x508040002c7a [(9,.s 0 0x498a800020800 0xc88040000e38 0x440284002043a [(71,.c 0 0x80000410080000082a 0x800000c0a840020c00 0xd0804000060a)]),(35,.ds 0x8f11c [(47,.ds 0x17f [(13,.dc 0x17a23c6b)]),(43,.dc 0x1d75895d3d8ec2f0af0a80e)]),(71,.ds 0x23c [(47,.dc 0x8e5d76fd7a350af1b05c),(50,.dc 0x648be2bc5c)])]),(4,.ds 0x26 [(47,.ds 0xef35c8d08c06 [(6,.ds 0x17f478ec3506c17c570d816 [(21,.dc 0x470ad22c5c09814)])]),(39,.ds 0x13c [(35,.ds 0x47836 [(10,.dc 0x97da72e85713406)]),(6,.dc 0x9756742cea2a86c0dc2705806)]),(6,.c 0 0x400824202c05 0x102a00020854 0x8000014100000002451)]),(6,.ds 0x37 [(13,.c 0 0x8000000108800002065 0x800010c88000002008 0x14c00a0002004d),(21,.dc 0x25d5c9675790b2a85c0bc06)])]
private def c13a_71 : Cert := .ds 0x7d9de [(30,.s 0 0x1000064a02c0f 0x480003404022810 0x49428244002040f [(35,.s 0 0x800000000086000042f 0x4020000824822204 0x401028004480260b [(21,.dc 0x97def2a82e0980f),(4,.dc 0x975aa6896a0980d)]),(53,.s 0 0x8006000000044a02802 0x20000400022c39 0x800600100044000063b [(59,.c 0 0x20000044a00439 0x4a0000400022200 0x48000044002043b),(36,.dc 0x975f749c5613c2e0981e03406)]),(5,.ds 0x12c2e [(1,.ds 0x5bc0d [(43,.ds 0x15c [(13,.dc 0x6b)])]),(2,.ds 0x14 [(13,.dc 0x689272386b)])]),(9,.dc 0x689926156a5704d)]),(34,.s 0 0x1000424a0284f 0xa0c08004022800 0x94c8860000004f [(9,.ds 0x1aa689925e95c4f08d12c27 [(48,.dc 0x6ad855f08b1342a),(5,.dc 0x7dddf6e5ab6957c5c88b13c2a)]),(5,.ds 0x6157c5c95c4f10b2fcaf1bc2a [(29,.dc 0x7dddf6e5b76090f0b80d),(54,.ds 0 [(61,.dc 0x7bcad)])]),(54,.ds 0x25d5c95f4f027 [(61,.dc 0x7ddb96dd87574d209814)]),(4,.ds 0x69d3c23423 [(53,.dc 0x1722f88b09c0d)])]),(5,.s 0 0x4841409820802260 0x2000a020022c07 0x4851281a00800e47 [(47,.ds 0x5f0eb2346b1704b [(21,.c 0 0x800000867 0x80801800020800 0x81800000220047)]),(21,.c 0 0x488800000867 0x20b008b200020800 0x2091001800200047)]),(10,.s 0 0xc0802400040f 0x486100ba24820240 0x485528180080064f [(75,.ds 0x25a09814 [(47,.c 0 0x80080000004d 0x80001820000610 0x8000000002045d),(46,.c 0 0x4040082080024d 0xa0082a20020414 0xc0280000800659)]),(4,.ds 0x26 [(1,.dc 0x649765a80d),(2,.c 0 0x4855a09800800044 0x40a200020414 0x4841401804800650)])]),(2,.ds 0x18534814 [(13,.s 0 0x91c88800000004 0x180000205c 0x84a89200020058 [(54,.dc 0x96977)]),(3,.s 0 0xc89004a0080c 0x484088aa00020a40 0x800485540180000024c [(45,.dc 0x16a350bf)])]),(0,.s 0 0x4e88024202801 0x486000ba00822a40 0x8004855a81800800241 [(4,.ds 0x65426 [(47,.c 0 0x800804002851 0x480001024022a00 0x481000800220051),(45,.c 0 0x41408824802a41 0x8006800009004002810 0x8006840200800820241)]),(3,.ds 0x6541e [(43,.dc 0x5706e)])]),(3,.s 0 0x30e8a224200808 0x4841089800802a40 0x4875a03a00820048 [(75,.c 0 0xe88020202a08 0x406088ba00820840 0x8004040401820802248),(1,.ds 0x5f16d4ad0d13c0e [(53,.dc 0x6ac6c)])])]
private def c13a_72 : Cert := .s 0 0x1c48064800408 0x80082004b804020044 0x800814e81a4000044c [(75,.s 0 0x8800080c08820000404 0x80002000286002005d 0x80e88240000459 [(9,.s 0 0x88000204c8040000404 0x800020ac3000000209 0xe0a04002040d [(4,.c 0 0x20a0a840000405 0x80443800000210 0x80409040020415),(35,.c 0 0x800000080084000040d 0x8000204c8800000204 0xe08040020609)]),(23,.s 0 0xc804080040d 0xa04cb200020010 0x8060104000041d [(71,.dc 0x8f13f48d1c4348d),(35,.dc 0x56d534fd1c4348d09814)]),(42,.s 0 0x40c40060000409 0x43a00020044 0x800004080184000044d [(45,.c 0 0x4040086000004d 0x8000000041820000414 0x8000040240040020449),(4,.ds 0x27 [(2,.ds 0x5e816 [(54,.dc 0x25a5588d08c14)])])]),(36,.c 0 0x800004000806000004d 0x800020889020000414 0x60a80240020449)]),(54,.ds 0x1b65c806 [(1,.s 0 0x844c8004000430 0x8000210cb820020000 0x800081401820000412 [(45,.ds 0x5a8d4 [(5,.c 0 0x448800000422 0x800841001820000000 0x841248000020402),(3,.c 0 0x40802400040a 0x800841049800000000 0x84120180002040a)]),(3,.ds 0x1df6e5b7655855c8ea0780e [(71,.c 0 0x800004401804000008 0x80008000a800020402 0x8140900000040a)])]),(4,.ds 0x27 [(2,.dc 0x61d5634814)]),(5,.dc 0x1873bc2a)]),(9,.s 0 0x34ac804000040f 0x8008000cb800020010 0x80080100184000061f [(46,.dc 0x1ac651725b5534b08d12c2a),(5,.ds 0xb817 [(1,.dc 0x23c61d3e13c0d)])]),(5,.ds 0x8f1875c93e470ec2fc2a05006 [(1,.ds 0x1aa5e9765a95c47d0b0b80d [(29,.ds 0xef [(6,.c 0 0x801c83800000060 0x8ca020000402 0x801249a00020442)])]),(42,.ds 0x68d5748c8d [(48,.dc 0x6097c4b0ea2e88b15c360bc16)])]),(1,.ds 0x9c0e [(47,.dc 0x8f1873480d),(46,.dc 0x5c8bc)]),(4,.ds 0x26 [(47,.c 0 0x1040824000045 0x80841004000410 0x80800800020445),(0,.dc 0x1722fc06)]),(0,.ds 0x6 [(46,.dc 0x5c8bc)])]
private def c13a_73 : Cert := .s 0 0x41449c24b02a40 0x800024aca204022810 0x8000074a03e00820242 [(63,c13a_63),(65,c13a_65),(68,c13a_66),(73,c13a_67),(77,c13a_68),(38,c13a_69),(44,c13a_70),(62,c13a_71),(10,c13a_72),(30,.s 0 0x1040064b0200f 0x8000300c3c04802010 0x800004201c4002001f [(75,.ds 0x25a8f1ac5712f3ac6b1704b [(21,.dc 0x2598edbf6ad5b54d1c09814),(23,.ds 0x2fc23 [(37,.dc 0x1574ac8b09814)]),(4,.dc 0x1533b05e09814)]),(59,.ds 0x8f9de6955d22c2607c1703c07 [(9,.ds 0x1ac6895c54d2c2344b [(5,.dc 0x8e5d975dbf6948f0a81603806)]),(5,.ds 0x3b82a [(21,.dc 0x8f0ae)])]),(5,.ds 0xb817 [(1,.ds 0x23c6b15c2e8a622c5c13c0d [(13,.ds 0xa22386b [(45,.dc 0x1875a8a7)]),(45,.dc 0x61d6a3bcbf)]),(9,.ds 0x23c1704f [(2,.dc 0x6895d54d2f4708e12c14)]),(11,.c 0 0x8000210c0420a00805 0x8000300c3040100820 0x200440120025)]),(9,.ds 0x23c1704f [(4,.dc 0x1ac6899254d2c1784b)]),(11,.dc 0x23c6b15c48d163dcba29c5c)]),(2,.ds 0x14 [(13,.s 0 0x91c88800100004 0x40041c0000204c 0xc4a89600020048 [(5,.dc 0x6c42f),(4,.c 0 0x8000015009c00100054 0x80c48000002004 0x80e01e00020050)]),(26,.ds 0x688d5 [(59,.dc 0x75dbf6c57a5b50d3508d07816),(42,.ds 0x1534701e [(4,.ds 0x26 [(54,.dc 0x1eb75dbf6c51e)])]),(3,.c 0 0x10c0940410004c 0x4100aa04020000 0x41281c0000004c)]),(59,.s 0 0x810c48000b00204 0xa60002007c 0x8042c0400a00278 [(54,.dc 0x1b6694aa)]),(5,.ds 0x18554c2a [(21,.dc 0x1b768d544ad0b2b416)]),(42,.ds 0x1534701e [(4,.ds 0x25975dbf6556d5592345d0d [(47,.dc 0x1855e8ad)])]),(3,.c 0 0x8000015c8900010080c 0x4088ae00820a40 0x40601c00a0024c)]),(5,.s 0 0x801449020b02a20 0x6004ac00022841 0x851281e20a00241 [(47,.ds 0x23e6157c478ad1340f [(13,.dc 0x8e5d96fd7f48d1623c3603806),(42,.c 0 0x800c00100863 0x801841020200a00 0x801001c20220243)]),(71,.s 0 0x800000408800302a21 0x800851003a00800840 0x841209000a22241 [(34,.c 0 0x40408400902861 0x2090008200022802 0x20d1000400a00243),(1,.c 0 0x841409800902a60 0x48020a200222800 0xcc1201800a00242)]),(1,.ds 0xf [(54,.c 0 0x480648400122820 0x8210cb820202800 0xc81201c20220002)])]),(59,.ds 0x1de [(34,.ds 0x77d9557c8d07806 [(52,.dc 0x1a23bcaf),(1,.ds 0x239765bf6ad5b42c8f [(50,.dc 0x23b2340f),(4,.ds 0x1be6dcbf22c4f0dc26 [(47,.dc 0x1df6e57a55cec2bc36)])])]),(3,.s 0 0x44802430200b 0x86004a004822240 0x85428020080024b [(47,.dc 0x23f5e9573b0ad13436),(71,.s 0 0x54200004802249 0x48040a204a22000 0x4c040800020024b [(20,.ds 0xa2 [(45,.dc 0x1725b40f)])])]),(0,.s 0 0x40448024b02241 0x80082004a004022010 0x800854280200800251 [(47,.dc 0x5e9573b0ad13426)])]),(0,.ds 0x6 [(36,.ds 0x48c1e [(43,.dc 0x965d76fd5d)]),(3,.ds 0x1e [(35,.s 0 0x800040c00820900049 0x800020048824222200 0x502c8204a02249 [(75,.dc 0x8edd76fd5b54cbc2344e)])])]),(3,.ds 0x1e [(35,.s 0 0x800050c00820900248 0x8004a00c8820202000 0x4c0208200a22248 [(26,.dc 0x8edd16e5b74f11f3500e),(1,.ds 0x8edb12f00e [(9,.dc 0x23c745b95755722c4f)])])])]
private def c13a_74 : Cert := .s 0 0x12000010cc9400000800 0x20000cc3000209c2 0x100020010054802001c2 [(30,.s 0 0x100000000c0040200809 0x200000c3c00020910 0x20000005c4020019b [(52,.ds 0x1a5 [(38,.dc 0x99e0968d1c2a88f10c26),(44,.dc 0x267825624708f10c23)]),(48,.ds 0x187 [(44,.dc 0x9864f831ef615622b43f0980f),(34,.dc 0x614ad0fc0e)]),(44,.ds 0x26192a0c77d622b40e [(61,.dc 0x7ad675751c2a88f10c26),(7,.dc 0xaf0980d)]),(73,.ds 0 [(59,.dc 0x24f4dcad0fc26)])]),(37,.c 0 0x1000000140a000200049 0x1200400014c100000992 0x20040001460800208cb),(35,.s 0 0x100200004cc800000080 0x22010000b0002014a 0x20100cc0002001ca [(47,.c 0 0x800800200009 0x60001449000001d2 0x60009440000200cb),(44,.ds 0x59826 [(43,.c 0 0x40400800200049 0x2002000180800000182 0x20020401000000200cb),(39,.ds 0x4fc3f0d81e [(52,.dc 0x991a55893c47cae0f43709c06),(0,.ds 0x9864a58806 [(54,.dc 0x1b6)])]),(0,.c 0 0x10000000400800200009 0x20101008000001d0 0x1002002200d9)]),(4,.c 0 0x10000010408800200001 0x1000600004c1000001d2 0x6000044a002200c3),(0,.ds 0x6 [(42,.c 0 0x20040000800200049 0x2022010440800000180 0x20000504002000201c9)])]),(44,.s 0 0x20220109880000009c2 0x20000c89200020818 0x20114010802001da [(54,.c 0 0x10000001488000200891 0x1000201010900000010a 0x18008002089b),(59,.c 0 0x12000010c08000200009 0x100000001880000001d2 0x1002802200cb),(0,.c 0 0x20001c88000200059 0x2022010989000000980 0x20000001002800208d9)]),(4,.ds 0x13649c27 [(61,.c 0 0x1c084002008d1 0x604084c100000900 0x40400446800200d1),(1,.c 0 0x1c09400200950 0x484084c300020800 0x48400454800001d2),(0,.ds 0x7 [(36,.c 0 0x1000000080c0000008c1 0x849100200910 0x443802200c1),(8,.s 0 0x10000001400400200011 0x1000081004c000000900 0x80004c680020811 [(47,.dc 0x2617dd7f5513617023)])])]),(62,.ds 0x24f831a76097c2a83d0d81f [(0,.ds 0x989e96d9855dd272b43f07806 [(73,.dc 0x2649295e4f9171783e0dc1f)])]),(0,.ds 0x262925a74d9270f83607c06 [(47,.ds 0x17c [(42,.dc 0x7a57e45c3f0dc1e)]),(59,.dc 0x24f)]),(3,.ds 0x1f [(7,.s 0 0x200201144800020000a 0x10000000049700020000 0x1200201008540000008a [(47,.dc 0x985ef77d7c55d264580d)]),(38,.dc 0x98a4f7b9a65f0460d81e)])]
private def c13a_75 : Cert := .s 0 0x2100032c41402000140 0x2000022204c300020887 0x2010000100d4802009c7 [(30,.s 0 0x24000003000840200807 0x2000020006c02020980 0x22100000004442000187 [(52,.ds 0x25672da259cca2b814 [(49,.c 0 0x100002004400200085 0x104810000040000900 0x4800004440020885),(42,.ds 0x89dc954c8d [(7,.dc 0x9462673da55511f2a88b0f417)]),(8,.dc 0x94a2668caa23443)]),(36,.ds 0x925cb55127 [(44,.c 0 0x22000000100002000887 0x4000200001042200900 0x24000000000040220087),(38,.c 0 0x22000022004002000887 0x4000220001040200100 0x24000000004040220887)]),(44,.ds 0x7bd67 [(25,.dc 0x92a277a5cb6152c328ad),(8,.dc 0x95e4a885eb77d87588af23443)]),(42,.ds 0x154 [(35,.dc 0x269899ef54c8d0500f),(57,.dc 0x899eb2340f)]),(57,.dc 0x1cb4b05e)]),(35,.ds 0x6ad1c [(42,.c 0 0x24100000000800200047 0x2102010c40002000180 0x22000010c00a020201c7),(44,.ds 0x166 [(54,.ds 0 [(61,.c 0 0x4000000408802200005 0x2040100800020104 0x4000040108000220081),(8,.c 0 0x20000000408800200007 0x100010100800000100 0x20100000108000020007)]),(8,.ds 0x9a5ef11c14 [(0,.c 0 0x2000000100800200001 0x2010c08800000100 0xc08200220001)]),(74,.dc 0x7bc14)]),(54,.c 0 0x2400000040c800200005 0x2030000902020186 0x2410201000c002000183),(74,.dc 0x257925352bc3d0500d)]),(37,.ds 0x12b [(32,.dc 0x95a244b806),(74,.c 0 0x41040001440002000c2 0x10020040a000000904 0x420054c0800208c6),(57,.ds 0x72566 [(62,.c 0 0x100003008002200841 0x200400040a002020800 0x21040004000800000c3)]),(44,.c 0 0x220000001080020008c7 0x10000040a002020900 0x201000014000802001c7)]),(44,.ds 0x93def69d7c5893c3305c [(46,.ds 0x5d837 [(0,.c 0 0x4000022008c1 0x102000100002000900 0x1000001002800200c1),(2,.dc 0x7ad725990d33caa234430d814)]),(2,.dc 0x24a89dee6897a59cca0f814),(0,.dc 0x9292711c06)]),(54,.ds 0 [(74,.dc 0x1f77bdab55d3c17014),(61,.ds 0x1eb608cf2a88d10c06 [(2,.c 0 0x300c402200984 0x102000448100000804 0x100000404482020180)])]),(74,.dc 0x1f77bdab55d3c17014)]
private def c13a_76 : Cert := .s 0 0x2020013c08882200800 0x2020408a002020841 0x70868802000c3 [(36,.s 0 0x40200029cc002200882 0x20200889042000079 0x41440c00208fb [(75,.ds 0 [(67,.dc 0x25a87dc9588af1703608c06)])]),(42,.s 0 0x2020010c40402000891 0x8002000042040020842 0x80220010004c02000d3 [(50,.ds 0x1e972d95338aa07c07 [(73,.dc 0x94a4f725173d8cf0fc3607806),(74,.dc 0x1ef)]),(35,.dc 0x9660c72d57470f60fc360b81e),(74,.ds 0x9581f [(7,.c 0 0x4000000c02040200038 0x2200842400020000 0x2104004400200ba),(5,.ds 0x2f [(61,.c 0 0x20000c00040200860 0x4022000840400000800 0x40000000004c0020060),(1,.dc 0x8317c54d2e2a88f0d80d)])]),(5,.ds 0x2e [(7,.ds 0x3f [(30,.ds 0xf6 [(34,.dc 0x117),(65,.dc 0x20f)]),(65,.dc 0x20972da74bc3e0a80e)]),(65,.ds 0x83d173d836 [(61,.dc 0x20c7ad8254ccc2a88d),(1,.dc 0x20972d824bccf2a80d)])]),(3,.ds 0x1f [(75,.dc 0x96a0c5f17754d2e330af23436)])]),(74,.s 0 0x4020014882800200800 0x20200104c00020860 0x149864800000e2 [(39,.ds 0x13c09c1f [(35,.dc 0x6951e)]),(30,.ds 0x4d4f709c1f [(34,.dc 0x25769592571162bc2a0981e),(44,.c 0 0x4020000000840200838 0x2022000102800020882 0x20020141800400000ba)]),(46,.s 0 0x4502c00200078 0x6204002880020082 0x60001844800000fa [(11,.s 0 0x26000584000200842 0x20200080400020838 0x600410448000007a [(37,.dc 0x825f759d374b05f0b8260780d)])]),(4,.c 0 0x4000014800c00000850 0x2006000106800020882 0x60060001044802000d2),(3,.ds 0x1f [(38,.dc 0x1975f13547cff0d81e)])]),(67,.s 0 0x20015c82800200800 0x8020200104c00020860 0x80000149864800000e2 [(39,.s 0 0x800000400ac00000821 0x2001080000208c2 0x1102c802000c3 [(52,.ds 0x1a245cfe2b83d0bc27 [(59,.c 0 0x1084000000f1 0x80010008000020000 0x800100004802000d1)]),(59,.c 0 0x4102400000071 0xa0400a000220000 0x8000084802000f3),(4,.dc 0x1945893f4b11c17c3e0d826)]),(30,.ds 0x4d4f7 [(59,.c 0 0x80000002040200031 0x2080200106400020082 0x20000141844400000b3),(34,.dc 0x969a26495c3d8ae09c06),(4,.dc 0x93def695944dd2c3d85e09806),(44,.s 0 0x80004102840000022 0x20204082800020881 0xa0001080040200883 [(52,.dc 0x219831a52b85c0f406)]),(0,.ds 0x6 [(52,.dc 0x69536)])]),(59,.s 0 0x2080010d064000000c2 0xa0000882000020011 0x200001844802000d3 [(50,.dc 0x21f831955dd622bc8d08c06),(5,.dc 0x93e1f825cb69d775895c0a806)]),(4,.c 0 0x14c02800000891 0x8000204106c00020042 0x80000011044802008d3),(0,.dc 0x839a2651855e92c2b45e0f806)]),(44,.s 0 0x802000498a802000861 0x202201088800202080a 0x200201500288020004b [(46,.dc 0x965e972d7259caa0f42f09c0d),(30,.s 0 0x410284000002b 0x20204082802020890 0x2000108004220089b [(52,.dc 0x20969c26),(59,.dc 0x24a82567570ca2b83d0bc0d)]),(4,.dc 0x1a26498259d2b0fc26),(7,.dc 0x839945f95e4f92c4703e)]),(30,.s 0 0x20003000042200839 0xa026000006002020802 0xa00601408404000003b [(35,.dc 0x966497c5e972d5f470cf0f40d),(34,.c 0 0x20007080402000839 0x20a00080042220800 0x8100004402000bb),(7,.dc 0x20972da76515c4d52c0f40d)]),(34,.ds 0x15c45c2f09c1f [(50,.c 0 0x20000408400200059 0x2020200008002020882 0x20000040004020008db)]),(5,.ds 0x5702f [(37,.c 0 0x202000200c0020008c3 0x2400040a000020820 0x40014040802000e3)]),(4,.c 0 0x2000014c0e802000883 0x206002800020050 0x300c0802008d3),(3,.ds 0x5701f [(50,.c 0 0x2000040800020004b 0x202020000c002020880 0x20000040040020008cb)])]
private def c13a_77 : Cert := .s 0 0x882010044c800200020 0x20822020000b4002004a 0x280021100cc0400000ea [(47,.s 0 0x2c002000804802000046 0x100100900020134 0x28002100104000220062 [(42,.ds 0x9a6595583e [(0,.c 0 0x800200079 0x2000840802000180 0x8000020201f9),(3,.dc 0x7a5c555caf22c460f41e)]),(7,.s 0 0x4884000800800200004 0x80000000090002003d 0x840008040000000bb [(44,.ds 0x167 [(0,.dc 0x96a3f8657c5891f2b82a07806)])]),(0,.dc 0x97e3c7a5c54dcae2343707806),(3,.dc 0x2699663c7dde94dc8b1181e)]),(4,.s 0 0x2a0060101448000000c6 0x408940200114 0x610054c2402200c2 [(53,.c 0 0x4000000400840200051 0x202000c802020182 0xc00210000c0420001d3),(25,.ds 0x9797232807 [(77,.dc 0x9a5b6)]),(0,.ds 0x7 [(46,.dc 0x25f7c5ef5c96755d372a806)])]),(44,.s 0 0x820000508840200020 0x8200100808000001c7 0x1004082402200c7 [(54,.ds 0x9be5a4fc1e [(25,.ds 0x1ef33c14 [(77,.dc 0x9ad5f),(0,.c 0 0x8000040188802000021 0x2010488002200008 0x40400800220009)]),(61,.dc 0x1eb57c14)]),(74,.ds 0x256 [(46,.c 0 0x80200040080020014e 0x800100100a00020024 0x21001800000001ea),(3,.ds 0x1f [(7,.c 0 0x80000010084020000c 0x4820000088a00020004 0x402001008804020008a)])]),(67,.c 0 0x280200001008000000e7 0x20010488840200100 0x200001004082402200c7),(25,.s 0 0x2820000500802000068 0x820010088a40200001 0x100108040220069 [(1,.dc 0x1c15750d33caa22c0f),(2,.c 0 0x20000508042200028 0x20010088a02000044 0x10040084022004c)]),(3,.ds 0x1e [(39,.dc 0x69d0b22c470f41f05006)])]),(2,.ds 0x14 [(8,.ds 0x94a1f825c568d7756d0d23443 [(61,.ds 0x865eb5782f [(65,.dc 0x21f7d82e)]),(62,.dc 0x96a5783d7657d3f3d8ae0a81e)]),(25,.ds 0xcf [(65,.c 0 0x201040084200004c 0x8004100044b00020024 0x8006100044040200068),(6,.s 0 0x1040080200006c 0xccb00020004 0xcc000200068 [(56,.dc 0x929ee)]),(3,.c 0 0x200001040094220000c 0x800200004c800020004 0x80020000cc340200008)]),(65,.dc 0x21f825f6),(74,.ds 0x252 [(46,.dc 0x2517ddee71d574d4360bc1e)])]),(74,.ds 0x252 [(46,.c 0 0x80200040080020014a 0x804120040b00020020 0x61000c40000001ea),(8,.ds 0x47 [(30,.c 0 0x602201000080020010a 0x8200200c0840020020 0x200201000404002012a)])]),(0,.ds 0x1e96dc07 [(8,.s 0 0x820040400840200009 0x88200100cc800000120 0x800014004c240020029 [(53,.dc 0x25d7bdb16ac8b11c2e)]),(25,.s 0 0x820010400842000069 0x820020048b00220000 0xcc040200069 [(54,.ds 0x1b6 [(5,.dc 0x7bdb16955c55137478cf2b82a)]),(56,.ds 0x1c5 [(43,.dc 0x15e3dc1f)])])]),(8,.s 0 0x20820030400840200008 0x88220000cc800000102 0x800210044c24022000a [(5,.ds 0x2f [(1,.dc 0x8edab5c9534f8aa11c0e),(61,.dc 0x23b6ad534f8aa11c2e)])]),(25,.s 0 0x2a822010400842000042 0x8200200ccb00020000 0x280020000cc040200042 [(5,.ds 0x2f [(43,.dc 0x24933c2a)]),(3,.ds 0x1e [(75,.dc 0x965b6)])])]
private def c13a_78 : Cert := .s 0 0x1c8e002200887 0x884000883102000050 0x88410400d0000208c7 [(52,.s 0 0x40a0010008002200848 0x2000000c502020805 0x801100044000000cd [(4,.c 0 0xc4022008c5 0x84010008102000810 0x841100044000200c5),(5,.dc 0x8fe1977da54d9160b806),(54,.dc 0x95e1977db76951605806)]),(65,.ds 0x9ba0c7ad2f4585c [(5,.dc 0x2097bd852b48b0d82a),(3,.ds 0x1f [(62,.dc 0x25d825ef22c3f0d81e)])]),(74,.ds 0x2527c517 [(5,.ds 0x7ac2f [(46,.c 0 0x8000004844000008e6 0x806000082100020800 0x60000064002000c6),(71,.c 0 0x48000008084002008c0 0x200080b100020820 0x8000000045000200e2)]),(46,.ds 0x9463c7d9ee4dd2e1703f05c0f [(3,.ds 0x1e [(62,.dc 0x1f77ad944b11617c360580e)])]),(54,.ds 0x7ac27 [(3,.dc 0x23c4bc1f)]),(3,.c 0 0x600000088810020080a 0x200088f4000008c4 0x20001040045000200ce)]),(59,.s 0 0x2080040c82402200008 0x200000008861020000d7 0x220801440044000200cf [(5,.s 0 0x20000000c8e0020000a7 0x880000882502020040 0x2088000000c4002000c7 [(73,.c 0 0x2000000008402000065 0x80000a100220004 0x8000845002000e1)]),(39,.ds 0x13c [(37,.s 0 0x2208000000a002000087 0x880800002102020050 0x8008000080002000d7 [(3,.s 0 0x200000000810220000a 0x2080000000a0020200c4 0x228001000001000000ce [(0,.dc 0x7)])])])]),(54,.ds 0x1b7 [(71,.ds 0x8e5eb45c1f [(75,.dc 0x25d6d93c4d52f22c5c0fc1e),(5,.c 0 0x4140c402200801 0x200000b102020820 0x400045000200a3)]),(5,.c 0 0x2000000048c4020008a7 0x200008b102020800 0x20002001007400200087),(34,.dc 0x9b9f145c1f),(3,.dc 0x26e7c41f)]),(5,.c 0 0x22000000c8c4020008c7 0x200008b102020820 0x200000010045002200e7),(34,.c 0 0x20000001c8840220004f 0x800000888102020890 0x288001040004000008df),(3,.ds 0x26e7c41f [(71,.s 0 0x2802000c03002000848 0x80000000c100020883 0x200100f0002000cb [(50,.c 0 0x40c0022008c3 0x2002000009102000808 0x20000040041000200cb)])])]
private def c13a_79 : Cert := .s 0 0xc00280300c002200900 0x2000003008240200080f 0x2800280400c48002010f [(42,.s 0 0x2800201404000000082a 0x443002020990 0x2000201140108220019a [(0,.ds 0x689160b806 [(61,.dc 0x7bd95609722a826)]),(2,.ds 0x45816 [(52,.dc 0x1a255cca2bc460f42e09814),(61,.c 0 0x140040020013c 0x2000040002000884 0x40004820209b8)]),(34,.ds 0x117 [(46,.s 0 0x440400200138 0x20002000040002000882 0x40004820209ba [(75,.dc 0x97d573308b1703d)])])]),(71,.s 0 0x80000300c002200882 0x802010003400000129 0x400c4820208ab [(75,.ds 0x97d7659d37 [(0,.ds 0x6 [(25,.dc 0x8e5b65c93c3301e),(46,.ds 0x172 [(49,.dc 0x25d8e5b66308b),(3,.dc 0x1e)]),(3,.dc 0x2596dd36)]),(3,.ds 0x1624fd262b88b170470f41e [(25,.dc 0x8e5b65c9674f116330aa),(34,.dc 0x2596d977458aa)])]),(46,.ds 0x172 [(49,.dc 0x63d354588f1703d0b81e03406),(44,.ds 0x166 [(25,.dc 0x23b7bd674b0cc0b81e03c06)])]),(44,.ds 0x167 [(0,.ds 0x6 [(25,.dc 0x23f77d875893c330ae0a81e)])])]),(36,.ds 0x1665713c48c430b823 [(53,.c 0 0xc000000008082200801 0x20009002020938 0x50802001bb),(7,.ds 0x3f [(3,.dc 0x9ba596dd670f81603806)])]),(44,.ds 0x2515c9664f043 [(5,.ds 0x7ad5c0fc2e [(59,.c 0 0x200800001000820000a7 0x8001048a002200100 0x20000000408080220087)]),(7,.ds 0x3f [(3,.c 0 0x2000000148800020000f 0x200018a000020080 0x2800201410000000008f),(4,.ds 0x13f4b023 [(52,.dc 0x21c765a55893e2b88f0f406)])]),(4,.ds 0x23 [(52,.dc 0x87dd969d6233cae05006),(37,.dc 0x13f4b05f)])]),(5,.ds 0x5d9370fc2e [(61,.ds 0x7ad5c [(53,.dc 0x1ac5dd3f4d91633c5f10c06)]),(59,.dc 0x871d9)]),(7,.ds 0x3f [(46,.s 0 0x4080046400000200000 0x2000002400240002000f 0x2408004208440000008f [(4,.c 0 0x20000024406400200087 0x4080066002000000010 0x24080042004400020087)]),(4,.ds 0x1ac4b023 [(52,.dc 0x21e765a64f137)]),(3,.c 0 0x2400002708240020000d 0x800282408e000020000 0x2800281000c40000008f)]),(46,.ds 0x172 [(74,.dc 0x7adac5d95c4dc430981e),(49,.ds 0x18c [(4,.ds 0x965e9765b64585f10c23 [(37,.dc 0x9b9b763d2c1781603806)]),(11,.c 0 0x2000000048040020080f 0x2002082000020900 0x2800000200440002000f)]),(4,.c 0 0x20000024406000200807 0x80064002402000110 0x20080040004482020807)]),(4,.s 0 0x4080063002402200000 0x2000002000e000000917 0x2408004400c482020807 [(52,.c 0 0x200c402200805 0x84010008002000910 0x84010004480020005)])]
private def c13a_80 : Cert := .s 0 0x4020003001402200968 0x20020146002020882 0x141456000001ea [(77,.ds 0x1f7714fd [(67,.s 0 0x20080001404000200880 0x80000003600020160 0x200001040054800009e0 [(30,.ds 0x1674dd233d88d10c3f [(5,.dc 0x13523c3d)]),(44,.c 0 0x80001403000200160 0x20080000102000000880 0x1041012800209e0)]),(30,.ds 0x9ae095512f49d173d8cf23447 [(44,.ds 0x12c3305f [(36,.c 0 0x20000100042200828 0x20004001002020900 0x104000040220088),(8,.dc 0x269831df61d624acaf17043)]),(38,.c 0 0x20007001002000928 0x20800002042220800 0x9000050402001a8),(62,.dc 0x20c7c4cc)]),(59,.ds 0x1df63172 [(7,.dc 0x26e825d96510b0f42f)]),(46,.dc 0x18c5c85f)]),(31,.s 0 0x1040140200096c 0x8006020146000020806 0x800600014548020016a [(67,.c 0 0x8000020104400000867 0x82030403000200904 0x80000404480220043),(0,.ds 0x6 [(36,.dc 0x1aa58923330ae234430dc2f),(8,.dc 0x7addf6b1a3550aa23443)])]),(67,.ds 0x25d5c90b [(56,.ds 0x21e715353dc3705c07 [(52,.c 0 0x104400000845 0x80010000040200900 0x80100004440220045),(44,.c 0 0x20001400040200847 0x22800103000000900 0x900100040020047),(8,.c 0 0x21404400200807 0x82020003040000904 0x80100004440020003)]),(59,.c 0 0x201044000000e7 0x80030402040200104 0x800044046402200c3),(2,.s 0 0x8080000500040200824 0x20100074000009c4 0x800044046402201c0 [(48,.dc 0x7b98542cad22c36)]),(30,.ds 0x1173d806 [(36,.c 0 0x80000241040000008a3 0x80024001040200100 0x80000004040220883),(8,.dc 0x96985588ae11c2a)]),(0,.c 0 0x20025400000200881 0x8002034107400000160 0x80200001046000208e1)]),(56,.ds 0x839c5551353dcce0dc1f05c07 [(52,.ds 0x20c719664d8cc [(42,.c 0 0x4004020084d 0x10040402000900 0x10000044202004d),(8,.c 0 0x402000200004020080d 0x20010104400000900 0x10010444002000d)]),(44,.c 0 0x140004220084f 0x2000103002000900 0x10010004002004f),(46,.ds 0x2566b18e5c917 [(8,.c 0 0x2244040020000f 0x6022046000000900 0x410000440002080f)])]),(46,.ds 0x18c5c85f [(74,.dc 0x251825f77adac23414),(2,.ds 0x16 [(5,.s 0 0x4044020009a4 0x2002142200020844 0x20021444022001c0 [(62,.dc 0x83de933c36)]),(8,.dc 0x1f723443)]),(0,.ds 0x6 [(8,.ds 0x1af63c8d17043 [(38,.dc 0x6a992629774d50b2b88b11c2f)])])]),(2,.ds 0x16 [(5,.ds 0xf82f [(8,.ds 0x47 [(44,.c 0 0x100240020824 0x2010003000000904 0x1000240220000),(42,.dc 0x946097ada35512345cf623443),(30,.dc 0x83da34d52745cf6238430b814)]),(30,.ds 0x3d83d [(36,.dc 0x825f748c8e),(34,.dc 0x20f54d1733c8e0b814)])]),(8,.s 0 0x3104400200804 0x8006810003040000904 0x8004804104640020000 [(42,.dc 0x9665283de97655445cf607816),(3,.c 0 0x402000300004020080c 0x20010107400000900 0x410464002000c)]),(30,.ds 0xf6 [(36,.dc 0x945f7631232345f),(34,.dc 0x83d5445ccf)])]),(30,.ds 0x3d806 [(36,.s 0 0x8000022140040200029 0x22045002000982 0x400404222088b [(62,.c 0 0x4020002000042200829 0x20024001002020900 0x240000400200ab)]),(34,.ds 0x45c47 [(42,.ds 0x945eb54c8d [(52,.dc 0x20968954328ae23c430f42f)])]),(8,.c 0 0x2304004020080b 0x8006030146000000920 0x800400410404002002b)]),(0,.ds 0x6 [(36,.ds 0x6bd2323443 [(38,.dc 0x1974d50f23c3d)]),(8,.dc 0x97e097ddeb77dac68d5423443)])]
private def c13a_81 : Cert := .s 0 0x2000034c8a042200000 0x200000248864000001d5 0x2000010040c6c02200c5 [(42,.ds 0x54c1e [(5,.s 0 0x800440040000064 0x10842202020180 0x8108020c22001c4 [(0,.dc 0x929d96897a4ad170b806),(34,.ds 0x117 [(47,.dc 0x9b9d95f157458cc2bc8d10c3e),(52,.c 0 0x100004020001c4 0x40040020024 0x4c02201e0)])]),(8,.ds 0x1955e954 [(37,.dc 0x269925df5c92b2a82705806)]),(4,.ds 0x1955e954 [(37,.c 0 0x400042000055 0x800042000220004 0x9000400c02000d1)])]),(49,.ds 0x18a [(52,.c 0 0x200804020007d 0x10008400020104 0x1000044400200f9),(5,.s 0 0x802c88000000120 0x200000020066000200c5 0x2000080088c4002001c5 [(30,.c 0 0x2000040200025 0x22000000086400000184 0x220000000044400200a1),(73,.c 0 0x200c400200065 0x200000008a000000184 0x20000000046000200e1)]),(3,.dc 0x13c4ac1e)]),(44,.ds 0x21c6556256ccc [(52,.ds 0x68c2a [(3,.dc 0x4f01e),(4,.dc 0x1672a82705806)]),(5,.ds 0x2a [(73,.s 0 0x20000001880020001a0 0x8a240020045 0x20000000000c22001c5 [(67,.c 0 0x1000000000e5 0x80008a040200100 0x8000082c02200c5)])]),(3,.dc 0x13c4ac1e)]),(67,.ds 0x21e [(39,.ds 0x9a9ab6553c4ad0b22c4709c14 [(5,.c 0 0x200000200004000000e5 0x83000a000200104 0x200008000086802200c1),(0,.c 0 0x84002000d1 0x83000a000000100 0x9240006800200d1)]),(5,.c 0 0x20000020c044000000e5 0x830882040200100 0x200008000046c02200c5)]),(5,.ds 0x68c2a [(73,.c 0 0x88040000065 0x200002008e602020180 0x20000000044c22001c5),(25,.dc 0x6accc)]),(3,.c 0 0x20000000c0804020004d 0x200003088e602000180 0x220001040044c20201cd)]
private def c13a_82 : Cert := .s 0 0x4880003c48042200800 0x8800300c34000001d0 0x104c096c20209d0 [(76,c13a_74),(68,c13a_75),(57,c13a_76),(35,c13a_77),(32,c13a_78),(54,c13a_79),(65,c13a_80),(1,.s 0 0x400000380c4022009c2 0x20c8a042000838 0x1044046c00201fa [(42,.ds 0x153 [(36,.dc 0x9455748cf610c3f0b8260780f),(37,.dc 0x94572550cf22c3d0b8260780f)]),(44,.ds 0x5995c48c43 [(59,.ds 0 [(67,.dc 0x21c5895b4fd2c2bc460a823)])]),(36,.c 0 0x4000022880040200878 0x2088d002000982 0x10400c2c20201fa),(59,.ds 0 [(67,.dc 0x1df6b1945c93f4b0af0a823)])]),(59,c13a_81),(2,.ds 0x14 [(42,.s 0 0x1403402200984 0x4004000087c 0x1040036c20201f8 [(52,.c 0 0x4000000000402200978 0x400c2020804 0x100004c00201fc),(47,.dc 0x9497e49d17),(74,.dc 0x2525dc36)]),(38,.ds 0x8793748c5c [(5,.c 0 0x40000038040022008c4 0x10c03042000920 0x4042c00200e4),(3,.dc 0x5f0cc07816),(4,.c 0 0x40800038040022000c4 0x80010c03042000910 0x1044042c00208d4)]),(67,.ds 0x25a8656242cae1702a [(47,.c 0 0x8014000009d4 0x8000100100000020824 0x80001011014802001f0),(48,.dc 0x59d3c434aa10c360b826)]),(44,.ds 0x5dd664f10b33c5c0d82e0981e [(47,.dc 0x5fd23),(30,.ds 0x3dc43 [(7,.dc 0x6515c48c8f0f417),(36,.dc 0x95d62571233d8cc2bc2a08c16)])]),(5,.c 0 0x40000038884022008c4 0x10c8b042000920 0x4006c00200e4),(3,.dc 0x17c4f10b3305c07816)]),(44,.s 0 0x8000009090020008f0 0x80010c8a042200908 0x8801044012c02200d8 [(48,.ds 0x186 [(7,.c 0 0x988040000039 0x2200200088a200020080 0x220020010000402000b9),(0,.dc 0x86407)]),(74,.ds 0x7ad5c [(73,.c 0 0x4000000088040200078 0x200000018b000000980 0x20001041002c00208f8)]),(0,.ds 0x15c48c06 [(71,.ds 0x25a8e5eb [(73,.dc 0x24f59cf62a83f0b81e)])])]),(5,.ds 0x2f [(7,.s 0 0x22000020c864000000a0 0x400203088b040200001 0x2600000000c640220081 [(42,.c 0 0x4000001c40040200001 0x43600020020 0x40000108014400000a1),(48,.c 0 0x1888040200021 0x2080002088a600020000 0x208000000044400000a1),(49,.ds 0x6312b [(47,.dc 0x63c06),(43,.c 0 0x20000002400040200001 0x2001400020020 0x200000000814400000a1)])]),(38,.c 0 0x4800023004000200861 0x880030c03042000900 0x80000c042c2020061),(62,.ds 0 [(77,.dc 0x26b5712c),(0,.dc 0x6317233006)]),(0,.c 0 0x8000230c0400200861 0x800030ccb042000900 0xc086c2020061)]),(38,.s 0 0x48000230040002008c1 0x880030c03042000900 0x80104c042c20200c1 [(3,.ds 0x1f [(25,.ds 0xcc [(53,.dc 0x93deb705724dcf633c1e),(71,.dc 0x25f93e397ad7c5c9373d81e)])]),(4,.ds 0x23 [(52,.dc 0x9461933027),(37,.dc 0x21c4b05f)])]),(62,.ds 0x17c4f10b330ae1701e [(77,.dc 0x9ad5c4bd0d2a826),(0,.ds 0x6 [(46,.dc 0x177571162a88b0d826)])]),(0,.ds 0x6 [(46,.c 0 0x80002400402200059 0x8800220c2002000980 0x8001240406800208d9),(25,.c 0 0x8000210c0400200059 0x8000308cb042000000 0x1048086c2020059),(3,.ds 0x1f [(7,.dc 0x23f6955c4f10b22c1e)])]),(3,.ds 0x1f [(7,.dc 0x23f6955c4f10b22c1e)])]
private def c13a_83 : Cert := .ds 0x18f5c96e3a806 [(47,.s 0 0x80038008a0000810 0x100000900500020868 0x108103104c800000f8 [(42,.ds 0x1f97b982558fd15c3609c07 [(35,.c 0 0x4100000800820000079 0x100040820020400 0x1081000400000004f9)]),(74,.ds 0x256 [(31,.c 0 0x100000800420000c38 0x6000904000020840 0x106000104480000478),(35,.c 0 0x4100000900820000078 0x100000920020400 0x1081001040000004f8),(10,.c 0 0x4100000900020000078 0x100000120020400 0x1081001040000004f8)]),(10,.s 0 0x900020000429 0x8003000920020050 0x81038008800004d9 [(68,.dc 0x1f77bd8c615674dd1c3a83f),(38,.dc 0x5e935470ff15c360b826)]),(0,.ds 0x7 [(44,.dc 0x608fd0d806)])]),(30,.s 0 0x4120003000840000c39 0x20000304c20000880 0x1001043044400204b9 [(43,.dc 0x71d5d23c3d),(63,.ds 0x1ff [(34,.ds 0x1fd71d92550ee22c3d0bc07 [(74,.dc 0x945f97b9c53bc2a)]),(42,.dc 0x945f97ad9754cea23c3d),(44,.ds 0x162 [(48,.dc 0x7f5c759cea22c3d),(74,.c 0 0x2004100820000028 0x860020c00 0x2100100040000c88)])]),(42,.dc 0x251825eb71d6d54cea)]),(44,.s 0 0x120000500800000c38 0x280000808200008c1 0x1081044802800204f9 [(48,.c 0 0x20141088220000c01 0x120000188000020878 0x1081401002000004f9),(54,.s 0 0x8000188020000891 0x102000408020000428 0x108004480080020cb9 [(35,.ds 0x11c [(39,.dc 0x2267f5ef4fc8b1583d0b81e)])]),(39,.ds 0x13c [(35,.c 0 0x4000100008820000421 0x100000100a20020058 0x1081001080000004f9),(74,.dc 0x1f97bd673a88b)]),(74,.dc 0x825f97bd7259d5b3a823)]),(54,.s 0 0x74088a0020000 0x102000048520000439 0x108006284c800204b9 [(74,.ds 0 [(11,.c 0 0x100000488420000838 0x400a0002cc100000800 0x4108004204480020038),(62,.ds 0x7d995570ea2343e [(35,.c 0 0x4100000400820000438 0x2000008920020000 0x1020006880000004b8)])]),(11,.c 0 0x100001488420000839 0x20060c8180020800 0x108006204480020039)]),(5,.ds 0x16d0f42e [(74,.ds 0x2577f457 [(31,.c 0 0x4000000604420000060 0x220000c8020000c00 0x402000028c480020c40),(35,.dc 0x575564fd1c)]),(10,.c 0 0x280036848200000c1 0x20002048b00020420 0x80002cc0800004e1)]),(3,.s 0 0x14c8420000c09 0x60000cc3000208c0 0x61040044800004c9 [(49,.dc 0x831fd7c5c163d6d4d43d),(45,.ds 0x95e0f7c5e95b8570f436 [(35,.ds 0x4fd1c [(42,.dc 0x251825eb5bd53234560fc37)])]),(35,.s 0 0x22000400820000048 0x4020000008b00020401 0x400a00008c0000004c9 [(42,.c 0 0x400820000409 0x20000408000200c0 0x21000402000004c9)])]),(74,.ds 0x256 [(7,.s 0 0x4020004400c20000410 0x404cb00020000 0x40280002cc400000490 [(68,.dc 0x252899765513c4d51f45cef)]),(10,.ds 0x7f857 [(35,.s 0 0x20100448820000400 0x4028000080b00020050 0x40081002cc000000450 [(68,.dc 0x2255bd37)])])]),(10,.ds 0x7f857 [(35,.c 0 0x120000400820000051 0x20100048b00020400 0x1081002cc0000004d1)])]
private def c13a_84 : Cert := .s 0 0x10900100800402100c24 0x808203000980020814 0x10108103004c840006b0 [(8,.s 0 0x14900103000c04000824 0x800000800800000d1d 0x10100100800484020429 [(42,.c 0 0x4000000840404000c39 0x2000040804020904 0x8001000c8002043d),(38,.c 0 0x4000003800000000c39 0x2000800880020904 0x10000488402043d),(44,.c 0 0x900804000c2d 0x400a001000800000914 0x4008101800080020419),(63,.c 0 0x800404000c2d 0xa003800800000900 0x8103000c8002040d)]),(42,.ds 0x154 [(74,.ds 0x2527141e [(6,.ds 0x1fd71cfd350a715c360bc26 [(35,.c 0 0x80080010043c 0x2200040800020044 0x102100040004100478),(2,.c 0 0x100000800404100078 0x102000040004000c04 0x100000480020c7c)]),(2,.dc 0x2517e5eb54d1c23c26),(20,.ds 0xa6 [(34,.dc 0x945f97bcd428826)])]),(3,.ds 0x7141e05806 [(76,.s 0 0x10000000840000100c08 0x40400020ac1 0x80018004801006c9 [(35,.dc 0x47c3d)]),(6,.dc 0xfd35037)]),(2,.ds 0x1c509817 [(6,.c 0 0x800c06000864 0x2001840002100c10 0x101000c80120454),(63,.c 0 0x1800882100c04 0x2000040c00020824 0x1010004841206a0)]),(6,.dc 0x1853f4d40dc07),(0,.ds 0x6 [(76,.ds 0x2677f91e45cfe15c26 [(48,.dc 0x6143e)])])]),(44,.ds 0x252715660d81e [(76,.ds 0x985eb5f1622344e0f806 [(3,.c 0 0x10000000800800000c09 0x100800020ac0 0x80019000800006c9),(10,.ds 0x991e95f88b1343d [(6,.dc 0x3f437)])]),(0,.ds 0x8fd7c588d233006 [(6,.dc 0x3f4370a826)]),(10,.ds 0x47057 [(63,.s 0 0x80001900086000424 0x82200800002020048 0x21010000800006cc [(35,.ds 0x257879ff7a57e470d507814 [(25,.dc 0xcf)])])])]),(74,.ds 0x2527141e [(6,.ds 0x2517e5f77bd1c0d826 [(10,.s 0 0x480c000804800000044 0x90020000090002043c 0x10c100004080000478 [(26,.dc 0x8e5f97c5ee4d4ff3541e)])]),(20,.dc 0x2517e5ef47026)]),(3,.s 0 0x10800002800802100c0c 0x800300004d04020a85 0x8101804484100689 [(6,.ds 0x37 [(26,.ds 0xd2 [(49,.c 0 0x80040410040d 0x2202000004020040 0x200200440000044d)]),(56,.dc 0x7fdc563d875e935458a205806)])]),(6,.ds 0x37 [(31,.s 0 0x10100000804406100061 0x10900200000004000c14 0x200004480020c65 [(63,.dc 0x1fd72d7f3308b0a816)]),(0,.ds 0x6 [(76,.dc 0x2647f5825fd1e17c570d826)])]),(0,.ds 0x6 [(76,.dc 0x2677f9825f11e45cfe15c26)])]
private def c13a_85 : Cert := .s 0 0x14100002448046100c30 0x200248104020948 0x1001006000401007f8 [(71,.ds 0x8f13e470d5 [(31,.c 0 0x40408006900a69 0x802000008086000d00 0x800040200080820649),(48,.ds 0x608ba [(25,.c 0 0x208042000429 0x2041008100800240 0x141000040820669),(54,.c 0 0x1008004100c29 0x2040008104020900 0x402000000204a9),(0,.ds 0x6 [(20,.dc 0x16e4fcf729c360bc1e)])]),(54,.c 0 0x4800002008806000881 0x802000400900100d28 0x6080041204a9),(23,.c 0 0x4000002208802800881 0x2002400940900528 0x100408040120ca9),(0,.ds 0x7 [(8,.dc 0x1c75dd6d4fcd72344307806)])]),(54,.s 0 0x14000002048886020804 0x102000048104000d39 0x1000002008800204bd [(48,.ds 0x266608a2 [(25,.dc 0x54ccc)]),(20,.ds 0x5dca7 [(0,.s 0 0x101000004080041008a1 0x10102002040980000010 0x2208884020891 [(3,.dc 0x985b75b93c3f4d423c5c0f41e)])]),(46,.ds 0x177 [(0,.c 0 0x10100000440006000c39 0x2002040980020900 0x1000022008800204b9)])]),(31,.s 0 0x14000200648006000c04 0x48004800b59 0x1000020040008082064d [(68,.ds 0x22672ca6 [(2,.dc 0x55c14)]),(5,.ds 0x1cb2982e [(2,.c 0 0x4084000240002800a44 0x2000408000100d24 0x84000448080920660),(65,.c 0 0x4020000600002100061 0x20200040002000f00 0x4000000240080020c41)]),(65,.ds 0x20c [(20,.ds 0x95e1e83dcb5c96e2884b0d81e [(76,.dc 0x26454c5f),(2,.dc 0x251825eb54cd713c14)]),(26,.ds 0x9461e825f67b9cb558570d817 [(46,.ds 0x177 [(0,.dc 0x20c7a5725b8d222c06)])]),(42,.c 0 0x4000000240002000a49 0x10002200440000000d04 0x1000020040008002064d)]),(20,.ds 0x1cb29826 [(76,.c 0 0x448000900a49 0x2000048080000810 0x2000200080820249),(2,.c 0 0x408004800a4c 0x2000048080100814 0x200080920258)])]),(65,.ds 0x20c470d5 [(42,.ds 0x26683d875a91f29c16 [(5,.ds 0 [(6,.c 0 0x4020001000802000845 0x22000440002100c20 0x600800120465),(2,.dc 0x6096d54d1c33ca62344b0fc14),(0,.c 0 0x20001400840100c21 0x22000040802000b80 0x20002000420205a1)]),(6,.ds 0x98a51825ef5c96d478d40d806 [(48,.c 0 0x100000610004d 0x22000040006000c00 0x20000200000020c4d),(56,.dc 0x95e0c7adc154d1c2888d15c1e),(10,.c 0 0x2000040080600004d 0x4022000040800000400 0x400000020000002044d)]),(0,.ds 0x7806 [(76,.c 0 0x20001400840100c09 0x22000040800000b80 0x200040020789),(46,.c 0 0x20000400802100c09 0x20300040804000b80 0x100240004020489)]),(3,.ds 0x1e [(76,.c 0 0x20001400840100c08 0x22000040800000b80 0x200040120788)])]),(48,.ds 0x608cc28806 [(76,.dc 0x2617ddeb5b48d13c430fc1e),(2,.ds 0x16 [(5,.dc 0x1855b8f715c460f8360a817)])]),(2,.ds 0x16 [(20,.dc 0x9461f825ef63d6a07814),(5,.dc 0x18c5dd6a3dc5f15c460d817)]),(0,.ds 0x7 [(8,.c 0 0x10020000400844000c29 0xa2002000800000900 0x80002200040020409)])]),(48,.ds 0x608ba [(76,.ds 0x1865b4f729c57138460d827 [(23,.ds 0x999824f8f615847 [(0,.ds 0x2644f05e09806 [(42,.dc 0x157)])]),(0,.c 0 0x1048040100c19 0x6000048100000bc0 0x40002000400206d9)]),(25,.c 0 0x10000020804200043d 0x6001048100800244 0x104001000040820679),(2,.ds 0x35414 [(42,.s 0 0x1000000800bc4 0x2000040040100c3c 0x2000401207f8 [(26,.dc 0x7a554350a222c2607817)])]),(0,.ds 0x6 [(20,.dc 0x89d6e3dca70d82f09c1e)])]),(23,.ds 0xcf2e81e [(76,.ds 0x1725b53e2f0a71782707c06 [(35,.ds 0x11c [(42,.dc 0x985eb47ca223c430981e)])]),(2,.s 0 0x4000002408802800984 0x102000040940100c3c 0x1000006080421205b8 [(56,.c 0 0x4000002200802900118 0x2448940800c04 0x100408040120d1c)]),(35,.s 0 0x4000000608802900120 0x100200000940820419 0x1001004080401005b9 [(42,.ds 0x7adc97056d54cce2e88d0bc26 [(7,.c 0 0x100000400840900439 0x2200040800820000 0x1020002400400004b9)])]),(0,.c 0 0x2248042800c01 0x100202440100920138 0x100100408040100db9)]),(2,.ds 0x35414 [(42,.s 0 0x4000000200802000bc4 0x2000440840100c3c 0x4000401207f8 [(26,.dc 0x2515b4d20981e)]),(35,.dc 0x5dd6a4fd1c3dca715c460d81e)]),(35,.ds 0x470d5 [(42,.s 0 0x40000002008020003c0 0x102000440840100438 0x1000004000401207f8 [(26,.dc 0x1e972d54478d410c06),(0,.c 0 0x100000400842100439 0x20000408000003c0 0x1000002000400207f9)]),(39,.ds 0x99a277196a4f827 [(20,.dc 0x986217bdc54fca70d82607806),(0,.dc 0x992267153c47cd43302607806)]),(0,.ds 0x7 [(8,.c 0 0x400844000439 0x86000000800000100 0x84000200040020419)])]),(0,.ds 0x7 [(8,.c 0 0x100000448044000c39 0x10082002048004000900 0x10180002200040020439)])]
private def c13a_86 : Cert := .s 0 0x100800001000068002c1 0x10082000408042000d04 0x1044082c0020ec5 [(43,.ds 0x15e [(9,.s 0 0x10080000500842000824 0x4000000080800000e05 0x140800004800c2020401 [(48,.c 0 0x180042000c2d 0x10080000080002020800 0x1008000100004000060d),(3,.dc 0x98a565c96756cca1584f07c06)]),(74,.ds 0x11c1702f07c14 [(57,.c 0 0x500844800c28 0x4000200080800020840 0x40000004800c00004e8)]),(48,.ds 0x1ee705855708b1704607c07 [(76,.dc 0x985b7),(5,.ds 0x21972c2a [(23,.c 0 0x1080042800c05 0x200180002020920 0x1000400204a5)]),(67,.ds 0x865cb [(56,.dc 0x1e97158756cf62344305806)])]),(5,.s 0 0x40180802800861 0x200480042020c04 0x404008c08004c5 [(8,.dc 0x15b470f62e88d158430bc14)]),(35,.ds 0x87d1c07c14 [(76,.c 0 0x10000040400840800409 0x1808008001c0 0x401000400204c9),(25,.c 0 0x40084280040d 0x2000100800820040 0x200018004000044d)]),(3,.ds 0x1f [(11,.dc 0x99de973db656cf61701e)])]),(54,.ds 0x8f226864cf1583f0b82607814 [(48,.s 0 0x40108006000c29 0x2000008006020980 0xa041000000000589 [(4,.c 0 0x10000001008006000c05 0x10000040108006020110 0x40100000020c85),(2,.dc 0xd233c14)]),(35,.ds 0x11c [(76,.ds 0x267 [(7,.c 0 0x10000040108800000001 0x10000000408000020418 0x8040400800000499),(63,.dc 0x1b6)]),(63,.ds 0x1ff [(39,.dc 0x7f53c47ccc23c3d0a816)])]),(63,.dc 0x7fd3c)]),(57,.s 0 0x120000508046800c38 0x20205008802020840 0x1080054008c00004f8 [(74,.s 0 0x200508804800c20 0x102000000840800058 0x1002044080c0020c58 [(7,.c 0 0x100004500840800438 0x4020204008800020000 0x41280004080400004b8)]),(0,.ds 0x6 [(46,.dc 0x22765977478570d82f09c1f)])]),(5,.ds 0x2a [(48,.ds 0x1862f807 [(7,.c 0 0x20000108040800425 0x828001000200820000 0x808001008040000485)]),(74,.dc 0x8f11c170460bc14),(23,.c 0 0x108840800c25 0xa000400802800180 0x80004082c2020c85),(35,.ds 0x11e [(7,.c 0 0x820000108840000425 0x820000400a00020000 0x8000408040000485)])]),(4,.ds 0x26794a197a582598d417023 [(35,.ds 0x261945ee5c91c348ca2f007 [(9,.c 0 0x14000000408842000405 0x100800020014 0x4000000108040020601)]),(0,.ds 0x26417c07 [(46,.dc 0x99e1f588d21704b09806)])]),(48,.ds 0x61807 [(7,.c 0 0x1010000010804080040d 0x10828001008200020004 0x928001000040000489),(3,.c 0 0x10000001008046800c05 0x10002000100006000348 0x2100108240020c4d)]),(74,.s 0 0x900000500844800c0c 0x802000000800000bc4 0x1001044002c00207c8 [(39,.ds 0x13f [(6,.dc 0x15c36)])]),(35,.ds 0x11e [(7,.c 0 0x920000100840800409 0x10820000408a00020004 0x1010800040804000048d),(3,.dc 0x4f01f)]),(3,.ds 0x1e [(7,.dc 0xf61583f)])]
private def c13a_87 : Cert := .ds 0x6d806 [(5,.ds 0x2567f5724d4a21583d0a817 [(49,.c 0 0x2408000100c25 0x2042000400020100 0x4008c400020c85),(25,.ds 0xcc [(42,.dc 0x185559173f407)]),(8,.s 0 0x80c0014c8880000820 0x20000c8400000d05 0x80c001000c80020405 [(38,.c 0 0x800021400000000c25 0x802020000880020904 0x4880020421),(53,.c 0 0x4000020408000000c21 0x2020000c00020900 0x4008001008c80020401)])]),(7,.s 0 0x10800027400800120004 0x1090202004050000041d 0x108006084c00020499 [(74,.ds 0 [(62,.ds 0x899f77bdab4f11622c560981e [(50,.dc 0x2577c5e96dd925d917),(35,.dc 0x2527c5764fd1c)]),(39,.c 0 0x900004000c0010041c 0x802020008900020004 0x10a000008400000498)]),(39,.ds 0x1ee6ad926293e2988b [(35,.dc 0x9891c)])]),(2,.s 0 0x4000003400806000c14 0x20000cc900000904 0x40000070cc080020410 [(68,.ds 0x2528998a6097654ccf29847 [(34,.dc 0x4f117)]),(63,.c 0 0x448406100c0c 0xa003048904000900 0x8007000c8002040c),(20,.s 0 0x7408880120804 0x200004850000081c 0x6084c80020018 [(26,.ds 0xd5 [(43,.dc 0x63d1f458ff3508f07816)])]),(3,.ds 0x9498a60953458cf11c1e [(26,.ds 0x15735c43 [(43,.ds 0x95de96dd8f61d5d3488b15c46 [(31,.dc 0x7b9b156c8d)]),(46,.dc 0x2517dd8c34816)]),(46,.ds 0x176 [(34,.dc 0x95d8f5c95c550ca10c16)])]),(34,.c 0 0x4c8406000804 0x40000430c8100000910 0x4000047000480020004)]),(3,.ds 0x1581e [(38,.s 0 0x10802000400806100908 0x800027000980020c00 0x2007004080100508 [(0,.s 0 0x800060400002100c09 0x802026000980020900 0x46004884020409 [(48,.dc 0x2676c5824dcd733c8d)])]),(20,.ds 0x2397e5ee6dd8545cfd29807 [(26,.ds 0xd4 [(43,.c 0 0x1400404100009 0x2002000984020000 0x2080c80020009),(46,.c 0 0x800060400400100009 0x802022040980020000 0x42000c84020009)]),(46,.c 0 0x800060480400100809 0x80a0220c0980000800 0x8046000c80020009)]),(8,.s 0 0x140000620c0400000409 0x20204c8004000900 0x44408484020c09 [(35,.ds 0x11c [(42,.dc 0x2515c957),(43,.dc 0x95d7257cd2),(53,.c 0 0x4000000408804000401 0x2020000800020108 0x400a000008000000509)]),(48,.dc 0x2676085c)]),(46,.ds 0x23c63d72 [(74,.dc 0x25757d53470fd3488d)])]),(8,.s 0 0x100080034c8884000810 0x40020400c8400000d01 0x4008047000c80020411 [(68,.s 0 0x4000023448000000c00 0x102020040400000101 0x100000408480020c01 [(35,.ds 0x945f66d9725593647057 [(39,.dc 0x959f16c5aa15806),(53,.dc 0x959f16c5aa5dc06)]),(38,.dc 0x5dd3615c06)]),(53,.c 0 0x4000000400c04000c11 0x202000c800020900 0x400a00100c480000511),(38,.dc 0x13747056)]),(20,.s 0 0x10800027400880120000 0x1080202004c104000801 0x10800608c884020801 [(4,.dc 0x194631163f48d09806),(34,.s 0 0x900000480404100801 0x108020260c0100020800 0x10108027000484020001 [(39,.c 0 0x4000045008404100801 0x2022008184020800 0x400a042000480000001)])]),(10,.ds 0x56 [(38,.dc 0x95a276518c61572470fd34857),(46,.dc 0x95a3c63d72)]),(46,.dc 0x95a3c63d72)]
private def c13a_88 : Cert := .s 0 0x14820002080042000c0d 0x820220084400020b80 0x10010400444400078d [(4,.ds 0x11c09814 [(42,.s 0 0x4002001040046900800 0x40404000995 0x2104000442120085 [(9,.c 0 0x4000042100c11 0x2004040c00020004 0x1000c40020e15),(35,.c 0 0x4000000040046900411 0x2000040804820104 0x4000000000840020495),(10,.dc 0x7bdc133c5605806)]),(20,.ds 0x29807 [(48,.dc 0x991822fca21784d0f406),(23,.c 0 0x14000026004c00800805 0x200000840120814 0x4000100004440900091)]),(48,.dc 0x9918233cba1784d),(23,.ds 0x33cba [(76,.dc 0x9913547c8f178430f423)])]),(5,.ds 0x1fd6142e [(42,.s 0 0x20000000040900c25 0x22200040c00820000 0x200000c40020e85 [(8,.dc 0x94a09609542e88d170430b817),(25,.dc 0x1fd7a5853284b0b817),(48,.ds 0x185 [(7,.dc 0x7f5c96082f)])]),(20,.ds 0xba29807 [(2,.dc 0x6095d4d51c23c4b0f417),(35,.dc 0x5751c)]),(35,.dc 0x83dff57d35470cf2e84d0f414),(2,.dc 0x60935330ba23c5e12c430f42f),(23,.dc 0x33cba)]),(42,.ds 0x221825eb60953350cc2e88d [(76,.ds 0x9860c470bc2885e [(63,.ds 0x1fe [(10,.dc 0x2627fde961d5447c8b1343d),(3,.ds 0x1f [(7,.dc 0x2627f5e95508b0f41e)])]),(3,.ds 0 [(11,.dc 0x26782554458f72f85c13843)])]),(57,.ds 0x73d1f [(7,.dc 0x251899922f0a223c3d),(20,.c 0 0x20005040c04900801 0x2200040044020808 0x12a000000c40800009)]),(35,.c 0 0x100000040046900409 0x2000040804820104 0x10010000084002068d),(20,.dc 0x1ef458f729c4b0f81f)]),(63,.s 0 0x8007000842900800 0x10000222000c00820404 0x10008300000446000e84 [(74,.s 0 0x200000084090080c 0x220000c00020b84 0x2104000444100388 [(10,.c 0 0x4000844800408 0x2224000800020104 0x32000004002068c)]),(8,.s 0 0x20000044800c0d 0xa023000800000900 0x810700084002040d [(34,.dc 0x9921f7e58a609173585e07c14)]),(0,.ds 0x6 [(25,.dc 0x1ff72d94458f733cba1581e),(3,.ds 0x1f [(76,.dc 0x1fd458f72f85c1381e)])]),(3,.ds 0x1f [(76,.dc 0x7e5eb2e8a623c5c1581e)])]),(35,.ds 0x8e6267bd35470cf2f0a71343d [(2,.dc 0x1e947ccc2e8a623c4b10c17),(43,.dc 0x1e957cca)]),(48,.ds 0x608a2 [(76,.ds 0x2664d4bf1343d07c07 [(8,.dc 0x2674dcba2344307806)]),(25,.dc 0x890cf2e84d),(23,.c 0 0x800021084400800885 0x900220080040100d08 0x10010000444012048d)]),(20,.ds 0x29807 [(2,.ds 0x2e817 [(9,.dc 0x2578861f825ee6495d4d414)]),(23,.c 0 0x14800026084400800801 0x900200080040120808 0x4100100004440900089)]),(23,.ds 0x33cba [(76,.dc 0x99d5d4d48f10c3d)])]
private def c13a_89 : Cert := .ds 0x4d0f42e [(2,.ds 0x7f58f5c95d2fca21383e0a814 [(25,.s 0 0x48c002000024 0x6001040900800244 0x400108ca82820240 [(34,.c 0 0x240004c8002800260 0x20000088702020004 0xc001040480800244),(10,.ds 0x156470ca1582e [(43,.c 0 0x480802800260 0x80102020404 0x1000880800644),(38,.c 0 0x20001400802800260 0x20000000382020404 0x1004880800644)])]),(42,.c 0 0x4000001000c00800bc4 0x2000440800100c24 0x4006801207e0),(74,.s 0 0x4020000488800100c24 0x4f00020bc4 0x402800008c4800007c0 [(23,.ds 0x2fc3d [(8,.dc 0x1f97ad0d23443)])]),(10,.ds 0x8398e4d5063f85613c470f437 [(23,.c 0 0x3408800800424 0xb80020104 0x800048c2800204a0)])]),(20,.s 0 0x280034c8880100820 0x40002200cc700820841 0x4028003004c808002c1 [(71,.c 0 0x4800003004c00800a41 0x800000408b00120820 0x40c4809002e1)]),(10,.s 0 0x200004c8080000421 0x2230c8b00820240 0x280030048808006c1 [(71,.s 0 0x4000002408800800421 0x2002004b008201c0 0x400200100c0800005c1 [(9,.dc 0x8fde961d3547cff3304d),(25,.dc 0x8f1e95dd3f4d8ca2f8570d82f)]),(8,.s 0 0x20003448800800420 0x402a002084800800101 0x40080000cc280020421 [(53,.c 0 0x4020001000880800401 0x20020408800020120 0x800040c080000521)]),(25,.ds 0xcc [(42,.dc 0x20c61557478fd2f85713836)]),(74,.c 0 0x240004448008002e0 0x4020220088b00820400 0x400c0000cc0800006c0)]),(23,.ds 0xba [(25,.c 0 0x488c02800021 0x60200cc302020000 0xe001044c80800001),(46,.ds 0x8f1764d407 [(34,.dc 0x1fd45cfd)]),(0,.dc 0x8f1fd6093e45cfd11c06)]),(0,.ds 0x6 [(8,.ds 0x2397ad8f5c90d3f48d10c2a [(53,.c 0 0x20020004c00000821 0x20000408800020900 0x800140c480000121)]),(46,.dc 0x23c63d72)]),(46,.ds 0x23c63d72 [(74,.dc 0x2563f44e11c2a)])]
private def c13a_90 : Cert := .ds 0x338ba [(76,.s 0 0x100000004cc800800880 0xf00820419 0x80010cc480000c99 [(8,.ds 0x46 [(42,.c 0 0x10000000440400000c19 0x2001040800800900 0x1000e80820419),(11,.c 0 0x10000001408400800009 0x1000c00008c000000910 0xc000004680820809)]),(20,.c 0 0x100000004c8400800809 0x10c8b80120810 0x8001004c80900099)]),(2,.s 0 0x400000308c802800984 0x102000440900100c1c 0x10010448c282120598 [(67,.ds 0x7fde95d95f4dca6158470fc23 [(34,.c 0 0x1408400900804 0x104008380020914 0x8104080680820080)]),(34,.c 0 0x4100003488002900918 0x20000c8502000884 0x10010440068012019c)]),(20,.ds 0x29c06 [(71,.s 0 0x340c800900880 0x4002002000d00800001 0x400010400c680020881 [(3,.ds 0x1f [(74,.c 0 0x800000400c00900808 0x80200000cb00020880 0x210400c480800088)])]),(63,.s 0 0x3400c00900009 0x2222048b00800080 0x2104048480020089 [(67,.dc 0x7f5e971d974f11e2f88b1703d),(11,.dc 0x18f5513c3fcbe22c5c)]),(3,.ds 0x65d350f41e [(46,.s 0 0x2400c00900009 0x2220c4b00820880 0x1040c4480000889 [(74,.ds 0x1ef6b15c5510d2f85c [(35,.dc 0)])])]),(46,.ds 0x2275dcfd [(35,.c 0 0x4000000400800900011 0x82220040b00820000 0x40820000c4000000091)])]),(3,.s 0 0x40000030c8400800c09 0x22200cc302020980 0x2104004482000589 [(35,.ds 0x23c7f5c15753f4d51c [(42,.c 0 0x440202800409 0x2200040800820100 0x300000a00020489),(46,.dc 0x95a397e5c55c95e328bc0f41f)]),(46,.ds 0x176 [(34,.dc 0x23c7fde96b1774348d17c43),(0,.c 0 0x24c4002800881 0x2222040100800508 0x324084280020c89)])]),(10,.s 0 0x49000034c8000800410 0x82200cc302020180 0x908104404082000590 [(35,.s 0 0x4000000400802800411 0x222004cb00820080 0x410a0000cc000000491 [(8,.ds 0x47 [(42,.dc 0x2217e5c54348d10c23),(56,.dc 0x2528f1e9719774f9352e827)]),(56,.dc 0x8fdff7a5c5579544f93547c27)]),(0,.dc 0x8e61c7e5ef631725793f2f006)]),(46,.ds 0x23c5d807 [(38,.ds 0x1974d426 [(68,.dc 0x89d77478fe330470f406)]),(34,.dc 0x89dfe45cfd)]),(0,.ds 0x6 [(25,.c 0 0x1088c02800011 0x62200cc302020000 0x6104044c80000011),(8,.ds 0x1aa6490d2f88d10c23 [(68,.dc 0x885f77acfd)])])]
private def c13a_91 : Cert := .ds 0x29c06 [(71,.s 0 0x4800005004c00100a41 0x800000408b04020800 0x400010040c4840002c1 [(49,.dc 0x2397bd8f5c93c4d4d41341e),(3,.dc 0x2517ad955c9374348d0fc1e)]),(63,.s 0 0x10082003448000100044 0x10000224008b80020005 0x821060408840002c1 [(11,.ds 0x655173f45c13c1f [(76,.dc 0x985ff7ad534590d2344e07806)]),(3,.s 0 0x7400c0010004d 0x2226048b00020080 0x21000484040002cd [(31,.c 0 0x448404100249 0x10002220048004000004 0x1000022000048002024d),(76,.dc 0x1fd1383d)]),(34,.c 0 0x10000001408404100285 0x10082222048300020044 0x821060404840002c1)]),(2,.ds 0x16 [(9,.s 0 0x7408880120804 0x40220000c8100000814 0x4020006084880020210 [(3,.c 0 0x1408400100a0c 0x2006048980020804 0x6084c80020208),(34,.c 0 0x4020001408400100814 0x2048180020a04 0x4120006080580020010)]),(3,.s 0 0x1400c0010084c 0x20000cc900000884 0x10408c6800200c8 [(49,.c 0 0x2000048840010084c 0x20002088200020800 0x1020044040000cc),(26,.ds 0xd7 [(43,.dc 0x5751f3fcd423c16)])]),(46,.ds 0x172 [(49,.dc 0x886097bd8f56d0d350a223423),(74,.c 0 0x4000000480800100854 0x2000044d04000884 0x40001040846840200d0)])]),(3,.ds 0x649350f41e [(74,.ds 0x251825ee65d723484d [(34,.dc 0x7bd95354a21383f)]),(46,.ds 0x172 [(50,.dc 0x831eb7259754ca223c4d),(49,.dc 0x8318f2884d)])]),(46,.ds 0x172 [(49,.dc 0x221831ef7058f4d4a213426),(74,.ds 0x256 [(7,.c 0 0x120004400c00100010 0x2224040b00020000 0x1220000c4400000090)])])]
private def c13a_92 : Cert := .s 0 0x140000020cc402000bc0 0x8282210c8b80020810 0x928105004c840003d0 [(29,c13a_83),(47,c13a_84),(45,c13a_85),(44,c13a_86),(54,c13a_87),(30,c13a_88),(5,c13a_89),(23,c13a_90),(20,c13a_91),(2,.ds 0x14 [(43,.ds 0x63d725751c348570f41e [(56,.c 0 0x4000003480002000c0c 0x80d02020940 0x100400c0000054c),(74,.dc 0x25757cfd)]),(42,.s 0 0x400806000bc4 0x102000040c00000c1c 0x1001040006800207d8 [(48,.ds 0x186 [(7,.c 0 0x100040000041c 0x2000040200020004 0x2000040400000498)])]),(3,.s 0 0x400c06000a4c 0x4022003000900000d04 0x4020107000680020648 [(7,.c 0 0x7400c0000040c 0x4020006008b00020000 0x402800000c40000048c),(38,.dc 0x946097b9974d50b3fc8b13446),(39,.dc 0x9498a4f11f3505613c470dc16)]),(10,.s 0 0x4000003408006000414 0x600000c1000003c4 0x40041070042800206d0 [(67,.s 0 0x5408080000404 0x28000008b00020114 0x28105004884000790 [(6,.ds 0x37 [(65,.dc 0x83997)])]),(35,.c 0 0x108000400806000154 0x4020000008b00020404 0x412810000c0000007d0)]),(46,.ds 0x63d72 [(74,.c 0 0x4000000404c04000a44 0x6000000900000994 0x40061040046800202c0)])]),(3,.ds 0x8e6097e5f77b9974d44d0f41e [(34,.ds 0x1c76558545cfd35c4f0fc07 [(62,.ds 0x831f1 [(46,.s 0 0x10000020480406000a09 0x62200801000009c0 0x61040006800202c9 [(49,.c 0 0x20002080400000849 0x20200480200020900 0x1004004040003c9)])]),(46,.ds 0x2518f172 [(49,.c 0 0x820002080400000849 0x828200480200020900 0x81004004040003c9)])]),(10,.ds 0x57 [(35,.ds 0x95e0c7c57257d3f47007 [(42,.c 0 0x10000000400806000409 0x22000408000003c0 0x21000402000204c9)]),(62,.ds 0x831f1 [(46,.c 0 0x14020006480006000401 0x226000300020348 0x40201000800800007c9),(0,.c 0 0x10020007088006000401 0x10000220000306020348 0x201000880800007c9)]),(46,.ds 0x9463c5c807 [(49,.dc 0x2397bd8c5785611c3707c06)]),(0,.ds 0x7 [(48,.ds 0x1ef615373485611c3f0dc06 [(56,.dc 0x609533308d)])])]),(46,.s 0 0x14820202400802000b08 0x8280200c49000008c1 0x83044842800203c9 [(26,.c 0 0x4028002404804000041 0x8202220c0900000108 0x4008200004380020149)]),(0,.ds 0x7 [(48,.ds 0x83dff7c5e911c06 [(71,.dc 0x1eb6090f350cc23c43)]),(62,.dc 0x831f1)])]),(46,.ds 0x23c5c807 [(49,.s 0 0x60024040040000c0 0x20202080000000f11 0x26100084200020cd1 [(34,.dc 0x8fe267fdf17a5160fc06)]),(74,.ds 0x256 [(7,.c 0 0x920004400c00000410 0x6224044b00020000 0x92e0000c4400000490),(8,.s 0 0x9200204c0404000c10 0x60240c0880000900 0x924104000e80020410 [(38,.dc 0x825aa649764dd1c3f4d7)]),(10,.s 0 0x920004480804000410 0x6224044900020040 0x9261000c4200000650 [(31,.c 0 0x9240004c4004000240 0x4920220080000020410 0x400c000044080000650)])]),(10,.ds 0x57 [(63,.dc 0x1fe65d1e1343d),(35,.c 0 0x109200004c0006000411 0x8002200c0b00020140 0x1201000048000007d1)])]),(10,.ds 0x57 [(63,.dc 0x1fe65d864784d0f407),(35,.ds 0x89d354783d [(0,.ds 0x6 [(8,.c 0 0x10920020000800000401 0x8200000cc804000110 0x10010004c204020401)])]),(0,.ds 0x6 [(8,.c 0 0x9200270c0000000411 0x108000200cc004000100 0x1012010000c284020411)])]),(0,.ds 0x6 [(8,.s 0 0x1090000700c004000801 0x109200200c0c00000110 0x2010000ce84020911 [(63,.c 0 0x10000026048c04000801 0x8001048004000900 0x8101000e80020001)])])]
private def c13a_93 : Cert := .s 0 0x20020000a0c802800000 0x120000400b40920438 0x2010010040c0441006b8 [(43,.ds 0x26f5c95e288460f836 [(5,.ds 0x9b9d75dd62574f633c470f42a [(9,.dc 0x26f759765711f33056),(10,.ds 0x56 [(6,.dc 0x26f7d972598ca15c2e)])]),(44,.ds 0x26b87dd770577588d22e88d [(9,.dc 0x9a61e7597659d5b3d88f1581e),(25,.dc 0x269715b65995b2f81e)]),(58,.dc 0x26e75d5b41cf623c430f41e)]),(42,.s 0 0x200004008068001d0 0x20040840840900608 0x40a002401205d8 [(56,.dc 0x1d67157a5b8a209c1e),(68,.ds 0x26e75d7a3d8a2158470fc37 [(54,.dc 0x9a6247595647c8f10c3d)]),(5,.ds 0x7582a [(25,.dc 0x75db65f177478cc2f84e)]),(58,.ds 0x1d6 [(4,.dc 0x17a5590f354a223c4d10c23)])]),(6,.s 0 0x120000d00802100078 0x20020000008b00020400 0x2010010010c004000478 [(45,.dc 0x895765a93c47ca615837),(62,.dc 0x9aa257dd7c5d93c47ccc15837)]),(8,.ds 0x4d4f615847 [(44,.s 0 0x20040908804800020 0x180000c08040000518 0x1a0140400a40820408 [(58,.ds 0x1d7 [(68,.c 0 0x400508840800000 0x40800a00020100 0x100440c08240020000)])]),(58,.ds 0 [(54,.dc 0x9aa2675d3f1182e0981e),(62,.ds 0x26f75976434d2234430a823 [(47,.dc 0x26b895d73548f1182e0981e),(68,.dc 0x26a)])])]),(44,.s 0 0x204005088068000a0 0x20020040800840800408 0x540c08242020488 [(9,.c 0 0x120000d08042000438 0x20020000808802020000 0x100000400840020638),(4,.c 0 0x80040900a44800400 0x400408802000090 0x80540c08242020480)]),(58,.c 0 0x20120000c08042100038 0x24040808b02820000 0x1041404048449002b8)]
private def c13a_94 : Cert := .ds 0x99a5e8f2268311c3d85613c2e [(39,.s 0 0x90001020080210043c 0x4800020008900020205 0xc10000000800010063b [(76,.s 0 0x400308800000001 0x200001000090012040a 0x200041000800010060b [(62,.dc 0x2647ddd16893c47c560981e),(4,.dc 0x2647453c47826)]),(44,.ds 0x92966 [(10,.s 0 0xa800010008800000407 0x90000010080000023c 0x10000010800002043b [(25,.dc 0x964ca)])]),(58,.ds 0x24a [(62,.dc 0x2517dd3c47c06)])]),(4,.ds 0x26497dac4dd1e2344e08c0f [(30,.s 0 0x2000010000842100415 0x20340800020204 0x8000020304040020413 [(62,.ds 0x98a52925a5 [(58,.dc 0x97e4f7ddab69c8b1340f)]),(58,.ds 0 [(76,.ds 0x267 [(44,.dc 0x162)])])]),(10,.ds 0x9864f6ad6a4708b13426 [(46,.ds 0 [(45,.dc 0x9661f5b48d13c230580e)])])]),(1,.s 0 0x4024000b44802000200 0x20020400940120428 0x400054404010062a [(43,.c 0 0x400580042100428 0x4000080902020200 0x440040084000060a),(58,.ds 0x1d7 [(5,.c 0 0x820000c00842120020 0x824020140900000200 0x4000104040020222),(20,.c 0 0x920000c00940100008 0x10820020040800020200 0x1010002000414002000a)])]),(2,.ds 0 [(65,.s 0 0x8004010504802100024 0x8040004084000060c 0x8084400304040020428 [(32,.c 0 0x8041060080200040c 0x8004000000900120024 0x8084400404000100628)]),(3,.dc 0x2597581e)]),(3,.dc 0x986597581e),(0,.ds 0 [(76,.dc 0x985d6),(75,.ds 0x965d6 [(67,.dc 0x25a7457e5dd62)])])]
private def c13a_95 : Cert := .s 0 0x10820060100804800025 0x12880030c8000000051c 0x20a0050e00a00820409 [(42,.s 0 0xa000110c40804800020 0x84080051f 0x800010024024402042f [(68,.ds 0x89d544781603806 [(58,.dc 0x895b743c8f)]),(76,.ds 0x831b6 [(58,.ds 0x1d6 [(54,.dc 0x989d16dda55511f23c1e03806)])]),(58,.ds 0x20c [(54,.c 0 0x44000400002f 0x40040800020110 0x800005000080002000f)])]),(39,.ds 0x986567593e470ba1580f [(5,.dc 0x251865f7745b768d1f2fc0e),(53,.s 0 0x2104060000804800000 0x8100000008004000512 0xa004140008800820402 [(3,.c 0 0x4000400008004800409 0x2000020008804020100 0xa00040000080000050b),(0,.c 0 0x420008800800401 0x8100100000804800110 0x8100500008004020401)]),(54,.s 0 0x1880000010080400000e 0x4800400008800000515 0x400040030800002040b [(68,.c 0 0x100000308000000407 0x104050000800000100 0x4040008800020407),(52,.dc 0x68c26)]),(62,.ds 0x1f7 [(3,.s 0 0x200000000080480010e 0x4000400008800020405 0x600041020820000050b [(76,.dc 0x988bc)])])]),(38,.s 0 0x2920000400840800438 0x820030800a00020100 0x8100120c04244020438 [(54,.dc 0x989b76b17247cd20a81403406),(2,.c 0 0x2020010c0084080040c 0x120000000a00820130 0x810010000404400053c),(1,.ds 0x3480d [(56,.dc 0x252879d670423),(58,.dc 0x2676ad7a5dd0b3dcd722c46)]),(0,.c 0 0x2020010c00840800439 0x20420000a00820100 0x8000500004044000539),(58,.c 0 0x2120010c00800800138 0x10820020000a40820000 0x18900100004044000138)]),(30,.s 0 0x1892000008004400042f 0x2924000080800800110 0x200400020084082040f [(53,.ds 0x715ac [(68,.dc 0x2262e80f),(65,.dc 0x97dc76a91c35c2f)]),(52,.ds 0x715a3 [(4,.dc 0x9916209814),(44,.dc 0x26483d62)]),(56,.dc 0x1c55a962),(44,.dc 0x9920f5895b)]),(1,.s 0 0x10920100500804800420 0x820020a80a00020110 0x10100120e00200020422 [(3,.ds 0x1d67041e [(76,.c 0 0x10020040c00800800408 0x24000180800800102 0x4040b0020002040a),(74,.ds 0x2576ad5f22c46 [(10,.ds 0x57 [(45,.dc 0x16a)])])]),(58,.ds 0 [(54,.dc 0x98a247ddb76b9725991f2382a),(62,.dc 0x98a257d9c55c8bc0a80e)]),(74,.ds 0 [(62,.dc 0x2097ddac5f16d47d0d2340f)])]),(62,.ds 0 [(68,.c 0 0x6000430c00000000405 0x4060000800800104 0x4004440200a00820401),(74,.s 0 0x400003080080080040c 0x4100480804000134 0x4130600204020428 [(58,.s 0 0x2004040c00804800024 0x30080a0000011c 0x2004170800200820008 [(65,.c 0 0x40040080400012c 0x4020020000a00020004 0x4020410000000000108)])]),(58,.ds 0x25f929f771da25e97235c2f [(3,.c 0 0x18020000800804800005 0x20430c80200800108 0x50040080002010d)])]),(74,.ds 0 [(68,.dc 0x2266ddaa68d765a91c2fc56),(56,.dc 0x7156a)]),(58,.ds 0x969c5 [(68,.dc 0x92a276897a5c967)])]
private def c13a_96 : Cert := .s 0 0x28a4000040822900000 0x82022000084002040f 0x20840102c004080048f [(26,.s 0 0x282000000084010040f 0x824220144804020000 0x40103c404400040f [(4,.ds 0x9814 [(1,.dc 0x16a2980d)])]),(5,.ds 0x865624d82a [(29,.dc 0x24f7dd6755d373d8560b806),(25,.s 0 0x20000100840800427 0x2020220004802820000 0x2000010284042000407 [(42,.dc 0x24a689573282f),(58,.ds 0x759a74d40f [(2,.dc 0x925a356cce23c17)])])]),(4,.ds 0x25709c14 [(44,.c 0 0x6000000100860800415 0x80600000822020004 0x4080410000042000493),(1,.s 0 0x200862900410 0x4320044820820080 0x4100044040100492 [(58,.dc 0x262)]),(38,.c 0 0x2000010000822900091 0x10000220000860820404 0x18000100004040000495),(58,.s 0 0x4000010000862100015 0x2084220040820820004 0x6084100040040800091 [(76,.dc 0x929d62f08d0fc23),(75,.ds 0x25a [(25,.dc 0x25d)])])]),(44,.ds 0x256929d6588f63b0ce2e814 [(65,.c 0 0x1002000000086200040d 0x8020300100800020000 0x800011010004000048f)]),(38,.c 0 0x6820010000822900005 0x88062000086002040c 0x40a040000404080048b),(74,.ds 0 [(68,.dc 0x24f899f755cf62e8a615814),(56,.s 0 0x202001000086090000c 0x48204200c0800800400 0x400040020006002040c [(1,.dc 0x3a80e)])]),(58,.ds 0x1d7 [(2,.ds 0x14 [(65,.dc 0x25e87e09715a2)]),(1,.ds 0xd [(43,.dc 0x98a1f7c4f62f0a60780e)])])]
private def c13a_97 : Cert := .ds 0x991b10d826 [(23,.ds 0xbf [(56,.ds 0x1c5 [(45,.dc 0x1c74f91c2f08d158230580e),(1,.s 0 0x20500902920000 0x400048800800410 0x42014c100020402 [(67,.c 0 0x100800900410 0x120408900020000 0x10040c000100412),(74,.c 0 0x20508800900400 0x4000044900800012 0x410044c000120402)]),(10,.ds 0x1c74f937470bc2345608c16 [(53,.dc 0x949f1715774fd3522c26)])]),(75,.ds 0x259 [(67,.dc 0x969775893f470bc15817),(58,.s 0 0x420508802800080 0x4900800015 0x40040c202020085 [(42,.c 0 0x440002900085 0x200040a00820010 0x8000000000800000095),(57,.c 0 0x100800900011 0x600408802820080 0x40040c002000091),(20,.dc 0x975d16bd724d90f2888f05806)]),(10,.s 0 0x408802800405 0x20140900800090 0x20348200020485 [(38,.dc 0x739ae4dc07),(57,.ds 0x1ce [(0,.dc 0x7)])])]),(1,.ds 0xd [(45,.dc 0x2615d96a5511f29856),(10,.s 0 0x148800800400 0x220400b02020090 0x44c002000492 [(62,.dc 0x99a52)])]),(10,.ds 0x2616953747056 [(39,.dc 0x267959f15893f33cba)])]),(1,.ds 0xd [(45,.s 0 0x200448826120000 0x4080000248104000050 0x40802002008000200c2 [(76,.c 0 0x100040000408000000c2 0x408900100410 0x40006480001204c2),(10,.c 0 0x40000408260000c2 0x300408900000410 0x43006480000204c2)]),(10,.ds 0x35057 [(44,.ds 0x177588cc [(47,.c 0 0x1008260000d0 0x4080000800800020400 0x40800009000000004d2)]),(62,.dc 0x2527c577)]),(58,.dc 0x6dcd4)]),(10,.ds 0x57 [(26,.ds 0x15435017 [(44,.dc 0x95a496957f5dd624fd1c34814),(62,.dc 0x95a497c5a55fd774fd1c34814)]),(44,.ds 0x969a55dd62 [(47,.dc 0x9865d71567470560fc3709c16),(25,.dc 0x1c133017)]),(62,.dc 0x2577c5c1)]),(58,.ds 0 [(54,.ds 0x6dcd5 [(75,.ds 0x25d [(7,.ds 0x97db64dcea23823 [(53,.dc 0x1aa),(0,.dc 0x969d66c51c2343e)])])])])]
private def c13a_98 : Cert := .s 0 0x2020050c08822900005 0x8004320148324020024 0x80241403c48048000a1 [(77,c13a_93),(9,c13a_94),(8,c13a_95),(30,c13a_96),(4,c13a_97),(6,.ds 0xd80e [(65,.ds 0x20c759a55b937470ea0780d [(2,.ds 0x1d15b416 [(10,.c 0 0x8001060080200040c 0x4000144b00020064 0x8084100544004000468)]),(10,.s 0 0x18024000544826000060 0x20220000b0002040b 0x800401034400000046b [(56,.ds 0x71c0e [(3,.ds 0x95e0f7c5c1689353b01e [(42,.dc 0x20971557)])])])]),(74,.ds 0x23c899a55993f4dd1c0b81e [(62,.ds 0x2577c5d770457 [(26,.dc 0x2497597f5b95f3480d),(1,.ds 0x7597f5b95f0a80d [(68,.dc 0x2217d9d75f16d4f11e3a80e)])]),(1,.ds 0xd [(43,.dc 0x3a8d229c570bc0e),(45,.dc 0x2257156e354570a80f),(10,.dc 0x1c54d4d515c0f)]),(10,.ds 0x1a24d457 [(26,.dc 0x16e57cd5)])]),(3,.ds 0x9664f8f1d67051c0780f [(26,.ds 0x92a3f7455447cd40580e [(44,.c 0 0x988804000047 0x2800210c88000000408 0x2000010400a0002044f),(10,.dc 0x8e5f115837)]),(39,.s 0 0x12000010008802100047 0x10800620008120000408 0x400200b0002044f [(44,.c 0 0xa000400108022000409 0x800000008a22020044 0x80041000080000044f)]),(10,.dc 0x97e4a724560dc0e)]),(10,.ds 0xd415c16 [(44,.c 0 0x988806000067 0x2880210c88022000400 0x2080010400a00020447),(62,.dc 0x26489df1)]),(58,.ds 0x26489537 [(71,.dc 0x9763c7193e4d91c358370b80d)])]),(74,.ds 0 [(71,.s 0 0x2800050b04800800000 0x800000400b00120428 0x20001405040049004a8 [(39,.ds 0x4fc1e [(1,.dc 0x759c76c56e588d22e80d)]),(1,.s 0 0x4800000e00800100428 0x800000104b04820000 0x5040049004aa [(58,.dc 0x945c76d97e5dd624d4d22e82f)])]),(68,.ds 0x95a4f759b76953e4dd1c2fc56 [(1,.ds 0xd [(45,.dc 0x25289df16c577558ba29c0e)])]),(1,.s 0 0x20000500824900028 0x4020220888b00820400 0x400000098c0001004aa [(42,.ds 0x251719b7558d62881f [(45,.c 0 0x40082490040a 0x300040800820020 0x1002400001004aa)]),(45,.dc 0x949775a8ef35c56),(58,.ds 0x20f75976588ec2882a [(26,.dc 0x946097dd7c5713c47ca7)])]),(3,.s 0 0x10d0082490000c 0x4000620008b20020404 0x4000410e8c000100488 [(42,.s 0 0x2000010c0082490040c 0x340040a00020004 0x2000350e00200120488 [(65,.dc 0x75dcb715a25a95742cec3548b)]),(56,.ds 0x24a [(65,.dc 0x2517ddd6715aa69d6a29c56)]),(62,.dc 0x83dd66957f3a856)]),(10,.c 0 0x100148824800424 0x2004230c00b20020004 0x2004110ecc0000004a0)]),(1,.ds 0xd [(43,.s 0 0x10004140500826800000 0x200080900920400 0x4140180000100482 [(5,.dc 0x7c5d66c576588ec33ca21582a),(3,.dc 0x1f771db759d5d298560780e)]),(45,.ds 0x26489df15dd6a350cc29c57 [(42,.c 0 0x10120000400826900428 0x20000040800820002 0x1000002400001004aa),(3,.c 0 0x82000000082490040a 0x10820200408902020000 0x1000000060800210048a)]),(3,.s 0 0x1082000050082210000a 0x820620048b00020400 0x40014c00410048a [(47,.c 0 0x800400800822100408 0x804000144924020000 0x440014400400048a),(23,.dc 0x239714bc)]),(10,.ds 0x35057 [(44,.c 0 0x10000300508824800420 0x80040800a22820000 0x10080340c08202000482),(62,.dc 0x264825f6)]),(58,.ds 0x264 [(71,.dc 0x23c719b74f936470d62fc2e),(68,.dc 0x89df1759b15593e470bc)])]),(3,.s 0 0x12800010c0002610040c 0x10820260000b20820005 0x2020050e84800900489 [(42,.ds 0x261550ea [(2,.s 0 0x10c0080290040c 0x8000100040a04820000 0x800010064000400048c [(58,.dc 0x975d771572354be0fc14)]),(58,.ds 0x989c5 [(75,.dc 0x97e0c6d97255d1c438bc28806)])]),(44,.ds 0x989b66957f5c9664fd1c2f857 [(58,.ds 0x9764a715a25e95f3543f [(76,.dc 0x24e6957f)])]),(39,.ds 0x13c [(71,.c 0 0x410208802800081 0x2000040000b00920408 0xa000540008004100489),(58,.dc 0x96a4a7ddc5688d4330a205806)]),(58,.s 0 0x2020410c00802900009 0x10820220000b20820004 0x1080062000402400008d [(43,.ds 0x26193df772db7574ea2fc14 [(26,.dc 0x348a7)]),(75,.dc 0x23c83dcb6ddab5fcea2fc14)])]),(10,.ds 0x57 [(26,.dc 0x2498f1f16c53e47056),(44,.s 0 0x18800100c08822000424 0x2820240100a20820004 0x1a0201501880008004a0 [(0,.ds 0x98406 [(75,.dc 0x96a39839b65f9775893f33cbc)])]),(62,.dc 0x26489df1)]),(58,.ds 0x264 [(71,.ds 0x23c [(39,.c 0 0x2000410008802900081 0x8800000100904800020 0x80004001083040200a1)]),(68,.dc 0x2254dc3f)])]
private def c13a_99 : Cert := .ds 0x1163dcba15c46 [(45,.s 0 0x20880001048040800c07 0x10980100040004000130 0x30100100208044020c27 [(3,.ds 0x13f1701e [(62,.dc 0x20c)]),(62,.dc 0x20c)]),(42,.ds 0x82554 [(47,.s 0 0x401840004000c00 0x2000000004040400091f 0x2000040100040002040f [(5,.dc 0x9b9d16097c55d160bc1603806)]),(1,.ds 0xf [(76,.ds 0x2618381f [(54,.dc 0x1d76d92f23c5610c230780d),(58,.dc 0x831d755d0d3d88d10c230780e)]),(58,.s 0 0x141040204820800 0x400040044000918 0x54000024002000a [(5,.dc 0x1b161d0d3d8bc2345e0a80e)])]),(0,.dc 0x89dd64b90d3508d10c2f08c06),(58,.s 0 0x10020041040004800820 0x400040040000918 0x20541000240820008 [(68,.dc 0x8958255d0e3d8ba23814),(2,.c 0 0x40100004080080c 0x40004000934 0x500040244020028)])]),(1,.ds 0x21f7040d [(26,.ds 0x8660f7595f35027 [(47,.dc 0x8e57f23c5610c23),(30,.s 0 0x8a000108004000040a 0x820400082400020110 0x8040000644402040a [(53,.dc 0x21983dd66acd422c4709c0d)])]),(58,.ds 0x1d7 [(71,.ds 0x239719b64388e10c1f [(5,.dc 0x8f1d15f93f3d82f)]),(76,.ds 0x9995b2384308c1f [(33,.dc 0x2627ddd161cbf22c460981e)])])]),(58,.ds 0 [(54,.s 0 0x10800421000004000824 0x2080002008c000000915 0x2000040100c000020001 [(68,.dc 0x891aa17c17),(3,.c 0 0x3080002008c004000805 0x800420080000020908 0x2000040100c00000010d)]),(73,.s 0 0x12804021004000000804 0x1090002008004000013d 0x2104100004240020829 [(26,.dc 0x2497c5d64fd373d8d707806),(39,.c 0 0x1010002000800000082d 0x800401008000000914 0x100501000200020129)]),(62,.s 0 0x30024021888000800800 0x120000888044000931 0x104101000244820021 [(2,.s 0 0x40100804080080c 0x4100088004000934 0x4500000244020028 [(47,.c 0 0x80000000093c 0x401000000020804 0x100501000004000138)]),(3,.ds 0x1f [(26,.c 0 0x20000420008044000009 0x20000888204020100 0x20401880040000109)])]),(0,.dc 0x2618e62175d873d8d211c06)]),(0,.s 0 0x10820021888000800c01 0x10900020002600020138 0x12010088c404000d39 [(30,.s 0 0x20001080040800c39 0x2020020086400020900 0x2100100004444000539 [(76,.dc 0x2679255b23443)])])]
private def c13a_100 : Cert := .ds 0xba [(42,.ds 0x55006 [(25,.s 0 0x401240402800000 0x2000000004224002040f 0x2010040020044200040f [(5,.c 0 0x40040800427 0x400242602820000 0x401200442000407),(4,.c 0 0x20000001040040800407 0x400042402000010 0x20000400202642020407)]),(45,.c 0 0x20000001040040800c0f 0x100000040000120830 0x201000002000401004bf),(1,.dc 0x1c72980d),(20,.c 0 0x401002400800885 0x10000004004010083c 0x1005000026401200b9)]),(45,.s 0 0x10180101000002900420 0x30080200008142020807 0x20100100208040100ca7 [(3,.c 0 0x1008042800c0f 0x4100008102120800 0x410020004010048f),(4,.dc 0x70426)]),(58,.ds 0x40c06 [(62,.s 0 0x10004000008000800886 0x1010022000834002003d 0x1040010000400008bb [(56,.c 0 0x2000002108004080080f 0x420088102000810 0x2000040000804202000f),(77,.c 0 0x20100000088042000838 0x4001088302820800 0x1040010000408000b8),(43,.c 0 0x1000000008004200082f 0x4201080102820800 0x400100004080008f),(25,.c 0 0x10000100804080003d 0x620008302020004 0x10040000004200003b)]),(1,.ds 0x2980d [(56,.dc 0x9c0e)]),(20,.ds 0xa6 [(0,.dc 0x98639885d672ca70bc27)])]),(0,.ds 0x6 [(32,.dc 0x98639885f74bd1640ca7),(20,.dc 0x2618e61f724bf)]),(1,.ds 0x23971c0d [(20,.ds 0xa6 [(32,.dc 0x2618852e40c8f0bc23)])]),(20,.ds 0xa6 [(32,.ds 0x103 [(37,.dc 0x2618e53f4b05f)])])]
private def c13a_101 : Cert := .ds 0x209550570d806 [(47,.ds 0x261885d672dc15581f03c07 [(5,.dc 0x1d1),(4,.ds 0x26971427 [(2,.dc 0x1d161d7a55116350ca0f826),(1,.ds 0xe [(58,.c 0 0x1840006100850 0x400040024020a00 0x4010000000200d2)])])]),(25,.ds 0x22783dd6725c16156a32827 [(77,.ds 0x26e [(5,.ds 0x8242f [(58,.c 0 0x20040000042000060 0x20401040002000200 0x441000240020040)]),(58,.c 0 0x20120000000042000058 0x20401040002000200 0x100401000240020058)]),(2,.ds 0x226825c76dd5709814 [(34,.dc 0x93e0f705b160953434cf2344b),(58,.dc 0x75dc56c58754d0d2344b)]),(5,.s 0 0x40002000422 0x600202602020041 0x401242400000643 [(30,.dc 0x550f633c06)]),(73,.dc 0x9296e458f7),(1,.ds 0xe [(58,.c 0 0x120001000042000058 0x20340040202020200 0x10034000024002005a)])]),(45,.s 0 0x10100101040024100c20 0x2000020004004402084f 0x301001002000400004ef [(9,.dc 0x9922454cf62345f12c2607806),(4,.ds 0x9b9c9704f62343f08c16 [(73,.ds 0x261938f717817 [(7,.dc 0x15c3e)])])]),(1,.ds 0xf [(57,.c 0 0x401042404000848 0x200040044120c30 0x4000024401004fa),(76,.ds 0x26283db661d1629c4e09c0d [(30,.c 0 0x20001000040100c18 0x20400042400020a00 0x40000244012049a)]),(58,.s 0 0x141040224100a00 0x100000040044020878 0x1001400002400002fa [(65,.dc 0x831c755d0b3d8d713c360b81e)])]),(58,.ds 0 [(54,.ds 0x264891d654cd42345f0fc07 [(5,.c 0 0x200000000000201008a5 0x400040020020000 0x20000401040000000885),(4,.dc 0x9b9d755c5e0f82305806)]),(65,.ds 0x839cb3dc37 [(5,.dc 0x26e831573d8360bc16),(3,.dc 0x209758f635036)]),(73,.dc 0x9924f72d5717c14)])]
private def c13a_102 : Cert := .s 0 0x120001888162100c38 0x3082022088a602020804 0x309003000045440006bc [(8,c13a_99),(23,c13a_100),(42,c13a_101),(45,.ds 0x16d40c570d806 [(26,.dc 0x26e83dcb350270580e),(56,.ds 0x9ba0f61d6a328270500e [(29,.dc 0x20c6096e41cf72345f08c0f),(20,.dc 0x23c831c76096d4fc8d08c16)]),(9,.ds 0x24f8e48d1584b07c0f [(76,.dc 0x9864a7dd8713c230780e),(2,.dc 0x92506),(32,.c 0 0x20920000208002000c03 0x920000000100120038 0x20000001008000100e3b)]),(1,.ds 0x22772c0e [(4,.dc 0x26417c27),(5,.dc 0x8ed073dc8d0f82f)])]),(6,.ds 0x37 [(57,.ds 0x1cb03c06 [(37,.dc 0x87e097dd2f3500d),(58,.dc 0x93e1f7dc36)]),(1,.ds 0x21f7040d [(26,.c 0 0x2040088a404000048 0x20021888300120410 0x40100640010045a),(58,.ds 0x8e627865d671d030d82f [(4,.dc 0x1f6745c56bd364348d08c0e)])]),(0,.ds 0x6 [(58,.ds 0x103 [(62,.dc 0x262895d761cd232836),(73,.ds 0x89dd657cd40d827 [(76,.dc 0x9905f),(5,.dc 0x23c75d855713f4d8ca)])]),(32,.ds 0x103 [(37,.dc 0x26493e3983d073505f15c36)])]),(58,.ds 0 [(62,.s 0 0x30020421888022000840 0x20000888302020838 0x100501000004000078 [(2,.ds 0xa817 [(4,.dc 0x24a7ddd15e8ca09814)])]),(73,.ds 0x9298740cef32836 [(76,.dc 0x985d7)])])]),(1,.ds 0xd [(26,.ds 0xd7 [(71,.dc 0x8e5d76d97e4bd03350a6),(57,.ds 0x21f7d9d7724d615c1f [(4,.s 0 0x40080a404120000 0x201008004000410 0x601006400020402 [(30,.dc 0x75dcb6092f45cf62988b15826)])]),(58,.dc 0x1d761d03348a6)]),(56,.dc 0x21e759c14b91640cf715c27),(9,.ds 0x8e44f [(76,.ds 0x261 [(58,.dc 0x2627dd8740ca6),(62,.dc 0x9898556d2f23c4d08c0e)]),(58,.ds 0x1f7 [(71,.dc 0x23f61c4d0a80e)])]),(58,.ds 0 [(54,.ds 0x8f2277593e40cce0f82f09c1f [(76,.dc 0x989d761d3c2983d0981e)]),(62,.dc 0x989f772d8740cca)])]),(58,.ds 0x40c06 [(54,.ds 0x1d66bd5d3bcd4 [(68,.dc 0x895ab4dc3e),(5,.c 0 0x8c0021008a5 0x20800420088122020800 0x401004100020085),(4,.c 0 0x3000002000c026000885 0x4061000100100010 0x2000404100c000120885)]),(62,.ds 0x26a989f772dc7614d713c3f [(2,.ds 0xa816 [(68,.dc 0x92a245e93e3285e),(4,.c 0 0x401008140020804 0x808202000814 0x500800346020280),(73,.dc 0x1f175dc561cd21343d)]),(73,.dc 0x7c5d771587348ca1343d)]),(73,.s 0 0x1290000000006010003d 0x1080022000c326020884 0x10000100c046000ab9 [(56,.dc 0x925d6715ac6095f3a88d17023),(43,.ds 0x15f [(26,.dc 0x35016)])])]),(0,.ds 0x6 [(32,.ds 0x103 [(37,.ds 0x12f [(76,.dc 0x9920e1781f),(71,.dc 0x1874b8d415c2a)])])])]
private def c13a_103 : Cert := .s 0 0x3480002020c022000887 0x108004320821a0020104 0x2810040600c184020883 [(5,.ds 0x5c96d575232882a [(25,.s 0 0x400488182020020 0x2000003008a402000407 0x20000400204580020407 [(36,.ds 0x8ed23 [(53,.dc 0x75dae3fc0d)]),(71,.ds 0x23f5b92e459033fc8b03406 [(52,.dc 0x8f1a24fd373f4ca1582f)])]),(34,.s 0 0x200000004884001008a3 0x800820088120000904 0x208008200004a0020087 [(49,.dc 0x765a36315b4f91717816),(52,.s 0 0x4880000000420100024 0x800010008020000985 0x4080000008480020881 [(32,.c 0 0x8420100825 0x884000008100020804 0x8840100004000000a1)]),(74,.c 0 0x800000400420100924 0x4800020088100020804 0x40000000884a0000182)]),(74,.ds 0x251 [(10,.ds 0x1351583d [(62,.c 0 0x40000000081a0000406 0x2040b020020124 0x106811800005a2)]),(62,.ds 0x1f6 [(39,.c 0 0x20008120020824 0x400041020b000000904 0x40004002001800200a2)])]),(10,.ds 0x1351583d [(59,.ds 0 [(67,.c 0 0x20000000482080000427 0x82008e120020100 0x2000081020c0a0000587)])]),(59,.ds 0 [(67,.s 0 0x80400402180120020 0x2008002000e020000007 0x41028c180020087 [(8,.c 0 0x2000002040c000000027 0x80430282000000104 0x2008040020c080020003)])])]),(34,.s 0 0x1400000200840600080f 0x20900020088024100910 0x10000408048012011f [(75,.ds 0x96977570cc2883f [(49,.ds 0x9663c6d95d4fcef29c8b0f414 [(4,.c 0 0x408420100885 0x42008000000910 0x42000400020085)]),(32,.c 0 0x80000040042210081d 0x8800000008100020804 0x8000000088400000099)]),(52,.s 0 0x1098001000042210000c 0x10800000008124000995 0x180000008484020889 [(49,.c 0 0x10000000842010081d 0x52008000020904 0x100042000404020099),(62,.dc 0x989f769d3c3a8d209806)]),(7,.ds 0x5dd5c0f81f [(32,.ds 0x9aa3c8921c575033a88b [(74,.ds 0x8f994570ee0f40d [(39,.dc 0x9463f899f7648ec2882607814)]),(39,.c 0 0x10980004000400100019 0x30980000008120020004 0x2000000000842000009f)]),(59,.c 0 0x10180002400420100019 0x30880022088000000086 0x2010000400840002009f)]),(32,.s 0 0x3000000040842600080f 0x840008100120800 0x2010084408040010000f [(74,.ds 0x257350a2 [(4,.dc 0x1b123423)]),(4,.dc 0x99e1f765b1350a223423)]),(59,.ds 0 [(67,.dc 0x26e77daf5c95b3a8a210c23),(46,.dc 0x18c5c8d2)]),(46,.ds 0x177 [(43,.dc 0x26e99e5763d7256cea28843)])]),(20,.ds 0x2515c8a2 [(45,.ds 0x23b8916d48cd408c16 [(75,.ds 0x25a [(3,.dc 0x2596d93c1703d07814),(46,.dc 0x2598fe1c6d98c40c8d0fc17)]),(59,.ds 0 [(67,.dc 0x8713f40cfe35c8d),(3,.dc 0x13c0f41e)]),(3,.ds 0x13c0f41e [(11,.dc 0x269985b62345c0500f)])]),(36,.ds 0x48c23 [(43,.c 0 0x30000002080080000887 0x40081100120808 0x2800004000108410008f),(3,.s 0 0x1880004400100410080c 0x2480002000c100020805 0x2400004000d08010008b [(49,.dc 0x25d628d50fc0f)])]),(4,.ds 0x68823 [(37,.dc 0x21c6308b09c16),(59,.ds 0 [(67,.ds 0x87016 [(53,.dc 0x21f6ad3c4d4fe3508b0980d)])])]),(59,.ds 0 [(67,.dc 0x21c6ac16),(3,.ds 0x1e [(39,.ds 0x6ad924f03d [(71,.dc 0x2396d9a23f4d422c0d)]),(38,.ds 0x4d43d [(50,.dc 0x9be3f7599440c8b05c0d)]),(7,.ds 0x3d [(50,.dc 0x9be3f7599440c8b05c0d)])])]),(3,.s 0 0x18000034482004100008 0x2000002008e100020805 0x2000001040c08010088f [(49,.ds 0x25d8f18a4acd50fc0f [(58,.s 0 0x2000001048800010080f 0x402088000020800 0x2000040200400400008f [(75,.dc 0x23b6d95b23c14),(71,.dc 0x1b63500d)])]),(71,.s 0 0x800410400100100008 0x80000000e000020883 0x800040400c10400088b [(31,.dc 0x25a5d8fd35c0d)]),(58,.ds 0x991d66ada26515d4d4d42880f [(31,.c 0 0x3800001000c004100807 0x10000420480004000008 0x2000040040c08002080f)])])]),(4,.ds 0x48c23 [(52,.dc 0x95e1f689033f4d623457),(37,.c 0 0x3000000040e026000887 0x4080042002100000510 0x2408004200c080020c87),(59,.s 0 0x10004866404026000000 0x20000026008100000517 0x2000484020c000020407 [(7,.c 0 0x3000002640c020000087 0x80426000100000410 0x2008040020c000020487),(31,.c 0 0x3000002020c026000007 0x10080400400026000510 0x2008040040c080020407)]),(46,.s 0 0x14080422400026000404 0x20000020004120000997 0x24080406004080020c83 [(75,.ds 0x75db65b4ff3a85c [(38,.ds 0xfd [(58,.dc 0x976196c58f4d4ff23c5e0f806)])]),(45,.c 0 0x30000002400026000c07 0x4002000180000190 0x20004000200080020c87)]),(10,.ds 0x56 [(7,.dc 0x26297d8a5b48d15c16),(38,.dc 0x98a516518c4d4ea34816)])]),(36,.ds 0x123 [(43,.c 0 0x3c000000000006000c0f 0x4020011a6020900 0x40208018002048f),(10,.ds 0x56 [(7,.c 0 0x3c00002600c000000087 0x900026001120000408 0x10000020c10002048f),(38,.s 0 0x308000020000a2000407 0x90002000112002010c 0x2810000000508400050b [(50,.dc 0x19233c1e)]),(3,.ds 0x1e [(39,.ds 0x13c [(53,.dc 0x25f95daa3f4d43308d),(71,.dc 0x96a396d96d350cc2340f)])])]),(3,.s 0 0x1480000200102200010c 0x3080002000c120020887 0x2800000400d00400098b [(31,.s 0 0x3080002000000600080f 0xc80002000d020000904 0x2c00000000c08002000b [(45,.dc 0x99e525a8d7),(58,.ds 0x9bdd6 [(1,.c 0 0x1000002000802600090a 0x80404000d006000800 0x404000408002010a)])]),(45,.ds 0x16a [(49,.c 0 0x2800000000800400080f 0x42009020020900 0x2000004220000002008f)]),(58,.ds 0x989b6 [(8,.ds 0x97dd66c5ac48cd72345c10c06 [(77,.dc 0x26a6305f),(1,.c 0 0x10000426008004000908 0x804000009004020800 0x80440000500000010a)]),(62,.ds 0x7dd3c [(77,.dc 0x9b9b764927350cc1703d),(0,.c 0 0x10000066008006000809 0x400009126020800 0x440000100020089)])])])]),(10,.ds 0x56 [(7,.s 0 0x3c98002040002000040c 0x1080002000c120020087 0x18001468c00000048b [(49,.ds 0x26f6292b [(75,.c 0 0x42088000000409 0x80000048a020020004 0x80004060402000048d)]),(37,.c 0 0x3c00000000a02000000d 0x980000408120020404 0x98000040600000048b)]),(38,.ds 0x945724d41e [(50,.dc 0x95e3977db76513740cea23416),(68,.dc 0x2246bcfe3a816),(59,.ds 0 [(67,.dc 0x871af3f8ea34816)])]),(3,.ds 0x1e [(39,.ds 0x13c [(53,.dc 0x97e5777daa3f4d43308d),(71,.dc 0x96a396d96d350cc2340f)]),(46,.ds 0x172 [(74,.dc 0x2517ddaa64977418fd35c8d),(45,.ds 0x5b4d2 [(75,.c 0 0x42200002000409 0x800002400122000104 0x8000404000a002040d)])])]),(46,.s 0 0x14080042482022000400 0x20000020082180020007 0x2c180046000084000407 [(45,.c 0 0x309800004000a6000407 0x4980042000100000100 0x24000042200080020407),(8,.s 0 0x30000022400004000407 0x4000862082000000100 0x24000844000080020407 [(75,.dc 0x23c87d8f),(68,.dc 0x946247ddd96c5aa62977)])]),(59,.ds 0 [(67,.c 0 0x2000002408a024000407 0x80034282100000100 0x20080010208080020407)])]),(3,.ds 0x1e [(7,.s 0 0x3c80040000202000000d 0x1080002000c120020086 0x41428e00000008b [(49,.ds 0x9bd8a [(75,.dc 0x25975db65dd354ac3d),(46,.dc 0x1764ac07)]),(46,.c 0 0x3c000404282000000009 0x800024482120020004 0x80040060402000008f)]),(11,.s 0 0x3c80040000012000010c 0x1080002000e020020807 0x41428c10000090b [(49,.ds 0x26f62976 [(75,.c 0 0x40060802000080d 0x4208a000020904 0x8000442204000020009)]),(31,.ds 0x5b95f3f40d [(52,.dc 0x99e57688eb2345c10c06),(46,.dc 0x5d96f)]),(46,.ds 0x176 [(32,.ds 0x103 [(37,.c 0 0x1080000040202000080d 0x24800000000100020804 0x2c00000000600000000b)])])]),(38,.ds 0x2515c935 [(50,.dc 0x95ddf745b74dd033a88d)]),(39,.ds 0x13c [(53,.dc 0x25a95d3f3f4d233c8d),(71,.ds 0x96a396d96d350cc [(1,.c 0 0x40620a006000108 0x800000008106020000 0x80040020208000010a)])]),(46,.ds 0x172 [(74,.c 0 0x80040440002400010c 0x4800020282120020004 0x400040068208000010a),(45,.ds 0x5b4d2 [(75,.dc 0x2596dd6e40cfd33c8d)])])]),(59,.ds 0 [(67,.s 0 0x80420600024000000 0x2000003008e000000187 0x2008040420c080020087 [(32,.dc 0x21c6956d5752e40c8b0f806)]),(46,.ds 0x172 [(45,.c 0 0x300000024000a6000087 0x900002000100000100 0x20900000200080020087)])]),(46,.ds 0x172 [(74,.ds 0x945f6 [(45,.c 0 0x4800000200100020804 0x900000400024000904 0x100000400184020082)]),(45,.ds 0x16e [(77,.dc 0x26b17046),(1,.dc 0x890ea3480d)])])]
private def c13a_104 : Cert := .s 0 0x14020000601026000800 0x2002020000014202084f 0x300001004010e40000cf [(9,.s 0 0x180800020001c2100020 0x30080002001002000e07 0x200000002001c0020c07 [(3,.ds 0x5d92640cff3dc8b1381e [(11,.ds 0 [(31,.c 0 0x2000040000010080f 0x24000001080000a00 0x400020008002000f),(62,.c 0 0x3402000200004000080f 0x20000401100020a00 0x2000000060104000020f)]),(62,.c 0 0x340200020000c2000407 0x20000401100020208 0x200000006010c000060f)]),(46,.s 0 0x140a0002400002000a20 0x20020000000182020c07 0x24080002200080000607 [(20,.c 0 0x30080002400000100827 0x100a0002000180000200 0x20020000200180020807)]),(62,.c 0 0x340200020000c2000c07 0x20000001100000a20 0x200000002001c0020427)]),(49,.ds 0x18c354a6 [(5,.c 0 0x200200020000001000e7 0x20202401060000c00 0x20000000600040020cc7),(11,.c 0 0x2002000040006010084f 0x20202001000000800 0x2000000220004002004f),(10,.c 0 0x2002000240006400040f 0x202022010000000c0 0x200001002000400204cf)]),(67,.ds 0 [(75,.c 0 0x200004000e0100c05 0xa0200001100020840 0x800002010c00004c5),(59,.c 0 0x200000004000e0100427 0x80200200120020044 0x200801002000c40004c3),(5,.c 0 0x200200004000001008e7 0x202000011e0000c00 0x200000002001c00204c7),(10,.c 0 0x200200004000e4000407 0xa0000001100020040 0x200800002010c00004c7),(20,.ds 0xa6 [(26,.c 0 0x20000000400044100047 0x20200001184000000 0x200200002001c0020047)])]),(5,.c 0 0x200000004000e2100c07 0x4200001100020860 0x200040002010c00004e7),(20,.s 0 0x2002000040004010084f 0x10020300001104020800 0x300001002010440000cf [(31,.dc 0x26283d233fcd429c8d)]),(10,.ds 0x57 [(6,.s 0 0x14020800600026000040 0x2002020000010002040d 0x2400080020008000044f [(36,.c 0 0x3400000020000600004f 0x100202000011a4000400 0x2002000000018002044f)])])]
private def c13a_105 : Cert := .s 0 0x8043040240010084c 0x20222001120000a04 0xa0506002780020048 [(1,.ds 0xa80e [(37,.s 0 0x40a0002400020100a40 0x200000021c0020800 0x40800020041c0000242 [(5,.ds 0x2a [(29,.dc 0x946197d98f3d82e),(62,.dc 0x825f772d774b1033f45f)]),(62,.ds 0x98a5272d8a5dd2e40cfd3bc1e [(9,.dc 0x25763d724ad063d84f)]),(3,.ds 0x1f [(31,.dc 0x4d8fd)])]),(30,.s 0 0x20026000040100828 0x20600001420020a00 0x40000444012002a [(56,.dc 0x7ddd171526458f73b8a722c0f),(62,.dc 0x989f774526458f72340f)]),(62,.s 0 0x10024104400020000820 0x20220001700020a48 0x410400148000026a [(49,.dc 0x7c5d77058f4991623c4b0d81e)]),(58,.s 0 0x40a0406000000100860 0x20220401320020a08 0x40806024010a000024a [(38,.ds 0x135 [(31,.c 0 0x20000401020100a48 0x10020220004000020820 0x1000000000508000026a)])]),(38,.ds 0x86536 [(3,.c 0 0x10000006401020100248 0x10000226004300020802 0x100005080000a4a)])]),(5,.s 0 0x20020220400020100824 0x4020010007400000a41 0x240002200046a0020245 [(32,.s 0 0x24010403000100860 0x20020000000500020805 0x20004010007400000245 [(29,.dc 0x1f769d364bd27458ea0b806)]),(30,.s 0 0x4020400000040100821 0x20020220002420020804 0x24000600004460000205 [(52,.ds 0x69537 [(9,.ds 0x4f [(49,.dc 0x18f),(2,.dc 0x16)]),(49,.ds 0x1d172d8c17816 [(62,.dc 0)])]),(49,.c 0 0x20020002000040100825 0x20602003420020200 0x20000400006440020805),(36,.dc 0x26e945f7745cb49cea0bc16)]),(49,.ds 0x18f4d916 [(0,.s 0 0x20002404000100821 0x20602003420020200 0x410006600020801 [(6,.s 0 0x402002400000841 0x4200401200120820 0x4400407400100061 [(52,.dc 0x1a5),(29,.dc 0xeb2342e)])]),(58,.dc 0x1d772da53ac8f12c36)]),(58,.c 0 0x20020030004000000845 0x24200401020100a20 0x4000405280120065)]),(30,.s 0 0x30080016000040100805 0x10080222003420020208 0x28000300005460000a0d [(62,.ds 0x26294a0c705a56558a1701e [(58,.c 0 0x3002002600004000080d 0x8024210001020000a00 0x2800411000004002000d)]),(58,.c 0 0x2802001400004010080d 0x10020222001020020a00 0x3000012200404002000d)]),(0,.ds 0x6 [(67,.s 0 0x8020414002400000841 0x20220401320120800 0x500407420100241 [(31,.dc 0x1d173d364acfd2884e)]),(62,.dc 0x264705946305f),(38,.s 0 0x8000414002000100849 0x10000220401320020800 0x10000700407020000249 [(31,.dc 0x97dcb6b1724dd233f4eb2344b),(49,.c 0 0x20412402000100049 0x20202005020000a00 0x400006200020849)])]),(62,.s 0 0x30004120401020000a04 0x60000270002084c 0x8004514403400000248 [(49,.c 0 0x20412402400000048 0x20020202001020000a04 0x2000040000260002084c),(31,.c 0 0x3c00042000240000084c 0x4230401020000a04 0x4410403480020048)]),(38,.s 0 0x38020200004020100804 0x20030003300020848 0x300003140070a000004c [(49,.c 0 0x20412402000100048 0x20020202005020000a04 0x2000040000620002084c),(9,.s 0 0x20414000180100800 0xa0020403000020808 0x80400405180000208 [(2,.dc 0x25a86417)]),(46,.c 0 0x8040040202010084c 0x3c000220004300020804 0x3c080504006080000048)])]
private def c13a_106 : Cert := .s 0 0x3808020600042210002c 0x100804320023c2020000 0x200007000045e402028c [(8,.s 0 0x100a0402400404000428 0x20020012003040000907 0x20080404200640020c0f [(53,.s 0 0x4020020400404000821 0x80420001040000d08 0x40a05000004c0020409 [(1,.ds 0xf [(38,.dc 0x25187a09759764dcf61581e),(58,.dc 0x9461e825f7759763d81e)]),(38,.dc 0x25a946095dd36)]),(56,.ds 0x1c55b857 [(38,.dc 0x1373d856),(62,.ds 0 [(74,.c 0 0x20010400040000c0e 0x4020400203400000900 0x400040020044002040e)])]),(31,.ds 0x4dcfd [(45,.dc 0x9ba5787d6f1701603806),(62,.dc 0x26e97df777dd11701603806)]),(38,.dc 0x4dcf6),(62,.ds 0 [(74,.dc 0x2561701f)])]),(45,c13a_104),(11,c13a_105),(36,.s 0 0x3802022200000600042c 0x200020050220002c3 0x200003240042800204cf [(32,.ds 0x26f41817 [(20,.c 0 0x2802000400000010006f 0x10020000001100020000 0x300001000050040002cf),(62,.ds 0x1d6 [(74,.dc 0x825f764814)])]),(30,.ds 0x7ddcb3d806 [(53,.dc 0x6ad3549ca722c4d0f40e),(20,.dc 0x99d924d527354a222c4d0f40e)]),(20,.s 0 0x18020106001004100020 0x2002022200020002004f 0x300001000050040002ef [(31,.s 0 0x18080000001004100268 0x30000220004004020005 0x2008000000508000024f [(58,.ds 0x1d66b1232344b0500f [(26,.c 0 0x20020000004004000047 0x20220001000120008 0x2000000000508010004f)])])]),(62,.dc 0x26b7ddcb6ad9249c4f03806)]),(1,.s 0 0x140200020000c2100402 0xa0620002700020048 0x805000064c41006ca [(50,.c 0 0x80404400422100408 0x4204000140020042 0x844000044400006ca),(29,.ds 0x18c5c8ea [(74,.s 0 0x4020400002420000040 0x20000400340020428 0x40004004024c00004ea [(38,.c 0 0x20000400060000068 0x20000002380020402 0x1000041c00004ea)]),(5,.ds 0x20e6392b418ec0a80d [(30,.dc 0x87a0c7598c4dcef)])]),(5,.dc 0x257631723302a),(46,.ds 0x63172 [(74,.ds 0x251 [(62,.ds 0x1f6 [(10,.c 0 0x402004000248 0x4020220002300020400 0x40200000000800006ca)])])])]),(6,.s 0 0x3008000240042210004d 0x18084132006206000020 0x2800410400448402006d [(57,.ds 0x759cb6892e [(10,.ds 0x9759763d354b0ff3548b15c2e [(62,.c 0 0x20002400006000429 0x24212002000020040 0x4014002080000469)])]),(32,.s 0 0x18004014400022100064 0x1008040000052002040c 0x8084504004404000468 [(77,.ds 0x26f8712c [(58,.dc 0x26e87e0c7c5925dccf0a81e)]),(37,.dc 0x975f74bcea1583707806),(0,.ds 0x7 [(67,.dc 0x25a759a764977458d40a806)])]),(10,.dc 0x989c5348ca15837),(58,.ds 0x26b7590d [(2,.ds 0x21e32814 [(49,.c 0 0x2000240000010006c 0x20412000200020000 0x50000400402004c)])])]),(0,.ds 0x15806 [(29,.s 0 0x80402400060000409 0x8084112006200000020 0x80045040040c0020429 [(32,.ds 0x715974d52c4590322c3d [(52,.dc 0x87da73b02a)]),(34,.dc 0x25983df1715170fc2e),(7,.s 0 0x20006000020000021 0xa0402402240020408 0x804044040400004a9 [(52,.dc 0x69536)])]),(57,.s 0 0x80200020044061000a1 0xa0412402042000408 0x804044044c4020489 [(62,.dc 0x7ddd66899235c8b1583d0bc1e)]),(62,.c 0 0x100200024004060002a1 0x20432002342000408 0x5040005c0020689),(46,.ds 0x267759c75dd2e40c8b15c2f [(31,.dc 0x2649660f5c92b1582a)])]),(10,.ds 0x56 [(29,.ds 0x21e63d763d8ec [(62,.c 0 0x20002400160000428 0x24016002200020000 0x41140023c00004a8)]),(46,.ds 0x176 [(77,.ds 0x83d723488b [(50,.dc 0x865df650ca)]),(62,.ds 0x98a5995e0c3f4d222c4f [(32,.dc 0x12f40c4d)])]),(62,.ds 0x98a59830d2 [(74,.c 0 0x2400014400042c 0x4230002200000284 0x41100021c00204a8)])]),(46,.ds 0x172 [(50,.s 0 0x4000404022100284 0x8060000052002000c 0x84404004400000288 [(77,.c 0 0x20020004000400100008 0xa0400400102020000 0x20080400404402000288)]),(75,.c 0 0x8040040242210000c 0x20222000380020004 0xa0402006580000288),(62,.ds 0x26295e0c4bd1740cfd3488b [(9,.ds 0 [(31,.dc 0x2517dddf7452b4584f)])])]),(62,.s 0 0x100204060001c6020020 0x2002023200262200000c 0x200007000005e002028c [(74,.ds 0x948d5 [(50,.dc 0x25783dcb3b08b07814),(5,.ds 0x95a0e75d1641cff3dcec23c14 [(57,.dc 0x1cb6952c)])])])]
private def c13a_107 : Cert := .ds 0 [(75,.ds 0x25e5c96d5753641ca209c14 [(9,.ds 0x25d5b9354b9232384b [(43,.c 0 0x8000000480040100c04 0x81500020200 0x4014c0000e04)]),(23,.ds 0xba [(36,.c 0 0x8000000008040900c04 0x1380820110 0x28c3c0020c84),(46,.ds 0x5dca7 [(31,.s 0 0x400000900c14 0x8000000086400000904 0x8000000404480120410 [(45,.dc 0x9661e5bc8b)]),(32,.c 0 0x400000900c14 0x80400002500020804 0x80400686400100490)]),(20,.dc 0x9693545d063f8f62fc26)]),(36,.dc 0x25f5b95e48d0d3f48d0f823)]),(46,.s 0 0x80400602400100864 0x104000380020914 0x805042066840202c0 [(43,.ds 0x1d77155b41cbe [(10,.dc 0x8715e40cd22f08b15c460f817)]),(10,.s 0 0x400184000434 0x80000002200820244 0x801000041808006d0 [(50,.c 0 0x40008003c4 0x80000400100000414 0x800044040000207c0),(45,.ds 0x16d [(56,.dc 0x779c15dd032e85711836),(8,.dc 0x1765bcfd2e88d10c2e)]),(8,.dc 0x21c4dd2c434fd2344308c16)]),(23,.dc 0x865df715954dd0d3f4bf2343e)]),(23,.s 0 0x20c400800984 0x1008a240100c34 0x1042044c01205b0 [(32,.ds 0x107 [(36,.c 0 0x104008000900c24 0x9100020814 0x1042850001004b0),(59,.ds 0x879d669d9757d354b90322c3d [(5,.c 0 0x10008400100424 0x80000a100820004 0x8002845008004a0),(4,.c 0 0x80014008000900404 0x80400202500820010 0x50020e400020484)]),(20,.c 0 0x400c400900824 0x1028a100000894 0x110286400820080)]),(36,.dc 0x15e48d0d),(59,.ds 0x1de [(34,.c 0 0x80004008040900024 0x80010080600800190 0x1000084c0020194),(7,.c 0 0x4008040100434 0x80000e200820004 0x810284040900490)])]),(32,.s 0 0x14a8a000100824 0x95000208d4 0x114a874040002d0 [(10,.c 0 0x814a89000000044 0x8a100020430 0x9000051040006f4),(59,.c 0 0x80414a0a400100044 0x88100020034 0x805002065040202e0)]),(59,.ds 0x1de [(34,.s 0 0x800148004001000c4 0x80000088044000130 0x1000086c40200e4 [(9,.dc 0x87da55f13c45cfe3d88e13c2a)]),(5,.dc 0x1a55f16d4d8a21382a),(20,.dc 0x5b95e4d8a209c14)]),(20,.ds 0xa2 [(45,.dc 0x16e48c8f0f82a08c14)])]
private def c13a_108 : Cert := .s 0 0x100014a89402000978 0x8a2c2020c04 0x1001000054c40007fc [(49,.ds 0x6297c5dcba [(45,.ds 0x89dde7056d29c4e0bc2707c14 [(26,.c 0 0x200004400004c 0x2409000100510 0x60804012044c)]),(52,.s 0 0x200c400800bc4 0x100010008040100c3c 0x1001000044401207f8 [(26,.ds 0x35843 [(6,.dc 0x1d76898f4d4d52888b0981e),(58,.dc 0x75da263d353d8d52888f0981e)]),(58,.ds 0x7d843 [(59,.ds 0x1de [(7,.c 0 0x10000200804090003c 0x480000c000020004 0x1048100040401000b8)])])]),(58,.s 0 0x402008040820804 0x10000048920010093c 0x1005004050441203b8 [(47,.c 0 0x10000080100010097c 0x402000000020804 0x1005020050040003f8),(6,.c 0 0x10000040900010087c 0x402088200020804 0x100502005004020078)]),(20,.dc 0x22729c2f09c16)]),(67,c13a_107),(32,.ds 0x5dd03 [(37,.c 0 0x100000408102100c3c 0x400080000a000820844 0x41008000041048006f8),(23,.ds 0x948ba [(50,.ds 0x1950f81f [(20,.ds 0x5d93745ca60fc1e [(58,.dc 0x95ddf649352fca20f414)]),(38,.c 0 0x400400102800408 0x5000800894 0x404004100020c8c),(58,.c 0 0x400040000010080000c 0x409002000894 0x404408102020888)]),(45,.dc 0x1df7057649cca2fca615814),(52,.dc 0x2517dddf4dcca2fca215814),(20,.ds 0x17645ca6 [(58,.dc 0x25175d5b41c8f08c14)]),(58,.ds 0x975d74fccf0fc14 [(43,.c 0 0x800000048100200082c 0x4800080102820800 0x490040100080008c)])]),(58,.ds 0x25a5f0a2 [(59,.ds 0x1df5d837 [(62,.ds 0x7d9c66597a5c95f358ca09c14 [(68,.dc 0x2251383e),(3,.dc 0x1f1765d6715a765d7f34836)])]),(62,.ds 0x7d81f [(68,.dc 0x2251383e),(4,.c 0 0x4010c09002000ac4 0x8000000008104000814 0x80041040010040202c0)])]),(20,.dc 0x65d725bd5f28814),(62,.ds 0 [(74,.s 0 0x4000014a88000000c04 0x10000000950002087c 0x41001000814040006f8 [(46,.c 0 0x4100004280400000078 0x100004480100020c04 0x100400404000efc)])])]),(46,.s 0 0x4000000600002100c3c 0x6600020bc4 0x81001044044041007f8 [(43,.s 0 0x4000400006000ac4 0x400080400000d0c 0x45000004800206c8 [(5,.ds 0x2882a [(25,.dc 0x1de7455c330be22c17),(23,.dc 0x2527c5762e8a623c560f42e)]),(20,.dc 0x1163fcd52f8a223c4d0f41e),(23,.dc 0x949f15d8cc2e88f1583d07816)]),(31,.s 0 0x4000000404406800a44 0x100000002000100d3c 0x4100000004480920678 [(45,.ds 0x5b84b [(23,.c 0 0x100000400000900c3c 0x4000000200002000904 0x4100000600082120438)]),(58,.ds 0x2517d9de [(75,.dc 0x97df74dca208c1e)])]),(58,.ds 0x7dc46 [(23,.ds 0x965f1758ce2e8a70f82f09c1f [(38,.ds 0x89d35 [(50,.c 0 0x400400002900008 0x4000800994 0x40400400002088c)])]),(59,.c 0 0x10000400000010017c 0x400400202020004 0x1005004040060003d8)]),(23,.dc 0x16f33cba)]),(20,.ds 0xa2 [(45,.c 0 0x10000000804490083c 0x209000000ac4 0x1001002000c01200f8),(23,.ds 0x969d768d5b2f88f0a814 [(68,.ds 0x95a217793648d17434fd2343f [(30,.dc 0x251899d94d4f62e8a623c3d)]),(4,.s 0 0x4000080c0820804 0x1400b200100814 0x5140062c0120080 [(34,.dc 0x1a264917438fd2fca2)])]),(58,.dc 0x75d5b23c14)]),(58,.ds 0x9697c [(23,.s 0 0x4000400008002800984 0x10001008920000083c 0x1005040010820201b8 [(30,.ds 0xf7 [(36,.ds 0x123 [(43,.dc 0x95dd77055d498cf22c3d0b81e),(38,.s 0 0x8000004000042020824 0x1002800918 0x10000404082008c [(68,.dc 0x224)])]),(38,.s 0 0x10000000004080083c 0x410000000020904 0x1005000040400200b8 [(50,.dc 0x759954dccf234470fc23),(25,.dc 0x25d77dd1688ca2fc8b)])]),(38,.ds 0x13748d0d [(68,.dc 0x885df),(4,.dc 0x97e5777dd16985e10c23),(3,.dc 0xcf0fc1e)])]),(59,.s 0 0x4148080c0020004 0x10000008820000017c 0x1005000040c40203f8 [(25,.c 0 0x10001080804200007c 0x480008c200000204 0x1049040040c0020278)]),(62,.s 0 0x8100114808006000824 0x4000089000000bd4 0x81041040012840202e0 [(30,.ds 0x1c5654f6 [(3,.c 0 0x4001004000b0c 0x4000400000042020804 0x4000410081042000388)]),(3,.c 0 0x800000488800600004c 0x4010889002000b80 0x41100002800208cc)])]),(23,.s 0 0x410000000840080043c 0x1028f002000984 0x100104284682020cb8 [(30,.ds 0xf6 [(34,.dc 0x15b45c5c)])]),(62,.ds 0 [(74,.ds 0x252 [(50,.dc 0x1944fc5f),(52,.ds 0x1c1694d4 [(9,.dc 0x257689173f4f62345612c14)])])])]
private def c13a_109 : Cert := .s 0 0x20000034c86400100083 0x900224883160000418 0x2010000020474002049b [(76,.s 0 0x10000010c08340120000 0x1000040000b400000019 0x400286740020089 [(10,.ds 0x15c0f [(37,.c 0 0x2040800419 0x1000000040a100020000 0x1000000040c04000049b),(23,.s 0 0x1000000000804080040b 0x10000000409300020010 0x1068104000049b [(38,.dc 0x985df689724d4bc)])]),(1,.ds 0x5bc0d [(43,.dc 0x7595b49cbf),(23,.ds 0xba [(46,.dc 0x17642d032988b0981e),(20,.s 0 0x10000000009400900008 0x1000080000a340020010 0x80000554080009a [(45,.dc 0x9856a49d033d8bf29826)])])]),(23,.ds 0xbf [(37,.dc 0x4ad0722c2607806),(58,.dc 0x7dddf7452742d0322c2607806)])]),(67,.s 0 0x4c86420900001 0x2800022488a340020402 0x2800001020c440800483 [(36,.s 0 0x4a01020900010 0x20000220008360820403 0x2000000008d040100493 [(75,.c 0 0x8000000888040100411 0x220889320820000 0x205060800491)]),(59,.ds 0x77807 [(34,.c 0 0x20080000c08060900003 0x80220800700820090 0x20000014088440000093),(4,.ds 0x26 [(23,.ds 0x2e8a6 [(46,.s 0 0x80024602200920000 0x20080000000100800413 0x20000024206200020483 [(58,.dc 0x1d6)]),(38,.c 0 0x80414000000900401 0x80820002340820010 0xc00004140000493)]),(38,.ds 0x135 [(52,.dc 0x688ec)])])]),(4,.ds 0x26 [(38,.c 0 0x28000014802020800001 0x220400360920410 0x4c06040100493),(23,.ds 0xba [(46,.c 0 0x80424202400800001 0x80200400300920410 0x400402400100493),(20,.c 0 0x80434202400800081 0x8080000008140900012 0x800040000a640120083)])])]),(49,.ds 0x629772e8a7 [(52,.ds 0x239759a54f0ec22c560f41e [(38,.c 0 0x100012000040900419 0x800a02000020820000 0x900a00004060000499)]),(39,.ds 0x13c [(37,.c 0 0x8100002000000900419 0x2000020200a020820000 0x2010020000802000049b),(58,.c 0 0x20000402008020800081 0x100202001200920018 0x810040000900010009b)]),(58,.ds 0 [(75,.s 0 0x402000060800009 0x800200401220820010 0x800400485040000099 [(47,.dc 0x23b75d8c5e9233aca223c26),(20,.dc 0x23c2e8a7)]),(62,.s 0 0x20000402400060800008 0x100202080200820011 0x10040048004000009b [(47,.dc 0x899d763d7c48c8f09806),(36,.ds 0x49c06 [(43,.dc 0x7ddd15740e)])]),(59,.s 0 0x402400060900009 0x900202080200820010 0x90040008404000009b [(47,.dc 0x9ae3b899d75e8eb23c26),(77,.dc 0x26a5d8a7)])])]),(39,.ds 0x13e [(34,.c 0 0x8100014000420900019 0x24000220008320820000 0x2410000000840000009b),(58,.s 0 0x4000404008020900001 0x900220001320820010 0x4900410009000000093 [(77,.dc 0x9aa2575d954fd262983f0981e),(3,.dc 0x25a8e41f)]),(62,.ds 0x959a549d0b40cea2e88b1583d [(1,.c 0 0x4100000008100800418 0x22420b220020000 0x10002420230002049a)]),(23,.ds 0xba [(52,.c 0 0x100010000000900419 0x4000800008100820000 0x4100800008000000499),(20,.ds 0xa7 [(32,.dc 0x23c891954bd2740c23)])])]),(58,.s 0 0x414800060900009 0x900220401320820010 0x900400485040000099 [(77,.c 0 0x20100004c80040100018 0x4804881300820000 0x104800405040900098),(1,.c 0 0x100004c80060900018 0x804a24881300020000 0x90480040504010009a),(62,.dc 0x9581f)]),(62,.ds 0 [(74,.c 0 0x4100004e82040000418 0x224083720820000 0x10001040146080049a),(23,.ds 0x6957742d032e88b1583d [(36,.dc 0x49cf6)])]),(23,.ds 0xba [(52,.c 0 0x100010000040900419 0x4000000004500820000 0x4100000004440000499),(46,.ds 0x5dca7 [(32,.ds 0x103 [(71,.c 0 0x4202400900009 0x800000400100820400 0x80000060640000048b)])]),(20,.ds 0xa7 [(32,.dc 0x23c891954bd2740c23)])])]
private def c13a_110 : Cert := .s 0 0x10080016801022900208 0x10980222400342020410 0x8900100405064800618 [(77,.ds 0x1de0d81f [(31,.ds 0x9aa194d92b48cfd350a72345c [(47,.ds 0x17c [(26,.dc 0x77d7e4dca61583708c1e)])]),(37,.ds 0x1724ad07 [(11,.dc 0x21e6385c)]),(11,.ds 0x26e8658a5f1273d8a71704d [(23,.c 0 0x180006401000900018 0x20080002000340820800 0x20100100405040000818)]),(58,.ds 0x1d7 [(68,.ds 0x890ca [(49,.s 0 0x20100002400040100000 0x802001200820240 0x100800405040900240 [(47,.dc 0x17f498a713436)])]),(4,.dc 0x33cbc13426)])]),(37,.s 0 0x10180002400062900418 0x14080202002102020041 0xc100100406044100459 [(9,.s 0 0x1c0800020001c2000402 0x10180002402002120018 0x1000004041c010061a [(11,.ds 0x5e [(31,.dc 0x2619463c864a217006),(0,.dc 0x986218652e40cf72885f07806)]),(0,.c 0 0x10980000400042100419 0x10980002002180020000 0x20041c0000619)]),(11,.ds 0x2618645c [(49,.c 0 0x900000400060100859 0x800002002000820800 0x810000200404080005b),(31,.s 0 0x4800000404020900841 0x880200002000020808 0x408000000608080004b [(4,.dc 0x9461c73d374acbc17c26)]),(1,.dc 0x8f21f725c15c92b418bf2880d)]),(31,.s 0 0x80000006006800043 0x980200402022100418 0x10000040408012045b [(76,.dc 0x989724d52b3fcbc22c260780d)]),(1,.ds 0x3480d [(56,.dc 0x9463f5c92b418ca2f0a209c0e)])]),(31,.s 0 0x10100010c04006100803 0x10980220001024800248 0x80000005080820a4b [(4,.ds 0x3b023 [(53,.dc 0x9761977d353f88b170560980d),(57,.dc 0x9761977d353f88b170560980d),(10,.dc 0x48cbe15c4e0d80f),(58,.ds 0x865df [(75,.dc 0x97d7c48cea2f85c13836)])]),(10,.ds 0xbe15c4e0d80f [(36,.dc 0x98656885ac5f1233a8d2)]),(58,.ds 0 [(75,.c 0 0x800020c00002900849 0x8800220005020000a00 0x8000000004080820049),(59,.dc 0x8f21c759373bcd722c360780d)])]),(11,.ds 0x5f [(68,.ds 0x95e2175d721703703407 [(49,.c 0 0x100012c00040900041 0x202005020800a02 0x100000004240020843)]),(6,.ds 0x8f2196b0ec0d82603c07 [(49,.ds 0x172 [(29,.ds 0xea [(52,.dc 0x69827),(47,.dc 0x25f6297c4dd233ac8d17006)]),(71,.dc 0x2598edd67053748d0d23406)]),(46,.dc 0x26771dab65d723a85c03406)]),(1,.ds 0xd [(56,.s 0 0x420c00160120800 0x4880022801000800810 0x4080402004140820002 [(3,.c 0 0x400000280004090080a 0x800020c01120020800 0x80010040506010000a)])]),(0,.ds 0x6 [(29,.dc 0x49cf63bc5e0981f),(36,.s 0 0x18000404800040000809 0x220801300120810 0x500005040100219 [(49,.ds 0x628ba [(75,.ds 0x259 [(71,.dc 0x23c)])]),(23,.dc 0x2648f21c744bf2885e0981f)])])]),(1,.s 0 0x10800000c0006210040a 0x10800a20004320820240 0x10090400404490064a [(49,.s 0 0x2c00064900408 0x900000001224820050 0x900000c0504010045a [(9,.dc 0x239899d76317a48c8f12c26),(58,.ds 0x1cb [(56,.c 0 0x2c0004090004a 0x800802005020800010 0x90000406002004a),(59,.dc 0x8e62675dc963d7a5c8a20d826)]),(59,.c 0 0x100000c00064900058 0x2000224820402 0x10010200404000045a)]),(4,.s 0 0x10000804801026800240 0x10000220400366120410 0x800405040900652 [(56,.dc 0x95e1f75d7c5c8ea328bc28826)]),(36,.s 0 0x10100004001026900248 0x10100224800344020400 0x80504080064a [(56,.dc 0x95e3c879d75e8ec),(71,.dc 0x8fd7a)])]),(0,.ds 0xd806 [(29,.ds 0x89a1977d945c9273d8ef15826 [(6,.ds 0 [(10,.c 0 0x80012c04000000041 0x180002001120000418 0x100104004300020459)])]),(36,.s 0 0x6800042100419 0x226001300820240 0x8000100005044800659 [(58,.ds 0x1d6 [(4,.dc 0x259871c1648cf2f04d0d827)])]),(58,.ds 0 [(59,.ds 0x22577d955c9373d8bf13c26 [(71,.dc 0x8e5d97599763d35350ca2f04d)])])]),(6,.ds 0x8fa19778ec29c360981f [(49,.dc 0x8e626765d77258f5c8d42881e)]),(58,.ds 0 [(59,.ds 0x1de [(3,.c 0 0x410c00066900008 0x10000026000324820000 0x10000506004040000208)])])]
private def c13a_111 : Cert := .s 0 0x410e8a400100809 0x24880222888020800a40 0x4080506202680820249 [(30,.ds 0x1c15b4f6 [(37,.s 0 0x34000002000060800803 0x2020920018 0x2810010000004010081b [(57,.dc 0x899cb4bcba170260780d),(9,.dc 0x2598f2248704d)]),(4,.ds 0x26 [(1,.ds 0x99194631173a88b1780d [(45,.dc 0x261879f67258f2345c08c0e),(58,.c 0 0x10004026000060800802 0x10000226000000100210 0x4100000040120812)]),(34,.dc 0x9921c6498c45c5e),(58,.dc 0x9925a946197ddd1715926305e),(62,.dc 0x26f99daa6498c5a8bc1784b)]),(1,.c 0 0x4880422080400800808 0x804220080060100a02 0x8440420044012000a),(34,.ds 0x117 [(49,.ds 0x8998a29807 [(52,.c 0 0x2000420900209 0x804202000040020800 0x804010000440800a09)]),(62,.dc 0x9aa62899aa6955d3a88b)]),(62,.ds 0x98a526958a5748e07c07 [(68,.dc 0x26f891af69cba2345f12c06)])]),(32,.ds 0x40c23 [(71,.ds 0x239 [(75,.dc 0x975d75e96f4bd172f88b13836),(1,.ds 0x75d925bd2f45cbe22c4e0d80d [(46,.s 0 0x800104600000100800 0x800000000500820a48 0x10040040090024a [(37,.dc 0x257705724bcbe2884e0d81e)]),(56,.dc 0x949c62e8a60dc1f)])]),(77,.ds 0x9a5f7 [(68,.c 0 0x4000c08000900a40 0x40020a500020800 0x104400202400800240)]),(29,.s 0 0x100000c08120000818 0x4000410a8a400000841 0x4100404202500020059 [(67,.c 0 0x400e8a420000841 0x104888100020810 0x8000514202400020043),(1,.ds 0x8c0e [(68,.dc 0x95a277596e4b91640c8b0d80d)])]),(1,.ds 0x1c15b40e [(37,.ds 0x25189a197dd2b4188b0980d [(56,.dc 0x25787df1)]),(58,.ds 0x1d7 [(9,.c 0 0x10100004c88000100818 0x4000888100020a00 0x10400040000010021a),(23,.dc 0x949f65dcba2981f),(62,.dc 0x98a51895f7745c522c360980f)]),(62,.dc 0x949f75e9772e836)]),(62,.ds 0x1f7 [(74,.ds 0x251 [(68,.dc 0x949a75e9772e88b13436)])])]),(1,.ds 0xe [(37,.ds 0x23e899c97052b3a88b0980d [(3,.ds 0x99e528fdcf629773bcbe13836 [(20,.dc 0x986578e5c97158f5c8bf13c0e)]),(62,.ds 0x262 [(57,.dc 0x949f7629772e836)])]),(45,.ds 0x5a8a6 [(4,.c 0 0x4080002408020900a40 0x4000008080000812 0x4084002200080820242),(62,.s 0 0x4004000208000800a40 0x200408020020808 0x40004000a080024a [(49,.dc 0x89df16296d3acba2344b0780e)]),(46,.dc 0x23c879c15b8ea2888b0d80d)]),(4,.ds 0x1c93a823 [(53,.ds 0x745ac4f917 [(62,.c 0 0x8400800850 0x4120408000020a00 0x4100400480000252)]),(62,.ds 0x1f6 [(34,.ds 0x117 [(49,.dc 0x1f172dc14590b22c360980d)]),(58,.ds 0x989d1 [(57,.dc 0x945cf629772e836)])]),(58,.ds 0x262744a6 [(57,.c 0 0x4080006808000900840 0x200408000020810 0x4080002400080800052)])]),(58,.ds 0x262744a6 [(68,.dc 0x7d9d742cea2f8a222c4e0d80d),(62,.ds 0x1f6 [(3,.ds 0x9441f [(49,.c 0 0xc88020800848 0x602888200020a00 0x40200000082004a)])])]),(62,.dc 0x2527ddc1629772e836)]),(4,.ds 0x26 [(37,.ds 0x2694acea [(57,.c 0 0xc000002002000900041 0x202408000800810 0x400020040a080020841),(62,.dc 0x26e989c14f92c17823)]),(45,.ds 0x9a6513a823 [(57,.dc 0x96a56865cf631774fcbc17c36),(62,.dc 0x9ae62959c15b4ff2f84e0d827)]),(58,.ds 0x1d1 [(76,.dc 0x1f77597a0d823),(75,.ds 0x1d66b13e3a823 [(57,.dc 0x871cf6317a4fcbc17c36)]),(62,.ds 0x945f7 [(49,.ds 0x18e [(0,.dc 0x69d8a5dcba12c36)])])]),(62,.ds 0 [(76,.dc 0x989a3)])]),(62,.ds 0 [(76,.dc 0x989a3),(68,.ds 0x226 [(37,.dc 0x252885f7629772e836),(45,.dc 0x252885f7629772e836),(58,.ds 0x225638fe23807 [(33,.dc 0x94a27629772e88d0d806)])])])]
private def c13a_112 : Cert := .s 0 0x10080002400426800249 0x10080236a82302020000 0x134a82680800249 [(68,.s 0 0x100410e08042000400 0x20100220000420000043 0x4004086c0020443 [(37,.s 0 0x200a022800041 0x100200408162020400 0x1000004020c0000443 [(9,.dc 0x9ba254fd2c3f8f63285613c0e),(77,.ds 0x9aa2563d2b418fe3d8bf15837 [(46,.c 0 0x4802002002800040 0x100000402100020400 0x104800400080800440)])]),(32,.s 0 0x10a00422800241 0x400408120020400 0x100400408400800641 [(77,.ds 0x9b8bc [(9,.dc 0x2241584d)]),(1,.ds 0x2f00e [(9,.dc 0x2241584d)])]),(9,.ds 0x26f6a8ce15c4b [(49,.dc 0x9ba2575d8c5c96f23c5603806)]),(23,.ds 0x2276310b2f08b15c0d [(77,.dc 0x8918a5bd0d33cba23456)]),(49,.ds 0x26f8958c42c8b [(29,.ds 0xee [(58,.c 0 0xc08060000043 0x412808200020000 0x100402000040020043),(10,.c 0 0x100000c08060000041 0x2808000020402 0x100012200240000443)])])]),(77,.s 0 0x80404e82406000048 0x2000000488a140000410 0x200805002086c0020448 [(9,.ds 0x4b [(49,.c 0 0x2c88040000418 0x20000400a8a400020000 0x400602440020618),(32,.dc 0x26a655775b4cc1584f),(4,.c 0 0x20000000c08040000410 0x80400a0a402000200 0x804046024c2020410)]),(49,.ds 0x628ba [(46,.dc 0x18c56d2e45cbc),(26,.ds 0x15b4b8d4 [(47,.dc 0x9a9d763cd522c26)])]),(23,.ds 0x195330ba [(46,.ds 0x5d917 [(45,.dc 0x21c5a8ca2f08b15826)])])]),(30,.s 0 0x1008000200006680040b 0x10080322002402020200 0x31428044000060b [(58,.ds 0x1d6 [(4,.ds 0x1f7725c569c8d08c0f [(53,.dc 0x21977dd16b0ca2fc0e),(9,.dc 0x1f175da26488f1340e)]),(1,.s 0 0x10080406080042000008 0x224080024820200 0x8040000006480020a [(56,.dc 0x871d77158c56cea330ba2340e)])]),(4,.ds 0x26 [(1,.ds 0xd [(50,.dc 0x72d923bcbf),(45,.dc 0x8d08c0e)])])]),(58,.s 0 0x10080402000026800049 0x10080322408102020200 0x714488200000249 [(47,.ds 0x1cb5e8fd35c0d [(29,.dc 0x87dd77158f5f08d08c0e),(4,.ds 0x1f6779d17148d1382303c07 [(26,.dc 0x7c5d97598f5f0d222c2703406),(57,.dc 0x1f1765d673c8f03406)])]),(31,.s 0 0x10004800488006800240 0x80022008802000000b 0x480000008082024b [(52,.c 0 0x10000410008026000049 0x10084000008026800210 0x84400000080820249),(4,.dc 0x1f777cea2fc8b13c2603406)]),(4,.s 0 0x10084032000024800042 0x10000422408102000010 0x84514408202020042 [(9,.c 0 0x10000036408002000003 0x10004826000100000210 0x4800008000020203),(0,.c 0 0x10080402408026800001 0x80a22000300820050 0xc14008000000051)]),(1,.ds 0x42c0d [(50,.dc 0x879d772d924f0ec2f84e),(43,.s 0 0x10000802080026800040 0x80600400124820008 0x80c0048000000004a [(9,.dc 0x879d97598f5c95c41c8f12c1e)])])]),(4,.s 0 0x80036a08026000402 0x4800008126800250 0x84802000280820642 [(37,.s 0 0x84800402026800240 0x8000000a102000413 0x4800008080820643 [(49,.ds 0x1d97158e [(62,.ds 0x1f1 [(57,.dc 0x1cf631774acba22c2603406)])])]),(34,.s 0 0x10080012c00402000051 0x10080222000126800200 0x1040006a4820251 [(1,.s 0 0x10080000c08426800240 0x222808382020010 0x80002000480800252 [(50,.dc 0x1925dcec),(56,.c 0 0x80022000420800042 0x22c08102000010 0x80100c08402020042)]),(39,.c 0 0x10000026008426800241 0x84010008126000010 0x84110000680820241)]),(46,.s 0 0x10084802400026800240 0x10080002000182000413 0x4804200280820643 [(53,.dc 0x865c56b0ca)]),(0,.c 0 0x10000010a08026000411 0x10080222008324820240 0x80106000080800651)]),(39,.s 0 0x10000034208426800249 0x10080202008126020402 0x8010200068080064b [(37,.dc 0x18a4bcfe2e8561343707c0e)]),(1,.ds 0xd [(56,.c 0 0x80000e00422800048 0x22882100800402 0x8010220050002044a),(10,.c 0 0x10080004c82026800248 0x226882380020402 0x8000220008080064a)]),(10,.ds 0x57 [(37,.dc 0x1cf4ad07),(45,.dc 0x1c75b4ff)])]
private def d13a_0_ch0 : List (Nat × Nat × Cert) := [(61,0x3002200000000000000,c13a_17)]
private def d13a_0_ch1 : List (Nat × Nat × Cert) := [(42,0x3060000000000,c13a_29)]
private def d13a_0_ch2 : List (Nat × Nat × Cert) := [(21,0xa02200,c13a_37)]
private def d13a_0_ch3 : List (Nat × Nat × Cert) := [(56,0x29100000000000000,c13a_43),(32,0x501100000000,c13a_46)]
private def d13a_0_ch4 : List (Nat × Nat × Cert) := [(58,0x440000000000000,c13a_49),(31,0xc880000000,c13a_50),(30,0x440000000,c13a_51),(8,0x501100,.s 0 0x34200028802000410421 0x810024a82000011110 0x2461001c200010000503 [(33,.ds 0x9763942c14 [(4,.dc 0x986017dddf43ce219c43)]),(2,.ds 0x4bc14 [(47,.dc 0x2528ce06668b719c430b817)])]),(55,0x14880000000000000,.s 0 0xa04028802008010060 0x20000020802030010407 0xa04014280200000447 [(75,.c 0 0x8800020880020000405 0xa04028002028000054 0x204000a82200010441),(4,.ds 0x8adf16f99b3a8e236c560dc26 [(64,.dc 0x9aa076fcda15c3608c1603806)]),(59,.ds 0x1de [(69,.dc 0x8a5bf64816)])]),(10,0x440,.c 0 0x200028802038010061 0xc00020882000010416 0x20001c200200000467),(4,0x30,.c 0 0x20802038010007 0x18000028802000010010 0x18000014200200000007)]
private def d13a_0 : D1Cert := .o 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (d13a_0_ch0 ++ (d13a_0_ch1 ++ (d13a_0_ch2 ++ (d13a_0_ch3 ++ d13a_0_ch4))))
private def d13a_1_ch0 : List (Nat × Nat × Cert) := [(60,0x1001000000000000000,c13a_62)]
private def d13a_1_ch1 : List (Nat × Nat × Cert) := [(55,0x80000000000000,c13a_73)]
private def d13a_1_ch2 : List (Nat × Nat × Cert) := [(21,0x202000,c13a_82)]
private def d13a_1_ch3 : List (Nat × Nat × Cert) := [(61,0xa000000000000000,c13a_92)]
private def d13a_1_ch4 : List (Nat × Nat × Cert) := [(35,0x100800000000,c13a_98),(48,0x1040000000000,c13a_102)]
private def d13a_1_ch5 : List (Nat × Nat × Cert) := [(54,0x40000000000000,c13a_103),(65,0x2020000000000000000,c13a_106),(2,0x24,c13a_108),(7,0x180,c13a_109)]
private def d13a_1_ch6 : List (Nat × Nat × Cert) := [(38,0x5000000000,c13a_110),(11,0x100800,c13a_111),(59,0x4800000000000000,c13a_112),(39,0x408000000000,.s 0 0x400040220a426800049 0x28000230008326020402 0x2800051420248000044b [(9,.ds 0x4d [(50,.dc 0x9ba518fdd16485609c0e),(31,.s 0 0x980010208002000201 0x980420002400020408 0x40000848000060b [(4,.c 0 0x38000010008402000411 0x1000002020a002020200 0x20202480020413)]),(4,.c 0 0x80032208002000403 0x80402002502020010 0x40000a400020603)]),(4,.ds 0x26474426 [(37,.c 0 0x4080002002026800041 0x28080002008100800412 0x2c00000000a080020443),(45,.c 0 0x4080002200026800041 0x28080002008100800412 0x2c000000208080020443)])]),(1,0x12,.s 0 0x88206680040a 0x4000620a82702020040 0x40005042004c000044a [(49,.ds 0x18a3544d [(29,.ds 0x7058e4ac2607c0d [(30,.dc 0x18a4b0eb23c1e)]),(4,.ds 0x74427 [(45,.dc 0x1c963d6a350bc15c360980f)])]),(9,.dc 0x2526b194418ca23c4b0980d),(4,.s 0 0x4080000800426800042 0x200023e4800410 0x800042005c0020452 [(58,.c 0 0x4800064800050 0x4080424800302020000 0x40804000000c2000052)])]),(6,0x40,.ds 0xd806 [(29,.ds 0x21963cec [(10,.c 0 0x4000006282020000041 0x80016800300020408 0x4080010a82080000449)]),(10,.c 0 0x4000006882082000401 0x80034a82300020048 0x8180110200084000449)]),(10,0x400,.ds 0x15806 [(29,.dc 0x8658f3d8ec),(9,.c 0 0x24000024a82042000409 0x26082180020200 0x280000120001c0020409)]),(0,0x9,.ds 0x6 [(29,.dc 0x96621759c1689925752e434eb)])]
private def d13a_1 : D1Cert := .o 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (d13a_1_ch0 ++ (d13a_1_ch1 ++ (d13a_1_ch2 ++ (d13a_1_ch3 ++ (d13a_1_ch4 ++ (d13a_1_ch5 ++ d13a_1_ch6))))))
private def orbs_13a : List (Nat × Nat × D1Cert) := [(16,0x8010008010000,d13a_0),(17,0x3060003060000,d13a_1)]
set_option maxHeartbeats 8000000 in
private lemma modes_13a_ok : checkModesOk5 l4_13a cands_13a modes_13a badCols_13a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma vm_13a_ok : checkVmCompatOk cands_13a 0x7 0x38 0x3fffffc0 0x3fffffc0000000 0x3c00003c00003c0 0x3c00003c00003c00 0xffc0000fc0000fc018 0x100c400304400304400 0x2030040c08040c08040 0x1c1c19870108870108a8 0x2e652819421019421003 0x35a842aa14012a140105 0x3bd2b774a82234a82236 compat_13a = true := by decide
set_option maxHeartbeats 8000000 in
private lemma comp_13a_ok : checkCandsComplete l4_13a cands_13a = true := by decide
set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
private lemma auts_13a_ok : checkAutsOk5 l4_13a cands_13a auts_13a orbs_13a = true := by decide
set_option maxRecDepth 4096 in
private lemma cands_13a_nodup : cands_13a.Nodup := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_0_ch0_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (1 <<< 16) 0x3fe3fffffefff8f03777 d13a_0_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_0_ch1_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (1 <<< 16) 0x3ce3ddfffefff8f03777 d13a_0_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_0_ch2_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (1 <<< 16) 0x3ce3ddfcf8fff8f03777 d13a_0_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_0_ch3_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (1 <<< 16) 0x3ce3ddfcf8fff8501577 d13a_0_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_0_ch4_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x6200078c00000910045 0x242a2228412204 0xc60004c282218c00043 (1 <<< 16) 0x3ce14cfca8eef8501577 d13a_0_ch4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb13a_0_ok : checkD1Cert chkMode_13a compat_13a 0 0x0 0x0 0x0 (1 <<< 16) 0x3fe3fffffefff8f03777 d13a_0 = true := by
  unfold d13a_0; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb13a_0_ch0_ok ?_
  rw [show peelOrbsC 0x3fe3fffffefff8f03777 d13a_0_ch0 = 0x3ce3ddfffefff8f03777 by decide]
  refine checkD1OrbsG_append_of orb13a_0_ch1_ok ?_
  rw [show peelOrbsC 0x3ce3ddfffefff8f03777 d13a_0_ch1 = 0x3ce3ddfcf8fff8f03777 by decide]
  refine checkD1OrbsG_append_of orb13a_0_ch2_ok ?_
  rw [show peelOrbsC 0x3ce3ddfcf8fff8f03777 d13a_0_ch2 = 0x3ce3ddfcf8fff8501577 by decide]
  refine checkD1OrbsG_append_of orb13a_0_ch3_ok ?_
  rw [show peelOrbsC 0x3ce3ddfcf8fff8501577 d13a_0_ch3 = 0x3ce14cfca8eef8501577 by decide]
  exact orb13a_0_ch4_ok
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch0_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3f9afff7fcffe6b02fff d13a_1_ch0 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch1_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3e9aeff7fcffe6b02fff d13a_1_ch1 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch2_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3e9aef77fcffe6b02fff d13a_1_ch2 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch3_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3e9aef77fcffe6900fff d13a_1_ch3 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch4_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3e9a4f77fcffe6900fff d13a_1_ch4 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch5_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3e9a4f76e8f7e6900fff d13a_1_ch5 = true := by decide
set_option maxHeartbeats 12000000 in
private lemma orb13a_1_ch6_ok : checkD1OrbsG chkMode_13a compat_13a 0 0x4080002a41422802308 0x804320c23c0822000 0x81005040015e4020308 (1 <<< 17) 0x3c984f36e8f7e6900e5b d13a_1_ch6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb13a_1_ok : checkD1Cert chkMode_13a compat_13a 0 0x0 0x0 0x0 (1 <<< 17) 0x3f9afff7fcffe6b02fff d13a_1 = true := by
  unfold d13a_1; refine checkD1Cert_o_of (by decide) ?_
  refine checkD1OrbsG_append_of orb13a_1_ch0_ok ?_
  rw [show peelOrbsC 0x3f9afff7fcffe6b02fff d13a_1_ch0 = 0x3e9aeff7fcffe6b02fff by decide]
  refine checkD1OrbsG_append_of orb13a_1_ch1_ok ?_
  rw [show peelOrbsC 0x3e9aeff7fcffe6b02fff d13a_1_ch1 = 0x3e9aef77fcffe6b02fff by decide]
  refine checkD1OrbsG_append_of orb13a_1_ch2_ok ?_
  rw [show peelOrbsC 0x3e9aef77fcffe6b02fff d13a_1_ch2 = 0x3e9aef77fcffe6900fff by decide]
  refine checkD1OrbsG_append_of orb13a_1_ch3_ok ?_
  rw [show peelOrbsC 0x3e9aef77fcffe6900fff d13a_1_ch3 = 0x3e9a4f77fcffe6900fff by decide]
  refine checkD1OrbsG_append_of orb13a_1_ch4_ok ?_
  rw [show peelOrbsC 0x3e9a4f77fcffe6900fff d13a_1_ch4 = 0x3e9a4f76e8f7e6900fff by decide]
  refine checkD1OrbsG_append_of orb13a_1_ch5_ok ?_
  rw [show peelOrbsC 0x3e9a4f76e8f7e6900fff d13a_1_ch5 = 0x3c984f36e8f7e6900e5b by decide]
  exact orb13a_1_ch6_ok
private lemma orbs_13a_ok : checkOrbsG5 chkMode_13a compat_13a 0 0x0 0x0 0x0 0x3fffffffffffffffffff orbs_13a = true := by
  unfold orbs_13a
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3fffffffffffffffffff - (1 <<< 16)) &&& compat_13a 16 = 0x3fe3fffffefff8f03777 by decide]; exact orb13a_0_ok
  rw [show 0x3fffffffffffffffffff - (0x3fffffffffffffffffff &&& 0x8010008010000) = 0x3ffffff7fefff7feffff by decide]
  refine checkOrbsG5_cons_of (by decide) ?_ ?_
  · rw [show (0x3ffffff7fefff7feffff - (1 <<< 17)) &&& compat_13a 17 = 0x3f9afff7fcffe6b02fff by decide]; exact orb13a_1_ok
  rw [show 0x3ffffff7fefff7feffff - (0x3ffffff7fefff7feffff &&& 0x3060003060000) = 0x3ffffff4f8fff4f8ffff by decide]
  rfl
private lemma solve_cls_13a {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 5)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_13a)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hhit : ∃ u < cands_13a.length,
      (∃ b ∈ L.filter (fun b => b.card = 3), blkMask b = cands_13a.getD u 0) ∧
      (foldOrbsD1 orbs_13a 0).testBit u = true) : False := by
  have hall_bit : ∀ i, i < cands_13a.length → (0x3fffffffffffffffffff).testBit i = true := by
    have : 0x3fffffffffffffffffff = 2 ^ cands_13a.length - 1 := by decide
    intro i hi; rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
  have hinv : checkInitInv cands_13a auts_13a 0x3fffffffffffffffffff = true := by
    unfold checkInitInv; simp only [List.all_eq_true, List.mem_range]
    intro g _ i hi
    simp only [hall_bit i hi, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_eq_true, List.mem_range]
    intro j hj; split_ifs; exact hall_bit j hj; rfl
  obtain ⟨u, hul, hu3, hbit⟩ := hhit
  rw [foldOrbsD1_testBit] at hbit
  simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq] at hbit
  obtain ⟨p, hp, hpu⟩ := hbit
  exact solve_class_of_orbs5_gen modes_13a_ok vm_13a_ok comp_13a_ok auts_13a_ok cands_13a_nodup
    hinv orbs_13a_ok hlin hb4 hL3_le13 hn4 hL4_eq hno7 (fun i hi _ => hall_bit i hi)
    (Or.inr ⟨p, hp, u, hul, hu3, hpu⟩)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H4_R1.H1 := by
  intro L L3 d4 hlin hL3hi hb4 hn4 hno3 hno7 hw1 hd0 hpm13
  have hK5 := K5_of_D4_eq_zero hd0
  have hd3 : ∃ v0 : Fin 13, 3 ≤ (L.filter fun b => b.card = 4 ∧ v0 ∈ b).card := by
    by_contra h; push Not at h
    obtain ⟨τ, hτ⟩ := n45_classify_k5_deg2 hlin hn4 hK5 (fun v => Nat.lt_succ_iff.mp (h v))
    have h3 := (w0_card_eq_of_masks (by decide : 16 < 17) hτ).symm.trans hw1
    exact absurd h3 (by decide)
  obtain ⟨σ, cid, hcid, hL4_eq⟩ := n45_classify_star hlin hn4 hK5 hd3
  have hw := (w0_card_eq_of_masks hcid hL4_eq).symm.trans hw1
  have hd := (disjOrd_eq_of_masks hcid hL4_eq).symm.trans hd0
  have hcase : cid = 13 := by
    have hall : (List.range 17).all (fun c =>
      !(maskW0Count (n45TargetMasks c) == 1 && maskDisjOrd (n45TargetMasks c) == 0) || c == 13) = true := by decide
    have h := List.all_eq_true.mp hall cid (List.mem_range.mpr hcid)
    simp only [hw, hd, beq_self_eq_true, Bool.and_self, Bool.not_true, Bool.false_or, beq_iff_eq] at h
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
  have hnd13 : (n45TargetMasks 13).Nodup := by decide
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
  have hdeg13 : ∀ v : Fin 13, ((mapFam σ L).filter fun a => a.card = 4 ∧ v ∈ a).card = maskDeg (n45TargetMasks 13) v.1 :=
    deg4_eq_maskDeg hnd13 hL4_eq
  have hblk_deg1 : ∀ b' ∈ (mapFam σ L).filter (fun b => b.card = 4),
      (b'.filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card =
      ((List.range 13).filter fun k => (blkMask b').testBit k && maskDeg (n45TargetMasks 13) k == 1).length := by
    intro b' _
    have himg : ((b'.filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).image Fin.val) =
        ((List.range 13).filter fun k => (blkMask b').testBit k && maskDeg (n45TargetMasks 13) k == 1).toFinset := by
      ext k; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq]
      constructor
      · rintro ⟨v, ⟨hvb, hv1⟩, rfl⟩; exact ⟨v.2, by rw [blkMask_testBit]; simp [v.2, hvb], (hdeg13 v).symm.trans hv1⟩
      · rintro ⟨hk, hbit, hd1⟩; rw [blkMask_testBit] at hbit; simp only [hk, exists_true_left, decide_eq_true_eq] at hbit
        exact ⟨⟨k, hk⟩, ⟨hbit, (hdeg13 ⟨k, hk⟩).trans hd1⟩, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  have hpm13_iff : ∀ t ∈ L, t.card = 3 →
      (((∀ v ∈ t, d4 v = 1) ∧
        ∃ v ∈ t, ∃ b ∈ L, b.card = 4 ∧ v ∈ b ∧ (b.filter fun x => d4 x = 1).card = 2) ↔
       ((blkMask (mapBlk σ t) &&& 0x11b3) = 0 ∧ (blkMask (mapBlk σ t) &&& 0x000c) ≠ 0)) := by
    intro t htL ht3
    have hbit0 : (blkMask (mapBlk σ t) &&& 0x11b3) = 0 ↔ ∀ v ∈ t, σ v ∈ ({2, 3, 6, 9, 10, 11} : Block13) := by
      rw [← show blkMask ({0, 1, 4, 5, 7, 8, 12} : Block13) = 0x11b3 by decide, blkMask_and_eq_zero_iff]
      constructor
      · intro hd v hv
        have hnot : σ v ∉ ({0, 1, 4, 5, 7, 8, 12} : Block13) :=
          Finset.disjoint_left.mp hd (mem_map.mpr ⟨v, hv, rfl⟩)
        exact (by decide : ∀ y : Fin 13, y ∉ ({0, 1, 4, 5, 7, 8, 12} : Block13) → y ∈ ({2, 3, 6, 9, 10, 11} : Block13)) (σ v) hnot
      · intro hall; refine Finset.disjoint_left.mpr fun y hy1 hy2 => ?_
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hy1
        exact (by decide : ∀ z : Fin 13, z ∈ ({2, 3, 6, 9, 10, 11} : Block13) → z ∉ ({0, 1, 4, 5, 7, 8, 12} : Block13)) (σ v) (hall v hv) hy2
    have hbit23 : (blkMask (mapBlk σ t) &&& 0x000c) ≠ 0 ↔ ∃ v ∈ t, σ v ∈ ({2, 3} : Block13) := by
      have hm12 : blkMask ({2, 3} : Block13) = 0x000c := by decide
      rw [((congrArg (blkMask (mapBlk σ t) &&& ·) hm12).symm.trans (blkMask_inter _ _).symm)]
      constructor
      · intro hne
        have hne_s : (mapBlk σ t ∩ {2, 3}).Nonempty := by
          by_contra hem; rw [Finset.not_nonempty_iff_eq_empty] at hem; exact hne (by rw [hem]; decide)
        obtain ⟨y, hy⟩ := hne_s; obtain ⟨v, hv, rfl⟩ := mem_map.mp (mem_inter.mp hy).1
        exact ⟨v, hv, (mem_inter.mp hy).2⟩
      · rintro ⟨v, hv, hvS⟩ h0
        have := congrArg (fun n => n.testBit (σ v).1) h0
        rw [blkMask_testBit, Nat.zero_testBit] at this
        have hmem : σ v ∈ mapBlk σ t ∩ {2, 3} := mem_inter.mpr ⟨mem_map.mpr ⟨v, hv, rfl⟩, hvS⟩
        simp [(σ v).2, hmem] at this
    rw [hbit0, hbit23]
    have h1 : (∀ v ∈ t, d4 v = 1) ↔ (∀ v ∈ t, σ v ∈ ({2, 3, 6, 9, 10, 11} : Block13)) := by
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      change (L.filter fun a => a.card = 4 ∧ v ∈ a).card = 1 ↔ _
      rw [hdeg_map v, hdeg13 (σ v)]
      exact (by decide : ∀ y : Fin 13, maskDeg (n45TargetMasks 13) y.1 = 1 ↔ y ∈ ({2, 3, 6, 9, 10, 11} : Block13)) (σ v)
    constructor
    · rintro ⟨hall1, v, hvt, b, hbL, hbc4, hvb, h2c⟩
      refine ⟨h1.mp hall1, v, hvt, ?_⟩
      have hb'4 : mapBlk σ b ∈ (mapFam σ L).filter (fun b => b.card = 4) :=
        mem_filter.mpr ⟨mem_image.mpr ⟨b, hbL, rfl⟩, by rw [mapBlk_card]; exact hbc4⟩
      have hbm : blkMask (mapBlk σ b) ∈ n45TargetMasks 13 := (hL4_eq _).mp ⟨mapBlk σ b, hb'4, rfl⟩
      have h2c' : ((mapBlk σ b).filter fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1).card = 2 := by
        have hfeq : (mapBlk σ b).filter (fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1) =
            (b.filter fun x => d4 x = 1).map σ.toEmbedding := by
          ext y; obtain ⟨x, rfl⟩ := σ.surjective y
          simp only [mem_filter, mapBlk, mem_map, Equiv.toEmbedding_apply]
          constructor
          · rintro ⟨⟨x', hx', hxx⟩, hx1⟩; obtain rfl := (σ.injective hxx).symm; exact ⟨x, ⟨hx', (hdeg_map x).trans hx1⟩, rfl⟩
          · rintro ⟨x', ⟨hx', hx1⟩, hxx⟩; obtain rfl := (σ.injective hxx).symm; exact ⟨⟨x, hx', rfl⟩, (hdeg_map x).symm.trans hx1⟩
        rw [hfeq, Finset.card_map]; exact h2c
      rw [hblk_deg1 _ hb'4] at h2c'
      have hbm_eq : blkMask (mapBlk σ b) = 0xf := by
        have hall : (n45TargetMasks 13).all (fun m =>
          (((List.range 13).filter fun k => m.testBit k && maskDeg (n45TargetMasks 13) k == 1).length != 2) || m == 0xf) = true := by decide
        have := List.all_eq_true.mp hall _ hbm
        simp [h2c'] at this; exact this
      have hvb' : (0xf : Nat).testBit (σ v).1 = true := by
        rw [← hbm_eq, blkMask_testBit]; simp [(σ v).2]; exact mem_map.mpr ⟨v, hvb, rfl⟩
      have hv1 := h1.mp hall1 v hvt
      exact (by decide : ∀ y : Fin 13, (0xf : Nat).testBit y.1 = true → y ∈ ({2, 3, 6, 9, 10, 11} : Block13) → y ∈ ({2, 3} : Block13)) (σ v) hvb' hv1
    · rintro ⟨hall1, v, hvt, hv23⟩
      refine ⟨h1.mpr hall1, v, hvt, ?_⟩
      obtain ⟨b', hb'4, hbm⟩ := (hL4_eq 0xf).mpr (by decide)
      obtain ⟨hb'L, hb'c4⟩ := mem_filter.mp hb'4
      obtain ⟨b, hbL, rfl⟩ := mem_image.mp hb'L
      have hvb' : σ v ∈ mapBlk σ b := by
        have hbit : (blkMask (mapBlk σ b)).testBit (σ v).1 = true := by
          rw [hbm]; exact (by decide : ∀ y : Fin 13, y ∈ ({2, 3} : Block13) → (0xf : Nat).testBit y.1 = true) (σ v) hv23
        rw [blkMask_testBit] at hbit; simpa [(σ v).2] using hbit
      obtain ⟨u, hub, huv⟩ := mem_map.mp hvb'; obtain rfl := σ.injective huv
      refine ⟨b, hbL, by simpa [mapBlk_card] using hb'c4, hub, ?_⟩
      have hfeq : (mapBlk σ b).filter (fun x => ((mapFam σ L).filter fun a => a.card = 4 ∧ x ∈ a).card = 1) =
          (b.filter fun x => d4 x = 1).map σ.toEmbedding := by
        ext y; obtain ⟨x, rfl⟩ := σ.surjective y
        simp only [mem_filter, mapBlk, mem_map, Equiv.toEmbedding_apply]
        constructor
        · rintro ⟨⟨x', hx', hxx⟩, hx1⟩; obtain rfl := (σ.injective hxx).symm; exact ⟨x, ⟨hx', (hdeg_map x).trans hx1⟩, rfl⟩
        · rintro ⟨x', ⟨hx', hx1⟩, hxx⟩; obtain rfl := (σ.injective hxx).symm; exact ⟨⟨x, hx', rfl⟩, (hdeg_map x).symm.trans hx1⟩
      have h2c' := hblk_deg1 (mapBlk σ b) hb'4
      rw [hfeq, Finset.card_map] at h2c'; simp_rw [hbm] at h2c'
      exact h2c'.trans (by decide)
  obtain ⟨t, htL, ht3, hpm⟩ := hpm13
  have hbits := (hpm13_iff t htL ht3).mp hpm
  obtain ⟨u, hul, hum⟩ := cands_mem_of_complete comp_13a_ok hL'_lin hL4_eq (mem_image.mpr ⟨t, htL, rfl⟩) (by rw [mapBlk_card]; exact ht3)
  have hhit_u : (foldOrbsD1 orbs_13a 0).testBit u = true := by
    have hall : (List.range cands_13a.length).all (fun i =>
      let m := cands_13a.getD i 0
      !((m &&& 0x11b3) == 0 && (m &&& 0x000c) != 0) ||
      (foldOrbsD1 orbs_13a 0).testBit i) = true := by decide
    have h := List.all_eq_true.mp hall u (List.mem_range.mpr hul)
    rw [hum] at h
    rcases (Bool.or_eq_true _ _).mp h with hbad | hok
    · simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq] at hbad
      rcases hbad with h1 | h2
      · exact absurd hbits.1 h1
      · exact absurd h2 hbits.2
    · exact hok
  exact False.elim (solve_cls_13a hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_eq hL'_no7
    ⟨u, hul, ⟨mapBlk σ t, mem_filter.mpr ⟨mem_image.mpr ⟨t, htL, rfl⟩, by rw [mapBlk_card]; exact ht3⟩, hum.symm⟩, hhit_u⟩)

end
