import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic

/-!
Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H4.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1.H3` (L_4 != K_6, |W_0| = 0, |W_1| != 4, 13 isomorphism classes).
Classifies `L_4 != K_6` into its canonical isomorphism classes and refutes every class via
hitting-set 7-coloring certificates with zero uncolorable leaves.
-/

-- ========== cert_engine_v2.lean ==========

section

open Finset
open scoped Classical

namespace E19CertV2

abbrev Block13 := Finset (Fin 13)

-- ## 1. Bitmask primitives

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

-- ## 2. Fast O(1) singleton+pencil+triangle coloring verifier & Cert tree

inductive Cert where
  | c (m b0 b1 b2 : Nat) : Cert
  | s (m b0 b1 b2 : Nat) (ch : List (Nat × Cert)) : Cert
  | u (P_target : Nat) : Cert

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
    (P allowed rem : Nat) : Cert → Bool
  | .c m b0 b1 b2 =>
    let U := if rem == 0 then P else (P ||| allowed)
    chkMode m U b0 b1 b2
  | .u P_targ =>
    (rem == 0) && (P == P_targ)
  | .s m b0 b1 b2 ch =>
    match rem with
    | 0 => false
    | rem' + 1 =>
      let H := foldH ch 0
      let U := P ||| allowed
      chkMode m (U - (U &&& H)) b0 b1 b2 &&
      checkChG chkMode compat P allowed rem' ch

def checkChG (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (P allowed rem' : Nat) : List (Nat × Cert) → Bool
  | [] => true
  | (u, ch) :: rest =>
    let bit := 1 <<< u
    if (allowed &&& bit) == 0 then false
    else
      let al' := allowed - bit
      checkCertG chkMode compat (P ||| bit) (al' &&& compat u) rem' ch &&
      checkChG chkMode compat P al' rem' rest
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
def hasTarget (P_targ : Nat) : Cert → Bool
  | .c _ _ _ _ => false
  | .u Pt => Pt == P_targ
  | .s _ _ _ _ ch => hasTargetCh P_targ ch

def hasTargetCh (P_targ : Nat) : List (Nat × Cert) → Bool
  | [] => false
  | (_, c) :: rest => hasTarget P_targ c || hasTargetCh P_targ rest
end

mutual
lemma checkCertG_refutes (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (S : Finset Nat)
    (hS_compat : ∀ u ∈ S, ∀ w ∈ S, u ≠ w → (compat u).testBit w = true)
    (hS_uncol : ∀ m U b0 b1 b2, chkMode m U b0 b1 b2 = true → (∀ i ∈ S, U.testBit i = true) → False)
    (P allowed rem : Nat) : ∀ (cert : Cert),
      checkCertG chkMode compat P allowed rem cert = true →
      (∀ u, P.testBit u = true → u ∈ S) →
      (∀ u ∈ S, P.testBit u = true ∨ allowed.testBit u = true) →
      (P &&& allowed) = 0 →
      (S.filter fun u => !P.testBit u).card ≤ rem →
      ∃ Pt, hasTarget Pt cert = true ∧ ∀ u, Pt.testBit u = decide (u ∈ S)
  | .c m b0 b1 b2, hchk, hPsub, hSub, _, hrem => by
    unfold checkCertG at hchk
    exfalso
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
  | .u Pt, hchk, hPsub, _, _, hrem => by
    unfold checkCertG at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨hr0, hPeq⟩ := hchk
    refine ⟨Pt, by simp [hasTarget], fun u => ?_⟩
    subst hPeq
    by_cases hu : u ∈ S
    · simp only [hu, decide_true]
      have hcard0 : (S.filter fun x => !P.testBit x).card = 0 := by omega
      have hnot : u ∉ S.filter fun x => !P.testBit x := by
        rw [Finset.card_eq_zero.mp hcard0]; simp
      simp only [mem_filter, hu, true_and, Bool.not_eq_true'] at hnot
      cases hPu : P.testBit u <;> [exact absurd hPu hnot; rfl]
    · simp only [hu, decide_false]
      cases hPu : P.testBit u
      · rfl
      · exact absurd (hPsub u hPu) hu
  | .s m b0 b1 b2 ch, hchk, hPsub, hSub, hdisj, hrem => by
    unfold checkCertG at hchk
    cases rem with
    | zero => simp at hchk
    | succ rem' =>
      simp only [Bool.and_eq_true] at hchk
      obtain ⟨hcol, hch⟩ := hchk
      by_cases hhit : ∃ p ∈ ch, p.1 ∈ S
      · obtain ⟨Pt, hPt_t, hPt_S⟩ :=
          checkChG_refutes chkMode compat S hS_compat hS_uncol P allowed rem' ch hch hPsub hSub hdisj hrem hhit
        exact ⟨Pt, hPt_t, hPt_S⟩
      · exfalso
        refine hS_uncol m _ b0 b1 b2 hcol (fun i hi => ?_)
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
    (P allowed rem' : Nat) : ∀ (ch : List (Nat × Cert)),
      checkChG chkMode compat P allowed rem' ch = true →
      (∀ u, P.testBit u = true → u ∈ S) →
      (∀ u ∈ S, P.testBit u = true ∨ allowed.testBit u = true) →
      (P &&& allowed) = 0 →
      (S.filter fun u => !P.testBit u).card ≤ rem' + 1 →
      (∃ p ∈ ch, p.1 ∈ S) →
      ∃ Pt, hasTargetCh Pt ch = true ∧ ∀ u, Pt.testBit u = decide (u ∈ S)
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
      obtain ⟨Pt, hPt_t, hPt_S⟩ :=
        checkCertG_refutes chkMode compat S hS_compat hS_uncol (P ||| (1 <<< u)) ((allowed - (1 <<< u)) &&& compat u) rem' cu hcu hP'sub hSub' hdisj' hrem'
      exact ⟨Pt, by simp [hasTargetCh, hPt_t], hPt_S⟩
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
      obtain ⟨Pt, hPt_t, hPt_S⟩ :=
        checkChG_refutes chkMode compat S hS_compat hS_uncol P (allowed - (1 <<< u)) rem' rest hrest hPsub hSub' hdisj' hrem hhit'
      exact ⟨Pt, by simp [hasTargetCh, hPt_t], hPt_S⟩
end

end E19CertV2

end

-- ========== E19K6Bridge minimal ==========
-- Auto-generated K6 classification + Aut-orbit bridge + (#27, T_*) k=8 closure
-- (expects E19CertV2 definitions in scope)

namespace E19K6Bridge

open Finset E19CertV2
open scoped Classical

-- ## 1. Permutation transport of hypergraph hypotheses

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

-- ## 4. Permutation from `List Nat` & `blkMask` equivariance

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

-- ========== root_bridge.lean ==========

namespace E19RootBridge

open Finset E19CertV2 E19K6Bridge
open scoped Classical

-- ## 6. Reusable class-data verification & root-orbit soundness bridge

def listGetD2 (xs : List (List Nat)) (i j : Nat) : Nat :=
  (xs.getD i []).getD j 0

def checkModesOk (l4 cands : List Nat) (modes badCols : List (List Nat)) : Bool :=
  (l4.length == 6) &&
  (modes.length == badCols.length) &&
  (List.range modes.length).all fun m =>
    let mc := modes.getD m []
    let bc := badCols.getD m []
    (mc.length == 6) && (bc.length == 7) &&
    ((List.range 6).all fun j => mc.getD j 0 < 7) &&
    ((List.range 6).all fun j1 =>
      (List.range 6).all fun j2 =>
        if j1 == j2 || (l4.getD j1 0 &&& l4.getD j2 0) == 0 then true
        else mc.getD j1 0 != mc.getD j2 0) &&
    ((List.range cands.length).all fun i =>
      (List.range 6).all fun j =>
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

def checkAutsOk (l4 cands : List Nat) (auts : List (List Nat)) (orbs : List (Nat × Nat × Cert)) : Bool :=
  auts.all (fun g =>
    isPerm13 g &&
    l4.all (fun b4 => l4.contains (permApplyMask g b4)) &&
    auts.any (fun g' => (List.range 13).all fun v => g'.getD (g.getD v 0) 0 == v)) &&
  orbs.all fun (r, om, _) =>
    (r < cands.length) &&
    (om < (1 <<< cands.length)) &&
    checkOrbHits auts (cands.getD r 0) om cands 0 &&
    auts.all fun g => checkOrbInv g om cands cands 0

def checkColByMode (v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat) (badCols : List (List Nat))
    (m U b0 b1 b2 : Nat) : Bool :=
  if m < badCols.length then
    let bc := badCols.getD m []
    checkCol v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12
      (bc.getD 0 0) (bc.getD 1 0) (bc.getD 2 0) (bc.getD 3 0)
      (bc.getD 4 0) (bc.getD 5 0) (bc.getD 6 0) U b0 b1 b2
  else false

def foldOrbs : List (Nat × Nat × Cert) → Nat → Nat
  | [], acc => acc
  | (_, om, _) :: xs, acc => foldOrbs xs (acc ||| om)

def hasTargetOrbs (Pt : Nat) : List (Nat × Nat × Cert) → Bool
  | [] => false
  | (_, _, ch) :: xs => hasTarget Pt ch || hasTargetOrbs Pt xs

lemma foldOrbs_testBit (orbs : List (Nat × Nat × Cert)) (acc k : Nat) :
    (foldOrbs orbs acc).testBit k = (acc.testBit k || decide (∃ p ∈ orbs, p.2.1.testBit k = true)) := by
  induction orbs generalizing acc with
  | nil => simp [foldOrbs]
  | cons p rest ih =>
    rcases p with ⟨r, om, ch⟩
    simp only [foldOrbs, ih, Nat.testBit_or]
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
  -- Sort x, y, z into a < b < c!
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

/-- Soundness of `checkColByMode`: if `checkColByMode` accepts a mask `U` covering `S` (indices of 3-blocks of `L`),
    then `L_3` has a proper 7-coloring! -/
lemma checkColByMode_gives_col7 {l4 cands : List Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat} {compat : Nat → Nat}
    {modes badCols : List (List Nat)}
    (hmodes : checkModesOk l4 cands modes badCols = true)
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
    unfold checkModesOk at hmodes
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
    have hL4_idx : ∀ b ∈ L, b.card = 4 → ∃ j < 6, l4.getD j 0 = blkMask b := by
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

def checkOrbsG (chkMode : Nat → Nat → Nat → Nat → Nat → Bool) (compat : Nat → Nat)
    (al : Nat) : List (Nat × Nat × Cert) → Bool
  | [] => true
  | (r, om, ch) :: rest =>
    let bit := 1 <<< r
    if (al &&& bit) == 0 then false
    else
      checkCertG chkMode compat bit ((al - bit) &&& compat r) 6 ch &&
      checkOrbsG chkMode compat (al - (al &&& om)) rest

/-- Master root-orbit soundness theorem: works for EVERY class (#0..#27)! -/
lemma solve_class_of_orbs {l4 cands : List Nat}
    {v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 : Nat} {compat : Nat → Nat}
    {modes badCols auts : List (List Nat)}
    {m0 b0 b1 b2 : Nat} {orbs : List (Nat × Nat × Cert)}
    (hmodes : checkModesOk l4 cands modes badCols = true)
    (hvm : checkVmCompatOk cands v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 compat = true)
    (hcomp : checkCandsComplete l4 cands = true)
    (hauts : checkAutsOk l4 cands auts orbs = true)
    (hcands_nodup : cands.Nodup)
    (hroot_col : checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols m0
      (((1 <<< cands.length) - 1) - (((1 <<< cands.length) - 1) &&& foldOrbs orbs 0)) b0 b1 b2 = true)
    (horbs_ok : checkOrbsG (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols) compat
      ((1 <<< cands.length) - 1) orbs = true)
    {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4_eq : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) :
    ∃ g ∈ auts, ∃ hp : isPerm13 g = true, ∃ Pt,
      hasTargetOrbs Pt orbs = true ∧
      ∀ i < cands.length, Pt.testBit i =
        decide (∃ b ∈ (mapFam (permOfList g hp) L).filter (fun b => b.card = 3), blkMask b = cands.getD i 0) := by
  let all := (1 <<< cands.length) - 1
  have hall_bit : ∀ i, i < cands.length → all.testBit i = true := by
    intro i hi
    have : all = 2 ^ cands.length - 1 := by simp [all, shiftLeft_one_eq_two_pow]
    rw [this, Nat.testBit_two_pow_sub_one]; simp [hi]
  -- Index set S of L's 3-blocks in cands:
  let mkS : Finset Block13 → Finset Nat := fun F =>
    (Finset.range cands.length).filter fun i => ∃ b ∈ F.filter (fun b => b.card = 3), blkMask b = cands.getD i 0
  have hS_le7 : ∀ F : Finset Block13,
      (F.filter fun b => 3 ≤ b.card).card ≤ 13 → (F.filter fun b => b.card = 4).card = 6 →
      (∀ b ∈ F, b.card ≤ 4) → (mkS F).card ≤ 7 := by
    intro F hF13 hF4 hFb4
    have hF3_le7 : (F.filter fun b => b.card = 3).card ≤ 7 := by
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
  -- Check if mkS L misses foldOrbs orbs 0: if so, hroot_col gives 7-coloring -> contradiction!
  by_cases hhit : ∃ p ∈ orbs, ∃ u ∈ mkS L, p.2.1.testBit u = true
  · -- Walk `orbs` to find the FIRST (r, om, ch) hit by mkS L!
    unfold checkAutsOk at hauts
    simp only [Bool.and_eq_true, List.all_eq_true] at hauts
    obtain ⟨hauts_perm, horbs_aut⟩ := hauts
    have hwalk : ∀ (al : Nat) (os : List (Nat × Nat × Cert)),
        (∀ p ∈ os, p ∈ orbs) →
        checkOrbsG (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols) compat al os = true →
        (∀ u ∈ mkS L, al.testBit u = true) →
        (∀ g ∈ auts, ∀ hp : isPerm13 g = true, ∀ u ∈ mkS (mapFam (permOfList g hp) L), al.testBit u = true) →
        (∃ p ∈ os, ∃ u ∈ mkS L, p.2.1.testBit u = true) →
        ∃ g ∈ auts, ∃ hp : isPerm13 g = true, ∃ Pt,
          hasTargetOrbs Pt os = true ∧
          ∀ i < cands.length, Pt.testBit i =
            decide (∃ b ∈ (mapFam (permOfList g hp) L).filter (fun b => b.card = 3), blkMask b = cands.getD i 0) := by
      intro al os
      induction os generalizing al with
      | nil => intro _ _ _ _ ⟨p, hp, _⟩; simp at hp
      | cons p rest ih =>
        rcases p with ⟨r, om, ch⟩
        intro hos_sub hgo hSal hGal hhit_os
        unfold checkOrbsG at hgo; dsimp only at hgo
        have hal_r : (al &&& (1 <<< r)) ≠ 0 := by
          intro h0; rw [if_pos (beq_iff_eq.mpr h0)] at hgo; simp at hgo
        rw [if_neg (by simp [hal_r])] at hgo
        simp only [Bool.and_eq_true] at hgo
        obtain ⟨hch_ok, hrest_ok⟩ := hgo
        have hpo := horbs_aut (r, om, ch) (hos_sub _ (List.mem_cons_self ..))
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hpo
        obtain ⟨⟨⟨hr_lt, hom_lt⟩, hom_orb⟩, hom_inv⟩ := hpo
        by_cases hhit_here : ∃ u ∈ mkS L, om.testBit u = true
        · obtain ⟨u, huS, huom⟩ := hhit_here
          have hu_lt := Finset.mem_range.mp (mem_filter.mp huS).1
          obtain ⟨g, hg_in, hgu_eq'⟩ := checkOrbHits_spec auts (cands.getD r 0) om cands 0 hom_orb u hu_lt (by simpa using huom)
          have hgu_eq : permApplyMask g (cands.getD u 0) = cands.getD r 0 := by
            rw [list_getD_eq_getElem hu_lt]; exact hgu_eq'
          have hg_spec := hauts_perm g hg_in
          simp only [List.contains_iff_mem] at hg_spec
          obtain ⟨⟨hgp, hgl4⟩, _⟩ := hg_spec
          let σ := permOfList g hgp
          let L' := mapFam σ L
          -- L' has exact same L4, linearity, b.card <= 4, no7, |L3'| <= 13, and r ∈ mkS L'!
          have hL'4_eq : ∀ m, (∃ b ∈ L'.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4 := by
            intro m
            have hsub4 : ((L'.filter fun b => b.card = 4).image blkMask) ⊆ l4.toFinset := by
              intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
              obtain ⟨hbL', hbc4⟩ := mem_filter.mp hb
              obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL'
              rw [blkMask_mapBlk_permOfList]
              exact List.mem_toFinset.mpr (hgl4 _ ((hL4_eq _).mp ⟨a, mem_filter.mpr ⟨ha, by simpa [mapBlk_card] using hbc4⟩, rfl⟩))
            have hl4_card : l4.toFinset.card ≤ 6 := by
              have hl4l : l4.length = 6 := by
                unfold checkModesOk at hmodes; simp only [Bool.and_eq_true, beq_iff_eq] at hmodes; exact hmodes.1.1
              have := List.toFinset_card_le l4; omega
            have hcard_img : ((L'.filter fun b => b.card = 4).image blkMask).card = 6 := by
              rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h)]
              dsimp only [L']
              rw [mapFam_filter_card σ L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ), hn4]
            have heq := Finset.eq_of_subset_of_card_le hsub4 (by omega)
            constructor
            · rintro ⟨b, hb, rfl⟩; exact List.mem_toFinset.mp (heq ▸ mem_image.mpr ⟨b, hb, rfl⟩)
            · intro hm; exact mem_image.mp (heq.symm ▸ List.mem_toFinset.mpr hm)
          have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
            intro a ha b hb hne
            obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
            rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
          have hL'_b4 : ∀ b ∈ L', b.card ≤ 4 := by
            intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [mapBlk_card]; exact hb4 x hx
          have hL'_13 : (L'.filter fun b => 3 ≤ b.card).card ≤ 13 := by
            dsimp only [L']; rw [mapFam_filter_card σ L (3 ≤ ·), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hL3_le13
          have hL'_n4 : (L'.filter fun b => b.card = 4).card = 6 := by
            dsimp only [L']; rw [mapFam_filter_card σ L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hn4
          have hL'_no7 := mapFam_no7 σ hno7
          have hr_in_S' : r ∈ mkS L' := by
            refine mem_filter.mpr ⟨Finset.mem_range.mpr hr_lt, ?_⟩
            obtain ⟨b, hb3, hbm⟩ := (mem_filter.mp huS).2
            refine ⟨mapBlk σ b, mem_filter.mpr ⟨mem_image.mpr ⟨b, (mem_filter.mp hb3).1, rfl⟩,
              by rw [mapBlk_card]; exact (mem_filter.mp hb3).2⟩, ?_⟩
            rw [blkMask_mapBlk_permOfList, hbm]; exact hgu_eq
          have hS'_compat : ∀ a ∈ mkS L', ∀ b ∈ mkS L', a ≠ b → (compat a).testBit b = true := by
            intro a ha b hb hab
            have hal := Finset.mem_range.mp (mem_filter.mp ha).1
            have hbl := Finset.mem_range.mp (mem_filter.mp hb).1
            obtain ⟨ba, hba3, hbam⟩ := (mem_filter.mp ha).2
            obtain ⟨bb, hbb3, hbbm⟩ := (mem_filter.mp hb).2
            have hne_b : ba ≠ bb := fun h => hab (by
              have heq_c : cands.getD a 0 = cands.getD b 0 := hbam.symm.trans (h ▸ hbbm)
              rw [list_getD_eq_getElem hal, list_getD_eq_getElem hbl] at heq_c
              exact (List.Nodup.getElem_inj_iff hcands_nodup).mp heq_c)
            have hlin_b := (blkMask_inter_card_le_one_iff ba bb).mpr (hL'_lin ba (mem_filter.mp hba3).1 bb (mem_filter.mp hbb3).1 hne_b)
            have hvm2 := (Bool.and_eq_true _ _).mp hvm
            have hcomp_ok := List.all_eq_true.mp hvm2.2 a (List.mem_range.mpr hal)
            have hcomp_ok2 := List.all_eq_true.mp hcomp_ok b (List.mem_range.mpr hbl)
            rw [if_neg (by simp [hab]), if_pos (by rw [← hbam, ← hbbm]; exact beq_iff_eq.mpr hlin_b)] at hcomp_ok2
            exact hcomp_ok2
          have hS'_uncol : ∀ m U b0 b1 b2,
              checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols m U b0 b1 b2 = true →
              (∀ i ∈ mkS L', U.testBit i = true) → False := by
            intro m U b0 b1 b2 hchk hU
            apply hL'_no7
            refine checkColByMode_gives_col7 hmodes hvm hcomp hL'_lin hL'_b4 hL'4_eq hchk ?_
            intro b hbL' hbc3 i hil hic
            exact hU i (mem_filter.mpr ⟨Finset.mem_range.mpr hil, ⟨b, mem_filter.mpr ⟨hbL', hbc3⟩, hic.symm⟩⟩)
          have hal_r_bit : al.testBit r = true := hGal g hg_in hgp r hr_in_S'
          have hal'_bit : ∀ k, (al - (1 <<< r)).testBit k = (al.testBit k && decide (k ≠ r)) := by
            intro k
            have heq_and : al &&& (1 <<< r) = 1 <<< r := by
              apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
              by_cases hrj : r = j
              · subst hrj; simp [hal_r_bit]
              · simp [hrj]
            rw [← heq_and, sub_and_testBit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
            by_cases hkr : k = r
            · subst hkr; simp
            · simp [hkr, Ne.symm hkr]
          have hPsub : ∀ x, (1 <<< r).testBit x = true → x ∈ mkS L' := by
            intro x hx; rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at hx
            have : r = x := by simpa using hx
            exact this ▸ hr_in_S'
          have hSub : ∀ x ∈ mkS L', (1 <<< r).testBit x = true ∨ ((al - (1 <<< r)) &&& compat r).testBit x = true := by
            intro x hx
            by_cases hxr : x = r
            · left; subst hxr; rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]; simp
            · right; rw [Nat.testBit_and, hal'_bit, hGal g hg_in hgp x hx, hS'_compat r hr_in_S' x hx (Ne.symm hxr)]
              simp [hxr]
          have hdisj : ((1 <<< r) &&& ((al - (1 <<< r)) &&& compat r)) = 0 := by
            rw [nat_eq_zero_iff_testBit]; intro k
            rw [Nat.testBit_and, Nat.testBit_and, hal'_bit, shiftLeft_one_eq_two_pow, Nat.testBit_two_pow]
            by_cases hkr : k = r
            · subst hkr; simp
            · simp [Ne.symm hkr]
          have hrem6 : ((mkS L').filter fun x => !(1 <<< r).testBit x).card ≤ 6 := by
            have hle7 := hS_le7 L' hL'_13 hL'_n4 hL'_b4
            have hsub_e : ((mkS L').filter fun x => !(1 <<< r).testBit x) ⊆ (mkS L').erase r := by
              intro x hx
              refine mem_erase.mpr ⟨?_, (mem_filter.mp hx).1⟩
              intro hxr; subst hxr
              have := (mem_filter.mp hx).2
              rw [shiftLeft_one_eq_two_pow, Nat.testBit_two_pow] at this; simp at this
            have hle := Finset.card_le_card hsub_e
            rw [Finset.card_erase_of_mem hr_in_S'] at hle; omega
          obtain ⟨Pt, hPt_t, hPt_S'⟩ :=
            checkCertG_refutes (checkColByMode v0 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 badCols)
              compat (mkS L') hS'_compat hS'_uncol (1 <<< r) ((al - (1 <<< r)) &&& compat r) 6 ch
              hch_ok hPsub hSub hdisj hrem6
          refine ⟨g, hg_in, hgp, Pt, by simp [hasTargetOrbs, hPt_t], fun i hil => ?_⟩
          rw [hPt_S' i]; simp [mkS, L', σ, hil]
        · -- mkS L misses om! Since om is auts-invariant, mkS (mapFam g L) ALSO misses om for ALL g ∈ auts!
          have hhit_rest : ∃ q ∈ rest, ∃ u ∈ mkS L, q.2.1.testBit u = true := by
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
          have hGal' : ∀ g ∈ auts, ∀ hp : isPerm13 g = true, ∀ w ∈ mkS (mapFam (permOfList g hp) L),
              (al - (al &&& om)).testBit w = true := by
            intro g hg hp w hw
            rw [sub_and_testBit, hGal g hg hp w hw]
            have hnot : om.testBit w = false := by
              cases h : om.testBit w
              · rfl
              · exfalso; apply hhit_here
                obtain ⟨b', hb'3, hbm'⟩ := (mem_filter.mp hw).2
                obtain ⟨a, haL, rfl⟩ := mem_image.mp (mem_filter.mp hb'3).1
                have ha3 : a.card = 3 := by simpa [mapBlk_card] using (mem_filter.mp hb'3).2
                obtain ⟨u, hul, hum⟩ := cands_mem_of_complete hcomp hlin hL4_eq haL ha3
                have huS : u ∈ mkS L := mem_filter.mpr ⟨Finset.mem_range.mpr hul, ⟨a, mem_filter.mpr ⟨haL, ha3⟩, hum.symm⟩⟩
                have hg_spec := hauts_perm g hg
                simp only [List.any_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hg_spec
                obtain ⟨⟨_, _⟩, ⟨g', hg'_in, hg'inv⟩⟩ := hg_spec
                have hg'_p : isPerm13 g' = true := (hauts_perm g' hg'_in).1.1
                -- Show permApplyMask g' (cands.getD w 0) = cands.getD u 0!
                have hinv_perm : permOfList g' hg'_p * permOfList g hp = 1 := by
                  ext v
                  simp only [Equiv.Perm.mul_apply, Equiv.Perm.one_apply, permOfList_apply]
                  exact hg'inv v.1 v.2
                have hmap_back : mapBlk (permOfList g' hg'_p) (mapBlk (permOfList g hp) a) = a := by
                  ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply]
                  constructor
                  · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩
                    have := Equiv.Perm.ext_iff.mp hinv_perm x
                    simpa using this ▸ hx
                  · intro hv
                    refine ⟨permOfList g hp v, ⟨v, hv, rfl⟩, ?_⟩
                    exact Equiv.Perm.ext_iff.mp hinv_perm v
                have hgw_eq : permApplyMask g' (cands.getD w 0) = cands.getD u 0 := by
                  rw [← hbm', ← blkMask_mapBlk_permOfList g' hg'_p, hmap_back, hum]
                have hw_lt := Finset.mem_range.mp (mem_filter.mp hw).1
                have hinv_om := hom_inv g' hg'_in
                have hgw_eq' : permApplyMask g' cands[w] = cands[u] := by
                  rw [← list_getD_eq_getElem hw_lt, ← list_getD_eq_getElem hul]; exact hgw_eq
                exact ⟨u, huS, checkOrbInv_spec g' om cands cands 0 hinv_om w hw_lt (by simpa using h) u hul hgw_eq'⟩
            simp [hnot]
          obtain ⟨g, hg, hp, Pt, hPt_t, hPt_eq⟩ :=
            ih (al - (al &&& om)) (fun q hq => hos_sub q (List.mem_cons_of_mem _ hq)) hrest_ok hSal' hGal' hhit_rest
          exact ⟨g, hg, hp, Pt, by simp [hasTargetOrbs, hPt_t], hPt_eq⟩
    exact hwalk all orbs (fun _ h => h) horbs_ok
      (fun u hu => hall_bit u (Finset.mem_range.mp (mem_filter.mp hu).1))
      (fun g _ hp u hu => hall_bit u (Finset.mem_range.mp (mem_filter.mp hu).1)) hhit
  · -- mkS L misses foldOrbs orbs 0 -> hroot_col gives 7-coloring -> contradicts hno7!
    exfalso; apply hno7
    refine checkColByMode_gives_col7 hmodes hvm hcomp hlin hb4 hL4_eq hroot_col ?_
    intro b hbL hb3 i hil hic
    rw [sub_and_testBit, hall_bit i hil, foldOrbs_testBit]
    have hnot : ¬ ∃ p ∈ orbs, p.2.1.testBit i = true := by
      rintro ⟨p, hp, hpi⟩
      exact hhit ⟨p, hp, i, mem_filter.mpr ⟨Finset.mem_range.mpr hil, ⟨b, mem_filter.mpr ⟨hbL, hb3⟩, hic.symm⟩⟩, hpi⟩
    simp [hnot]

def noTargets : Cert → Bool
  | .c _ _ _ _ => true
  | .s _ _ _ _ ch => noTargetsCh ch
  | .u _ => false
where
  noTargetsCh : List (Nat × Cert) → Bool
    | [] => true
    | (_, sub) :: rest => noTargets sub && noTargetsCh rest

lemma noTargets_imp_false : ∀ (c : Cert), noTargets c = true → ∀ Pt, hasTarget Pt c = false
  | .c _ _ _ _, _, _ => rfl
  | .u _, h, _ => by simp [noTargets] at h
  | .s _ _ _ _ ch, h, Pt => by
    simp only [noTargets] at h
    exact noTargetsCh_imp_false ch h Pt
where
  noTargetsCh_imp_false : ∀ (ch : List (Nat × Cert)), noTargets.noTargetsCh ch = true → ∀ Pt, hasTargetCh Pt ch = false
    | [], _, _ => rfl
    | (_, sub) :: rest, h, Pt => by
      simp only [noTargets.noTargetsCh, Bool.and_eq_true] at h
      simp only [hasTargetCh, noTargets_imp_false sub h.1 Pt, noTargetsCh_imp_false rest h.2 Pt, Bool.false_or]

def noTargetsOrbs : List (Nat × Nat × Cert) → Bool
  | [] => true
  | (_, _, ch) :: rest => noTargets ch && noTargetsOrbs rest

lemma noTargetsOrbs_imp_false {orbs : List (Nat × Nat × Cert)} (h : noTargetsOrbs orbs = true) (Pt : Nat) :
    hasTargetOrbs Pt orbs = false := by
  induction orbs with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨r, om, ch⟩
    simp only [noTargetsOrbs, Bool.and_eq_true] at h
    simp only [hasTargetOrbs, noTargets_imp_false ch h.1 Pt, ih h.2, Bool.false_or]

def onlyTarget (tgt : Nat) : Cert → Bool
  | .c _ _ _ _ => true
  | .s _ _ _ _ ch => onlyTargetCh tgt ch
  | .u q => q == tgt
where
  onlyTargetCh (tgt : Nat) : List (Nat × Cert) → Bool
    | [] => true
    | (_, sub) :: rest => onlyTarget tgt sub && onlyTargetCh tgt rest

lemma onlyTarget_imp {tgt : Nat} : ∀ (c : Cert), onlyTarget tgt c = true → ∀ {Pt}, hasTarget Pt c = true → Pt = tgt
  | .c _ _ _ _, _, _, ht => by simp [hasTarget] at ht
  | .u q, h, Pt, ht => by
    simp only [onlyTarget, beq_iff_eq] at h
    simp only [hasTarget, beq_iff_eq] at ht
    exact ht.symm.trans h
  | .s _ _ _ _ ch, h, Pt, ht => by
    simp only [onlyTarget] at h
    exact onlyTargetCh_imp ch h ht
where
  onlyTargetCh_imp {tgt : Nat} : ∀ (ch : List (Nat × Cert)), onlyTarget.onlyTargetCh tgt ch = true →
      ∀ {Pt}, hasTargetCh Pt ch = true → Pt = tgt
    | [], _, _, ht => by simp [hasTargetCh] at ht
    | (_, sub) :: rest, h, Pt, ht => by
      simp only [onlyTarget.onlyTargetCh, Bool.and_eq_true] at h
      simp only [hasTargetCh, Bool.or_eq_true] at ht
      rcases ht with h1 | h2
      · exact onlyTarget_imp sub h.1 h1
      · exact onlyTargetCh_imp rest h.2 h2

def onlyTargetOrbs (tgt : Nat) : List (Nat × Nat × Cert) → Bool
  | [] => true
  | (_, _, ch) :: rest => onlyTarget tgt ch && onlyTargetOrbs tgt rest

lemma onlyTargetOrbs_imp {tgt : Nat} {orbs : List (Nat × Nat × Cert)} (h : onlyTargetOrbs tgt orbs = true)
    {Pt : Nat} (ht : hasTargetOrbs Pt orbs = true) : Pt = tgt := by
  induction orbs with
  | nil => simp [hasTargetOrbs] at ht
  | cons p rest ih =>
    rcases p with ⟨r, om, ch⟩
    simp only [onlyTargetOrbs, Bool.and_eq_true] at h
    simp only [hasTargetOrbs, Bool.or_eq_true] at ht
    rcases ht with h1 | h2
    · exact onlyTarget_imp ch h.1 h1
    · exact ih h.2 h2

/-- Any linear family on 13 vertices with 6 four-blocks has `|W_0| <= 2`! -/
lemma w0_le_two_of_n4_eq_6 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6) :
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card ≤ 2 := by
  let L4 := L.filter fun b => b.card = 4
  let W0 := Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0
  let S := Finset.univ \ W0
  have hS_card : S.card + W0.card = 13 := by
    have h1 := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ W0)
    rw [Finset.card_univ, Fintype.card_fin] at h1; exact h1
  change W0.card ≤ 2
  by_contra hgt
  have hSle10 : S.card ≤ 10 := by omega
  have hsubS : ∀ b ∈ L4, b ⊆ S := by
    intro b hb v hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun hw => ?_⟩
    have h0 := (mem_filter.mp hw).2
    have hmem : b ∈ L.filter fun b => b.card = 4 ∧ v ∈ b :=
      mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2, hv⟩
    have hpos := Finset.card_pos.mpr ⟨b, hmem⟩
    omega
  have hdeg_le2 : ∀ v ∈ S, (L4.filter fun b => v ∈ b).card ≤ 2 := by
    intro v _
    by_contra hge3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq (show 3 ≤ (L4.filter fun b => v ∈ b).card by omega)
    obtain ⟨A0, A1, A2, h01, h02, h12, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have hA0 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_self _ _))
    have hA1 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_of_mem (mem_insert_self _ _)))
    have hA2 := mem_filter.mp (hTsub (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))))
    let R0 := A0.erase v; let R1 := A1.erase v; let R2 := A2.erase v
    have hc0 : R0.card = 3 := by rw [Finset.card_erase_of_mem hA0.2, (mem_filter.mp hA0.1).2]
    have hc1 : R1.card = 3 := by rw [Finset.card_erase_of_mem hA1.2, (mem_filter.mp hA1.1).2]
    have hc2 : R2.card = 3 := by rw [Finset.card_erase_of_mem hA2.2, (mem_filter.mp hA2.1).2]
    have hdisj_er : ∀ {X Y : Block13}, X ∈ L4 → Y ∈ L4 → X ≠ Y → v ∈ X → v ∈ Y → Disjoint (X.erase v) (Y.erase v) := by
      intro X Y hX hY hne hvX hvY
      refine Finset.disjoint_left.mpr fun w hwX hwY => ?_
      have hle := hlin X (mem_filter.mp hX).1 Y (mem_filter.mp hY).1 hne
      have hsub2 : ({v, w} : Block13) ⊆ X ∩ Y := by
        intro z hz; rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨hvX, hvY⟩
        · rw [mem_singleton.mp hz']; exact mem_inter.mpr ⟨(mem_erase.mp hwX).2, (mem_erase.mp hwY).2⟩
      have h2 := Finset.card_le_card hsub2
      rw [Finset.card_pair (mem_erase.mp hwX).1.symm] at h2; omega
    have hD01 := hdisj_er hA0.1 hA1.1 h01 hA0.2 hA1.2
    have hD02 := hdisj_er hA0.1 hA2.1 h02 hA0.2 hA2.2
    have hD12 := hdisj_er hA1.1 hA2.1 h12 hA1.2 hA2.2
    let U := insert v (R0 ∪ R1 ∪ R2)
    have hUsubS : U ⊆ S := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw'
      · exact hsubS A0 hA0.1 hA0.2
      · simp only [mem_union] at hw'
        rcases hw' with (h | h) | h
        · exact hsubS A0 hA0.1 (mem_erase.mp h).2
        · exact hsubS A1 hA1.1 (mem_erase.mp h).2
        · exact hsubS A2 hA2.1 (mem_erase.mp h).2
    have hUcard : U.card = 10 := by
      have hv_not : v ∉ R0 ∪ R1 ∪ R2 := by simp [R0, R1, R2]
      rw [Finset.card_insert_of_notMem hv_not,
          Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hD02, hD12⟩),
          Finset.card_union_of_disjoint hD01, hc0, hc1, hc2]
    have hUS : U = S := Finset.eq_of_subset_of_card_le hUsubS (by omega)
    have hrem : (L4 \ T).card = 3 := by
      rw [Finset.card_sdiff_of_subset (fun x hx => (mem_filter.mp (hTsub hx)).1), hn4, hTcard]
    obtain ⟨B, hB⟩ := Finset.card_pos.mp (by omega : 0 < (L4 \ T).card)
    have hB4 := (mem_sdiff.mp hB).1
    have hBnotT := (mem_sdiff.mp hB).2
    have hB_ne0 : B ≠ A0 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_self _ _)
    have hB_ne1 : B ≠ A1 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_of_mem (mem_insert_self _ _))
    have hB_ne2 : B ≠ A2 := fun h => hBnotT (h ▸ hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have hBsubU : B ⊆ U := hUS ▸ hsubS B hB4
    by_cases hvB : v ∈ B
    · have hBe3 : (B.erase v).card = 3 := by rw [Finset.card_erase_of_mem hvB, (mem_filter.mp hB4).2]
      obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (B.erase v).card)
      have hwU := hBsubU (mem_erase.mp hw).2
      rcases mem_insert.mp hwU with hEq | hw'
      · exact (mem_erase.mp hw).1 hEq
      · simp only [mem_union] at hw'
        rcases hw' with (h | h) | h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA0.1 hB_ne0 hvB hA0.2) hw h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA1.1 hB_ne1 hvB hA1.2) hw h
        · exact Finset.disjoint_left.mp (hdisj_er hB4 hA2.1 hB_ne2 hvB hA2.2) hw h
    · have hBsubR : B ⊆ (B ∩ R0) ∪ (B ∩ R1) ∪ (B ∩ R2) := by
        intro w hw
        have hwU := hBsubU hw
        rcases mem_insert.mp hwU with rfl | hw'
        · exact absurd hw hvB
        · simp only [mem_union] at hw' ⊢
          rcases hw' with (h | h) | h
          · exact Or.inl (Or.inl (mem_inter.mpr ⟨hw, h⟩))
          · exact Or.inl (Or.inr (mem_inter.mpr ⟨hw, h⟩))
          · exact Or.inr (mem_inter.mpr ⟨hw, h⟩)
      have h0 : (B ∩ R0).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A0)))
        (hlin B (mem_filter.mp hB4).1 A0 (mem_filter.mp hA0.1).1 hB_ne0)
      have h1 : (B ∩ R1).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A1)))
        (hlin B (mem_filter.mp hB4).1 A1 (mem_filter.mp hA1.1).1 hB_ne1)
      have h2 : (B ∩ R2).card ≤ 1 := le_trans (Finset.card_le_card (Finset.inter_subset_inter_left (Finset.erase_subset v A2)))
        (hlin B (mem_filter.mp hB4).1 A2 (mem_filter.mp hA2.1).1 hB_ne2)
      have hBcard := Finset.card_le_card hBsubR
      have hu1 := Finset.card_union_le ((B ∩ R0) ∪ (B ∩ R1)) (B ∩ R2)
      have hu2 := Finset.card_union_le (B ∩ R0) (B ∩ R1)
      have hBc4 := (mem_filter.mp hB4).2
      omega
  have hsum : ∑ b ∈ L4, b.card = ∑ v ∈ S, (L4.filter fun b => v ∈ b).card := by
    have h1 : ∑ b ∈ L4, b.card = ∑ b ∈ L4, ∑ v ∈ S, if v ∈ b then 1 else 0 := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [← Finset.card_filter]
      congr 1; ext v; simp only [mem_filter]
      exact ⟨fun h => ⟨hsubS b hb h, h⟩, fun h => h.2⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.card_filter]
  have hLHS : ∑ b ∈ L4, b.card = 24 := by
    calc ∑ b ∈ L4, b.card = ∑ _b ∈ L4, 4 := Finset.sum_congr rfl fun b hb => (mem_filter.mp hb).2
      _ = L4.card * 4 := by simp
      _ = 24 := by rw [hn4]
  have hRHS : ∑ v ∈ S, (L4.filter fun b => v ∈ b).card ≤ 20 := by
    calc ∑ v ∈ S, (L4.filter fun b => v ∈ b).card
        ≤ ∑ _v ∈ S, 2 := Finset.sum_le_sum hdeg_le2
      _ = S.card * 2 := by simp
      _ ≤ 20 := by omega
  omega

end E19RootBridge

-- ========== nk6_tables.lean ==========
namespace E19NonK6
open Finset E19CertV2 E19K6Bridge

def nk6RemMasks : List Nat := [0xc21,0x1421,0x1821,0xc41,0x1441,0x1841,0xc81,0x1481,0x1881,0x1c01,0xc12,0x1412,0x1812,0x522,0x922,0x1122,0x622,0xa22,0x1222,0xc22,0x1422,0x1822,0x542,0x942,0x1142,0x642,0xa42,0x1242,0xc42,0x1442,0x1842,0x582,0x982,0x1182,0x682,0xa82,0x1282,0xc82,0x1482,0x1882,0xd02,0x1502,0x1902,0xe02,0x1602,0x1a02,0x1c02,0xc14,0x1414,0x1814,0x524,0x924,0x1124,0x624,0xa24,0x1224,0xc24,0x1424,0x1824,0x544,0x944,0x1144,0x644,0xa44,0x1244,0xc44,0x1444,0x1844,0x584,0x984,0x1184,0x684,0xa84,0x1284,0xc84,0x1484,0x1884,0xd04,0x1504,0x1904,0xe04,0x1604,0x1a04,0x1c04,0xc18,0x1418,0x1818,0x528,0x928,0x1128,0x628,0xa28,0x1228,0xc28,0x1428,0x1828,0x548,0x948,0x1148,0x648,0xa48,0x1248,0xc48,0x1448,0x1848,0x588,0x988,0x1188,0x688,0xa88,0x1288,0xc88,0x1488,0x1888,0xd08,0x1508,0x1908,0xe08,0x1608,0x1a08,0x1c08,0x1c10,0xd20,0x1520,0x1920,0xe20,0x1620,0x1a20,0x1c20,0xd40,0x1540,0x1940,0xe40,0x1640,0x1a40,0x1c40,0xd80,0x1580,0x1980,0xe80,0x1680,0x1a80,0x1c80]
def nk6B3Reps : List Nat := [0xc21,0x1c01,0x522,0xc22,0xd02,0x1c02]
def nk6B4Reps : List (Nat × Nat) := [(0,0x1412),(0,0x1122),(0,0x542),(0,0x1142),(0,0x1442),(0,0x1502),(0,0x1540),(1,0x522),(2,0xa42),(2,0x1842),(2,0x1a02),(2,0x944),(2,0x644),(2,0xa44),(2,0xc44),(2,0x1844),(2,0x1904),(2,0xe04),(2,0x1a04),(2,0x1c04),(3,0x1444),(3,0x1504),(4,0x1604),(4,0x1620)]

def nk6TargetMasks (cid : Nat) : List Nat := match cid with
  | 0 => [0xf,0xf0,0x701,0x1812,0x924,0x1248]
  | 1 => [0xf,0xf0,0x701,0x1902,0xa14,0x1428]
  | 2 => [0xf,0xf0,0x701,0x1811,0x922,0x1244]
  | 3 => [0xf,0xf0,0x701,0x1812,0x924,0x1244]
  | 4 => [0xf,0xf0,0x701,0x1812,0x924,0x1228]
  | 5 => [0xf,0xf0,0x701,0x1902,0xa14,0x1424]
  | 6 => [0xf,0xf0,0x701,0x1902,0xa14,0x1418]
  | 7 => [0xf,0xf0,0x701,0x912,0x1214,0xc28]
  | 8 => [0xf,0xf0,0x311,0xc21,0x1142,0x1484]
  | 9 => [0xf,0xf0,0x701,0x1811,0x922,0x1242]
  | 10 => [0xf,0xf0,0x701,0x1811,0x922,0x1224]
  | 11 => [0xf,0xf0,0x701,0x1811,0x922,0xa44]
  | 12 => [0xf,0xf0,0x701,0x912,0x1222,0x1414]
  | 13 => [0xf,0xf0,0x311,0xc21,0x1412,0x944]
  | 14 => [0xf,0xf0,0x311,0xc21,0x1412,0x1844]
  | 15 => [0xf,0xf0,0x311,0xc21,0x1142,0x644]
  | 16 => [0xf,0xf0,0x311,0x522,0x944,0x1188]
  | 17 => [0xf,0xf0,0x311,0xc21,0x1412,0x942]
  | 18 => [0xf,0xf0,0x311,0xc21,0x1412,0x544]
  | 21 => [0xf,0xf0,0x311,0xc22,0x544,0xa88]
  | 22 => [0xf,0xf0,0x701,0x912,0xa24,0xc48]
  | 23 => [0xf,0xf0,0x311,0xc21,0x542,0xa84]
  | 24 => [0xf,0xf0,0x311,0xc21,0x542,0xa82]
  | 25 => [0xf,0xf0,0x311,0xc21,0x542,0xa44]
  | 26 => [0xf,0xf0,0x311,0xc21,0x542,0x984]
  | 28 => [0xf,0xf0,0x311,0xc21,0x542,0x1284]
  | 29 => [0xf,0xf0,0x311,0xc21,0x542,0x1904]
  | 30 => [0xf,0xf0,0x311,0x522,0x1844,0xe08]
  | _ => []

def nk6ValidCids : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,21,22,23,24,25,26,28,29,30]
def nk6W1Cids : List Nat := [21,22,23,24,25,26]
def nk6W0Cids : List Nat := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,28,29,30]

def nk6B3Table : List (Nat × Nat × List Nat) := [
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

def nk6B3Idx (m : Nat) : Nat :=
  match pop13 (m &&& 0x0011), pop13 (m &&& 0x0300), pop13 (m &&& 0x1c00) with
  | 1, 0, 2 => 0
  | 1, 0, 3 => 1
  | 0, 1, 1 => 2
  | 0, 0, 2 => 3
  | 0, 1, 2 => 4
  | 0, 0, 3 => 5
  | _, _, _ => 99

def nk6B4Table : List (Nat × Nat × Nat × List Nat) := [
  (0,0x542,2,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x544,2,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x548,2,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x582,2,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (0,0x584,2,[0,2,1,3,4,5,7,6,8,9,10,11,12]),
  (0,0x588,2,[0,2,3,1,4,5,7,6,8,9,10,11,12]),
  (0,0x642,2,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0,0x644,2,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0,0x648,2,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0,0x682,2,[0,1,2,3,4,5,7,6,9,8,10,11,12]),
  (0,0x684,2,[0,2,1,3,4,5,7,6,9,8,10,11,12]),
  (0,0x688,2,[0,2,3,1,4,5,7,6,9,8,10,11,12]),
  (0,0x942,2,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0,0x944,2,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0,0x948,2,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (0,0x982,2,[0,1,2,3,4,5,7,6,8,9,11,10,12]),
  (0,0x984,2,[0,2,1,3,4,5,7,6,8,9,11,10,12]),
  (0,0x988,2,[0,2,3,1,4,5,7,6,8,9,11,10,12]),
  (0,0xa42,2,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (0,0xa44,2,[0,2,1,3,4,5,6,7,9,8,11,10,12]),
  (0,0xa48,2,[0,2,3,1,4,5,6,7,9,8,11,10,12]),
  (0,0xa82,2,[0,1,2,3,4,5,7,6,9,8,11,10,12]),
  (0,0xa84,2,[0,2,1,3,4,5,7,6,9,8,11,10,12]),
  (0,0xa88,2,[0,2,3,1,4,5,7,6,9,8,11,10,12]),
  (0,0x1122,1,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1124,1,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1128,1,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x1142,3,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1144,3,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1148,3,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x1182,3,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (0,0x1184,3,[0,2,1,3,4,5,7,6,8,9,10,11,12]),
  (0,0x1188,3,[0,2,3,1,4,5,7,6,8,9,10,11,12]),
  (0,0x1222,1,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1224,1,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1228,1,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0,0x1242,3,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1244,3,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1248,3,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0,0x1282,3,[0,1,2,3,4,5,7,6,9,8,10,11,12]),
  (0,0x1284,3,[0,2,1,3,4,5,7,6,9,8,10,11,12]),
  (0,0x1288,3,[0,2,3,1,4,5,7,6,9,8,10,11,12]),
  (0,0x1412,0,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1414,0,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1418,0,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x1442,4,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1444,4,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1448,4,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x1482,4,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (0,0x1484,4,[0,2,1,3,4,5,7,6,8,9,10,11,12]),
  (0,0x1488,4,[0,2,3,1,4,5,7,6,8,9,10,11,12]),
  (0,0x1502,5,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1504,5,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1508,5,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (0,0x1540,6,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (0,0x1580,6,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (0,0x1602,5,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1604,5,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1608,5,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (0,0x1640,6,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (0,0x1680,6,[0,1,2,3,4,5,7,6,9,8,10,11,12]),
  (0,0x1812,0,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1814,0,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1818,0,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (0,0x1842,4,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1844,4,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1848,4,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (0,0x1882,4,[0,1,2,3,4,5,7,6,8,9,11,10,12]),
  (0,0x1884,4,[0,2,1,3,4,5,7,6,8,9,11,10,12]),
  (0,0x1888,4,[0,2,3,1,4,5,7,6,8,9,11,10,12]),
  (0,0x1902,5,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1904,5,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1908,5,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (0,0x1940,6,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (0,0x1980,6,[0,1,2,3,4,5,7,6,8,9,11,10,12]),
  (0,0x1a02,5,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (0,0x1a04,5,[0,2,1,3,4,5,6,7,9,8,11,10,12]),
  (0,0x1a08,5,[0,2,3,1,4,5,6,7,9,8,11,10,12]),
  (0,0x1a40,6,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (0,0x1a80,6,[0,1,2,3,4,5,7,6,9,8,11,10,12]),
  (1,0x522,7,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (1,0x524,7,[0,2,1,3,4,5,6,7,8,9,10,11,12]),
  (1,0x528,7,[0,2,3,1,4,5,6,7,8,9,10,11,12]),
  (1,0x542,7,[0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (1,0x544,7,[0,2,1,3,4,6,5,7,8,9,10,11,12]),
  (1,0x548,7,[0,2,3,1,4,6,5,7,8,9,10,11,12]),
  (1,0x582,7,[0,1,2,3,4,6,7,5,8,9,10,11,12]),
  (1,0x584,7,[0,2,1,3,4,6,7,5,8,9,10,11,12]),
  (1,0x588,7,[0,2,3,1,4,6,7,5,8,9,10,11,12]),
  (1,0x622,7,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (1,0x624,7,[0,2,1,3,4,5,6,7,9,8,10,11,12]),
  (1,0x628,7,[0,2,3,1,4,5,6,7,9,8,10,11,12]),
  (1,0x642,7,[0,1,2,3,4,6,5,7,9,8,10,11,12]),
  (1,0x644,7,[0,2,1,3,4,6,5,7,9,8,10,11,12]),
  (1,0x648,7,[0,2,3,1,4,6,5,7,9,8,10,11,12]),
  (1,0x682,7,[0,1,2,3,4,6,7,5,9,8,10,11,12]),
  (1,0x684,7,[0,2,1,3,4,6,7,5,9,8,10,11,12]),
  (1,0x688,7,[0,2,3,1,4,6,7,5,9,8,10,11,12]),
  (1,0x922,7,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (1,0x924,7,[0,2,1,3,4,5,6,7,8,9,11,10,12]),
  (1,0x928,7,[0,2,3,1,4,5,6,7,8,9,11,10,12]),
  (1,0x942,7,[0,1,2,3,4,6,5,7,8,9,11,10,12]),
  (1,0x944,7,[0,2,1,3,4,6,5,7,8,9,11,10,12]),
  (1,0x948,7,[0,2,3,1,4,6,5,7,8,9,11,10,12]),
  (1,0x982,7,[0,1,2,3,4,6,7,5,8,9,11,10,12]),
  (1,0x984,7,[0,2,1,3,4,6,7,5,8,9,11,10,12]),
  (1,0x988,7,[0,2,3,1,4,6,7,5,8,9,11,10,12]),
  (1,0xa22,7,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (1,0xa24,7,[0,2,1,3,4,5,6,7,9,8,11,10,12]),
  (1,0xa28,7,[0,2,3,1,4,5,6,7,9,8,11,10,12]),
  (1,0xa42,7,[0,1,2,3,4,6,5,7,9,8,11,10,12]),
  (1,0xa44,7,[0,2,1,3,4,6,5,7,9,8,11,10,12]),
  (1,0xa48,7,[0,2,3,1,4,6,5,7,9,8,11,10,12]),
  (1,0xa82,7,[0,1,2,3,4,6,7,5,9,8,11,10,12]),
  (1,0xa84,7,[0,2,1,3,4,6,7,5,9,8,11,10,12]),
  (1,0xa88,7,[0,2,3,1,4,6,7,5,9,8,11,10,12]),
  (1,0x1122,7,[0,1,2,3,4,5,6,7,8,9,11,12,10]),
  (1,0x1124,7,[0,2,1,3,4,5,6,7,8,9,11,12,10]),
  (1,0x1128,7,[0,2,3,1,4,5,6,7,8,9,11,12,10]),
  (1,0x1142,7,[0,1,2,3,4,6,5,7,8,9,11,12,10]),
  (1,0x1144,7,[0,2,1,3,4,6,5,7,8,9,11,12,10]),
  (1,0x1148,7,[0,2,3,1,4,6,5,7,8,9,11,12,10]),
  (1,0x1182,7,[0,1,2,3,4,6,7,5,8,9,11,12,10]),
  (1,0x1184,7,[0,2,1,3,4,6,7,5,8,9,11,12,10]),
  (1,0x1188,7,[0,2,3,1,4,6,7,5,8,9,11,12,10]),
  (1,0x1222,7,[0,1,2,3,4,5,6,7,9,8,11,12,10]),
  (1,0x1224,7,[0,2,1,3,4,5,6,7,9,8,11,12,10]),
  (1,0x1228,7,[0,2,3,1,4,5,6,7,9,8,11,12,10]),
  (1,0x1242,7,[0,1,2,3,4,6,5,7,9,8,11,12,10]),
  (1,0x1244,7,[0,2,1,3,4,6,5,7,9,8,11,12,10]),
  (1,0x1248,7,[0,2,3,1,4,6,5,7,9,8,11,12,10]),
  (1,0x1282,7,[0,1,2,3,4,6,7,5,9,8,11,12,10]),
  (1,0x1284,7,[0,2,1,3,4,6,7,5,9,8,11,12,10]),
  (1,0x1288,7,[0,2,3,1,4,6,7,5,9,8,11,12,10]),
  (2,0x644,12,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x648,12,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x684,12,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0x688,12,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (2,0x944,11,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x948,11,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x984,11,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0x988,11,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (2,0xa24,8,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0xa28,8,[4,5,7,6,0,1,2,3,8,9,10,11,12]),
  (2,0xa42,8,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0xa44,13,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0xa48,13,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0xa82,8,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0xa84,13,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0xa88,13,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (2,0xc44,14,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0xc48,14,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0xc84,14,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0xc88,14,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (2,0xe04,17,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0xe08,17,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0xe40,17,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0xe80,17,[4,5,6,7,0,1,3,2,8,9,10,11,12]),
  (2,0x1144,11,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (2,0x1148,11,[0,1,3,2,4,5,6,7,8,9,10,12,11]),
  (2,0x1184,11,[0,1,2,3,4,5,7,6,8,9,10,12,11]),
  (2,0x1188,11,[0,1,3,2,4,5,7,6,8,9,10,12,11]),
  (2,0x1224,8,[4,5,6,7,0,1,2,3,8,9,10,12,11]),
  (2,0x1228,8,[4,5,7,6,0,1,2,3,8,9,10,12,11]),
  (2,0x1242,8,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (2,0x1244,13,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (2,0x1248,13,[0,1,3,2,4,5,6,7,8,9,10,12,11]),
  (2,0x1282,8,[0,1,2,3,4,5,7,6,8,9,10,12,11]),
  (2,0x1284,13,[0,1,2,3,4,5,7,6,8,9,10,12,11]),
  (2,0x1288,13,[0,1,3,2,4,5,7,6,8,9,10,12,11]),
  (2,0x1444,14,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (2,0x1448,14,[0,1,3,2,4,5,6,7,8,9,10,12,11]),
  (2,0x1484,14,[0,1,2,3,4,5,7,6,8,9,10,12,11]),
  (2,0x1488,14,[0,1,3,2,4,5,7,6,8,9,10,12,11]),
  (2,0x1604,17,[0,1,2,3,4,5,6,7,8,9,10,12,11]),
  (2,0x1608,17,[0,1,3,2,4,5,6,7,8,9,10,12,11]),
  (2,0x1640,17,[4,5,6,7,0,1,2,3,8,9,10,12,11]),
  (2,0x1680,17,[4,5,6,7,0,1,3,2,8,9,10,12,11]),
  (2,0x1824,9,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0x1828,9,[4,5,7,6,0,1,2,3,8,9,10,11,12]),
  (2,0x1842,9,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1844,15,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1848,15,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x1882,9,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0x1884,15,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (2,0x1888,15,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (2,0x1904,16,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1908,16,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x1940,16,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0x1980,16,[4,5,6,7,0,1,3,2,8,9,10,11,12]),
  (2,0x1a02,10,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1a04,18,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1a08,18,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x1a20,10,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0x1a40,18,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0x1a80,18,[4,5,6,7,0,1,3,2,8,9,10,11,12]),
  (2,0x1c04,19,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (2,0x1c08,19,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (2,0x1c40,19,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (2,0x1c80,19,[4,5,6,7,0,1,3,2,8,9,10,11,12]),
  (3,0x1444,20,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (3,0x1448,20,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (3,0x1484,20,[0,1,2,3,4,5,7,6,8,9,10,11,12]),
  (3,0x1488,20,[0,1,3,2,4,5,7,6,8,9,10,11,12]),
  (3,0x1504,21,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (3,0x1508,21,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (3,0x1540,21,[4,5,6,7,0,1,2,3,8,9,10,11,12]),
  (3,0x1580,21,[4,5,6,7,0,1,3,2,8,9,10,11,12]),
  (3,0x1604,21,[0,1,2,3,4,5,6,7,9,8,10,11,12]),
  (3,0x1608,21,[0,1,3,2,4,5,6,7,9,8,10,11,12]),
  (3,0x1640,21,[4,5,6,7,0,1,2,3,9,8,10,11,12]),
  (3,0x1680,21,[4,5,6,7,0,1,3,2,9,8,10,11,12]),
  (3,0x1844,20,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (3,0x1848,20,[0,1,3,2,4,5,6,7,8,9,11,10,12]),
  (3,0x1884,20,[0,1,2,3,4,5,7,6,8,9,11,10,12]),
  (3,0x1888,20,[0,1,3,2,4,5,7,6,8,9,11,10,12]),
  (3,0x1904,21,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (3,0x1908,21,[0,1,3,2,4,5,6,7,8,9,11,10,12]),
  (3,0x1940,21,[4,5,6,7,0,1,2,3,8,9,11,10,12]),
  (3,0x1980,21,[4,5,6,7,0,1,3,2,8,9,11,10,12]),
  (3,0x1a04,21,[0,1,2,3,4,5,6,7,9,8,11,10,12]),
  (3,0x1a08,21,[0,1,3,2,4,5,6,7,9,8,11,10,12]),
  (3,0x1a40,21,[4,5,6,7,0,1,2,3,9,8,11,10,12]),
  (3,0x1a80,21,[4,5,6,7,0,1,3,2,9,8,11,10,12]),
  (4,0x1604,22,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (4,0x1608,22,[0,1,3,2,4,5,6,7,8,9,10,11,12]),
  (4,0x1620,23,[0,1,2,3,4,5,6,7,8,9,10,11,12]),
  (4,0x1640,23,[0,1,2,3,4,6,5,7,8,9,10,11,12]),
  (4,0x1680,23,[0,1,2,3,4,6,7,5,8,9,10,11,12]),
  (4,0x1a04,22,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (4,0x1a08,22,[0,1,3,2,4,5,6,7,8,9,11,10,12]),
  (4,0x1a20,23,[0,1,2,3,4,5,6,7,8,9,11,10,12]),
  (4,0x1a40,23,[0,1,2,3,4,6,5,7,8,9,11,10,12]),
  (4,0x1a80,23,[0,1,2,3,4,6,7,5,8,9,11,10,12])
]

def nk6B5ByO4 (o4 : Nat) : List (Nat × Nat × List Nat) := match o4 with
  | 0 => [(0x942,17,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0xa42,17,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x982,17,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0xa82,17,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0x1124,17,[4,5,6,7,0,1,2,3,8,9,10,12,11]),(0x1224,17,[4,5,6,7,0,1,2,3,9,8,10,12,11]),(0x544,18,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x944,13,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1144,13,[4,5,6,7,0,1,2,3,8,9,10,12,11]),(0x644,18,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0xa44,13,[0,1,2,3,4,5,6,7,9,8,10,11,12]),(0x1244,13,[4,5,6,7,0,1,2,3,9,8,10,12,11]),(0x1844,14,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x584,18,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x984,13,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1184,13,[4,5,6,7,0,1,3,2,8,9,10,12,11]),(0x684,18,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0xa84,13,[0,1,2,3,4,5,7,6,9,8,10,11,12]),(0x1284,13,[4,5,6,7,0,1,3,2,9,8,10,12,11]),(0x1884,14,[0,1,2,3,4,5,7,6,8,9,10,11,12]),(0x1904,12,[1,2,0,3,4,5,6,7,8,11,12,9,10]),(0x1a04,12,[1,2,0,3,4,5,6,7,11,8,12,9,10]),(0x1128,17,[4,5,7,6,0,1,2,3,8,9,10,12,11]),(0x1228,17,[4,5,7,6,0,1,2,3,9,8,10,12,11]),(0x548,18,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x948,13,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1148,13,[4,5,7,6,0,1,2,3,8,9,10,12,11]),(0x648,18,[0,1,3,2,4,5,6,7,9,8,10,11,12]),(0xa48,13,[0,1,3,2,4,5,6,7,9,8,10,11,12]),(0x1248,13,[4,5,7,6,0,1,2,3,9,8,10,12,11]),(0x1848,14,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x588,18,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x988,13,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1188,13,[4,5,7,6,0,1,3,2,8,9,10,12,11]),(0x688,18,[0,1,3,2,4,5,7,6,9,8,10,11,12]),(0xa88,13,[0,1,3,2,4,5,7,6,9,8,10,11,12]),(0x1288,13,[4,5,7,6,0,1,3,2,9,8,10,12,11]),(0x1888,14,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1908,12,[1,2,3,0,4,5,6,7,8,11,12,9,10]),(0x1a08,12,[1,2,3,0,4,5,6,7,11,8,12,9,10]),(0x1940,12,[4,5,6,7,1,2,0,3,8,11,12,10,9]),(0x1a40,12,[4,5,6,7,1,2,0,3,11,8,12,10,9]),(0x1980,12,[4,5,6,7,1,2,3,0,8,11,12,10,9]),(0x1a80,12,[4,5,6,7,1,2,3,0,11,8,12,10,9])]
  | 1 => [(0x642,17,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0xa42,17,[0,1,2,3,5,4,6,7,10,11,9,8,12]),(0x682,17,[0,1,2,3,5,4,7,6,10,11,8,9,12]),(0xa82,17,[0,1,2,3,5,4,7,6,10,11,9,8,12]),(0x1414,17,[4,6,5,7,0,1,2,3,8,9,10,12,11]),(0x1814,17,[4,6,5,7,0,1,2,3,8,9,12,10,11]),(0x544,18,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x944,18,[0,1,2,3,5,4,6,7,10,11,9,8,12]),(0x644,13,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0xa44,13,[0,1,2,3,5,4,6,7,10,11,9,8,12]),(0x1244,14,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x1444,13,[4,5,6,7,1,0,2,3,10,12,8,9,11]),(0x1844,13,[4,5,6,7,1,0,2,3,10,12,9,8,11]),(0x584,18,[0,1,2,3,5,4,7,6,10,11,8,9,12]),(0x984,18,[0,1,2,3,5,4,7,6,10,11,9,8,12]),(0x684,13,[0,1,2,3,5,4,7,6,10,11,8,9,12]),(0xa84,13,[0,1,2,3,5,4,7,6,10,11,9,8,12]),(0x1284,14,[0,1,2,3,5,4,7,6,10,11,8,9,12]),(0x1484,13,[4,5,6,7,1,0,3,2,10,12,8,9,11]),(0x1884,13,[4,5,6,7,1,0,3,2,10,12,9,8,11]),(0x1604,12,[1,2,0,3,5,4,6,7,12,9,8,11,10]),(0x1a04,12,[1,2,0,3,5,4,6,7,12,9,11,8,10]),(0x1418,17,[4,6,7,5,0,1,2,3,8,9,10,12,11]),(0x1818,17,[4,6,7,5,0,1,2,3,8,9,12,10,11]),(0x548,18,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0x948,18,[0,1,3,2,5,4,6,7,10,11,9,8,12]),(0x648,13,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0xa48,13,[0,1,3,2,5,4,6,7,10,11,9,8,12]),(0x1248,14,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0x1448,13,[4,5,7,6,1,0,2,3,10,12,8,9,11]),(0x1848,13,[4,5,7,6,1,0,2,3,10,12,9,8,11]),(0x588,18,[0,1,3,2,5,4,7,6,10,11,8,9,12]),(0x988,18,[0,1,3,2,5,4,7,6,10,11,9,8,12]),(0x688,13,[0,1,3,2,5,4,7,6,10,11,8,9,12]),(0xa88,13,[0,1,3,2,5,4,7,6,10,11,9,8,12]),(0x1288,14,[0,1,3,2,5,4,7,6,10,11,8,9,12]),(0x1488,13,[4,5,7,6,1,0,3,2,10,12,8,9,11]),(0x1888,13,[4,5,7,6,1,0,3,2,10,12,9,8,11]),(0x1608,12,[1,2,3,0,5,4,6,7,12,9,8,11,10]),(0x1a08,12,[1,2,3,0,5,4,6,7,12,9,11,8,10]),(0x1640,12,[4,5,6,7,2,1,0,3,12,10,8,11,9]),(0x1a40,12,[4,5,6,7,2,1,0,3,12,10,11,8,9]),(0x1680,12,[4,5,6,7,2,1,3,0,12,10,8,11,9]),(0x1a80,12,[4,5,6,7,2,1,3,0,12,10,11,8,9])]
  | 2 => [(0x1812,17,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1222,17,[0,1,2,3,5,4,6,7,11,10,8,9,12]),(0xa82,24,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1282,14,[0,4,8,9,11,2,12,6,10,5,1,3,7]),(0x1882,14,[0,4,8,9,2,11,12,6,1,3,10,5,7]),(0x1a02,9,[1,0,2,3,5,6,4,7,11,8,12,9,10]),(0x1414,18,[0,2,1,3,4,5,6,7,8,9,10,11,12]),(0x1814,13,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1124,18,[0,2,1,3,5,4,6,7,10,11,8,9,12]),(0x1224,13,[0,2,1,3,5,4,6,7,11,10,8,9,12]),(0xa44,25,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1244,15,[0,2,1,3,4,5,6,7,9,8,10,11,12]),(0x1844,15,[0,2,1,3,5,4,6,7,10,11,9,8,12]),(0x984,26,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1184,13,[4,10,1,12,8,6,11,2,0,9,5,7,3]),(0x684,26,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0xa84,23,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1284,28,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1484,13,[4,10,1,12,6,8,11,2,5,7,0,9,3]),(0x1884,28,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x1904,29,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1604,29,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0x1a04,3,[2,1,0,3,5,6,4,7,11,8,12,9,10]),(0x1418,18,[0,2,3,1,4,5,6,7,8,9,10,11,12]),(0x1818,13,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1128,18,[0,2,3,1,5,4,6,7,10,11,8,9,12]),(0x1228,13,[0,2,3,1,5,4,6,7,11,10,8,9,12]),(0xa48,25,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1248,15,[0,2,3,1,4,5,6,7,9,8,10,11,12]),(0x1848,15,[0,2,3,1,5,4,6,7,10,11,9,8,12]),(0x988,26,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1188,13,[4,10,12,1,8,6,11,2,0,9,5,7,3]),(0x688,26,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0xa88,23,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1288,28,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1488,13,[4,10,12,1,6,8,11,2,5,7,0,9,3]),(0x1888,28,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0x1908,29,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1608,29,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0x1a08,3,[2,1,3,0,5,6,4,7,11,8,12,9,10]),(0x1a40,10,[5,4,6,7,1,2,0,3,11,8,12,9,10]),(0x1980,12,[4,5,6,7,8,10,9,0,1,11,12,2,3]),(0x1680,12,[4,5,6,7,10,8,9,0,12,2,1,11,3]),(0x1a80,4,[5,4,6,7,2,3,1,0,11,8,12,9,10])]
  | 3 => [(0x682,14,[0,4,8,9,11,2,6,12,5,10,1,3,7]),(0xa82,14,[0,4,8,9,11,2,6,12,5,10,3,1,7]),(0x1414,13,[4,6,5,7,0,1,2,3,8,9,10,12,11]),(0x1814,13,[4,6,5,7,0,1,2,3,8,9,12,10,11]),(0x1224,14,[0,2,1,3,5,4,6,7,11,10,8,9,12]),(0x644,15,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0xa44,15,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x584,13,[4,1,10,12,8,6,2,11,0,9,5,7,3]),(0x984,13,[4,1,10,12,8,6,2,11,0,9,7,5,3]),(0x684,28,[0,2,1,3,4,5,7,6,9,8,10,11,12]),(0xa84,28,[0,2,1,3,4,5,7,6,9,8,11,10,12]),(0x1284,7,[4,2,9,12,11,5,3,10,1,8,6,7,0]),(0x1484,8,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1884,8,[0,1,2,3,4,5,6,7,8,9,11,10,12]),(0x1604,28,[0,5,10,11,9,2,7,12,4,8,1,3,6]),(0x1a04,28,[0,5,10,11,9,2,7,12,4,8,3,1,6]),(0x1418,13,[4,6,7,5,0,1,2,3,8,9,10,12,11]),(0x1818,13,[4,6,7,5,0,1,2,3,8,9,12,10,11]),(0x1228,14,[0,2,3,1,5,4,6,7,11,10,8,9,12]),(0x648,15,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0xa48,15,[0,1,3,2,4,5,6,7,8,9,11,10,12]),(0x588,13,[4,1,12,10,8,6,2,11,0,9,5,7,3]),(0x988,13,[4,1,12,10,8,6,2,11,0,9,7,5,3]),(0x688,28,[0,2,3,1,4,5,7,6,9,8,10,11,12]),(0xa88,28,[0,2,3,1,4,5,7,6,9,8,11,10,12]),(0x1288,7,[4,2,12,9,11,5,3,10,1,8,6,7,0]),(0x1488,8,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x1888,8,[0,1,3,2,4,5,6,7,8,9,11,10,12]),(0x1608,28,[0,5,11,10,9,2,7,12,4,8,1,3,6]),(0x1a08,28,[0,5,11,10,9,2,7,12,4,8,3,1,6]),(0x1680,7,[4,5,6,7,1,2,3,0,11,8,9,12,10]),(0x1a80,7,[4,5,6,7,1,2,3,0,11,8,12,9,10])]
  | 4 => [(0x982,14,[0,4,8,9,2,11,6,12,1,3,5,10,7]),(0xa82,14,[0,4,8,9,2,11,6,12,3,1,5,10,7]),(0x1814,14,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x1124,13,[4,6,5,7,1,0,2,3,10,12,8,9,11]),(0x1224,13,[4,6,5,7,1,0,2,3,12,10,8,9,11]),(0x944,15,[0,1,2,3,5,4,6,7,10,11,8,9,12]),(0xa44,15,[0,1,2,3,5,4,6,7,11,10,8,9,12]),(0x584,13,[4,1,10,12,6,8,2,11,5,7,0,9,3]),(0x984,28,[0,2,1,3,5,4,7,6,10,11,9,8,12]),(0x1184,8,[0,2,1,3,4,5,7,6,8,9,10,11,12]),(0x684,13,[4,1,10,12,6,8,2,11,7,5,0,9,3]),(0xa84,28,[0,2,1,3,5,4,7,6,11,10,9,8,12]),(0x1284,8,[0,2,1,3,4,5,7,6,9,8,10,11,12]),(0x1884,7,[4,2,9,12,5,11,3,10,6,7,1,8,0]),(0x1904,28,[0,5,10,11,2,9,7,12,1,3,4,8,6]),(0x1a04,28,[0,5,10,11,2,9,7,12,3,1,4,8,6]),(0x1818,14,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x1128,13,[4,6,7,5,1,0,2,3,10,12,8,9,11]),(0x1228,13,[4,6,7,5,1,0,2,3,12,10,8,9,11]),(0x948,15,[0,1,3,2,5,4,6,7,10,11,8,9,12]),(0xa48,15,[0,1,3,2,5,4,6,7,11,10,8,9,12]),(0x588,13,[4,1,12,10,6,8,2,11,5,7,0,9,3]),(0x988,28,[0,2,3,1,5,4,7,6,10,11,9,8,12]),(0x1188,8,[0,2,3,1,4,5,7,6,8,9,10,11,12]),(0x688,13,[4,1,12,10,6,8,2,11,7,5,0,9,3]),(0xa88,28,[0,2,3,1,5,4,7,6,11,10,9,8,12]),(0x1288,8,[0,2,3,1,4,5,7,6,9,8,10,11,12]),(0x1888,7,[4,2,12,9,5,11,3,10,6,7,1,8,0]),(0x1908,28,[0,5,11,10,2,9,7,12,1,3,4,8,6]),(0x1a08,28,[0,5,11,10,2,9,7,12,3,1,4,8,6]),(0x1980,7,[4,5,6,7,2,1,3,0,9,12,11,8,10]),(0x1a80,7,[4,5,6,7,2,1,3,0,12,9,11,8,10])]
  | 5 => [(0xa42,9,[1,0,2,3,5,6,4,7,8,11,9,12,10]),(0xa82,9,[1,0,2,3,5,6,7,4,8,11,9,12,10]),(0x1814,12,[1,0,2,3,4,5,6,7,8,11,9,12,10]),(0x1224,12,[1,0,2,3,5,4,6,7,9,12,8,11,10]),(0x944,29,[0,2,1,3,4,5,6,7,8,9,11,10,12]),(0x644,29,[0,2,1,3,5,4,6,7,11,10,8,9,12]),(0xa44,3,[2,0,1,3,5,6,4,7,8,11,9,12,10]),(0x1244,28,[0,10,5,11,9,2,7,12,8,4,1,3,6]),(0x1844,28,[0,10,5,11,2,9,7,12,1,3,8,4,6]),(0x984,29,[0,2,1,3,4,5,7,6,8,9,11,10,12]),(0x684,29,[0,2,1,3,5,4,7,6,11,10,8,9,12]),(0xa84,3,[2,0,1,3,5,6,7,4,8,11,9,12,10]),(0x1284,28,[0,10,5,11,9,2,12,7,8,4,1,3,6]),(0x1884,28,[0,10,5,11,2,9,12,7,1,3,8,4,6]),(0x1a04,5,[2,0,1,3,4,5,6,7,9,11,10,12,8]),(0x1818,12,[1,0,3,2,4,5,6,7,8,11,9,12,10]),(0x1228,12,[1,0,3,2,5,4,6,7,9,12,8,11,10]),(0x948,29,[0,2,3,1,4,5,6,7,8,9,11,10,12]),(0x648,29,[0,2,3,1,5,4,6,7,11,10,8,9,12]),(0xa48,3,[2,0,3,1,5,6,4,7,8,11,9,12,10]),(0x1248,28,[0,10,11,5,9,2,7,12,8,4,1,3,6]),(0x1848,28,[0,10,11,5,2,9,7,12,1,3,8,4,6]),(0x988,29,[0,2,3,1,4,5,7,6,8,9,11,10,12]),(0x688,29,[0,2,3,1,5,4,7,6,11,10,8,9,12]),(0xa88,3,[2,0,3,1,5,6,7,4,8,11,9,12,10]),(0x1288,28,[0,10,11,5,9,2,12,7,8,4,1,3,6]),(0x1888,28,[0,10,11,5,2,9,12,7,1,3,8,4,6]),(0x1a08,5,[2,0,3,1,4,5,6,7,9,11,10,12,8]),(0x1a40,4,[5,4,6,7,8,9,0,10,11,2,12,3,1]),(0x1a80,4,[5,4,6,7,8,9,10,0,11,2,12,3,1])]
  | 6 => [(0x1812,12,[4,5,6,7,1,2,0,3,8,11,10,12,9]),(0x1222,12,[4,5,6,7,2,1,0,3,10,12,8,11,9]),(0xa42,10,[5,4,6,7,1,2,0,3,8,11,9,12,10]),(0x982,12,[4,5,6,7,8,10,0,9,1,11,2,12,3]),(0x682,12,[4,5,6,7,10,8,0,9,2,12,1,11,3]),(0xa82,4,[5,4,6,7,2,3,0,1,8,11,9,12,10]),(0x1282,7,[4,5,6,7,1,2,0,3,8,11,9,12,10]),(0x1882,7,[4,5,6,7,2,1,0,3,9,12,8,11,10]),(0x1a02,4,[5,4,6,7,8,9,0,10,2,11,3,12,1]),(0x1814,12,[4,6,5,7,1,2,0,3,8,11,10,12,9]),(0x1224,12,[4,6,5,7,2,1,0,3,10,12,8,11,9]),(0xa44,10,[5,6,4,7,1,2,0,3,8,11,9,12,10]),(0x984,12,[4,6,5,7,8,10,0,9,1,11,2,12,3]),(0x684,12,[4,6,5,7,10,8,0,9,2,12,1,11,3]),(0xa84,4,[5,6,4,7,2,3,0,1,8,11,9,12,10]),(0x1284,7,[4,6,5,7,1,2,0,3,8,11,9,12,10]),(0x1884,7,[4,6,5,7,2,1,0,3,9,12,8,11,10]),(0x1a04,4,[5,6,4,7,8,9,0,10,2,11,3,12,1]),(0x1818,12,[4,6,7,5,1,2,0,3,8,11,10,12,9]),(0x1228,12,[4,6,7,5,2,1,0,3,10,12,8,11,9]),(0xa48,10,[5,6,7,4,1,2,0,3,8,11,9,12,10]),(0x988,12,[4,6,7,5,8,10,0,9,1,11,2,12,3]),(0x688,12,[4,6,7,5,10,8,0,9,2,12,1,11,3]),(0xa88,4,[5,6,7,4,2,3,0,1,8,11,9,12,10]),(0x1288,7,[4,6,7,5,1,2,0,3,8,11,9,12,10]),(0x1888,7,[4,6,7,5,2,1,0,3,9,12,8,11,10]),(0x1a08,4,[5,6,7,4,8,9,0,10,2,11,3,12,1]),(0x1a80,6,[4,5,6,7,2,3,0,1,9,11,10,12,8])]
  | 7 => [(0xa42,9,[0,1,2,3,4,5,6,7,11,12,8,9,10]),(0x1242,9,[0,1,2,3,4,5,6,7,11,12,8,10,9]),(0xa82,9,[0,1,2,3,4,5,7,6,11,12,8,9,10]),(0x1282,9,[0,1,2,3,4,5,7,6,11,12,8,10,9]),(0xa24,10,[0,1,2,3,4,5,6,7,11,12,8,9,10]),(0x1224,10,[0,1,2,3,4,5,6,7,11,12,8,10,9]),(0x944,11,[0,1,2,3,4,5,6,7,11,12,8,9,10]),(0x1144,11,[0,1,2,3,4,5,6,7,11,12,8,10,9]),(0x644,9,[0,8,9,10,4,5,6,7,11,12,1,2,3]),(0xa44,2,[0,1,2,3,4,5,6,7,11,12,8,9,10]),(0x1244,2,[0,1,2,3,4,5,6,7,11,12,8,10,9]),(0x984,11,[0,1,2,3,4,5,7,6,11,12,8,9,10]),(0x1184,11,[0,1,2,3,4,5,7,6,11,12,8,10,9]),(0x684,9,[0,8,9,10,4,5,7,6,11,12,1,2,3]),(0xa84,2,[0,1,2,3,4,5,7,6,11,12,8,9,10]),(0x1284,2,[0,1,2,3,4,5,7,6,11,12,8,10,9]),(0xa28,10,[0,1,3,2,4,5,6,7,11,12,8,9,10]),(0x1228,10,[0,1,3,2,4,5,6,7,11,12,8,10,9]),(0x948,11,[0,1,3,2,4,5,6,7,11,12,8,9,10]),(0x1148,11,[0,1,3,2,4,5,6,7,11,12,8,10,9]),(0x648,9,[0,8,10,9,4,5,6,7,11,12,1,2,3]),(0xa48,2,[0,1,3,2,4,5,6,7,11,12,8,9,10]),(0x1248,2,[0,1,3,2,4,5,6,7,11,12,8,10,9]),(0x988,11,[0,1,3,2,4,5,7,6,11,12,8,9,10]),(0x1188,11,[0,1,3,2,4,5,7,6,11,12,8,10,9]),(0x688,9,[0,8,10,9,4,5,7,6,11,12,1,2,3]),(0xa88,2,[0,1,3,2,4,5,7,6,11,12,8,9,10]),(0x1288,2,[0,1,3,2,4,5,7,6,11,12,8,10,9])]
  | 8 => [(0x1224,18,[2,0,1,3,6,4,5,7,8,10,9,11,12]),(0x1824,13,[2,0,1,3,6,4,5,7,8,11,9,10,12]),(0x1144,18,[2,0,1,3,6,5,4,7,10,8,11,9,12]),(0x1444,13,[2,0,1,3,6,5,4,7,11,8,10,9,12]),(0x984,26,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1184,13,[10,4,1,12,11,8,6,2,0,5,9,7,3]),(0x684,26,[1,0,2,3,6,5,4,7,10,8,11,9,12]),(0x1284,13,[10,4,1,12,11,6,8,2,5,0,7,9,3]),(0xc84,23,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1484,28,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1884,28,[1,0,2,3,6,5,4,7,10,8,11,9,12]),(0x1904,29,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1604,29,[1,0,2,3,6,5,4,7,10,8,11,9,12]),(0x1c04,3,[1,2,0,3,4,5,6,7,11,12,8,9,10]),(0x1228,18,[2,0,3,1,6,4,5,7,8,10,9,11,12]),(0x1828,13,[2,0,3,1,6,4,5,7,8,11,9,10,12]),(0x1148,18,[2,0,3,1,6,5,4,7,10,8,11,9,12]),(0x1448,13,[2,0,3,1,6,5,4,7,11,8,10,9,12]),(0x988,26,[1,0,3,2,6,4,5,7,8,10,9,11,12]),(0x1188,13,[10,4,12,1,11,8,6,2,0,5,9,7,3]),(0x688,26,[1,0,3,2,6,5,4,7,10,8,11,9,12]),(0x1288,13,[10,4,12,1,11,6,8,2,5,0,7,9,3]),(0xc88,23,[1,0,3,2,6,4,5,7,8,10,9,11,12]),(0x1488,28,[1,0,3,2,6,4,5,7,8,10,9,11,12]),(0x1888,28,[1,0,3,2,6,5,4,7,10,8,11,9,12]),(0x1908,29,[1,0,3,2,6,4,5,7,8,10,9,11,12]),(0x1608,29,[1,0,3,2,6,5,4,7,10,8,11,9,12]),(0x1c08,3,[1,2,3,0,4,5,6,7,11,12,8,9,10]),(0x1980,12,[5,4,6,7,9,8,10,0,1,12,11,2,3]),(0x1680,12,[5,4,6,7,9,10,8,0,12,1,2,11,3]),(0x1c80,4,[4,5,6,7,1,2,3,0,11,12,8,9,10])]
  | 9 => [(0xa24,13,[6,4,5,7,2,0,1,3,8,11,9,10,12]),(0x1224,13,[6,4,5,7,2,0,1,3,8,11,9,12,10]),(0x644,14,[2,0,1,3,6,5,4,7,11,12,10,8,9]),(0x984,13,[1,4,10,12,2,8,6,11,0,3,9,5,7]),(0x1184,13,[1,4,10,12,2,8,6,11,0,3,9,7,5]),(0x684,7,[2,4,9,12,3,11,5,10,1,0,8,6,7]),(0xa84,8,[1,0,2,3,6,4,5,7,8,12,9,10,11]),(0x1284,8,[1,0,2,3,6,4,5,7,8,12,9,11,10]),(0xc84,28,[2,0,1,3,7,4,5,6,9,12,8,10,11]),(0x1484,28,[2,0,1,3,7,4,5,6,9,12,8,11,10]),(0xe04,28,[5,0,10,11,7,9,2,12,4,6,8,1,3]),(0x1604,28,[5,0,10,11,7,9,2,12,4,6,8,3,1]),(0xa28,13,[6,4,7,5,2,0,1,3,8,11,9,10,12]),(0x1228,13,[6,4,7,5,2,0,1,3,8,11,9,12,10]),(0x648,14,[2,0,3,1,6,5,4,7,11,12,10,8,9]),(0x988,13,[1,4,12,10,2,8,6,11,0,3,9,5,7]),(0x1188,13,[1,4,12,10,2,8,6,11,0,3,9,7,5]),(0x688,7,[2,4,12,9,3,11,5,10,1,0,8,6,7]),(0xa88,8,[1,0,3,2,6,4,5,7,8,12,9,10,11]),(0x1288,8,[1,0,3,2,6,4,5,7,8,12,9,11,10]),(0xc88,28,[2,0,3,1,7,4,5,6,9,12,8,10,11]),(0x1488,28,[2,0,3,1,7,4,5,6,9,12,8,11,10]),(0xe08,28,[5,0,11,10,7,9,2,12,4,6,8,1,3]),(0x1608,28,[5,0,11,10,7,9,2,12,4,6,8,3,1]),(0xe80,7,[5,4,6,7,3,1,2,0,11,10,8,9,12]),(0x1680,7,[5,4,6,7,3,1,2,0,11,10,8,12,9])]
  | 10 => [(0x944,11,[1,0,2,3,5,4,6,7,11,8,12,9,10]),(0x1144,11,[1,0,2,3,5,4,6,7,11,8,12,10,9]),(0x644,9,[8,0,9,10,5,4,6,7,11,1,12,2,3]),(0xc44,2,[1,0,2,3,5,4,6,7,11,8,12,9,10]),(0x1444,2,[1,0,2,3,5,4,6,7,11,8,12,10,9]),(0x984,11,[1,0,2,3,5,4,7,6,11,8,12,9,10]),(0x1184,11,[1,0,2,3,5,4,7,6,11,8,12,10,9]),(0x684,9,[8,0,9,10,5,4,7,6,11,1,12,2,3]),(0xc84,2,[1,0,2,3,5,4,7,6,11,8,12,9,10]),(0x1484,2,[1,0,2,3,5,4,7,6,11,8,12,10,9]),(0x948,11,[1,0,3,2,5,4,6,7,11,8,12,9,10]),(0x1148,11,[1,0,3,2,5,4,6,7,11,8,12,10,9]),(0x648,9,[8,0,10,9,5,4,6,7,11,1,12,2,3]),(0xc48,2,[1,0,3,2,5,4,6,7,11,8,12,9,10]),(0x1448,2,[1,0,3,2,5,4,6,7,11,8,12,10,9]),(0x988,11,[1,0,3,2,5,4,7,6,11,8,12,9,10]),(0x1188,11,[1,0,3,2,5,4,7,6,11,8,12,10,9]),(0x688,9,[8,0,10,9,5,4,7,6,11,1,12,2,3]),(0xc88,2,[1,0,3,2,5,4,7,6,11,8,12,9,10]),(0x1488,2,[1,0,3,2,5,4,7,6,11,8,12,10,9])]
  | 11 => [(0x1242,18,[2,0,1,3,6,5,4,7,10,8,11,12,9]),(0xa82,26,[1,0,2,3,6,4,7,5,8,10,9,11,12]),(0x1282,13,[10,4,1,12,11,8,2,6,0,5,9,3,7]),(0x1882,13,[1,4,10,12,2,8,11,6,0,3,9,5,7]),(0x1a02,11,[1,0,2,3,5,4,6,7,11,8,12,9,10]),(0x1224,18,[2,1,0,3,6,4,5,7,10,8,12,11,9]),(0x684,26,[1,2,0,3,6,7,4,5,8,10,11,9,12]),(0x1284,13,[10,1,4,12,11,2,8,6,0,5,3,9,7]),(0x1484,13,[1,10,4,12,2,11,8,6,0,3,5,9,7]),(0x1604,11,[1,2,0,3,5,6,4,7,11,8,9,12,10]),(0xa28,26,[6,4,7,5,1,0,2,3,8,10,9,11,12]),(0x1228,13,[11,8,2,6,10,4,1,12,0,5,9,3,7]),(0x1828,13,[2,8,11,6,1,4,10,12,0,3,9,5,7]),(0x648,26,[6,7,4,5,1,2,0,3,8,10,11,9,12]),(0x1248,13,[11,2,8,6,10,1,4,12,0,5,3,9,7]),(0x1448,13,[2,11,8,6,1,10,4,12,0,3,5,9,7]),(0x1188,16,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x688,23,[8,10,1,6,9,11,2,7,0,4,5,3,12]),(0xa88,23,[8,1,10,6,9,2,11,7,0,4,3,5,12]),(0x1288,2,[11,1,8,5,12,2,9,6,0,4,3,10,7]),(0xc88,23,[1,8,10,6,2,9,11,7,0,3,4,5,12]),(0x1488,2,[1,11,8,5,2,12,9,6,0,3,4,10,7]),(0x1888,2,[1,8,11,5,2,9,12,6,0,3,10,4,7]),(0xe08,22,[1,2,3,0,4,5,6,7,11,8,9,10,12]),(0x1608,3,[11,12,1,4,8,9,0,10,2,5,6,3,7]),(0x1a08,3,[11,1,12,4,8,0,9,10,2,5,3,6,7]),(0x1c08,3,[1,11,12,4,0,8,9,10,2,3,5,6,7]),(0x1a20,11,[5,4,6,7,1,0,2,3,11,8,12,9,10]),(0x1640,11,[5,6,4,7,1,2,0,3,11,8,9,12,10]),(0xe80,22,[4,5,6,7,1,2,3,0,11,8,9,10,12]),(0x1680,3,[8,9,0,10,11,12,1,4,2,5,6,3,7]),(0x1a80,3,[8,0,9,10,11,1,12,4,2,5,3,6,7]),(0x1c80,3,[0,8,9,10,1,11,12,4,2,3,5,6,7])]
  | 12 => [(0x1842,14,[2,0,1,3,6,5,4,7,11,12,10,8,9]),(0xa82,26,[1,0,2,3,6,5,7,4,10,8,11,9,12]),(0x1282,26,[1,0,2,3,6,5,7,4,10,8,11,12,9]),(0x1882,7,[2,4,9,12,3,11,10,5,1,0,8,6,7]),(0x1a02,9,[8,0,9,10,5,4,6,7,11,1,12,2,3]),(0x1824,14,[2,1,0,3,6,4,5,7,12,11,10,8,9]),(0x984,26,[1,2,0,3,6,7,5,4,8,10,11,9,12]),(0x1184,26,[1,2,0,3,6,7,5,4,8,10,11,12,9]),(0x1884,7,[2,9,4,12,3,10,11,5,0,1,8,6,7]),(0x1904,9,[8,9,0,10,5,6,4,7,1,11,12,2,3]),(0xa28,26,[6,5,7,4,1,0,2,3,10,8,11,9,12]),(0x1228,26,[6,5,7,4,1,0,2,3,10,8,11,12,9]),(0x1828,7,[3,11,10,5,2,4,9,12,1,0,8,6,7]),(0x948,26,[6,7,5,4,1,2,0,3,8,10,11,9,12]),(0x1148,26,[6,7,5,4,1,2,0,3,8,10,11,12,9]),(0x1848,7,[3,10,11,5,2,9,4,12,0,1,8,6,7]),(0x988,23,[8,10,6,1,9,11,7,2,0,4,5,3,12]),(0x1188,23,[8,10,6,1,9,11,7,2,0,4,5,12,3]),(0xa88,23,[8,6,10,1,9,7,11,2,4,0,5,3,12]),(0x1288,23,[8,6,10,1,9,7,11,2,4,0,5,12,3]),(0xc88,23,[6,8,10,1,7,9,11,2,4,5,0,3,12]),(0x1488,23,[6,8,10,1,7,9,11,2,4,5,0,12,3]),(0x1888,1,[2,9,11,4,3,10,12,5,0,1,8,6,7]),(0x1908,4,[11,12,1,4,8,9,0,10,5,2,3,6,7]),(0x1a08,4,[11,1,12,4,8,0,9,10,2,5,3,6,7]),(0x1c08,4,[1,11,12,4,0,8,9,10,2,3,5,6,7]),(0x1a20,9,[5,4,6,7,8,0,9,10,11,1,12,2,3]),(0x1940,9,[5,6,4,7,8,9,0,10,1,11,12,2,3]),(0x1980,4,[8,9,0,10,11,12,1,4,5,2,3,6,7]),(0x1a80,4,[8,0,9,10,11,1,12,4,2,5,3,6,7]),(0x1c80,4,[0,8,9,10,1,11,12,4,2,3,5,6,7])]
  | 13 => [(0x1282,13,[10,4,1,12,11,6,2,8,5,0,7,3,9]),(0x1882,8,[1,0,2,3,6,4,7,5,8,12,9,10,11]),(0x1184,13,[10,1,4,12,11,2,6,8,0,5,3,7,9]),(0x1484,8,[1,2,0,3,6,7,4,5,12,8,10,9,11]),(0x1228,13,[11,6,2,8,10,4,1,12,5,0,7,3,9]),(0x1828,8,[6,4,7,5,1,0,2,3,8,12,9,10,11]),(0x1148,13,[11,2,6,8,10,1,4,12,0,5,3,7,9]),(0x1448,8,[6,7,4,5,1,2,0,3,12,8,10,9,11]),(0x988,23,[8,1,6,10,9,2,7,11,0,4,3,5,12]),(0x1188,2,[11,1,5,8,12,2,6,9,0,4,3,7,10]),(0x688,23,[8,6,1,10,9,7,2,11,4,0,5,3,12]),(0x1288,2,[11,5,1,8,12,6,2,9,4,0,7,3,10]),(0xc88,21,[0,2,3,1,4,6,7,5,8,9,10,11,12]),(0x1488,0,[2,11,8,5,3,12,9,6,1,0,4,10,7]),(0x1888,0,[2,8,11,5,3,9,12,6,0,1,10,4,7]),(0x1908,28,[8,1,6,10,9,2,7,12,0,4,3,5,11]),(0x1608,28,[8,6,1,10,9,7,2,12,4,0,5,3,11]),(0x1c08,0,[1,2,3,0,4,5,6,7,11,12,8,9,10]),(0x1980,28,[9,2,7,12,8,1,6,10,0,4,3,5,11]),(0x1680,28,[9,7,2,12,8,6,1,10,4,0,5,3,11]),(0x1c80,0,[4,5,6,7,1,2,3,0,11,12,8,9,10])]
  | 14 => [(0x1242,13,[2,0,1,3,6,5,4,7,11,8,10,12,9]),(0xa82,23,[1,0,2,3,6,4,7,5,8,10,9,11,12]),(0x1282,28,[1,0,2,3,6,4,7,5,8,10,9,12,11]),(0x1882,28,[2,0,1,3,7,4,6,5,9,12,8,10,11]),(0x1a02,2,[1,0,2,3,5,4,6,7,11,8,12,9,10]),(0x1224,13,[6,5,4,7,2,0,1,3,11,8,10,12,9]),(0x1184,13,[1,10,4,12,2,11,6,8,0,3,5,7,9]),(0x1284,8,[1,2,0,3,6,7,5,4,12,8,10,11,9]),(0xa28,23,[6,4,7,5,1,0,2,3,8,10,9,11,12]),(0x1228,28,[6,4,7,5,1,0,2,3,8,10,9,12,11]),(0x1828,28,[7,4,6,5,2,0,1,3,9,12,8,10,11]),(0x1148,13,[2,11,6,8,1,10,4,12,0,3,5,7,9]),(0x1248,8,[6,7,5,4,1,2,0,3,12,8,10,11,9]),(0x988,23,[1,8,6,10,2,9,7,11,0,3,4,5,12]),(0x1188,2,[1,11,5,8,2,12,6,9,0,3,4,7,10]),(0x688,23,[6,8,1,10,7,9,2,11,4,5,0,3,12]),(0xa88,21,[0,2,1,3,4,6,5,7,8,9,10,11,12]),(0x1288,0,[2,11,5,8,3,12,6,9,1,0,4,7,10]),(0x1488,2,[5,11,1,8,6,12,2,9,4,7,0,3,10]),(0x1888,0,[5,11,2,8,6,12,3,9,4,7,1,0,10]),(0x1908,28,[1,8,6,10,2,9,7,12,0,3,4,5,11]),(0x1608,28,[6,8,1,10,7,9,2,12,4,5,0,3,11]),(0x1a08,0,[2,1,3,0,5,4,6,7,11,8,12,9,10]),(0x1a20,2,[5,4,6,7,1,0,2,3,11,8,12,9,10]),(0x1980,28,[2,9,7,12,1,8,6,10,0,3,4,5,11]),(0x1680,28,[7,9,2,12,6,8,1,10,4,5,0,3,11]),(0x1a80,0,[5,4,6,7,2,1,3,0,11,8,12,9,10])]
  | 15 => [(0xa82,28,[1,0,2,3,6,5,7,4,10,8,11,9,12]),(0x1282,28,[1,0,2,3,6,5,7,4,10,8,11,12,9]),(0x684,7,[2,9,4,12,3,10,5,11,0,1,8,6,7]),(0xa28,28,[6,5,7,4,1,0,2,3,10,8,11,9,12]),(0x1228,28,[6,5,7,4,1,0,2,3,10,8,11,12,9]),(0x648,7,[3,10,5,11,2,9,4,12,0,1,8,6,7]),(0x988,2,[1,8,5,11,2,9,6,12,0,3,10,4,7]),(0x1188,2,[1,8,5,11,2,9,6,12,0,3,10,7,4]),(0x688,1,[2,9,4,11,3,10,5,12,0,1,8,6,7]),(0xa88,0,[2,8,5,11,3,9,6,12,0,1,10,4,7]),(0x1288,0,[2,8,5,11,3,9,6,12,0,1,10,7,4]),(0xc88,0,[5,11,8,2,6,12,9,3,4,7,1,0,10]),(0x1488,0,[5,11,8,2,6,12,9,3,4,7,1,10,0]),(0xe08,30,[0,1,2,3,4,5,6,7,8,9,10,11,12]),(0x1608,30,[0,1,2,3,4,5,6,7,8,9,10,12,11]),(0xe80,30,[4,5,6,7,0,1,2,3,8,9,10,11,12]),(0x1680,30,[4,5,6,7,0,1,2,3,8,9,10,12,11])]
  | 16 => [(0xa42,29,[1,0,2,3,6,4,5,7,8,10,9,11,12]),(0x1242,29,[1,0,2,3,6,4,5,7,8,10,9,12,11]),(0xa82,29,[1,0,2,3,6,4,7,5,8,10,9,11,12]),(0x1282,29,[1,0,2,3,6,4,7,5,8,10,9,12,11]),(0x644,9,[8,9,0,10,5,6,4,7,1,11,12,2,3]),(0x684,9,[8,9,0,10,5,6,7,4,1,11,12,2,3]),(0xa28,12,[9,8,0,10,5,4,6,7,1,12,11,2,3]),(0x1228,12,[9,8,0,10,5,4,6,7,1,12,11,3,2]),(0x648,4,[11,12,4,1,8,9,0,10,5,2,3,6,7]),(0xa48,28,[8,1,10,6,9,2,7,12,0,4,3,5,11]),(0x1248,28,[8,1,10,6,9,2,7,12,0,4,3,11,5]),(0xc48,28,[1,8,10,6,2,9,7,12,0,3,4,5,11]),(0x1448,28,[1,8,10,6,2,9,7,12,0,3,4,11,5]),(0x688,4,[11,12,4,1,8,9,10,0,5,2,3,6,7]),(0xa88,28,[8,1,10,6,9,2,12,7,0,4,3,5,11]),(0x1288,28,[8,1,10,6,9,2,12,7,0,4,3,11,5]),(0xc88,28,[1,8,10,6,2,9,12,7,0,3,4,5,11]),(0x1488,28,[1,8,10,6,2,9,12,7,0,3,4,11,5]),(0xe08,5,[9,10,0,8,4,5,6,7,2,11,12,1,3]),(0x1608,5,[9,10,0,8,4,5,6,7,2,11,12,3,1]),(0xe40,3,[8,9,0,10,5,6,4,7,2,11,12,1,3]),(0x1640,3,[8,9,0,10,5,6,4,7,2,11,12,3,1]),(0xe80,3,[8,9,0,10,5,6,7,4,2,11,12,1,3]),(0x1680,3,[8,9,0,10,5,6,7,4,2,11,12,3,1])]
  | 17 => [(0x1242,29,[1,0,2,3,6,5,4,7,10,8,11,12,9]),(0x1842,28,[5,0,10,11,7,9,2,12,4,6,8,1,3]),(0x1282,29,[1,0,2,3,6,5,7,4,10,8,11,12,9]),(0x1882,28,[5,0,10,11,7,9,12,2,4,6,8,1,3]),(0x1144,11,[1,2,0,3,5,6,4,7,11,8,9,10,12]),(0x1184,11,[1,2,0,3,5,6,7,4,11,8,9,10,12]),(0x1228,12,[9,10,0,8,5,4,6,7,12,1,2,3,11]),(0x1828,7,[3,1,0,2,5,4,6,7,11,10,8,9,12]),(0x948,22,[1,2,0,3,4,5,6,7,11,8,9,10,12]),(0x1148,3,[11,12,4,1,8,9,0,10,2,5,6,7,3]),(0x1248,28,[8,6,10,1,9,7,2,12,4,0,5,11,3]),(0x1448,28,[6,8,10,1,7,9,2,12,4,5,0,11,3]),(0x1848,30,[0,1,3,2,4,5,6,7,8,9,10,11,12]),(0x988,22,[1,2,0,3,4,5,7,6,11,8,9,10,12]),(0x1188,3,[11,12,4,1,8,9,10,0,2,5,6,7,3]),(0x1288,28,[8,6,10,1,9,7,12,2,4,0,5,11,3]),(0x1488,28,[6,8,10,1,7,9,12,2,4,5,0,11,3]),(0x1888,30,[0,1,3,2,4,5,7,6,8,9,10,11,12]),(0x1908,5,[9,10,8,0,4,5,6,7,2,11,12,1,3]),(0x1940,3,[5,6,4,7,8,9,0,10,2,11,12,1,3]),(0x1980,3,[5,6,4,7,8,9,10,0,2,11,12,1,3])]
  | 18 => [(0x948,3,[11,1,4,12,8,0,9,10,2,5,3,6,7]),(0x1148,3,[11,1,4,12,8,0,9,10,2,5,3,7,6]),(0x648,4,[11,1,4,12,8,0,9,10,2,5,3,6,7]),(0xc48,0,[2,1,0,3,5,4,6,7,11,8,12,9,10]),(0x1448,0,[2,1,0,3,5,4,6,7,11,8,12,10,9]),(0x988,3,[11,1,4,12,8,0,10,9,2,5,3,6,7]),(0x1188,3,[11,1,4,12,8,0,10,9,2,5,3,7,6]),(0x688,4,[11,1,4,12,8,0,10,9,2,5,3,6,7]),(0xc88,0,[2,1,0,3,5,4,7,6,11,8,12,9,10]),(0x1488,0,[2,1,0,3,5,4,7,6,11,8,12,10,9])]
  | 19 => [(0xa42,3,[1,2,0,3,4,5,6,7,11,12,8,9,10]),(0x1242,3,[1,2,0,3,4,5,6,7,11,12,8,10,9]),(0xa82,3,[1,2,0,3,4,5,7,6,11,12,8,9,10]),(0x1282,3,[1,2,0,3,4,5,7,6,11,12,8,10,9]),(0xa28,4,[1,2,0,3,4,5,6,7,11,12,8,9,10]),(0x1228,4,[1,2,0,3,4,5,6,7,11,12,8,10,9]),(0x948,3,[1,11,4,12,0,8,9,10,2,3,5,6,7]),(0x1148,3,[1,11,4,12,0,8,9,10,2,3,5,7,6]),(0x648,4,[1,11,4,12,0,8,9,10,2,3,5,6,7]),(0xa48,0,[1,2,0,3,4,5,6,7,11,12,8,9,10]),(0x1248,0,[1,2,0,3,4,5,6,7,11,12,8,10,9]),(0x988,3,[1,11,4,12,0,8,10,9,2,3,5,6,7]),(0x1188,3,[1,11,4,12,0,8,10,9,2,3,5,7,6]),(0x688,4,[1,11,4,12,0,8,10,9,2,3,5,6,7]),(0xa88,0,[1,2,0,3,4,5,7,6,11,12,8,9,10]),(0x1288,0,[1,2,0,3,4,5,7,6,11,12,8,10,9])]
  | 20 => [(0x1888,1,[4,2,9,11,5,3,10,12,6,7,0,1,8]),(0x1908,30,[2,0,1,3,6,4,5,7,11,12,8,9,10]),(0x1a08,30,[2,0,1,3,6,4,5,7,12,11,8,9,10]),(0x1980,30,[6,4,5,7,2,0,1,3,11,12,8,9,10]),(0x1a80,30,[6,4,5,7,2,0,1,3,12,11,8,9,10])]
  | 21 => [(0x1848,30,[2,0,3,1,6,4,5,7,11,12,9,8,10]),(0x1888,30,[2,0,3,1,6,4,7,5,11,12,9,8,10]),(0x1a08,1,[2,3,0,1,4,5,6,7,9,11,10,12,8]),(0x1a40,0,[5,6,4,7,8,9,0,10,11,2,12,3,1]),(0x1a80,0,[5,6,4,7,8,9,10,0,11,2,12,3,1])]
  | 22 => []
  | 23 => []
  | _ => []

end E19NonK6

-- ========== nk6_classify_logic.lean ==========
namespace E19NonK6

open Finset E19CertV2 E19K6Bridge
open scoped Classical

-- 1. Check tables by decide (fast, < 1s total!)
def checkNk6Rem4 : Bool :=
  (List.range 13).all fun a =>
    (List.range 13).all fun b => if b <= a then true else
      (List.range 13).all fun c => if c <= b then true else
        (List.range 13).all fun d => if d <= c then true else
          let m := (1 <<< a) ||| (1 <<< b) ||| (1 <<< c) ||| (1 <<< d)
          let ok := ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun b4 =>
            let x := m &&& b4
            (x &&& (x - 1)) == 0) && ((m &&& (0x000f ||| 0x00f0)) != 0)
          if ok then nk6RemMasks.contains m else true

set_option maxHeartbeats 2000000 in
lemma checkNk6Rem4_ok : checkNk6Rem4 = true := by decide

def checkNk6B3Table : Bool :=
  nk6B3Table.all fun (m3, o3, p) =>
    isPerm13 p &&
    (o3 < nk6B3Reps.length) &&
    ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun bm => ([0x000f, 0x00f0, 0x0311] : List Nat).contains (permApplyMask p bm)) &&
    (permApplyMask p m3 == nk6B3Reps.getD o3 0) &&
    (permApplyMask p 0x0011 == 0x0011) &&
    (permApplyMask p 0x0300 == 0x0300) &&
    (permApplyMask p 0x1c00 == 0x1c00)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checkNk6B3Table_ok : checkNk6B3Table = true := by decide

def checkNk6B3Complete : Bool :=
  nk6RemMasks.all fun m => nk6B3Table.any fun e => e.1 == m

set_option maxRecDepth 4096 in
lemma checkNk6B3Complete_ok : checkNk6B3Complete = true := by decide

def checkNk6B4Table : Bool :=
  nk6B4Table.all fun (o3, m4, o4, p) =>
    isPerm13 p &&
    (o3 < nk6B3Reps.length) &&
    (o4 < nk6B4Reps.length) &&
    (let r3 := nk6B3Reps.getD o3 0
     let pair := nk6B4Reps.getD o4 (99, 0)
     (pair.1 == o3) &&
     ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun bm => ([0x000f, 0x00f0, 0x0311] : List Nat).contains (permApplyMask p bm)) &&
     (permApplyMask p r3 == r3) &&
     (permApplyMask p m4 == pair.2)) &&
    (permApplyMask p 0x0011 == 0x0011) &&
    (permApplyMask p 0x0300 == 0x0300) &&
    (permApplyMask p 0x1c00 == 0x1c00)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
lemma checkNk6B4Table_ok : checkNk6B4Table = true := by decide

def checkNk6B4Complete : Bool :=
  (List.range nk6B3Reps.length).all fun o3 =>
    let r3 := nk6B3Reps.getD o3 0
    nk6RemMasks.all fun m4 =>
      let x := m4 &&& r3
      if m4 == r3 || (x &&& (x - 1)) != 0 || nk6B3Idx m4 < o3 then true
      else nk6B4Table.any fun e => e.1 == o3 && e.2.1 == m4

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
lemma checkNk6B4Complete_ok : checkNk6B4Complete = true := by decide

def checkNk6B5Table : Bool :=
  (List.range nk6B4Reps.length).all fun o4 =>
    let pair := nk6B4Reps.getD o4 (99, 0)
    let r3 := nk6B3Reps.getD pair.1 0
    let r4 := pair.2
    (nk6B5ByO4 o4).all fun (m5, cid, p) =>
      isPerm13 p &&
      nk6ValidCids.contains cid &&
      (let tgt := nk6TargetMasks cid
       ([0x000f, 0x00f0, 0x0311, r3, r4, m5] : List Nat).all fun bm => tgt.contains (permApplyMask p bm))

set_option maxHeartbeats 4000000 in
lemma checkNk6B5Table_ok : checkNk6B5Table = true := by decide

def hasThreeDisj6 (xs : List Nat) : Bool :=
  (List.range 6).any fun i =>
    (List.range 6).any fun j =>
      if j <= i then false else
      (List.range 6).any fun k =>
        if k <= j then false else
        let a := xs.getD i 0; let b := xs.getD j 0; let c := xs.getD k 0
        (a &&& b) == 0 && (a &&& c) == 0 && (b &&& c) == 0

def checkNk6B5Complete : Bool :=
  (List.range nk6B4Reps.length).all fun o4 =>
    let pair := nk6B4Reps.getD o4 (99, 0)
    let o3 := pair.1
    let r3 := nk6B3Reps.getD o3 0
    let r4 := pair.2
    let tbl := nk6B5ByO4 o4
    nk6RemMasks.all fun m5 =>
      let x3 := m5 &&& r3
      let x4 := m5 &&& r4
      if m5 == r3 || m5 == r4 || (x3 &&& (x3 - 1)) != 0 || (x4 &&& (x4 - 1)) != 0 || nk6B3Idx m5 < o3 then true
      else
        let blks := [0x000f, 0x00f0, 0x0311, r3, r4, m5]
        let u := 0x000f ||| 0x00f0 ||| 0x0311 ||| r3 ||| r4 ||| m5
        let miss := 0x1fff - u
        if (miss &&& (miss - 1)) != 0 then true
        else if hasThreeDisj6 blks then true
        else tbl.any fun e => e.1 == m5

set_option maxHeartbeats 4000000 in
lemma checkNk6B5Complete_ok : checkNk6B5Complete = true := by decide

-- 2. Helper: relabel disjoint 4-sets A0, A1 and remaining 5-set R -> {0..3}, {4..7}, {8..12}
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

lemma nk6_rem_complete_blk (b : Block13) (hc4 : b.card = 4)
    (hinter : ∀ bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat),
      ((blkMask b &&& bm) &&& ((blkMask b &&& bm) - 1)) = 0)
    (hhit01 : (blkMask b &&& (0x000f ||| 0x00f0)) ≠ 0) :
    blkMask b ∈ nk6RemMasks := by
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
    change v ∈ l ↔ _
    rw [hl_eq]; simp
  have hmask : blkMask b = (1 <<< a.1) ||| (1 <<< b'.1) ||| (1 <<< c.1) ||| (1 <<< d.1) := by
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
          · simp only [hka, hkb, hkc, hkd, decide_false, Bool.or_false, Bool.false_or]
            by_cases hk13 : k < 13
            · simp only [hk13, exists_true_left, decide_eq_false_iff_not, hmem_iff]
              rintro (h | h | h | h)
              · exact hka (congrArg Fin.val h).symm
              · exact hkb (congrArg Fin.val h).symm
              · exact hkc (congrArg Fin.val h).symm
              · exact hkd (congrArg Fin.val h).symm
            · simp [hk13]
  have hchk := checkNk6Rem4_ok
  unfold checkNk6Rem4 at hchk
  simp only [List.all_eq_true, List.mem_range] at hchk
  have h1 := hchk a.1 a.2 b'.1 b'.2
  rw [if_neg (by omega)] at h1
  simp only [List.all_eq_true, List.mem_range] at h1
  have h2 := h1 c.1 c.2
  rw [if_neg (by omega)] at h2
  simp only [List.all_eq_true, List.mem_range] at h2
  have h3 := h2 d.1 d.2
  rw [if_neg (by omega)] at h3
  have hok_true : ((([0x000f, 0x00f0, 0x0311] : List Nat).all fun b4 =>
      (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& b4) &&&
        (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& b4) - 1)) == 0) &&
      (((1 <<< a.1 ||| 1 <<< b'.1 ||| 1 <<< c.1 ||| 1 <<< d.1) &&& (0x000f ||| 0x00f0)) != 0)) = true := by
    rw [← hmask, Bool.and_eq_true, List.all_eq_true, bne_iff_ne]
    exact ⟨fun bm hbm => beq_iff_eq.mpr (hinter bm hbm), hhit01⟩
  rw [if_pos hok_true, List.contains_iff_mem, ← hmask] at h3
  exact h3

-- 3. Helper: nk6B3Idx agrees with nk6B3Table and is invariant under Stab({0,4},{8,9},{10,11,12})!
set_option maxRecDepth 4096 in
lemma nk6B3Idx_table_ok : nk6B3Table.all (fun e => nk6B3Idx e.1 == e.2.1) = true := by decide

lemma nk6B3Idx_eq_of_mem {m o3 : Nat} {p : List Nat} (hmem : (m, o3, p) ∈ nk6B3Table) :
    nk6B3Idx m = o3 :=
  beq_iff_eq.mp (List.all_eq_true.mp nk6B3Idx_table_ok (m, o3, p) hmem)

lemma blkMask_inter (a b : Block13) : blkMask (a ∩ b) = blkMask a &&& blkMask b := by
  apply Nat.eq_of_testBit_eq; intro k
  rw [Nat.testBit_and, blkMask_testBit, blkMask_testBit, blkMask_testBit]
  by_cases hk : k < 13
  · simp [hk]
  · simp [hk]

lemma pop13_blkMask (b : Block13) : pop13 (blkMask b) = b.card := by
  have hsum : b.card = ∑ k ∈ Finset.range 13, if h : k < 13 then (if (⟨k, h⟩ : Fin 13) ∈ b then 1 else 0) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun k => if h : k < 13 then (if (⟨k, h⟩ : Fin 13) ∈ b then 1 else 0) else 0) 13]
    have h1 : b.card = ∑ v : Fin 13, if v ∈ b then 1 else 0 := by
      rw [← Finset.card_filter]; congr 1; ext v; simp
    rw [h1]; refine Finset.sum_congr rfl fun v _ => ?_
    simp [v.2]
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

lemma nk6B3Idx_mapBlk_eq {p : List Nat} (hp : isPerm13 p = true)
    (h04 : permApplyMask p 0x0011 = 0x0011)
    (h89 : permApplyMask p 0x0300 = 0x0300)
    (h10 : permApplyMask p 0x1c00 = 0x1c00)
    (b : Block13) :
    nk6B3Idx (blkMask (mapBlk (permOfList p hp) b)) = nk6B3Idx (blkMask b) := by
  let σ := permOfList p hp
  have hfix : ∀ (S : Block13) (sm : Nat), blkMask S = sm → permApplyMask p sm = sm →
      pop13 (blkMask (mapBlk σ b) &&& sm) = pop13 (blkMask b &&& sm) := by
    intro S sm hSm hpS
    have hS_eq : mapBlk σ S = S := blkMask_inj (by rw [blkMask_mapBlk_permOfList, hSm]; exact hpS)
    rw [← hSm, ← blkMask_inter, ← blkMask_inter, pop13_blkMask, pop13_blkMask]
    conv_lhs => rw [← hS_eq]
    rw [mapBlk_inter, mapBlk_card]
  unfold nk6B3Idx
  rw [hfix {0, 4} 0x0011 (by decide) h04,
      hfix {8, 9} 0x0300 (by decide) h89,
      hfix {10, 11, 12} 0x1c00 (by decide) h10]

lemma mapBlk_mul_eq (σ τ : Equiv.Perm (Fin 13)) (b : Block13) :
    mapBlk (σ * τ) b = mapBlk σ (mapBlk τ b) := by
  ext v; simp only [mapBlk, mem_map, Equiv.toEmbedding_apply, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨u, hu, h⟩ => ⟨τ u, ⟨u, hu, rfl⟩, h⟩, fun ⟨_, ⟨u, hu, rfl⟩, h⟩ => ⟨u, hu, h⟩⟩

-- 4. Main non-K6 classification theorem:
-- Any linear family on Fin 13 with 6 four-blocks, no 3 pairwise disjoint 4-blocks,
-- |W0| <= 1, and two disjoint 4-blocks is isomorphic to one of the 28 canonical classes!
set_option maxHeartbeats 400000 in
lemma nk6_classify {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1)
    (hdisj : ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b) :
    ∃ (σ : Equiv.Perm (Fin 13)) (cid : Nat), cid ∈ nk6ValidCids ∧
      ∀ m, (∃ b ∈ (mapFam σ L).filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid := by
  -- Step 1: Relabel disjoint A0, A1 -> {0,1,2,3}, {4,5,6,7}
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
  have hL14_card : L14.card = 6 := by
    dsimp only [L14, L1]; rw [mapFam_filter_card σ1 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ1), hn4]
  have hB0_14 : ({0, 1, 2, 3} : Block13) ∈ L14 := mem_filter.mpr ⟨mem_image.mpr ⟨A0, hA0L, hσ1_0⟩, by decide⟩
  have hB1_14 : ({4, 5, 6, 7} : Block13) ∈ L14 := mem_filter.mpr ⟨mem_image.mpr ⟨A1, hA1L, hσ1_1⟩, by decide⟩
  have hL1_lin : ∀ a ∈ L1, ∀ b ∈ L1, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL1_no3 : ¬ ∃ b₁ ∈ L1, ∃ b₂ ∈ L1, ∃ b₃ ∈ L1,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ := by
    rintro ⟨b1, hb1, b2, hb2, b3, hb3, c1, c2, c3, d12, d13, d23⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hb1
    obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb2
    obtain ⟨x3, hx3, rfl⟩ := mem_image.mp hb3
    exact hno3 ⟨x1, hx1, x2, hx2, x3, hx3, by simpa [mapBlk_card] using c1, by simpa [mapBlk_card] using c2,
      by simpa [mapBlk_card] using c3, (mapBlk_disjoint σ1 x1 x2).mp d12,
      (mapBlk_disjoint σ1 x1 x3).mp d13, (mapBlk_disjoint σ1 x2 x3).mp d23⟩
  -- Step 2: Find B2 in L14 \ {B0, B1} hitting BOTH B0 and B1 (else 4 * C(3,2) = 12 > 10 = C(5,2)!)
  let rem4 := L14 \ {{0, 1, 2, 3}, {4, 5, 6, 7}}
  have hsub01 : ({{0, 1, 2, 3}, {4, 5, 6, 7}} : Finset Block13) ⊆ L14 := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hrem4_c : rem4.card = 4 := by
    rw [Finset.card_sdiff_of_subset hsub01, hL14_card]; decide
  have hB2_ex : ∃ B2 ∈ rem4, (B2 ∩ {0, 1, 2, 3}).Nonempty ∧ (B2 ∩ {4, 5, 6, 7}).Nonempty := by
    by_contra hnone
    push Not at hnone
    let R5 : Block13 := {8, 9, 10, 11, 12}
    have hcov13 : ∀ v : Fin 13, v ∈ ({0, 1, 2, 3} : Block13) ∨ v ∈ ({4, 5, 6, 7} : Block13) ∨ v ∈ R5 := by
      intro v; fin_cases v <;> decide
    have h3inR : ∀ b ∈ rem4, 3 ≤ (b ∩ R5).card := by
      intro b hb
      have hb14 := (mem_sdiff.mp hb).1
      have hbnot := (mem_sdiff.mp hb).2
      have hbL := (mem_filter.mp hb14).1
      have hbc4 := (mem_filter.mp hb14).2
      have hne0 : b ≠ {0, 1, 2, 3} := fun h => hbnot (h ▸ mem_insert_self _ _)
      have hne1 : b ≠ {4, 5, 6, 7} := fun h => hbnot (h ▸ mem_insert_of_mem (mem_singleton_self _))
      have hle0 : (b ∩ {0, 1, 2, 3}).card ≤ 1 := hL1_lin b hbL {0, 1, 2, 3} (mem_filter.mp hB0_14).1 hne0
      have hle1 : (b ∩ {4, 5, 6, 7}).card ≤ 1 := hL1_lin b hbL {4, 5, 6, 7} (mem_filter.mp hB1_14).1 hne1
      have h01 : (b ∩ {0, 1, 2, 3}).card + (b ∩ {4, 5, 6, 7}).card ≤ 1 := by
        by_cases h0 : (b ∩ {0, 1, 2, 3}).Nonempty
        · have h1 := hnone b hb h0
          rw [h1, Finset.card_empty]; omega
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
    -- Pairwise disjoint powersetCard 2 sets inside R5.powersetCard 2!
    have hpw_disj : Set.PairwiseDisjoint (↑rem4 : Set Block13) (fun b => (b ∩ R5).powersetCard 2) := by
      intro b1 hb1 b2 hb2 hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => ?_
      rw [Finset.mem_powersetCard] at hp1 hp2
      have hpsub : p ⊆ b1 ∩ b2 := fun v hv => mem_inter.mpr ⟨(mem_inter.mp (hp1.1 hv)).1, (mem_inter.mp (hp2.1 hv)).1⟩
      have hle := hL1_lin b1 (mem_filter.mp (mem_sdiff.mp hb1).1).1 b2 (mem_filter.mp (mem_sdiff.mp hb2).1).1 hne
      have h2 := Finset.card_le_card hpsub
      omega
    have hbiu_sub : rem4.biUnion (fun b => (b ∩ R5).powersetCard 2) ⊆ R5.powersetCard 2 := by
      intro p hp
      obtain ⟨b, _, hpb⟩ := mem_biUnion.mp hp
      rw [Finset.mem_powersetCard] at hpb ⊢
      exact ⟨fun v hv => (mem_inter.mp (hpb.1 hv)).2, hpb.2⟩
    have h12 : 12 ≤ (rem4.biUnion fun b => (b ∩ R5).powersetCard 2).card := by
      rw [Finset.card_biUnion hpw_disj]
      calc 12 = ∑ _b ∈ rem4, 3 := by simp [hrem4_c]
        _ ≤ ∑ b ∈ rem4, ((b ∩ R5).powersetCard 2).card := by
          apply Finset.sum_le_sum; intro b hb
          rw [Finset.card_powersetCard]
          have := h3inR b hb
          have hle4 : (b ∩ R5).card ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_left) (by rw [(mem_filter.mp (mem_sdiff.mp hb).1).2])
          interval_cases (b ∩ R5).card <;> decide
    have h10 : (R5.powersetCard 2).card = 10 := by decide
    have := Finset.card_le_card hbiu_sub
    omega
  obtain ⟨B2, hB2_rem, ⟨x0, hx0⟩, ⟨x4, hx4⟩⟩ := hB2_ex
  have hB2_14 := (mem_sdiff.mp hB2_rem).1
  have hB2_not := (mem_sdiff.mp hB2_rem).2
  have hB2_L := (mem_filter.mp hB2_14).1
  have hB2_c4 := (mem_filter.mp hB2_14).2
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
    have hvB2 := (mem_sdiff.mp hv).1
    have hvnot := (mem_sdiff.mp hv).2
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
  -- Step 3: Build σ2 fixing {0..3}, {4..7} and mapping B2 -> {0,4,8,9}!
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
    constructor
    · rintro ⟨v, rfl | rfl | rfl | rfl, rfl⟩
      · left; exact hσ2_x0
      · right; left; exact hσ2_x4
      · right; right; left; exact hσ2_x8
      · right; right; right; exact hσ2_x9
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨x0, Or.inl rfl, hσ2_x0⟩
      · exact ⟨x4, Or.inr (Or.inl rfl), hσ2_x4⟩
      · exact ⟨x8, Or.inr (Or.inr (Or.inl rfl)), hσ2_x8⟩
      · exact ⟨x9, Or.inr (Or.inr (Or.inr rfl)), hσ2_x9⟩
  -- Step 4: Work on L2 = mapFam (σ2 * σ1) L having base3 = {{0..3}, {4..7}, {0,4,8,9}}
  let σ12 : Equiv.Perm (Fin 13) := σ2 * σ1
  let L2 := mapFam σ12 L
  let L24 := L2.filter fun b => b.card = 4
  have hL2_eq : L2 = mapFam σ2 L1 := by
    ext y; simp only [L2, L1, mapFam, mem_image]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨mapBlk σ1 x, ⟨x, hx, rfl⟩, (mapBlk_mul_eq σ2 σ1 x).symm.trans h⟩,
           fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, (mapBlk_mul_eq σ2 σ1 x).trans h⟩⟩
  have hL24_eq : L24 = L14.image (mapBlk σ2) := by
    dsimp only [L24, L14]; rw [hL2_eq, mapFam_filter_card σ2 L1 (· = 4)]
  have hL24_card : L24.card = 6 := by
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
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hb1
    obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb2
    obtain ⟨x3, hx3, rfl⟩ := mem_image.mp hb3
    exact hno3 ⟨x1, hx1, x2, hx2, x3, hx3, by simpa [mapBlk_card] using c1, by simpa [mapBlk_card] using c2,
      by simpa [mapBlk_card] using c3, (mapBlk_disjoint σ12 x1 x2).mp d12,
      (mapBlk_disjoint σ12 x1 x3).mp d13, (mapBlk_disjoint σ12 x2 x3).mp d23⟩
  let base3 : Finset Block13 := {{0, 1, 2, 3}, {4, 5, 6, 7}, {0, 4, 8, 9}}
  have hbase3_sub : base3 ⊆ L24 := by
    intro x hx; simp only [base3, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hrem3_c : (L24 \ base3).card = 3 := by
    rw [Finset.card_sdiff_of_subset hbase3_sub, hL24_card]; decide
  obtain ⟨C3, C4, C5, hC34, hC35, hC45, hrem3_eq⟩ := Finset.card_eq_three.mp hrem3_c
  -- Reorder (C3, C4, C5) -> (B3, B4, B5) so nk6B3Idx (blkMask B3) is minimum!
  have hmin_ex : ∃ B3 B4 B5 : Block13, B3 ≠ B4 ∧ B3 ≠ B5 ∧ B4 ≠ B5 ∧
      L24 \ base3 = {B3, B4, B5} ∧
      nk6B3Idx (blkMask B3) ≤ nk6B3Idx (blkMask B4) ∧
      nk6B3Idx (blkMask B3) ≤ nk6B3Idx (blkMask B5) := by
    by_cases h1 : nk6B3Idx (blkMask C3) ≤ nk6B3Idx (blkMask C4) ∧ nk6B3Idx (blkMask C3) ≤ nk6B3Idx (blkMask C5)
    · exact ⟨C3, C4, C5, hC34, hC35, hC45, hrem3_eq, h1.1, h1.2⟩
    · by_cases h2 : nk6B3Idx (blkMask C4) ≤ nk6B3Idx (blkMask C3) ∧ nk6B3Idx (blkMask C4) ≤ nk6B3Idx (blkMask C5)
      · refine ⟨C4, C3, C5, hC34.symm, hC45, hC35, ?_, h2.1, h2.2⟩
        rw [hrem3_eq]; ext x; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
      · refine ⟨C5, C3, C4, hC35.symm, hC45.symm, hC34, ?_, by omega, by omega⟩
        rw [hrem3_eq]; ext x; simp only [mem_insert, mem_singleton]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp, fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
  obtain ⟨B3, B4, B5, h34, h35, h45, hremB_eq, hmin34, hmin35⟩ := hmin_ex
  have hB3_in : B3 ∈ L24 \ base3 := hremB_eq ▸ mem_insert_self _ _
  have hB4_in : B4 ∈ L24 \ base3 := hremB_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hB5_in : B5 ∈ L24 \ base3 := hremB_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
  have hmem_rem : ∀ b ∈ L24 \ base3, blkMask b ∈ nk6RemMasks := by
    intro b hb
    have hb24 := (mem_sdiff.mp hb).1
    have hbnot := (mem_sdiff.mp hb).2
    refine nk6_rem_complete_blk b (mem_filter.mp hb24).2 ?_ ?_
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
        rw [← blkMask_and_eq_zero_iff]
        have hm0 : blkMask ({0, 1, 2, 3} : Block13) = 0x000f := by decide
        rw [hm0]; apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask b).testBit k <;> cases h0k : (0x000f : Nat).testBit k <;> simp [hbk, h0k] at hk ⊢
      have hd1 : Disjoint b {4, 5, 6, 7} := by
        rw [← blkMask_and_eq_zero_iff]
        have hm1 : blkMask ({4, 5, 6, 7} : Block13) = 0x00f0 := by decide
        rw [hm1]; apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask b).testBit k <;> cases h1k : (0x00f0 : Nat).testBit k <;> simp [hbk, h1k] at hk ⊢
      exact hL2_no3 ⟨{0, 1, 2, 3}, (mem_filter.mp h2_0).1, {4, 5, 6, 7}, (mem_filter.mp h2_1).1, b, (mem_filter.mp hb24).1,
        by decide, by decide, (mem_filter.mp hb24).2, by decide, hd0.symm, hd1.symm⟩
  -- Step 5: Normalize B3 via nk6B3Table!
  have hB3_found : ∃ o3 p3, (blkMask B3, o3, p3) ∈ nk6B3Table := by
    have hcomp := checkNk6B3Complete_ok
    unfold checkNk6B3Complete at hcomp
    simp only [List.all_eq_true, List.any_eq_true, beq_iff_eq] at hcomp
    obtain ⟨⟨m', o3, p3⟩, hmem, hm'eq⟩ := hcomp (blkMask B3) (hmem_rem B3 hB3_in)
    exact ⟨o3, p3, hm'eq ▸ hmem⟩
  obtain ⟨o3, p3, hp3_mem⟩ := hB3_found
  have ho3_eq : nk6B3Idx (blkMask B3) = o3 := nk6B3Idx_eq_of_mem hp3_mem
  have hp3_ok := List.all_eq_true.mp checkNk6B3Table_ok (blkMask B3, o3, p3) hp3_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hp3_ok
  obtain ⟨⟨⟨⟨⟨⟨hp3_perm, ho3_lt⟩, hp3_fix3⟩, hp3_B3⟩, hp3_04⟩, hp3_89⟩, hp3_10⟩ := hp3_ok
  let σ3 : Equiv.Perm (Fin 13) := permOfList p3 hp3_perm
  -- Helper: any perm p fixing [0x000f, 0x00f0, 0x0311] preserves membership in nk6RemMasks!
  have hfix3_rem : ∀ (p : List Nat) (hp : isPerm13 p = true),
      (∀ bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat), permApplyMask p bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat)) →
      ∀ (F : Finset Block13), (∀ a ∈ F, ∀ b ∈ F, a ≠ b → (a ∩ b).card ≤ 1) →
      (¬ ∃ b₁ ∈ F, ∃ b₂ ∈ F, ∃ b₃ ∈ F, b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃) →
      base3 ⊆ F.filter (fun b => b.card = 4) →
      ∀ b ∈ F.filter (fun b => b.card = 4), b ∉ base3 →
        blkMask (mapBlk (permOfList p hp) b) ∈ nk6RemMasks := by
    intro p hp hp_fix F hFlin hFno3 hFb3 b hbF hbnot
    let τ := permOfList p hp
    -- First show permApplyMask p is bijective on base3 masks!
    have hbase3_surj : ∀ bm ∈ ([0x000f, 0x00f0, 0x0311] : List Nat), ∃ X ∈ base3, permApplyMask p (blkMask X) = bm := by
      have hinj_m : ∀ a b, permApplyMask p a = permApplyMask p b →
          a ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) → b ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) → a = b := by
        intro a b hab ha hb
        have getB : ∀ m ∈ ([0x000f, 0x00f0, 0x0311] : List Nat), ∃ X ∈ base3, blkMask X = m := by
          intro m hm; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          · exact ⟨{0, 1, 2, 3}, by simp [base3], by decide⟩
          · exact ⟨{4, 5, 6, 7}, by simp [base3], by decide⟩
          · exact ⟨{0, 4, 8, 9}, by simp [base3], by decide⟩
        obtain ⟨Xa, _, rfl⟩ := getB a ha; obtain ⟨Xb, _, rfl⟩ := getB b hb
        rw [← blkMask_mapBlk_permOfList p hp, ← blkMask_mapBlk_permOfList p hp] at hab
        exact congrArg blkMask (mapBlk_inj τ (blkMask_inj hab))
      have hsub_i : (([0x000f, 0x00f0, 0x0311] : List Nat).toFinset.image (permApplyMask p)) ⊆
          ([0x000f, 0x00f0, 0x0311] : List Nat).toFinset := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        exact List.mem_toFinset.mpr (hp_fix x (List.mem_toFinset.mp hx))
      have hcard_i : (([0x000f, 0x00f0, 0x0311] : List Nat).toFinset.image (permApplyMask p)).card =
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
    refine nk6_rem_complete_blk (mapBlk τ b) (by rw [mapBlk_card]; exact (mem_filter.mp hbF).2) ?_ ?_
    · intro bm hbm
      obtain ⟨X, hXb, hXeq⟩ := hbase3_surj bm hbm
      rw [← blkMask_mapBlk_permOfList p hp X] at hXeq; subst hXeq
      refine (blkMask_inter_card_le_one_iff (mapBlk τ b) (mapBlk τ X)).mpr ?_
      rw [mapBlk_inter, mapBlk_card]
      exact hFlin b (mem_filter.mp hbF).1 X (mem_filter.mp (hFb3 hXb)).1 (fun h => hbnot (h ▸ hXb))
    · intro h0
      obtain ⟨X0, hX0b, hX0eq⟩ := hbase3_surj 0x000f (by simp)
      obtain ⟨X1, hX1b, hX1eq⟩ := hbase3_surj 0x00f0 (by simp)
      rw [← blkMask_mapBlk_permOfList p hp X0] at hX0eq
      rw [← blkMask_mapBlk_permOfList p hp X1] at hX1eq
      have hd0 : Disjoint (mapBlk τ b) (mapBlk τ X0) := by
        rw [← blkMask_and_eq_zero_iff, hX0eq]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask (mapBlk τ b)).testBit k <;> cases h0k : (0x000f : Nat).testBit k <;> simp [hbk, h0k] at hk ⊢
      have hd1 : Disjoint (mapBlk τ b) (mapBlk τ X1) := by
        rw [← blkMask_and_eq_zero_iff, hX1eq]
        apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit k) h0
        simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
        cases hbk : (blkMask (mapBlk τ b)).testBit k <;> cases h1k : (0x00f0 : Nat).testBit k <;> simp [hbk, h1k] at hk ⊢
      have hd01 : Disjoint (mapBlk τ X0) (mapBlk τ X1) := by
        rw [← blkMask_and_eq_zero_iff, hX0eq, hX1eq]; decide
      exact hFno3 ⟨X0, (mem_filter.mp (hFb3 hX0b)).1, X1, (mem_filter.mp (hFb3 hX1b)).1, b, (mem_filter.mp hbF).1,
        (mem_filter.mp (hFb3 hX0b)).2, (mem_filter.mp (hFb3 hX1b)).2, (mem_filter.mp hbF).2,
        (mapBlk_disjoint τ X0 X1).mp hd01, ((mapBlk_disjoint τ b X0).mp hd0).symm, ((mapBlk_disjoint τ b X1).mp hd1).symm⟩
  -- Apply σ3 to L2 -> L3
  let σ123 := σ3 * σ12
  let L3 := mapFam σ123 L
  have hL3_eq : L3 = mapFam σ3 L2 := by
    ext y; simp only [L3, L2, mapFam, mem_image]
    exact ⟨fun ⟨x, hx, h⟩ => ⟨mapBlk σ12 x, ⟨x, hx, rfl⟩, (mapBlk_mul_eq σ3 σ12 x).symm.trans h⟩,
           fun ⟨_, ⟨x, hx, rfl⟩, h⟩ => ⟨x, hx, (mapBlk_mul_eq σ3 σ12 x).trans h⟩⟩
  have hL3_lin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL3_no3 : ¬ ∃ b₁ ∈ L3, ∃ b₂ ∈ L3, ∃ b₃ ∈ L3, b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧ Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃ := by
    rintro ⟨b1, hb1, b2, hb2, b3, hb3, c1, c2, c3, d12, d13, d23⟩
    obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hb1; obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hb2; obtain ⟨x3, hx3, rfl⟩ := mem_image.mp hb3
    exact hno3 ⟨x1, hx1, x2, hx2, x3, hx3, by simpa [mapBlk_card] using c1, by simpa [mapBlk_card] using c2,
      by simpa [mapBlk_card] using c3, (mapBlk_disjoint σ123 x1 x2).mp d12,
      (mapBlk_disjoint σ123 x1 x3).mp d13, (mapBlk_disjoint σ123 x2 x3).mp d23⟩
  have hbase3_L3 : base3 ⊆ L3.filter (fun b => b.card = 4) := by
    -- Since σ3 permutes base3 bijectively!
    have hsurj : ∀ X ∈ base3, ∃ Y ∈ base3, mapBlk σ3 Y = X := by
      have hinj : ∀ a ∈ base3, ∀ b ∈ base3, mapBlk σ3 a = mapBlk σ3 b → a = b := fun a _ b _ h => mapBlk_inj σ3 h
      have hsub : base3.image (mapBlk σ3) ⊆ base3 := by
        intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
        have hxm : blkMask x ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          simp only [base3, mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> decide
        have hpx := hp3_fix3 _ hxm
        rw [← blkMask_mapBlk_permOfList p3 hp3_perm x] at hpx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpx
        rcases hpx with h | h | h
        · have : mapBlk σ3 x = {0, 1, 2, 3} := blkMask_inj (h.trans (by decide)); rw [this]; simp [base3]
        · have : mapBlk σ3 x = {4, 5, 6, 7} := blkMask_inj (h.trans (by decide)); rw [this]; simp [base3]
        · have : mapBlk σ3 x = {0, 4, 8, 9} := blkMask_inj (h.trans (by decide)); rw [this]; simp [base3]
      have hcard : (base3.image (mapBlk σ3)).card = base3.card := Finset.card_image_of_injOn (fun a ha b hb h => hinj a ha b hb h)
      have heq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
      intro X hX; exact mem_image.mp (heq.symm ▸ hX)
    intro X hX; obtain ⟨Y, hYb, rfl⟩ := hsurj X hX
    rw [hL3_eq, mapFam_filter_card σ3 L2 (· = 4)]
    exact mem_image.mpr ⟨Y, hbase3_sub hYb, rfl⟩
  let B3' := mapBlk σ3 B3; let B4' := mapBlk σ3 B4; let B5' := mapBlk σ3 B5
  have hB3'_m : blkMask B3' = nk6B3Reps.getD o3 0 := by rw [blkMask_mapBlk_permOfList]; exact hp3_B3
  have hm4'_rem : blkMask B4' ∈ nk6RemMasks := hfix3_rem p3 hp3_perm hp3_fix3 L2 hL2_lin hL2_no3 hbase3_sub B4 (mem_sdiff.mp hB4_in).1 (mem_sdiff.mp hB4_in).2
  have hm5'_rem : blkMask B5' ∈ nk6RemMasks := hfix3_rem p3 hp3_perm hp3_fix3 L2 hL2_lin hL2_no3 hbase3_sub B5 (mem_sdiff.mp hB5_in).1 (mem_sdiff.mp hB5_in).2
  have ho3_le4' : o3 ≤ nk6B3Idx (blkMask B4') := by
    rw [nk6B3Idx_mapBlk_eq hp3_perm hp3_04 hp3_89 hp3_10 B4, ← ho3_eq]; exact hmin34
  have ho3_le5' : o3 ≤ nk6B3Idx (blkMask B5') := by
    rw [nk6B3Idx_mapBlk_eq hp3_perm hp3_04 hp3_89 hp3_10 B5, ← ho3_eq]; exact hmin35
  -- Step 6: Normalize B4' via nk6B4Table!
  have hB4_found : ∃ o4 p4, (o3, blkMask B4', o4, p4) ∈ nk6B4Table := by
    have hcomp := checkNk6B4Complete_ok; unfold checkNk6B4Complete at hcomp
    simp only [List.all_eq_true, List.mem_range] at hcomp
    have h1 := hcomp o3 ho3_lt (blkMask B4') hm4'_rem
    have hne43 : blkMask B4' ≠ nk6B3Reps.getD o3 0 := by
      rw [← hB3'_m]; intro h; exact h34 (mapBlk_inj σ3 (blkMask_inj h)).symm
    have hlin43 : ((blkMask B4' &&& nk6B3Reps.getD o3 0) &&& ((blkMask B4' &&& nk6B3Reps.getD o3 0) - 1)) = 0 := by
      rw [← hB3'_m]; exact (blkMask_inter_card_le_one_iff B4' B3').mpr (by
        rw [mapBlk_inter, mapBlk_card]; exact hL2_lin B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 B3 (mem_filter.mp (mem_sdiff.mp hB3_in).1).1 h34.symm)
    rw [if_neg (by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not, not_lt]
      exact ⟨⟨hne43, hlin43⟩, ho3_le4'⟩)] at h1
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨o3', m4', o4, p4⟩, hmem, ho3', hm4'⟩ := h1
    exact ⟨o4, p4, ho3' ▸ hm4' ▸ hmem⟩
  obtain ⟨o4, p4, hp4_mem⟩ := hB4_found
  have hp4_ok := List.all_eq_true.mp checkNk6B4Table_ok (o3, blkMask B4', o4, p4) hp4_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq] at hp4_ok
  obtain ⟨⟨⟨⟨⟨⟨hp4_perm, _⟩, ho4_lt⟩, ⟨⟨⟨hpair1, hp4_fix3⟩, hp4_fixR3⟩, hp4_B4⟩⟩, hp4_04⟩, hp4_89⟩, hp4_10⟩ := hp4_ok
  let σ4 : Equiv.Perm (Fin 13) := permOfList p4 hp4_perm
  let B5'' := mapBlk σ4 B5'
  have hB5'_not_base3 : B5' ∉ base3 := by
    intro hmem
    have h5m : blkMask B5' ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
      simp only [base3, mem_insert, mem_singleton] at hmem; rcases hmem with h | h | h <;> rw [h] <;> decide
    have hno : ([0x000f, 0x00f0, 0x0311] : List Nat).all (fun m => !nk6RemMasks.contains m) = true := by decide
    have := List.all_eq_true.mp hno (blkMask B5') h5m
    simp [List.contains_iff_mem, hm5'_rem] at this
  have hB5'_L34 : B5' ∈ L3.filter (fun b => b.card = 4) := by
    rw [hL3_eq, mapFam_filter_card σ3 L2 (· = 4)]; exact mem_image.mpr ⟨B5, (mem_sdiff.mp hB5_in).1, rfl⟩
  have hm5''_rem : blkMask B5'' ∈ nk6RemMasks := hfix3_rem p4 hp4_perm hp4_fix3 L3 hL3_lin hL3_no3 hbase3_L3 B5' hB5'_L34 hB5'_not_base3
  have ho3_le5'' : o3 ≤ nk6B3Idx (blkMask B5'') := by
    rw [nk6B3Idx_mapBlk_eq hp4_perm hp4_04 hp4_89 hp4_10 B5']; exact ho3_le5'
  -- Step 7: Lookup (o4, blkMask B5'') in nk6B5Table!
  let σ1234 := σ4 * σ123
  let B3'' := mapBlk σ4 B3'; let B4'' := mapBlk σ4 B4'
  have hB3''_m : blkMask B3'' = nk6B3Reps.getD o3 0 := by rw [blkMask_mapBlk_permOfList, hB3'_m]; exact hp4_fixR3
  have hB4''_m : blkMask B4'' = (nk6B4Reps.getD o4 (99, 0)).2 := by rw [blkMask_mapBlk_permOfList]; exact hp4_B4
  have hL24_eq6 : L24 = insert B3 (insert B4 (insert B5 base3)) := by
    ext x; by_cases hx : x ∈ base3
    · simp [hx, hbase3_sub hx]
    · simp only [mem_insert, hx, or_false]
      constructor
      · intro hx24; have : x ∈ L24 \ base3 := mem_sdiff.mpr ⟨hx24, hx⟩; rw [hremB_eq] at this; simpa using this
      · rintro (rfl | rfl | rfl)
        · exact (mem_sdiff.mp hB3_in).1
        · exact (mem_sdiff.mp hB4_in).1
        · exact (mem_sdiff.mp hB5_in).1
  have hL4_all : ((mapFam σ1234 L).filter fun b => b.card = 4).image blkMask =
      ([0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] : List Nat).toFinset := by
    have hsub : ((mapFam σ1234 L).filter fun b => b.card = 4).image blkMask ⊆
        ([0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] : List Nat).toFinset := by
      intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
      obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb
      obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
      have ha24 : mapBlk σ12 a ∈ L24 := mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩
      have hmap : mapBlk σ1234 a = mapBlk σ4 (mapBlk σ3 (mapBlk σ12 a)) := by
        dsimp only [σ1234, σ123]; rw [mapBlk_mul_eq, mapBlk_mul_eq]
      rw [hmap, List.mem_toFinset]
      rw [hL24_eq6] at ha24; simp only [mem_insert] at ha24
      rcases ha24 with h | h | h | hbase
      · rw [h]; change blkMask B3'' ∈ _; rw [hB3''_m]; simp
      · rw [h]; change blkMask B4'' ∈ _; rw [hB4''_m]; simp
      · rw [h]; change blkMask B5'' ∈ _; simp
      · have hXm : blkMask (mapBlk σ12 a) ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          simp only [base3, mem_insert, mem_singleton] at hbase; rcases hbase with h | h | h <;> rw [h] <;> decide
        have h3m : blkMask (mapBlk σ3 (mapBlk σ12 a)) ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          rw [blkMask_mapBlk_permOfList]; exact hp3_fix3 _ hXm
        have h4m : blkMask (mapBlk σ4 (mapBlk σ3 (mapBlk σ12 a))) ∈ ([0x000f, 0x00f0, 0x0311] : List Nat) := by
          rw [blkMask_mapBlk_permOfList]; exact hp4_fix3 _ h3m
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h4m ⊢
        rcases h4m with h | h | h <;> simp [h]
    have hcard_l : (((mapFam σ1234 L).filter fun b => b.card = 4).image blkMask).card = 6 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h),
          mapFam_filter_card σ1234 L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ1234), hn4]
    have hcard_r : ([0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] : List Nat).toFinset.card ≤ 6 :=
      List.toFinset_card_le _
    exact Finset.eq_of_subset_of_card_le hsub (by omega)
  have hB5_found : ∃ cid p5, (blkMask B5'', cid, p5) ∈ nk6B5ByO4 o4 := by
    have hcomp := checkNk6B5Complete_ok; unfold checkNk6B5Complete at hcomp
    simp only [List.all_eq_true, List.mem_range] at hcomp
    have h1 := hcomp o4 ho4_lt (blkMask B5'') hm5''_rem
    have hne53 : blkMask B5'' ≠ nk6B3Reps.getD o3 0 := by
      rw [← hB3''_m]; intro h; exact h35 (mapBlk_inj σ3 (mapBlk_inj σ4 (blkMask_inj h))).symm
    have hne54 : blkMask B5'' ≠ (nk6B4Reps.getD o4 (99, 0)).2 := by
      rw [← hB4''_m]; intro h; exact h45 (mapBlk_inj σ3 (mapBlk_inj σ4 (blkMask_inj h))).symm
    have hlin53 : ((blkMask B5'' &&& nk6B3Reps.getD o3 0) &&& ((blkMask B5'' &&& nk6B3Reps.getD o3 0) - 1)) = 0 := by
      rw [← hB3''_m]; exact (blkMask_inter_card_le_one_iff B5'' B3'').mpr (by
        rw [mapBlk_inter, mapBlk_card, mapBlk_inter, mapBlk_card]
        exact hL2_lin B5 (mem_filter.mp (mem_sdiff.mp hB5_in).1).1 B3 (mem_filter.mp (mem_sdiff.mp hB3_in).1).1 h35.symm)
    have hlin54 : ((blkMask B5'' &&& (nk6B4Reps.getD o4 (99, 0)).2) &&& ((blkMask B5'' &&& (nk6B4Reps.getD o4 (99, 0)).2) - 1)) = 0 := by
      rw [← hB4''_m]; exact (blkMask_inter_card_le_one_iff B5'' B4'').mpr (by
        rw [mapBlk_inter, mapBlk_card, mapBlk_inter, mapBlk_card]
        exact hL2_lin B5 (mem_filter.mp (mem_sdiff.mp hB5_in).1).1 B4 (mem_filter.mp (mem_sdiff.mp hB4_in).1).1 h45.symm)
    have hmiss_le1 :
        let u := 0x000f ||| 0x00f0 ||| 0x0311 ||| nk6B3Reps.getD o3 0 ||| (nk6B4Reps.getD o4 (99, 0)).2 ||| blkMask B5''
        ((0x1fff - u) &&& ((0x1fff - u) - 1)) = 0 := by
      dsimp only; rw [and_sub_one_eq_zero_iff]
      let u := 0x000f ||| 0x00f0 ||| 0x0311 ||| nk6B3Reps.getD o3 0 ||| (nk6B4Reps.getD o4 (99, 0)).2 ||| blkMask B5''
      have hu_lt : u < 2 ^ 13 := by
        have h0 : (0x000f ||| 0x00f0 ||| 0x0311) < 2 ^ 13 := by decide
        have h1 : nk6B3Reps.getD o3 0 < 2 ^ 13 := by
          have : (List.range nk6B3Reps.length).all (fun k => nk6B3Reps.getD k 0 < 2 ^ 13) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this o3 (List.mem_range.mpr ho3_lt))
        have h2 : (nk6B4Reps.getD o4 (99, 0)).2 < 2 ^ 13 := by
          have : (List.range nk6B4Reps.length).all (fun k => (nk6B4Reps.getD k (99, 0)).2 < 2 ^ 13) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this o4 (List.mem_range.mpr ho4_lt))
        have h3 : blkMask B5'' < 2 ^ 13 := by
          have : nk6RemMasks.all (fun m => m < 2 ^ 13) = true := by decide
          exact of_decide_eq_true (List.all_eq_true.mp this _ hm5''_rem)
        exact Nat.or_lt_two_pow (Nat.or_lt_two_pow (Nat.or_lt_two_pow h0 h1) h2) h3
      have hand_u : 0x1fff &&& u = u := by
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        by_cases hj : j < 13
        · have : ∀ k < 13, (0x1fff : Nat).testBit k = true := by decide
          simp [this j hj]
        · have : u.testBit j = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le hu_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))
          simp [this]
      have hmiss_bit : ∀ k, (0x1fff - u).testBit k = (decide (k < 13) && !u.testBit k) := by
        intro k; rw [← hand_u, sub_and_testBit]
        have h1fff : (0x1fff : Nat).testBit k = decide (k < 13) := by
          by_cases hk : k < 13
          · have : ∀ j < 13, (0x1fff : Nat).testBit j = true := by decide
            simp [hk, this k hk]
          · have : (0x1fff : Nat) < 2 ^ k := lt_of_lt_of_le (by decide : 0x1fff < 2 ^ 13) (Nat.pow_le_pow_right (by norm_num) (by omega))
            simp [hk, Nat.testBit_lt_two_pow this]
        rw [h1fff, hand_u]
      have hW0_all : (Finset.univ.filter fun v : Fin 13 => ((mapFam σ1234 L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1 := by
        have heq : (Finset.univ.filter fun v : Fin 13 => ((mapFam σ1234 L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) =
            (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).map σ1234.toEmbedding := by
          ext y; obtain ⟨x, rfl⟩ := σ1234.surjective y
          simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
          have hfc : ((mapFam σ1234 L).filter fun b => b.card = 4 ∧ σ1234 x ∈ b) =
              (L.filter fun b => b.card = 4 ∧ x ∈ b).image (mapBlk σ1234) := by
            ext z; simp only [mem_filter, mapFam, mem_image]
            constructor
            · rintro ⟨⟨a, ha, rfl⟩, hc, hx⟩; exact ⟨a, ⟨ha, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩, rfl⟩
            · rintro ⟨a, ⟨ha, hc, hx⟩, rfl⟩; exact ⟨⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hc, by simpa [mapBlk] using hx⟩
          rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σ1234)]
          exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => (σ1234.injective hzx) ▸ hz⟩
        rw [heq, Finset.card_map]; exact hW0
      intro i j hi hj
      rw [hmiss_bit] at hi hj
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hi hj
      have hv_in_W0 : ∀ (k : Nat) (hk : k < 13), u.testBit k = false →
          (⟨k, hk⟩ : Fin 13) ∈ Finset.univ.filter (fun v : Fin 13 => ((mapFam σ1234 L).filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) := by
        intro k hk huk
        refine mem_filter.mpr ⟨mem_univ _, Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr ?_))⟩
        intro b hb
        obtain ⟨hbL, hbc4, hvk⟩ := mem_filter.mp hb
        have hbm_in : blkMask b ∈ ([0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] : List Nat) :=
          List.mem_toFinset.mp (hL4_all ▸ mem_image.mpr ⟨b, mem_filter.mpr ⟨hbL, hbc4⟩, rfl⟩)
        have hbit_b : (blkMask b).testBit k = true := by rw [blkMask_testBit]; simp [hk, hvk]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hbm_in
        simp only [u, Nat.testBit_or, Bool.or_eq_false_iff] at huk
        rcases hbm_in with h | h | h | h | h | h
        · rw [h] at hbit_b; rw [huk.1.1.1.1.1] at hbit_b; exact absurd hbit_b (by decide)
        · rw [h] at hbit_b; rw [huk.1.1.1.1.2] at hbit_b; exact absurd hbit_b (by decide)
        · rw [h] at hbit_b; rw [huk.1.1.1.2] at hbit_b; exact absurd hbit_b (by decide)
        · rw [h] at hbit_b; rw [huk.1.1.2] at hbit_b; exact absurd hbit_b (by decide)
        · rw [h] at hbit_b; rw [huk.1.2] at hbit_b; exact absurd hbit_b (by decide)
        · rw [h] at hbit_b; rw [huk.2] at hbit_b; exact absurd hbit_b (by decide)
      exact congrArg Fin.val (Finset.card_le_one.mp hW0_all ⟨i, hi.1⟩ (hv_in_W0 i hi.1 hi.2) ⟨j, hj.1⟩ (hv_in_W0 j hj.1 hj.2))
    have hno3_blks : hasThreeDisj6 [0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] = false := by
      cases h : hasThreeDisj6 [0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5'']
      · rfl
      · exfalso
        unfold hasThreeDisj6 at h
        simp only [List.any_eq_true, List.mem_range] at h
        obtain ⟨i, hi, j, hj, h2⟩ := h
        by_cases hji : j ≤ i
        · rw [if_pos hji] at h2; simp at h2
        · rw [if_neg hji] at h2
          simp only [List.any_eq_true, List.mem_range] at h2
          obtain ⟨k, hk, h3⟩ := h2
          by_cases hkj : k ≤ j
          · rw [if_pos hkj] at h3; simp at h3
          · rw [if_neg hkj] at h3
            simp only [Bool.and_eq_true, beq_iff_eq] at h3
            let xs := ([0x000f, 0x00f0, 0x0311, nk6B3Reps.getD o3 0, (nk6B4Reps.getD o4 (99, 0)).2, blkMask B5''] : List Nat)
            have getB : ∀ idx < 6, ∃ B ∈ (mapFam σ1234 L).filter (fun b => b.card = 4), blkMask B = xs.getD idx 0 := by
              intro idx hidx
              have hmem : xs.getD idx 0 ∈ xs.toFinset := List.mem_toFinset.mpr (by
                rw [list_getD_eq_getElem (show idx < xs.length by simpa [xs] using hidx)]; exact List.getElem_mem _)
              exact mem_image.mp (hL4_all.symm ▸ hmem)
            obtain ⟨X1, hX1, hm1⟩ := getB i hi
            obtain ⟨X2, hX2, hm2⟩ := getB j hj
            obtain ⟨X3, hX3, hm3⟩ := getB k hk
            obtain ⟨a1, ha1, rfl⟩ := mem_image.mp (mem_filter.mp hX1).1
            obtain ⟨a2, ha2, rfl⟩ := mem_image.mp (mem_filter.mp hX2).1
            obtain ⟨a3, ha3, rfl⟩ := mem_image.mp (mem_filter.mp hX3).1
            exact hno3 ⟨a1, ha1, a2, ha2, a3, ha3,
              by simpa [mapBlk_card] using (mem_filter.mp hX1).2,
              by simpa [mapBlk_card] using (mem_filter.mp hX2).2,
              by simpa [mapBlk_card] using (mem_filter.mp hX3).2,
              (mapBlk_disjoint σ1234 a1 a2).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm1, hm2]; exact h3.1.1)),
              (mapBlk_disjoint σ1234 a1 a3).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm1, hm3]; exact h3.1.2)),
              (mapBlk_disjoint σ1234 a2 a3).mp ((blkMask_and_eq_zero_iff _ _).mp (by rw [hm2, hm3]; exact h3.2))⟩
    rw [hpair1] at h1
    rw [if_neg (by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq, not_or, not_not, not_lt]
      exact ⟨⟨⟨⟨hne53, hne54⟩, hlin53⟩, hlin54⟩, ho3_le5''⟩)] at h1
    rw [if_neg (by simp only [bne_iff_ne, ne_eq, not_not]; exact hmiss_le1)] at h1
    rw [hno3_blks, if_neg (by decide)] at h1
    simp only [List.any_eq_true, beq_iff_eq] at h1
    obtain ⟨⟨m5', cid, p5⟩, hmem, hm5'⟩ := h1
    exact ⟨cid, p5, hm5' ▸ hmem⟩
  obtain ⟨cid, p5, hp5_mem⟩ := hB5_found
  have hp5_ok_all := List.all_eq_true.mp checkNk6B5Table_ok o4 (List.mem_range.mpr ho4_lt)
  have hp5_ok := List.all_eq_true.mp hp5_ok_all (blkMask B5'', cid, p5) hp5_mem
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hp5_ok
  obtain ⟨⟨hp5_perm, hcid_ok⟩, hp5_maps⟩ := hp5_ok
  rw [hpair1] at hp5_maps
  let σ5 : Equiv.Perm (Fin 13) := permOfList p5 hp5_perm
  let σfin : Equiv.Perm (Fin 13) := σ5 * σ1234
  refine ⟨σfin, cid, hcid_ok, fun m => ?_⟩
  have hLfin4 : ((mapFam σfin L).filter fun b => b.card = 4).card = 6 := by
    rw [mapFam_filter_card σfin L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σfin), hn4]
  have hsub_tgt : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask) ⊆ (nk6TargetMasks cid).toFinset := by
    intro y hy; obtain ⟨b, hb, rfl⟩ := mem_image.mp hy
    obtain ⟨hbL, hbc4⟩ := mem_filter.mp hb
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hbL
    have hmap : mapBlk σfin a = mapBlk σ5 (mapBlk σ1234 a) := mapBlk_mul_eq σ5 σ1234 a
    rw [hmap, blkMask_mapBlk_permOfList, List.mem_toFinset]
    apply hp5_maps
    exact List.mem_toFinset.mp (hL4_all ▸ mem_image.mpr ⟨mapBlk σ1234 a,
      mem_filter.mpr ⟨mem_image.mpr ⟨a, ha, rfl⟩, by simpa [mapBlk_card] using hbc4⟩, rfl⟩)
  have hcard_tgt : (nk6TargetMasks cid).toFinset.card = 6 := by
    have hall : nk6ValidCids.all (fun c => (nk6TargetMasks c).toFinset.card == 6) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hall cid hcid_ok)
  have hcard_img : (((mapFam σfin L).filter fun b => b.card = 4).image blkMask).card = 6 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h), hLfin4]
  have heq_sets := Finset.eq_of_subset_of_card_le hsub_tgt (by omega)
  exact ⟨fun ⟨b, hb, h⟩ => List.mem_toFinset.mp (heq_sets ▸ mem_image.mpr ⟨b, hb, h⟩),
         fun hm => mem_image.mp (heq_sets.symm ▸ List.mem_toFinset.mpr hm)⟩

end E19NonK6

namespace E19NonK6
open Finset E19CertV2 E19K6Bridge
open scoped Classical

def nk6UnionMask (ms : List Nat) : Nat :=
  ms.foldl (fun acc m => acc ||| m) 0

def deg4Mask (ms : List Nat) (v : Nat) : Nat :=
  (ms.filter fun m => m.testBit v).length

def nk6W1Count (ms : List Nat) : Nat :=
  ((List.range 13).filter fun v => deg4Mask ms v == 1).length

def nk6H1Cids : List Nat := [21,22,23,24,25,26]
def nk6H2Cids : List Nat := [9,10,11,12,13,14,15,16,29]
def nk6H3Cids : List Nat := [0,1,2,3,4,5,6,7,8,17,18,28,30]

lemma nk6H1_filter_ok :
    nk6ValidCids.all (fun cid =>
      (nk6UnionMask (nk6TargetMasks cid) != 0x1fff) == nk6H1Cids.contains cid) = true := by decide

lemma nk6H2_filter_ok :
    nk6ValidCids.all (fun cid =>
      (nk6UnionMask (nk6TargetMasks cid) == 0x1fff && nk6W1Count (nk6TargetMasks cid) == 4) == nk6H2Cids.contains cid) = true := by decide

lemma nk6H3_filter_ok :
    nk6ValidCids.all (fun cid =>
      (nk6UnionMask (nk6TargetMasks cid) == 0x1fff && nk6W1Count (nk6TargetMasks cid) != 4) == nk6H3Cids.contains cid) = true := by decide

lemma nk6_unionMask_testBit (ms : List Nat) (v : Fin 13) :
    (nk6UnionMask ms).testBit v.1 = decide (∃ m ∈ ms, m.testBit v.1 = true) := by
  suffices h : ∀ (acc : Nat) (l : List Nat),
      (l.foldl (fun a m => a ||| m) acc).testBit v.1 = (acc.testBit v.1 || decide (∃ m ∈ l, m.testBit v.1 = true)) by
    simpa [nk6UnionMask] using h 0 ms
  intro acc l
  induction l generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_assoc]
    congr 1
    by_cases hx : x.testBit v.1 = true
    · simp [hx]
    · simp only [hx, Bool.false_or, decide_eq_decide]
      constructor
      · rintro ⟨m, hm, hmt⟩; exact ⟨m, List.mem_cons_of_mem _ hm, hmt⟩
      · rintro ⟨m, hm, hmt⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact absurd hmt hx
        · exact ⟨m, hm', hmt⟩

lemma nk6_w0_iff_union_eq {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid) :
    ((Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0) ↔
    nk6UnionMask (nk6TargetMasks cid) = 0x1fff := by
  have hlt13 : nk6UnionMask (nk6TargetMasks cid) < 2 ^ 13 := by
    have hall : nk6ValidCids.all (fun c => nk6UnionMask (nk6TargetMasks c) < 2 ^ 13) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid hcid)
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 13
    · have h1fff : ∀ j < 13, (0x1fff : Nat).testBit j = true := by decide
      rw [h1fff k hk]
      have hnot0 := hall ⟨k, hk⟩
      simp only [mem_filter, mem_univ, true_and, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem, not_forall, not_not] at hnot0
      obtain ⟨b, hbL, hbc4, hvk⟩ := hnot0
      have hbm : blkMask b ∈ nk6TargetMasks cid := (hL4 _).mp ⟨b, mem_filter.mpr ⟨hbL, hbc4⟩, rfl⟩
      rw [nk6_unionMask_testBit _ ⟨k, hk⟩]
      exact decide_eq_true ⟨blkMask b, hbm, by rw [blkMask_testBit]; simp [hk, hvk]⟩
    · have h1 : (nk6UnionMask (nk6TargetMasks cid)).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hlt13 (Nat.pow_le_pow_right (by norm_num) (by omega)))
      have h2 : (0x1fff : Nat).testBit k = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 0x1fff < 2 ^ 13) (Nat.pow_le_pow_right (by norm_num) (by omega)))
      rw [h1, h2]
  · intro heq v hv
    have h1fff : ∀ j < 13, (0x1fff : Nat).testBit j = true := by decide
    have hbit : (nk6UnionMask (nk6TargetMasks cid)).testBit v.1 = true := by rw [heq]; exact h1fff v.1 v.2
    rw [nk6_unionMask_testBit] at hbit
    obtain ⟨m, hm, hmv⟩ := of_decide_eq_true hbit
    obtain ⟨b, hb4, rfl⟩ := (hL4 m).mpr hm
    rw [blkMask_testBit] at hmv
    have hvb : v ∈ b := by simpa [v.2] using hmv
    have hmem : b ∈ L.filter (fun b => b.card = 4 ∧ v ∈ b) :=
      mem_filter.mpr ⟨(mem_filter.mp hb4).1, (mem_filter.mp hb4).2, hvb⟩
    have h0 := (mem_filter.mp hv).2
    have hpos := Finset.card_pos.mpr ⟨b, hmem⟩
    omega

lemma nk6_deg4_eq {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid)
    (v : Fin 13) :
    (L.filter fun b => b.card = 4 ∧ v ∈ b).card = deg4Mask (nk6TargetMasks cid) v.1 := by
  have hnodup : (nk6TargetMasks cid).Nodup := by
    have hall : nk6ValidCids.all (fun c => (nk6TargetMasks c).Nodup) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp hall cid hcid)
  have himg : (L.filter fun b => b.card = 4 ∧ v ∈ b).image blkMask =
      ((nk6TargetMasks cid).filter fun m => m.testBit v.1).toFinset := by
    ext m; simp only [mem_image, mem_filter, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨b, ⟨hbL, hc4, hv⟩, rfl⟩
      exact ⟨(hL4 _).mp ⟨b, mem_filter.mpr ⟨hbL, hc4⟩, rfl⟩, by rw [blkMask_testBit]; simp [v.2, hv]⟩
    · rintro ⟨hm, hbit⟩
      obtain ⟨b, hb4, rfl⟩ := (hL4 m).mpr hm
      rw [blkMask_testBit] at hbit
      exact ⟨b, ⟨(mem_filter.mp hb4).1, (mem_filter.mp hb4).2, by simpa [v.2] using hbit⟩, rfl⟩
  rw [← Finset.card_image_of_injective _ (fun _ _ h => blkMask_inj h), himg,
      List.toFinset_card_of_nodup (hnodup.filter _)]
  rfl

lemma nk6_w1_count_eq {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid) :
    (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card =
    nk6W1Count (nk6TargetMasks cid) := by
  have himg : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).image Fin.val =
      ((List.range 13).filter fun k => deg4Mask (nk6TargetMasks cid) k == 1).toFinset := by
    ext k; simp only [mem_image, mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_filter, List.mem_range, beq_iff_eq]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨v.2, (nk6_deg4_eq hcid hL4 v).symm.trans hv⟩
    · rintro ⟨hk, hd⟩
      exact ⟨⟨k, hk⟩, (nk6_deg4_eq hcid hL4 ⟨k, hk⟩).trans hd, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg,
      List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  rfl

lemma nk6_cid_mem_H1 {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid)
    (hW1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 1) :
    cid ∈ nk6H1Cids := by
  have hne : nk6UnionMask (nk6TargetMasks cid) ≠ 0x1fff := by
    intro h; have := (nk6_w0_iff_union_eq hcid hL4).mpr h; omega
  have hchk := List.all_eq_true.mp nk6H1_filter_ok cid hcid
  rw [bne_iff_ne.mpr hne] at hchk
  simpa [List.contains_iff_mem] using hchk.symm

lemma nk6_cid_mem_H2 {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0)
    (hW1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card = 4) :
    cid ∈ nk6H2Cids := by
  have heq := (nk6_w0_iff_union_eq hcid hL4).mp hW0
  have hw1 := (nk6_w1_count_eq hcid hL4).symm.trans hW1
  have hchk := List.all_eq_true.mp nk6H2_filter_ok cid hcid
  rw [beq_iff_eq.mpr heq, beq_iff_eq.mpr hw1] at hchk
  simpa [List.contains_iff_mem] using hchk.symm

lemma nk6_cid_mem_H3 {L : Finset Block13} {cid : Nat}
    (hcid : cid ∈ nk6ValidCids)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks cid)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0)
    (hW1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≠ 4) :
    cid ∈ nk6H3Cids := by
  have heq := (nk6_w0_iff_union_eq hcid hL4).mp hW0
  have hw1 : nk6W1Count (nk6TargetMasks cid) ≠ 4 := fun h => hW1 ((nk6_w1_count_eq hcid hL4).trans h)
  have hchk := List.all_eq_true.mp nk6H3_filter_ok cid hcid
  rw [beq_iff_eq.mpr heq, bne_iff_ne.mpr hw1] at hchk
  simpa [List.contains_iff_mem] using hchk.symm

end E19NonK6

namespace E19NonK6_H3
open Finset E19CertV2 E19K6Bridge E19RootBridge E19NonK6
open scoped Classical

-- Class 0 (ncands=31, norbs=4, nauts=4)
private def l4_0 : List Nat := [0xf,0xf0,0x701,0x1812,0x924,0x1248]
private def cands_0 : List Nat := [0x1021,0x841,0x881,0x1081,0x222,0x422,0x142,0x442,0x182,0x282,0x482,0x214,0x414,0x444,0x284,0x484,0x1084,0x1404,0x118,0x418,0x428,0x188,0x488,0x888,0xc08,0x1420,0xc40,0x1180,0xa80,0xc80,0x1480]
private def compat_0 (i : Nat) : Nat := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7dfffff6 else (if i < 2 then 0x7bfffff9 else 0x4f7ffff1)) else (if i < 5 then (if i < 4 then 0x37fefff2 else 0x7ffffdcf) else (if i < 6 then 0x7deffb4f else 0x7ffffe3f))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x7bffdb1f else 0x77dff8bf) else (if i < 10 then 0x6fffb8ef else 0x1fbf785f)) else (if i < 13 then (if i < 12 then 0x7fffa7ff else 0x7ff547ff) else (if i < 14 then 0x7bfd4f7f else 0x6ffe35ff)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0x1fbc0bff else 0x37fc3ff7) else (if i < 18 then 0x3dfc4fff else 0x7fd3ffff)) else (if i < 21 then (if i < 20 then 0x7ea3efff else 0x7ca7ffdf) else (if i < 22 then 0x771bfeff else 0x1e077bff))) else (if i < 27 then (if i < 25 then (if i < 24 then 0x4e1ffffb else 0x5a27ffff) else (if i < 26 then 0x3dedffde else 0x5affdf7d)) else (if i < 29 then (if i < 28 then 0x37defef7 else 0x4f7fbdfb) else (if i < 30 then 0xa3f7bfb else 0x15bc7bf7)))))
private def modes_0 : List (List Nat) := [[0,0,1,1,2,3],[0,0,2,3,1,1],[2,0,0,3,1,1],[2,3,0,0,1,1],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,2,0,0,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_0 : List (List Nat) := [[0x7fffffff,0x7fffffff,0x3fb7f977,0x5fff6adb,0x0,0x0,0x0],[0x7fffffff,0x7ffffbff,0x7f7effff,0x7f8f1fff,0x0,0x0,0x0],[0x7fffffff,0x7ffffbff,0x1ffffff,0x7f8f1fff,0x0,0x0,0x0],[0x7fffffff,0x7ffffbff,0x1ffffff,0x7efdffff,0x0,0x0,0x0],[0x7fffffff,0x7f7effff,0x7f8f1fff,0x3fb7f977,0x5fff6adb,0x0,0x0],[0x7fffffff,0x1ffffff,0x7f8f1fff,0x3fb7f977,0x5fff6adb,0x0,0x0],[0x7fffffff,0x1ffffff,0x7efdffff,0x3fb7f977,0x5fff6adb,0x0,0x0],[0x7ffffbff,0x1ffffff,0x7efdffff,0x7f7effff,0x7f8f1fff,0x0,0x0],[0x1ffffff,0x7efdffff,0x7f7effff,0x7f8f1fff,0x3fb7f977,0x5fff6adb,0x0]]
private def auts_0 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,6,5,7,9,8,10,12,11],[4,1,11,12,0,8,9,10,5,6,7,2,3],[4,1,12,11,0,9,8,10,6,5,7,3,2]]
private def chkMode_0 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0xf 0x7f0 0x3f800 0x1fc0000 0xc1800 0x2100031 0x40020c2 0x78e1c70c 0x8240140 0x10004a10 0x675ab4a0 0x35800006 0x4a030009 badCols_0 m U b0 b1 b2
private def r0_0 : Cert := .s 0 0x2a01805 0x918118c 0x4bbf8913 [(9,.s 0 0x2061206 0x4959100c 0xbbf0a8b [(15,.c 0 0x2048006 0x9188208 0xbb4088f),(29,.c 0 0x28190002 0x22060288 0xa3f1a03)]),(14,.s 0 0x20a21014 0x2818018e 0xabe5113 [(22,.c 0 0x21116 0x8401188 0xa06409f),(24,.c 0 0x2221106 0x4900101c 0xb264193),(30,.c 0 0xc1116 0x40105100 0xbc4097)]),(22,.c 0 0x8011112 0x1206118c 0x1a470817),(28,.s 2 0x9380100 0x52278012 0x491f899b [(12,.c 2 0x8301102 0x43110018 0x1925119b)]),(29,.s 0 0x20070012 0x28180188 0xa3f0913 [(12,.c 0 0x8111102 0x20001198 0x2a350013)])]
private def r0_1 : Cert := .s 0 0x12005045 0x4951140c 0x1f35405b [(23,.c 1 0xc114412 0x42944000 0x4e05105b),(29,.c 0 0x28201012 0x20110048 0xa355053)]
private def r0_2 : Cert := .c 1 0x42164402 0xcb06010 0x6f662053
private def r0_3 : Cert := .c 2 0x6a412 0x1810a000 0x31d60853
private def orbs_0 : List (Nat × Nat × Cert) := [(7,0x3a0,r0_0),(12,0x8100c,r0_1),(14,0x6204000,r0_2),(27,0x18102000,r0_3)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_0 : checkModesOk l4_0 cands_0 modes_0 badCols_0 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_0 : checkVmCompatOk cands_0 0xf 0x7f0 0x3f800 0x1fc0000 0xc1800 0x2100031 0x40020c2 0x78e1c70c 0x8240140 0x10004a10 0x675ab4a0 0x35800006 0x4a030009 compat_0 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_0 : checkCandsComplete l4_0 cands_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_0 : checkAutsOk l4_0 cands_0 auts_0 orbs_0 = true := by decide
private lemma nodup_0 : cands_0.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_0 : chkMode_0 2 (((1 <<< cands_0.length) - 1) - (((1 <<< cands_0.length) - 1) &&& foldOrbs orbs_0 0)) 0x21e02c41 0x1230202c 0x61d7887f = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_0_0 : checkCertG chkMode_0 compat_0 0x80 0x7bffdb1f 6 r0_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_0_1 : checkCertG chkMode_0 compat_0 0x1000 0x7ff5445f 6 r0_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_0_2 : checkCertG chkMode_0 compat_0 0x4000 0x6ff62453 6 r0_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_0_3 : checkCertG chkMode_0 compat_0 0x8000000 0x31d6ac53 6 r0_3 = true := by decide
private lemma orbs_ok_0 : checkOrbsG chkMode_0 compat_0 ((1 <<< cands_0.length) - 1) orbs_0 = true := by
  change checkOrbsG chkMode_0 compat_0 0x7fffffff [(7,0x3a0,r0_0),(12,0x8100c,r0_1),(14,0x6204000,r0_2),(27,0x18102000,r0_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffffff &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x7fffffff - 0x80) &&& compat_0 7) = 0x7bffdb1f by decide, orb_ok_0_0, Bool.true_and]
  rw [show (0x7fffffff - (0x7fffffff &&& 0x3a0)) = 0x7ffffc5f by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffc5f &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0x7ffffc5f - 0x1000) &&& compat_0 12) = 0x7ff5445f by decide, orb_ok_0_1, Bool.true_and]
  rw [show (0x7ffffc5f - (0x7ffffc5f &&& 0x8100c)) = 0x7ff7ec53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ff7ec53 &&& (1 <<< 14)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 14) = 0x4000 by decide, show ((0x7ff7ec53 - 0x4000) &&& compat_0 14) = 0x6ff62453 by decide, orb_ok_0_2, Bool.true_and]
  rw [show (0x7ff7ec53 - (0x7ff7ec53 &&& 0x6204000)) = 0x79d7ac53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x79d7ac53 &&& (1 <<< 27)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 27) = 0x8000000 by decide, show ((0x79d7ac53 - 0x8000000) &&& compat_0 27) = 0x31d6ac53 by decide, orb_ok_0_3, Bool.true_and]
  rw [show (0x79d7ac53 - (0x79d7ac53 &&& 0x18102000)) = 0x61c78c53 by decide]
  rfl
private lemma no_targets_0 : noTargetsOrbs orbs_0 = true := by decide
private lemma close_cls_0 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 0)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_0 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_0 vm_ok_0 comp_ok_0 auts_ok_0 nodup_0 root_col_0 orbs_ok_0 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_0 Pt]; decide)

-- Class 1 (ncands=30, norbs=2, nauts=24)
private def l4_1 : List Nat := [0xf,0xf0,0x701,0x1902,0xa14,0x1428]
private def cands_1 : List Nat := [0x1011,0x821,0x841,0x1041,0x881,0x1081,0x412,0x222,0x242,0x442,0x282,0x482,0x124,0x144,0x444,0x1044,0x184,0x484,0x1084,0x118,0x148,0x248,0x848,0x188,0x288,0x888,0x1240,0xc40,0x1280,0xc80]
private def compat_1 (i : Nat) : Nat := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x3fffffd6 else (if i < 2 then 0x3fffffe9 else 0x37bfffe1)) else (if i < 5 then (if i < 4 then 0x3bff7fd2 else 0x1dffffc9) else (if i < 6 then 0x2ffbffc6 else 0x3ffff5bf))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x3ffffa7f else 0x3bdff87f) else (if i < 10 then 0x37ffb4bf else 0x2efff27f)) else (if i < 13 then (if i < 12 then 0x1ffdf1bf else 0x3ffecfff) else (if i < 14 then 0x3fee0fff else 0x37fd1dff)))) else (if i < 22 then (if i < 18 then (if i < 16 then 0x3bfb1ff7 else (if i < 17 then 0x3f78cfff else 0x1ff8b7ff)) else (if i < 20 then (if i < 19 then 0x2ff87fdf else 0x3f67ffff) else (if i < 21 then 0x3f07dfff else 0x3a8ffeff))) else (if i < 26 then (if i < 24 then (if i < 23 then 0x358ffffb else 0x3c66ffff) else (if i < 25 then 0x2c5ffbff else 0x1c3fffef)) else (if i < 28 then (if i < 27 then 0x2bdf7ef7 else 0x17bfbdfb) else (if i < 29 then 0x2afbfbdf else 0x15fdf7ef)))))
private def modes_1 : List (List Nat) := [[0,0,2,3,1,1],[2,0,0,3,1,1],[2,0,3,0,1,1],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,0,2,0,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_1 : List (List Nat) := [[0x3fffffff,0x3fffffff,0x3dbb7fff,0x3eddbfff,0x0,0x0,0x0],[0x3fffffff,0x3fffffff,0x3ffffff,0x3eddbfff,0x0,0x0,0x0],[0x3fffffff,0x3fffffff,0x3ffffff,0x3dbb7fff,0x0,0x0,0x0],[0x3fffffff,0x3dbb7fff,0x3eddbfff,0x3f6ff5d7,0x3ffedaeb,0x0,0x0],[0x3fffffff,0x3ffffff,0x3eddbfff,0x3f6ff5d7,0x3ffedaeb,0x0,0x0],[0x3fffffff,0x3ffffff,0x3dbb7fff,0x3f6ff5d7,0x3ffedaeb,0x0,0x0],[0x3fffffff,0x3ffffff,0x3fffffff,0x3dbb7fff,0x3eddbfff,0x0,0x0],[0x3ffffff,0x3fffffff,0x3dbb7fff,0x3eddbfff,0x3f6ff5d7,0x3ffedaeb,0x0]]
private def auts_1 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,3,2,5,4,6,7,8,10,9,12,11],[0,1,3,2,5,4,7,6,8,10,9,12,11],[1,0,2,3,4,5,6,7,8,11,12,9,10],[1,0,2,3,4,5,7,6,8,11,12,9,10],[1,0,3,2,5,4,6,7,8,12,11,10,9],[1,0,3,2,5,4,7,6,8,12,11,10,9],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,8,9,10,4,5,7,6,1,2,3,11,12],[0,8,10,9,5,4,6,7,1,3,2,12,11],[0,8,10,9,5,4,7,6,1,3,2,12,11],[8,0,9,10,4,5,6,7,1,11,12,2,3],[8,0,9,10,4,5,7,6,1,11,12,2,3],[8,0,10,9,5,4,6,7,1,12,11,3,2],[8,0,10,9,5,4,7,6,1,12,11,3,2],[1,8,11,12,4,5,6,7,0,2,3,9,10],[1,8,11,12,4,5,7,6,0,2,3,9,10],[1,8,12,11,5,4,6,7,0,3,2,10,9],[1,8,12,11,5,4,7,6,0,3,2,10,9],[8,1,11,12,4,5,6,7,0,9,10,2,3],[8,1,11,12,4,5,7,6,0,9,10,2,3],[8,1,12,11,5,4,6,7,0,10,9,3,2],[8,1,12,11,5,4,7,6,0,10,9,3,2]]
private def chkMode_1 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0xfc0 0x7f000 0x3f80000 0x80041 0x1082 0xc70e30c 0x33870c30 0x993000 0x15200580 0x28024a40 0x2a400016 0x14048029 badCols_1 m U b0 b1 b2
private def r1_0 : Cert := .s 2 0xc50181 0x184c8c08 0x4a99dd9 [(9,.s 0 0x322481 0x4ee8008 0x498b699 [(16,.s 0 0x1210089 0x11708400 0x10590699 [(26,.c 0 0x1080210 0x5410000 0x4190691)]),(24,.c 0 0x122090 0x44e8008 0x518b299),(28,.s 0 0x10322000 0xea8088 0x1098b298 [(0,.c 5 0x10e01201 0x9a8280 0x7a3091)])]),(13,.s 4 0x1c400c89 0x12e0908 0x84e2591 [(6,.s 0 0x11222040 0x8e60081 0x1d8821d1 [(3,.c 3 0x11c42048 0x8aa0488 0x190825d0),(10,.c 0 0x4220050 0x8ee0000 0xc882451)]),(23,.c 4 0x14802c09 0x8e60088 0x8442d91)]),(14,.s 0 0x1084c08 0x1c54181 0x4a91dd9 [(20,.c 1 0x1104050 0x15054180 0x151dd9),(28,.c 1 0x84110 0x10605840 0xe919d9)]),(17,.s 1 0x8621401 0x15a28048 0x9d894d9 [(8,.s 1 0x1828048 0x18421001 0x1c89159 [(20,.c 1 0x120050 0x19028008 0x1109159)])]),(20,.s 2 0x148c01 0x1c059048 0x4111dd9 [(24,.c 3 0x8158881 0x5101848 0xc0111d9)]),(24,.c 0 0x5080110 0x1049848 0xc4919d9)]
private def r1_1 : Cert := .c 0 0x11220042 0x222a8080 0x394810c3
private def orbs_1 : List (Nat × Nat × Cert) := [(4,0x912f3c,r1_0),(15,0x3f66c000,r1_1)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_1 : checkModesOk l4_1 cands_1 modes_1 badCols_1 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_1 : checkVmCompatOk cands_1 0x3f 0xfc0 0x7f000 0x3f80000 0x80041 0x1082 0xc70e30c 0x33870c30 0x993000 0x15200580 0x28024a40 0x2a400016 0x14048029 compat_1 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_1 : checkCandsComplete l4_1 cands_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_1 : checkAutsOk l4_1 cands_1 auts_1 orbs_1 = true := by decide
private lemma nodup_1 : cands_1.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_1 : chkMode_1 0 (((1 <<< cands_1.length) - 1) - (((1 <<< cands_1.length) - 1) &&& foldOrbs orbs_1 0)) 0x4834042 0x4e448c 0xc8916ef = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_1_0 : checkCertG chkMode_1 compat_1 0x10 0x1dffffc9 6 r1_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_1_1 : checkCertG chkMode_1 compat_1 0x8000 0x3b6a10c3 6 r1_1 = true := by decide
private lemma orbs_ok_1 : checkOrbsG chkMode_1 compat_1 ((1 <<< cands_1.length) - 1) orbs_1 = true := by
  change checkOrbsG chkMode_1 compat_1 0x3fffffff [(4,0x912f3c,r1_0),(15,0x3f66c000,r1_1)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffff &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x3fffffff - 0x10) &&& compat_1 4) = 0x1dffffc9 by decide, orb_ok_1_0, Bool.true_and]
  rw [show (0x3fffffff - (0x3fffffff &&& 0x912f3c)) = 0x3f6ed0c3 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3f6ed0c3 &&& (1 <<< 15)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 15) = 0x8000 by decide, show ((0x3f6ed0c3 - 0x8000) &&& compat_1 15) = 0x3b6a10c3 by decide, orb_ok_1_1, Bool.true_and]
  rw [show (0x3f6ed0c3 - (0x3f6ed0c3 &&& 0x3f66c000)) = 0x810c3 by decide]
  rfl
private lemma no_targets_1 : noTargetsOrbs orbs_1 = true := by decide
private lemma close_cls_1 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 1)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_1 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_1 vm_ok_1 comp_ok_1 auts_ok_1 nodup_1 root_col_1 orbs_ok_1 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_1 Pt]; decide)

-- Class 2 (ncands=38, norbs=5, nauts=4)
private def l4_2 : List Nat := [0xf,0xf0,0x701,0x1811,0x922,0x1244]
private def cands_2 : List Nat := [0x212,0x412,0x442,0x282,0x482,0x1082,0x1402,0x114,0x414,0x424,0x184,0x484,0x884,0xc04,0x118,0x218,0x418,0x228,0x428,0x1028,0x148,0x448,0x848,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0xc08,0x1408,0x1420,0xc40,0x1180,0xa80,0xc80,0x1480]
private def compat_2 (i : Nat) : Nat := (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3fffff7ff4 else 0x3ffffefea8) else (if i < 3 then 0x3dffdfffa9 else 0x37feffffc6)) else (if i < 6 then (if i < 5 then 0xffdfff781 else 0x1bf7ffff87) else (if i < 7 then 0x1e7fffff89 else (if i < 8 then 0x3fffffba7f else 0x3ffffed47d)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3efffbd4ff else 0x3bff7fe37f) else (if i < 12 then 0xffdffc0ef else (if i < 13 then 0x27fbffc3ff else 0x2dbfffc4ff))) else (if i < 16 then (if i < 15 then 0x3fef6e3f7f else 0x3fdefc3ffe) else (if i < 17 then 0x3f3dda3efd else (if i < 18 then 0x3fdef17fff else 0x3e3dd0fdff))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x3e67f1ffff else 0x3fef0fbfff) else (if i < 22 then 0x3d3d8afffb else 0x3d9b8fffff)) else (if i < 25 then (if i < 24 then 0x3be06fbbff else 0x37d07d7ff7) else (if i < 26 then 0xf305af7ef else (if i < 27 then 0x27903fefff else 0x1b6077ffdf)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x3b6767bfff else 0x379abd7fff) else (if i < 31 then 0x2d199adfff else (if i < 32 then 0x1e25d2ffbf else 0x1e7ff3fdbf))) else (if i < 35 then (if i < 34 then 0x2dbf9fdffb else 0x1be77ffbdf) else (if i < 36 then 0x27daffeff7 else (if i < 37 then 0x5b9ffc7ef else 0xa75fff78f))))))
private def modes_2 : List (List Nat) := [[0,0,2,3,1,1],[2,0,0,3,1,1],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_2 : List (List Nat) := [[0x3fffffffff,0x3ffdfeffff,0x3ff3b7efdf,0x3ffc49f1e3,0x0,0x0,0x0],[0x3fffffffff,0x3ffdfeffff,0xffffffff,0x3ffc49f1e3,0x0,0x0,0x0],[0x3fffffffff,0x3ff3b7efdf,0x3ffc49f1e3,0x1f74de76ff,0x2fb97abfed,0x0,0x0],[0x3fffffffff,0xffffffff,0x3ffc49f1e3,0x1f74de76ff,0x2fb97abfed,0x0,0x0],[0x3ffdfeffff,0xffffffff,0x3f0fffdfbf,0x3ff3b7efdf,0x3ffc49f1e3,0x0,0x0],[0xffffffff,0x3f0fffdfbf,0x3ff3b7efdf,0x3ffc49f1e3,0x1f74de76ff,0x2fb97abfed,0x0]]
private def auts_2 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,4,6,5,7,9,8,10,12,11],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,9,8,10,4,6,5,7,2,1,3,12,11]]
private def chkMode_2 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x7f 0x3f80 0xffffc000 0x1c183 0x1000e0200 0x200700004 0x3c0f801c38 0x410904480 0x821028009 0x33c2252b56 0x1a64403000 0x2598080060 badCols_2 m U b0 b1 b2
private def c2_0 : Cert := .s 2 0x298a504228 0x329a2c2400 0x1b1418620a [(15,.s 2 0x289a500228 0x328a24a400 0x1a1410a20a [(19,.s 1 0x20210a228 0x3040700608 0xa4068a422 [(26,.c 1 0x20030a028 0x2004300208 0x20408a622)]),(30,.c 0 0x2100108208 0x48100628 0x2950008402),(32,.s 0 0x102308408 0x218702028 0xb1c00a402 [(36,.c 0 0x100308408 0x1000700028 0x1118008402)])]),(17,.s 3 0x299a106208 0x22ca620420 0x25470622a [(36,.c 2 0x1098304020 0x180620608 0x111050420a)]),(24,.s 1 0x241600220 0x3111106200 0x1250786422 [(18,.c 0 0x1210046400 0x2000540420 0x3211106002),(31,.c 0 0x1200106200 0x80500620 0x1281006402)]),(29,.s 1 0x2122240400 0x1200346628 0x213818622a [(31,.c 0 0x1200106208 0x80100228 0x12a0006402)]),(30,.c 0 0x2100104208 0x48100628 0x2950084402)]
private def c2_1 : Cert := .s 2 0x2418c08822 0x29803c9808 0x1dde8c1002 [(7,.s 2 0x29804c88a0 0x2418908a0a 0x1dde8c0082 [(12,.s 0 0x242f002a8 0x2100989200 0x27586080aa [(18,.c 2 0x22004090a0 0x241890800a 0x618c400a2),(31,.c 0 0x80900288 0x600d08220 0x68000908a)]),(13,.s 0 0x9823c0088 0x470a028 0xd988ca0a2 [(37,.c 2 0x2804488080 0x201034a008 0x810982082)]),(21,.s 2 0x29080888a0 0x2410208a08 0xd14880282 [(36,.c 0 0x1000280088 0x108208228 0x1510888282)]),(33,.s 0 0x9821c0a88 0x20c108a20 0xf908c80aa [(37,.c 2 0x2200088080 0x2810148208 0xa14900082)])]),(9,.s 0 0x2402908220 0x24cf00208 0x2e5068902a [(31,.c 2 0x680408020 0x1880101208 0x1e04809002),(36,.c 0 0x308208 0x1000780028 0x1418888202)]),(13,.s 0 0x230a028 0x9847c0008 0xd988ca022 [(37,.c 0 0xb42008 0x2004648008 0x281098a002)]),(33,.s 0 0x202108820 0x9841c1808 0xf988c802a [(37,.c 2 0x2210089000 0x2800148008 0xa14900002)])]
private def r2_0 : Cert := .s 3 0x2bca6000a8 0x309b907a00 0x12547078aa [(10,c2_0),(15,c2_1),(17,.s 3 0x2bca6000a8 0x209a126a00 0x254f062aa [(12,.s 0 0x2426200a8 0x2100125000 0x2758f040aa [(9,.s 1 0x242f002a8 0x2498900200 0x2d86210aa [(14,.c 2 0x26ca601020 0x208a024208 0x64060422a)]),(31,.c 0 0x200904088 0x80d01020 0x68002508a)]),(34,.s 0 0x982100a88 0x1204506a00 0x1f8002608a [(21,.c 1 0x1004200088 0x900206a08 0x1404026a82),(30,.c 0 0x900104a88 0x40100a00 0xd4002408a)]),(36,.s 0 0x1000320088 0x100704228 0x1118824282 [(31,.c 0 0x1000904280 0x80d00228 0x108002408a)])]),(18,.s 1 0x1010147808 0x26204400a8 0x303dd078a2 [(35,.s 0 0x800140880 0x218906820 0xe10c46082 [(37,.c 0 0x2000044080 0x200c42000 0x2a10906082)])]),(19,.s 1 0x1002983a00 0x2640f002a8 0x1a656838aa [(14,.s 0 0x3003004a08 0x641681228 0x3e64604822 [(13,.c 0 0x2206028 0x2400680008 0x2c25406022)])]),(29,.s 1 0x202b002a8 0x3110907a00 0x16302078aa [(27,.s 0 0x1000107a00 0x208300a88 0x122020708a [(32,.c 1 0x120300088 0x1200307808 0x128007882)]),(31,.c 3 0x6a00000a0 0x1080107a08 0x10208078a2)]),(34,.s 3 0xfc2600000 0x1083307a08 0x1644507802 [(7,.s 0 0x182100a88 0x644701a00 0xfc160008a [(13,.c 0 0x182300088 0x404702008 0xd81002082),(36,.c 1 0x81200288 0x1101100208 0x1480700082)])])]
private def r2_1 : Cert := .s 0 0x9838d008c 0x42dc00224 0x1db05c3aa9 [(10,.s 2 0x209a502229 0x29af020404 0x975152209 [(19,.c 4 0x3000480421 0x865402024 0x82518060d),(36,.c 4 0x1108500229 0xb9000024 0x12156060d)]),(17,.s 0 0x40a830204 0x9804200ac 0x1d98903a89 [(26,.c 0 0x18003008c 0x2404020024 0x2590102aa9),(30,.s 1 0x10121805 0xd08820204 0x458901aa9 [(37,.c 0 0x2000820084 0x810901204 0x2850120289)]),(37,.c 0 0x80003008c 0x2000421004 0x2810d02289)]),(30,.s 1 0x901900204 0x2411881805 0x950181aa9 [(27,.c 0 0x800100a84 0x108101a00 0x94000108d)]),(37,.c 0 0x82505028c 0x20004c1208 0x2835d02085)]
private def r2_2 : Cert := .s 0 0x618812011 0xc02c1410 0xffda42481 [(22,.c 0 0x901010090 0x804c1410 0xd998c3481)]
private def r2_3 : Cert := .c 0 0x66250480 0x980641420 0x1bf4083081
private def r2_4 : Cert := .c 0 0x21802504c0 0x4240400 0x23900820c9
private def orbs_2 : List (Nat × Nat × Cert) := [(1,0xc102,r2_0),(2,0x120204,r2_1),(4,0x1800810,r2_2),(5,0xc00001020,r2_3),(26,0x300c000000,r2_4)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_2 : checkModesOk l4_2 cands_2 modes_2 badCols_2 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_2 : checkVmCompatOk cands_2 0x0 0x7f 0x3f80 0xffffc000 0x1c183 0x1000e0200 0x200700004 0x3c0f801c38 0x410904480 0x821028009 0x33c2252b56 0x1a64403000 0x2598080060 compat_2 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_2 : checkCandsComplete l4_2 cands_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_2 : checkAutsOk l4_2 cands_2 auts_2 orbs_2 = true := by decide
private lemma nodup_2 : cands_2.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_2 : chkMode_2 3 (((1 <<< cands_2.length) - 1) - (((1 <<< cands_2.length) - 1) &&& foldOrbs orbs_2 0)) 0x1a9a292001 0x1a36106c8 0x3784c24c1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_2_0 : checkCertG chkMode_2 compat_2 0x2 0x3ffffefea8 6 r2_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_2_1 : checkCertG chkMode_2 compat_2 0x4 0x3dffdf3ea9 6 r2_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_2_2 : checkCertG chkMode_2 compat_2 0x10 0xffded3481 6 r2_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_2_3 : checkCertG chkMode_2 compat_2 0x20 0x1bf66d3481 6 r2_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_2_4 : checkCertG chkMode_2 compat_2 0x4000000 0x23902d24c9 6 r2_4 = true := by decide
private lemma orbs_ok_2 : checkOrbsG chkMode_2 compat_2 ((1 <<< cands_2.length) - 1) orbs_2 = true := by
  change checkOrbsG chkMode_2 compat_2 0x3fffffffff [(1,0xc102,r2_0),(2,0x120204,r2_1),(4,0x1800810,r2_2),(5,0xc00001020,r2_3),(26,0x300c000000,r2_4)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0x3fffffffff - 0x2) &&& compat_2 1) = 0x3ffffefea8 by decide, orb_ok_2_0, Bool.true_and]
  rw [show (0x3fffffffff - (0x3fffffffff &&& 0xc102)) = 0x3fffff3efd by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffff3efd &&& (1 <<< 2)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 2) = 0x4 by decide, show ((0x3fffff3efd - 0x4) &&& compat_2 2) = 0x3dffdf3ea9 by decide, orb_ok_2_1, Bool.true_and]
  rw [show (0x3fffff3efd - (0x3fffff3efd &&& 0x120204)) = 0x3fffed3cf9 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffed3cf9 &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x3fffed3cf9 - 0x10) &&& compat_2 4) = 0xffded3481 by decide, orb_ok_2_2, Bool.true_and]
  rw [show (0x3fffed3cf9 - (0x3fffed3cf9 &&& 0x1800810)) = 0x3ffe6d34e9 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffe6d34e9 &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0x3ffe6d34e9 - 0x20) &&& compat_2 5) = 0x1bf66d3481 by decide, orb_ok_2_3, Bool.true_and]
  rw [show (0x3ffe6d34e9 - (0x3ffe6d34e9 &&& 0xc00001020)) = 0x33fe6d24c9 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x33fe6d24c9 &&& (1 <<< 26)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 26) = 0x4000000 by decide, show ((0x33fe6d24c9 - 0x4000000) &&& compat_2 26) = 0x23902d24c9 by decide, orb_ok_2_4, Bool.true_and]
  rw [show (0x33fe6d24c9 - (0x33fe6d24c9 &&& 0x300c000000)) = 0x3f26d24c9 by decide]
  rfl
private lemma no_targets_2 : noTargetsOrbs orbs_2 = true := by decide
private lemma close_cls_2 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 2)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_2 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_2 vm_ok_2 comp_ok_2 auts_ok_2 nodup_2 root_col_2 orbs_ok_2 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_2 Pt]; decide)

-- Class 3 (ncands=37, norbs=9, nauts=2)
private def l4_3 : List Nat := [0xf,0xf0,0x701,0x1812,0x924,0x1244]
private def cands_3 : List Nat := [0x1021,0x841,0x881,0x1081,0x222,0x422,0x142,0x442,0x182,0x282,0x482,0x414,0x484,0x118,0x218,0x418,0x228,0x428,0x1028,0x148,0x448,0x848,0x188,0x288,0x488,0x888,0x1088,0x1108,0xa08,0xc08,0x1408,0x1420,0xc40,0x1180,0xa80,0xc80,0x1480]
private def compat_3 (i : Nat) : Nat := (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1f7ffbfff6 else 0x1effdffff9) else (if i < 3 then 0x13fdfffff1 else 0xdfbfffff2)) else (if i < 6 then (if i < 5 then 0x1ffffefdcf else 0x1f7ffdfb4f) else (if i < 7 then 0x1ffff7fe3f else (if i < 8 then 0x1effeffb1f else 0x1dffbff8bf)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x1bff7ff8ef else 0x7feffe85f) else (if i < 12 then 0x1fffff67ff else 0x7feffe3ff)) else (if i < 15 then (if i < 14 then 0x1ff7b71fff else 0x1fef7e1fff) else (if i < 16 then 0x1f9eed17ff else (if i < 17 then 0x1fef78bfef else 0x1f1ee87fdf))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0x1f33f8fffe else 0x1ff787dfbf) else (if i < 21 then 0x1e9ec57f7f else 0x1ecdc7fffd)) else (if i < 24 then (if i < 23 then 0x1df037deff else 0x1be83ebdff) else (if i < 25 then 0x7982d6bff else (if i < 26 then 0x13c81ffffb else 0xdb03bfff7)))) else (if i < 32 then (if i < 29 then (if i < 28 then 0x1db3b3dfff else 0x1bcd5ebfff) else (if i < 30 then 0x168ccd7fff else (if i < 31 then 0xf12e97fff else 0xf3ff9ffde))) else (if i < 34 then (if i < 33 then 0x16dfcfff7d else 0xdf3bffef7) else (if i < 35 then 0x13ed7ffdfb else (if i < 36 then 0x2dcffebfb else 0x53affebf7))))))
private def modes_3 : List (List Nat) := [[0,0,1,1,2,3],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,2,0,0,3,4],[0,1,2,3,4,5]]
private def badCols_3 : List (List Nat) := [[0x1fffffffff,0x1fffffffff,0xfba6f3977,0x17dcbd5adb,0x0,0x0,0x0],[0x1fffffffff,0x1ff9dbffff,0x1ffe24efff,0xfba6f3977,0x17dcbd5adb,0x0,0x0],[0x1fffffffff,0x7fffffff,0x1ffe24efff,0xfba6f3977,0x17dcbd5adb,0x0,0x0],[0x1fffffffff,0x7fffffff,0x1f87ffffff,0xfba6f3977,0x17dcbd5adb,0x0,0x0],[0x7fffffff,0x1f87ffffff,0x1ff9dbffff,0x1ffe24efff,0xfba6f3977,0x17dcbd5adb,0x0]]
private def auts_3 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,6,5,7,9,8,10,12,11]]
private def chkMode_3 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0xf 0x7f0 0x1800 0x7fffe000 0xe800 0x80070031 0x1003800c2 0x1e07c0170c 0x208482140 0x410814210 0x19e1129ca0 0xd32200006 0x12cc040009 badCols_3 m U b0 b1 b2
private def c3_0 : Cert := .s 0 0x20c40a814 0x1010a0f484 0x12dc661d50 [(0,.s 0 0x1082c0c5 0x104d4aa014 0x338f861d1 [(10,.s 0 0x30c40a014 0x6012e404 0x37cd20851 [(19,.c 2 0x354004401 0x44880814 0x300acc15),(21,.c 0 0x20c40a814 0x4082e044 0x24c620c51)]),(11,.s 0 0x8482814 0x1365302104 0x338f849d1 [(17,.s 0 0x108422014 0x1204220904 0x318e069d1 [(19,.c 0 0x10000a0014 0x304824084 0x1314080911)])]),(12,.s 0 0x80ab014 0x364328104 0x338b871d1 [(22,.c 0 0x120220014 0x40528084 0x1306050d1)])]),(19,.s 0 0x103102d400 0xe5868180 0x10d00c5d14 [(32,.s 0 0x100068104 0x10d582c004 0x1908c5910 [(10,.s 0 0x304028004 0x9082c404 0x394880810 [(18,.c 1 0x300044410 0x10884c00 0x310808814),(30,.c 0 0x10804400 0x340000400 0x310884814)]),(33,.c 3 0x300885810 0xd0844004 0xc10e9814)]),(33,.s 0 0x231000400 0xc1864484 0x2f00e1814 [(15,.c 1 0x200040490 0x90881480 0x290808014)])]),(20,.s 0 0x80042144 0x1010107404 0x129c445d50 [(23,.s 0 0x200102500 0x80842444 0x288141954 [(36,.c 0 0x800940 0x8140104 0x1008842854)])]),(24,.c 0 0x81040044 0x211204980 0x398242954),(29,.c 0 0xa0040144 0x1020807580 0x128c443c54),(32,.s 0 0xc006a144 0x101000fc04 0x3dc461950 [(23,.c 2 0x1308001c10 0x10c0860540 0xc806b954)])]
private def r3_0 : Cert := .s 0 0x30c4020a4 0x105111f064 0x139c6952c1 [(4,c3_0),(8,.s 0 0x30229901 0x116583c180 0x118a978a5 [(18,.s 1 0x1121340100 0x10118850a0 0x130b0e1a4 [(11,.s 1 0x1011240900 0x1101984080 0x110a069a4 [(29,.c 0 0x20002024 0x10008860a4 0x10200c0900)])]),(20,.s 0 0xc002824 0x1000113024 0x109c015901 [(23,.c 0 0x8003824 0x1000102124 0x88901901)]),(31,.s 0 0x808b804 0x10581e084 0x198295980 [(29,.c 0 0xa0082104 0x2c804180 0x8c093804)])]),(10,.s 0 0x320328004 0x804ae405 0x3b0f92841 [(18,.c 1 0x10844c40 0x320784400 0x330b0a844),(26,.s 0 0x10038844 0x124328004 0x130316c41 [(19,.s 0 0x1003c404 0x124028004 0x130094c01 [(31,.c 0 0xa0088004 0x12400c400 0x194090804)]),(31,.s 0 0x120302400 0x14012c40 0x1b0314844 [(15,.c 0 0x80208004 0x104008404 0x194210040)])]),(27,.c 3 0x1a0304401 0x18814c40 0x130b38845),(30,.s 0 0x300402004 0x50812844 0x310e90c41 [(14,.c 0 0x300400004 0x40004444 0x340680841)])]),(11,.s 0 0x10830864 0xc11a2225 0x39cc92ac1 [(14,.s 0 0x120320225 0x10800a40e4 0x13ac780a41 [(18,.s 0 0x21380200 0x12214040a0 0x2007c0ae4 [(32,.c 0 0x100440220 0x1201404020 0x3000c4a44)]),(24,.c 0 0x3080000a4 0x1280a24 0x388284ac1),(30,.c 0 0x300200024 0x40480a24 0x3006848c1)]),(18,.s 0 0x120502220 0x10014420e4 0x330340ac4 [(19,.c 3 0x1201880a00 0x131840080 0x1000c0aa4),(23,.c 0 0x320302024 0x10008020a4 0x1320340840)]),(21,.s 0 0x80202225 0x124d4020a4 0x288e10ac1 [(17,.c 3 0x1204a00a81 0xc8200c4 0x622a45)]),(29,.s 0 0x2284000a0 0x10a4082201 0x288492ae5 [(23,.c 0 0x208002824 0x10808820a4 0x12a8080841)]),(36,.c 0 0x10830864 0x11084220a4 0x118d92ac1)]),(17,.s 0 0x30c420084 0x10008a2204 0x131c4870c1 [(21,.s 0 0x25045 0x8c22284 0x12086070c1 [(26,.c 0 0x202204 0x4022084 0x225241)])]),(18,.s 0 0x1010407020 0x32070a220 0x13302450c4 [(19,.s 0 0x1000089004 0x21180c0a4 0x13100c52a0 [(29,.c 0 0x220000024 0x8442a4 0x12200c1200)]),(23,.c 0 0x32030a004 0x100080a0a4 0x320b410e0),(24,.c 0 0x100202224 0x211006024 0x3102442c0)]),(23,.s 2 0x10c09080c1 0x360389000 0x320a020e5 [(27,.s 0 0xa0800041 0x1020309000 0x1088a010e5 [(32,.c 0 0x108000024 0x1000009024 0x1188801041)])]),(29,.s 0 0x22c400080 0x1020015240 0x128c4970e4 [(0,.s 0 0x1000017064 0xc4820a4 0x1028495241 [(33,.c 0 0x13064 0x2200060a4 0x220091241)])])]
private def r3_1 : Cert := .s 0 0x4a00aa301 0x106182c180 0x16cd482a13 [(12,.s 1 0x20cc44092 0x480897281 0x6a84aa313 [(21,.s 0 0x20b001 0x4c086e280 0x6cc661211 [(8,.s 0 0x448068100 0x8482e181 0x4c8247011 [(16,.c 0 0x1b000 0x44c00a080 0x4c8211101)]),(16,.c 1 0x4c0208201 0x24c019280 0x68c402081)]),(25,.s 0 0x202010080 0xc206c302 0x2c80f3392 [(0,.c 0 0x200034102 0x480ab310 0x20a097093)]),(28,.s 0 0xc0068302 0xc4aa090 0xd84c3313 [(33,.s 0 0x210020080 0xc00a8201 0x290083093 [(18,.c 0 0x8b010 0x21000a080 0x2100c1212)])]),(30,.c 0 0x200410112 0x440c04380 0x640093213)]),(16,.s 0 0xc2a002080 0x18e7280201 0x688292b83 [(15,.s 0 0x80288301 0xc0c008180 0x1e88290203 [(22,.c 0 0x1080600002 0x800418200 0x1c80210083),(25,.c 0 0x1200018102 0x8088380 0x128a090203)]),(22,.c 2 0x14c0400081 0x1040210a02 0x820600a83)]),(18,.s 0 0x823482010 0x823844b82 0x12106c2b12 [(15,.s 1 0x412848280 0x1200688212 0x1612a00192 [(35,.c 1 0x848292 0x210e80180 0xa10208312)]),(34,.c 0 0x21482010 0x1421044080 0x6006c2992)]),(21,.s 0 0x880202101 0xa0cc06890 0x6cc628b11 [(24,.c 0 0x209000010 0x481006080 0x688202b11),(36,.c 0 0x842a110 0x140082c180 0x408e02a91)]),(25,.s 0 0x208028912 0x10800ae300 0x28a082a93 [(30,.c 0 0x202000812 0x42004180 0x240082b13)]),(28,.s 0 0x880022302 0x184d482810 0x984a0b93 [(15,.c 3 0x1884080281 0x21c400092 0x288488313),(33,.s 0 0x41020212 0x8010a2081 0xa50082a13 [(31,.c 0 0x881082000 0xa11000080 0x290082a12)])]),(35,.c 0 0x20c428912 0xc082c380 0xacc482a13)]
private def r3_2 : Cert := .s 0 0xa20122500 0x1cd7802441 0x6b2b21953 [(9,.s 0 0x810003841 0x1b65302000 0x3b0361a43 [(16,.s 0 0x8a2002201 0x1b67200002 0x380213a43 [(20,.c 0 0x800013802 0x1a04102200 0x1286011843)]),(25,.c 2 0x340041a41 0x10c0122202 0x1082043843)]),(16,.c 0 0x800013c02 0x1b65302500 0x7a2311943),(18,.s 0 0xb20302010 0x1c13802c40 0x732b40952 [(12,.s 0 0x422040040 0x322b00100 0x700343152 [(28,.c 0 0x41140 0x210100100 0x310043052)])]),(32,.s 0 0x412802c41 0x10c1022500 0x796820951 [(12,.c 0 0x23110 0x344020100 0x792803051)])]
private def r3_3 : Cert := .s 0 0x30c420102 0x412820f41 0x171ee81853 [(35,.c 0 0x20c420912 0x10a20300 0xa1c680853)]
private def r3_4 : Cert := .s 0 0x1823281010 0xc33808a40 0x1410ac1d52 [(22,.c 0 0xc20040840 0x1830209600 0x1510641c52),(32,.s 0 0x412808840 0x1001089410 0x5128c1b50 [(33,.c 1 0x300040610 0x412881e40 0x713808850)]),(33,.s 0 0xc23040840 0xa23808212 0x6002c9c52 [(28,.c 1 0x200048e12 0x10081640 0xa11008852)])]
private def r3_5 : Cert := .s 0 0x228008912 0x1860089500 0xa88881c53 [(32,.c 2 0x10c0808841 0x348089010 0x308800d51)]
private def r3_6 : Cert := .s 2 0x78c008212 0x10099b40 0xb3f010952 [(10,.s 0 0x32c008012 0x30018c00 0x79c090852 [(25,.c 0 0x82008040 0x8088c00 0x38a090852)])]
private def r3_7 : Cert := .c 0 0x220018112 0x106d009500 0x608091c53
private def r3_8 : Cert := .c 0 0x1020010112 0x28088300 0x101a090853
private def orbs_3 : List (Nat × Nat × Cert) := [(2,0xc,r3_0),(7,0xa0,r3_1),(13,0x6000,r3_2),(17,0x120000,r3_3),(18,0x240000,r3_4),(23,0xc00000,r3_5),(31,0x180000000,r3_6),(34,0x600000000,r3_7),(36,0x1800000000,r3_8)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_3 : checkModesOk l4_3 cands_3 modes_3 badCols_3 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_3 : checkVmCompatOk cands_3 0xf 0x7f0 0x1800 0x7fffe000 0xe800 0x80070031 0x1003800c2 0x1e07c0170c 0x208482140 0x410814210 0x19e1129ca0 0xd32200006 0x12cc040009 compat_3 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_3 : checkCandsComplete l4_3 cands_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_3 : checkAutsOk l4_3 cands_3 auts_3 orbs_3 = true := by decide
private lemma nodup_3 : cands_3.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_3 : chkMode_3 0 (((1 <<< cands_3.length) - 1) - (((1 <<< cands_3.length) - 1) &&& foldOrbs orbs_3 0)) 0x833010940 0x863389601 0x21c691d73 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_0 : checkCertG chkMode_3 compat_3 0x4 0x13fdfffff1 6 r3_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_1 : checkCertG chkMode_3 compat_3 0x80 0x1effeffb13 6 r3_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_2 : checkCertG chkMode_3 compat_3 0x2000 0x1ff7b71f53 6 r3_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_3 : checkCertG chkMode_3 compat_3 0x20000 0x1f1ee81f53 6 r3_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_4 : checkCertG chkMode_3 compat_3 0x40000 0x1f33e89f52 6 r3_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_5 : checkCertG chkMode_3 compat_3 0x800000 0x1be8089d53 6 r3_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_6 : checkCertG chkMode_3 compat_3 0x80000000 0xf3f099f52 6 r3_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_7 : checkCertG chkMode_3 compat_3 0x400000000 0x126d099d53 6 r3_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_3_8 : checkCertG chkMode_3 compat_3 0x1000000000 0x3a098b53 6 r3_8 = true := by decide
private lemma orbs_ok_3 : checkOrbsG chkMode_3 compat_3 ((1 <<< cands_3.length) - 1) orbs_3 = true := by
  change checkOrbsG chkMode_3 compat_3 0x1fffffffff [(2,0xc,r3_0),(7,0xa0,r3_1),(13,0x6000,r3_2),(17,0x120000,r3_3),(18,0x240000,r3_4),(23,0xc00000,r3_5),(31,0x180000000,r3_6),(34,0x600000000,r3_7),(36,0x1800000000,r3_8)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffff &&& (1 <<< 2)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 2) = 0x4 by decide, show ((0x1fffffffff - 0x4) &&& compat_3 2) = 0x13fdfffff1 by decide, orb_ok_3_0, Bool.true_and]
  rw [show (0x1fffffffff - (0x1fffffffff &&& 0xc)) = 0x1ffffffff3 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffff3 &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x1ffffffff3 - 0x80) &&& compat_3 7) = 0x1effeffb13 by decide, orb_ok_3_1, Bool.true_and]
  rw [show (0x1ffffffff3 - (0x1ffffffff3 &&& 0xa0)) = 0x1fffffff53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffff53 &&& (1 <<< 13)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 13) = 0x2000 by decide, show ((0x1fffffff53 - 0x2000) &&& compat_3 13) = 0x1ff7b71f53 by decide, orb_ok_3_2, Bool.true_and]
  rw [show (0x1fffffff53 - (0x1fffffff53 &&& 0x6000)) = 0x1fffff9f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffff9f53 &&& (1 <<< 17)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 17) = 0x20000 by decide, show ((0x1fffff9f53 - 0x20000) &&& compat_3 17) = 0x1f1ee81f53 by decide, orb_ok_3_3, Bool.true_and]
  rw [show (0x1fffff9f53 - (0x1fffff9f53 &&& 0x120000)) = 0x1fffed9f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffed9f53 &&& (1 <<< 18)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 18) = 0x40000 by decide, show ((0x1fffed9f53 - 0x40000) &&& compat_3 18) = 0x1f33e89f52 by decide, orb_ok_3_4, Bool.true_and]
  rw [show (0x1fffed9f53 - (0x1fffed9f53 &&& 0x240000)) = 0x1fffc99f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffc99f53 &&& (1 <<< 23)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 23) = 0x800000 by decide, show ((0x1fffc99f53 - 0x800000) &&& compat_3 23) = 0x1be8089d53 by decide, orb_ok_3_5, Bool.true_and]
  rw [show (0x1fffc99f53 - (0x1fffc99f53 &&& 0xc00000)) = 0x1fff099f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fff099f53 &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0x1fff099f53 - 0x80000000) &&& compat_3 31) = 0xf3f099f52 by decide, orb_ok_3_6, Bool.true_and]
  rw [show (0x1fff099f53 - (0x1fff099f53 &&& 0x180000000)) = 0x1e7f099f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1e7f099f53 &&& (1 <<< 34)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 34) = 0x400000000 by decide, show ((0x1e7f099f53 - 0x400000000) &&& compat_3 34) = 0x126d099d53 by decide, orb_ok_3_7, Bool.true_and]
  rw [show (0x1e7f099f53 - (0x1e7f099f53 &&& 0x600000000)) = 0x187f099f53 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x187f099f53 &&& (1 <<< 36)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 36) = 0x1000000000 by decide, show ((0x187f099f53 - 0x1000000000) &&& compat_3 36) = 0x3a098b53 by decide, orb_ok_3_8, Bool.true_and]
  rw [show (0x187f099f53 - (0x187f099f53 &&& 0x1800000000)) = 0x7f099f53 by decide]
  rfl
private lemma no_targets_3 : noTargetsOrbs orbs_3 = true := by decide
private lemma close_cls_3 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 3)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_3 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_3 vm_ok_3 comp_ok_3 auts_ok_3 nodup_3 root_col_3 orbs_ok_3 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_3 Pt]; decide)

-- Class 4 (ncands=37, norbs=6, nauts=4)
private def l4_4 : List Nat := [0xf,0xf0,0x701,0x1812,0x924,0x1228]
private def cands_4 : List Nat := [0x841,0x1041,0x881,0x1081,0x422,0x142,0x242,0x442,0x182,0x282,0x482,0x214,0x414,0x244,0x444,0x1044,0x284,0x484,0x1084,0x1404,0x118,0x418,0x148,0x448,0x848,0x188,0x488,0x888,0xc08,0x1140,0xa40,0xc40,0x1440,0x1180,0xa80,0xc80,0x1480]
private def compat_4 (i : Nat) : Nat := (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x1f3efffff8 else 0x1edfff7ff4) else (if i < 3 then 0x13f7fffff2 else 0xdfffbfff1)) else (if i < 6 then (if i < 5 then 0x1ffffffb6f else 0x1fdfbffe1f) else (if i < 7 then 0x1fbfffdd1f else (if i < 8 then 0x1e7f7fbb0f else 0x1dfdfff8df)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0x1bfffef8bf else 0x7fbfdf86f) else (if i < 12 then 0x1ffffec7ff else 0x1fffd5a7ff)) else (if i < 15 then (if i < 14 then 0x1fbffe17bf else 0x1e7f750f7f) else (if i < 16 then 0x1edff31ffd else (if i < 17 then 0x1bfff8d5ff else 0x7fbf0abff))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0xdfff07ff7 else 0xefff12fff) else (if i < 21 then 0x1ffd8fffff else 0x1feb4fefff)) else (if i < 24 then (if i < 23 then 0x1fdc2fffdf else 0x1e6a1fbf7f) else (if i < 25 then 0x1f263ffffe else (if i < 26 then 0x1df1affeff else 0x7e15dfbff)))) else (if i < 32 then (if i < 29 then (if i < 28 then 0x13e0fffffb else 0x17625fffff) else (if i < 30 then 0x1cdfbf7fdd else (if i < 31 then 0x1b3effdfbe else 0x162e7fbf7e))) else (if i < 34 then (if i < 33 then 0xe5f773f7d else 0xdddfbfef7) else (if i < 35 then 0x13b7fefdfb else (if i < 36 then 0x363fdfbfb else 0x4fbf1fbf7))))))
private def modes_4 : List (List Nat) := [[0,0,1,1,2,3],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,2,0,0,3,4],[0,1,2,3,4,5]]
private def badCols_4 : List (List Nat) := [[0x1fffffffff,0x1fffffffff,0xefb5ff935,0x177ffdaa5a,0x0,0x0,0x0],[0x1fffffffff,0x1ff6fb7fff,0x1ff93c9fff,0xefb5ff935,0x177ffdaa5a,0x0,0x0],[0x1fffffffff,0x1fffffff,0x1ff93c9fff,0xefb5ff935,0x177ffdaa5a,0x0,0x0],[0x1fffffffff,0x1fffffff,0x1feff7ffff,0xefb5ff935,0x177ffdaa5a,0x0,0x0],[0x1fffffff,0x1feff7ffff,0x1ff6fb7fff,0x1ff93c9fff,0xefb5ff935,0x177ffdaa5a,0x0]]
private def auts_4 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,3,2,4,5,6,7,9,8,10,12,11],[0,1,3,2,4,5,7,6,9,8,10,12,11]]
private def chkMode_4 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0xf 0x7f0 0xff800 0x1ff00000 0x301800 0x10 0x1e1c0e0e3 0x1e0e07070c 0x222500120 0x440012a40 0x1994aa5490 0xcd9000005 0x13200c800a badCols_4 m U b0 b1 b2
private def c4_0 : Cert := .s 0 0x202003911 0x500b8d309 0xf1e18ea70 [(16,.s 0 0x81c001161 0x102b8d109 0x93e59c070 [(33,.s 0 0xa00001021 0x90c28c060 0x30859d011 [(23,.c 0 0x808088020 0xa00801060 0x208199051),(28,.s 0 0x210005040 0x100485020 0x210590071 [(15,.c 0 0x10009020 0x200001061 0x210518011)])]),(36,.c 1 0x100a508050 0x1030a14060 0x32711131)]),(17,.s 0 0x202020921 0x110a22268 0x63a20a959 [(20,.s 0 0x210820901 0x528028241 0x73890a918 [(5,.c 0 0x210020809 0x508820221 0x61810a838)]),(22,.c 0 0x210022101 0x508228241 0x71840a918)]),(18,.s 2 0x520740250 0x81e206a60 0x81c541931 [(23,.c 0 0xc20001121 0x941341 0xc2a142870)]),(22,.s 0 0x400485300 0x81c20f148 0xe1c48aa11 [(32,.c 0 0x81c003901 0x300201349 0xe1c602858),(36,.c 0 0x1800f100 0x1000205b41 0x141840a811)]),(29,.s 0 0x1804003141 0x400b85309 0x1c2c186a50 [(25,.s 2 0xc20a00a18 0x1002a86240 0x1000081859 [(28,.c 0 0x400085201 0x1030001049 0x432086a10)]),(28,.c 0 0x400185301 0x1030001149 0x430186a10)]),(36,.s 0 0x400a01301 0x1018001961 0x41ab0aa30 [(14,.c 0 0x18004120 0x1400304340 0x41a300a31)])]
private def r4_0 : Cert := .s 0 0x5001ad201 0x1214a61049 0x730fdca28 [(4,c4_0),(7,.s 0 0x81c003901 0x10005e1189 0x1c3c7eaa00 [(16,.s 2 0x1202188088 0x83c410088 0x83e189101 [(21,.c 2 0x180a088088 0x220610088 0x22a288101)]),(25,.s 2 0xc30208288 0x10020c2088 0x10102e9201 [(11,.s 0 0x18000e0000 0xc20228288 0x14222c8a01 [(28,.s 0 0x30028201 0x14000a0009 0x432088a80 [(18,.c 0 0x10040001 0x420000281 0x432040a00)])])]),(33,.c 0 0x81c02b001 0x4007a1201 0xe1c58a880)]),(8,.s 2 0x15203e0049 0x81ce12848 0x181c1e7901 [(15,.s 0 0x10811901 0x1000721149 0x1c18d38800 [(26,.c 0 0x400109101 0x4001149 0x404518800)])]),(10,.s 0 0x20411821 0x50808d401 0x73869e868 [(18,.s 0 0x420401421 0x10a802c01 0x42a743860 [(14,.c 1 0x38240860 0x402704040 0x438500c21),(28,.s 0 0x2102401 0x520401401 0x432543060 [(11,.c 1 0x30040860 0x502500040 0x530100c21)])]),(20,.s 0 0x28001c21 0x310802449 0x63818f868 [(16,.s 2 0x32018c048 0x18810068 0x11818c421 [(12,.s 0 0x210001068 0x128009420 0x338118049 [(23,.c 1 0x8108449 0x220810048 0x220101421)])])]),(23,.s 0 0x202002441 0x20810c09 0x62a093860 [(15,.c 0 0x408008401 0x202801449 0x60a019860)]),(25,.c 0 0x10208c401 0x420201469 0x53209f820)]),(13,.s 0 0x10005e1001 0x310a23209 0x1e387c2028 [(25,.c 2 0xc30a40228 0x1102a82200 0x11100e1029),(26,.c 2 0x320440228 0x504182200 0x4005c1029)]),(25,.s 0 0xd000ac220 0x1810a70068 0x512adda01 [(29,.s 0 0x830021801 0x1400a31249 0xc32a94a00 [(18,.c 0 0x10845000 0xc20205240 0xc32840801)])]),(27,.s 0 0x1000161049 0x20e31a21 0x11285dc868 [(33,.c 1 0x208208a41 0x100f94240 0x3001a5821)]),(35,.s 0 0x90018c220 0x800e50068 0x300ddda01 [(29,.c 0 0x1c5001 0xa15248 0x8209d0a01)])]
private def r4_1 : Cert := .s 0 0x5001ad220 0x95a31820 0x7d319ea10 [(10,.s 0 0x291841020 0x50018d420 0x79b9ce800 [(16,.s 0 0x10a08d020 0x240201420 0x3dba9c000 [(20,.c 2 0x3c018c400 0x19810400 0x11918d020)]),(21,.s 0 0x2c1040020 0x50828c020 0x7c90cec00 [(25,.s 0 0x2c20 0xc1240020 0x1c30cec00 [(34,.s 1 0x4012c0020 0x182206800 0x580080c20 [(15,.c 0 0x2008020 0x400200420 0x483208800)])])]),(30,.c 0 0x10a08d020 0x40141420 0x35a9cc800)]),(18,.s 0 0x182105020 0x81ca03a20 0x9df146810 [(34,.c 0 0x91041020 0x504b05020 0x593146810)]),(27,.s 2 0x1248202a10 0x100b9c200 0x1081af830 [(31,.s 0 0x280021820 0x10003a1220 0x128818a810 [(16,.c 2 0x288208010 0x1000390000 0x1008189030)])]),(35,.c 0 0x90218c020 0xa41a01220 0x34319f810),(36,.c 2 0x1440b08210 0x93a16a00 0x491119830)]
private def r4_2 : Cert := .s 0 0xd001ac400 0xac5a60400 0x7cb1cc890 [(22,.s 0 0x1880404c80 0x2c4244090 0x1f484c8c10 [(17,.s 1 0x218208800 0x440620010 0x6d0000890 [(32,.c 0 0x18020800 0x340220000 0x658600810)]),(28,.s 0 0x210044080 0x1540084080 0x6504c0c10 [(15,.c 1 0x1440008410 0x1210400c00 0x650000890)])]),(28,.s 3 0x1722000c90 0x10501c0400 0x2421e4890 [(15,.c 0 0x10028000 0x1202020c80 0x652108890)]),(29,.s 0 0x882124480 0x1845ae0400 0x10eb1c4890 [(34,.c 2 0x425a00c10 0x1006be4000 0x10811e0c90)]),(36,.c 0 0x48010c080 0x10c1a04080 0x144b108810)]
private def r4_3 : Cert := .s 2 0x3c1c50090 0x93e80a080 0x839459010 [(10,.s 2 0x7e8008400 0x3c52400 0x529c59000 [(28,.c 2 0x530048400 0x242412400 0x25204b000)]),(34,.s 0 0x8200a090 0x1295840080 0x633c4b010 [(32,.c 0 0x211041000 0x106003000 0x617442010)]),(36,.s 0 0x8a00a090 0x1091810080 0x3bc1b010 [(30,.c 2 0x104a008090 0x30c10080 0x3a009010)])]
private def r4_4 : Cert := .s 2 0x192e088400 0x1245c10410 0x3cb08c090 [(28,.c 3 0x1260410490 0x112088480 0x12249c010)]
private def r4_5 : Cert := .s 0 0xc10e4080 0x1094804480 0x4798e0010 [(35,.c 0 0x410c4000 0x800804080 0x8610c0010)]
private def orbs_4 : List (Nat × Nat × Cert) := [(0,0xf,r4_0),(5,0x360,r4_1),(11,0x100800,r4_2),(12,0x201000,r4_3),(16,0x2412000,r4_4),(29,0x660000000,r4_5)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_4 : checkModesOk l4_4 cands_4 modes_4 badCols_4 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_4 : checkVmCompatOk cands_4 0xf 0x7f0 0xff800 0x1ff00000 0x301800 0x10 0x1e1c0e0e3 0x1e0e07070c 0x222500120 0x440012a40 0x1994aa5490 0xcd9000005 0x13200c800a compat_4 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_4 : checkCandsComplete l4_4 cands_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_4 : checkAutsOk l4_4 cands_4 auts_4 orbs_4 = true := by decide
private lemma nodup_4 : cands_4.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_4 : chkMode_4 0 (((1 <<< cands_4.length) - 1) - (((1 <<< cands_4.length) - 1) &&& foldOrbs orbs_4 0)) 0x10814e4100 0x99c80e300 0x181d5ea490 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_0 : checkCertG chkMode_4 compat_4 0x1 0x1f3efffff8 6 r4_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_1 : checkCertG chkMode_4 compat_4 0x20 0x1fdfbffe10 6 r4_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_2 : checkCertG chkMode_4 compat_4 0x800 0x1ffffec490 6 r4_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_3 : checkCertG chkMode_4 compat_4 0x1000 0x1fffc5a490 6 r4_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_4 : checkCertG chkMode_4 compat_4 0x10000 0x1bffc8c490 6 r4_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_4_5 : checkCertG chkMode_4 compat_4 0x20000000 0x1cdd8e4490 6 r4_5 = true := by decide
private lemma orbs_ok_4 : checkOrbsG chkMode_4 compat_4 ((1 <<< cands_4.length) - 1) orbs_4 = true := by
  change checkOrbsG chkMode_4 compat_4 0x1fffffffff [(0,0xf,r4_0),(5,0x360,r4_1),(11,0x100800,r4_2),(12,0x201000,r4_3),(16,0x2412000,r4_4),(29,0x660000000,r4_5)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x1fffffffff - 0x1) &&& compat_4 0) = 0x1f3efffff8 by decide, orb_ok_4_0, Bool.true_and]
  rw [show (0x1fffffffff - (0x1fffffffff &&& 0xf)) = 0x1ffffffff0 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffff0 &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0x1ffffffff0 - 0x20) &&& compat_4 5) = 0x1fdfbffe10 by decide, orb_ok_4_1, Bool.true_and]
  rw [show (0x1ffffffff0 - (0x1ffffffff0 &&& 0x360)) = 0x1ffffffc90 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffffffc90 &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0x1ffffffc90 - 0x800) &&& compat_4 11) = 0x1ffffec490 by decide, orb_ok_4_2, Bool.true_and]
  rw [show (0x1ffffffc90 - (0x1ffffffc90 &&& 0x100800)) = 0x1fffeff490 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffeff490 &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0x1fffeff490 - 0x1000) &&& compat_4 12) = 0x1fffc5a490 by decide, orb_ok_4_3, Bool.true_and]
  rw [show (0x1fffeff490 - (0x1fffeff490 &&& 0x201000)) = 0x1fffcfe490 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1fffcfe490 &&& (1 <<< 16)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 16) = 0x10000 by decide, show ((0x1fffcfe490 - 0x10000) &&& compat_4 16) = 0x1bffc8c490 by decide, orb_ok_4_4, Bool.true_and]
  rw [show (0x1fffcfe490 - (0x1fffcfe490 &&& 0x2412000)) = 0x1ffd8ec490 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x1ffd8ec490 &&& (1 <<< 29)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 29) = 0x20000000 by decide, show ((0x1ffd8ec490 - 0x20000000) &&& compat_4 29) = 0x1cdd8e4490 by decide, orb_ok_4_5, Bool.true_and]
  rw [show (0x1ffd8ec490 - (0x1ffd8ec490 &&& 0x660000000)) = 0x199d8ec490 by decide]
  rfl
private lemma no_targets_4 : noTargetsOrbs orbs_4 = true := by decide
private lemma close_cls_4 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 4)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_4 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_4 vm_ok_4 comp_ok_4 auts_ok_4 nodup_4 root_col_4 orbs_ok_4 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_4 Pt]; decide)

-- Class 5 (ncands=36, norbs=4, nauts=8)
private def l4_5 : List Nat := [0xf,0xf0,0x701,0x1902,0xa14,0x1424]
private def cands_5 : List Nat := [0x1011,0x821,0x841,0x1041,0x881,0x1081,0x412,0x222,0x242,0x442,0x282,0x482,0x144,0x184,0x118,0x418,0x1018,0x128,0x228,0x828,0x148,0x248,0x448,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x1208,0xc08,0x1240,0xc40,0x1280,0xc80]
private def compat_5 (i : Nat) : Nat := (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xffffeffd6 else 0xffff7ffe9) else (if i < 3 then 0xdff7fffe1 else 0xefeffffd2)) else (if i < 6 then (if i < 5 then 0x7efffffc9 else 0xbdfffffc6) else (if i < 7 then 0xfffff75bf else (if i < 8 then 0xffffbfa7f else 0xeffdff87f)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0xdffbff4bf else 0xbfbfff27f) else (if i < 12 then 0x7f7fff1bf else 0xfffefcfff)) else (if i < 15 then (if i < 14 then 0xffdffcfff else 0xffdec3fff) else (if i < 16 then 0xf77be3fbf else (if i < 17 then 0xf9efe3ffe else 0xffde1bfff))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0xfbbd1ff7f else 0xf6f71fffd) else (if i < 21 then 0xffc0dafff else 0xeba0bfeff)) else (if i < 24 then (if i < 23 then 0xd760f7dff else 0xd6e07fffb) else (if i < 25 then 0xe9e0efff7 else (if i < 26 then 0xfc1ed9fff else 0xb81dbfbff)))) else (if i < 31 then (if i < 29 then (if i < 28 then 0x741bf77ff else 0x74177ffef) else (if i < 30 then 0xb80feffdf else 0xa9adaffff)) else (if i < 33 then (if i < 32 then 0x567377fff else 0xabedffef7) else (if i < 34 then 0x57f3ffdfb else (if i < 35 then 0xa9bfffbdf else 0x567fff7ef))))))
private def modes_5 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[1,0,2,0,3,4],[0,1,2,3,4,5]]
private def badCols_5 : List (List Nat) := [[0xfffffffff,0xfce76ffff,0xff39b7fff,0xfd4adf5d7,0xfe94fbaeb,0x0,0x0],[0xfffffffff,0xffffffff,0xff39b7fff,0xfd4adf5d7,0xfe94fbaeb,0x0,0x0],[0xfffffffff,0xffffffff,0xfce76ffff,0xfd4adf5d7,0xfe94fbaeb,0x0,0x0],[0xffffffff,0xf3fffffff,0xfce76ffff,0xff39b7fff,0xfd4adf5d7,0xfe94fbaeb,0x0]]
private def auts_5 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,2,3,5,4,6,7,8,10,9,12,11],[0,1,2,3,5,4,7,6,8,10,9,12,11],[1,0,2,3,4,5,6,7,8,11,12,9,10],[1,0,2,3,4,5,7,6,8,11,12,9,10],[1,0,2,3,5,4,6,7,8,12,11,10,9],[1,0,2,3,5,4,7,6,8,12,11,10,9]]
private def chkMode_5 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0xfc0 0x3000 0xffffc000 0x1c041 0xe0082 0x301f0130c 0xc3e002c30 0x2127000 0x544240580 0xa88408a40 0xa90880016 0x561010029 badCols_5 m U b0 b1 b2
private def r5_0 : Cert := .s 0 0x4708a0a4a 0x427b888 0x46001f3d2 [(10,.s 0 0x1a88905a 0x24a252208 0x24011f652 [(17,.s 0 0x3002905a 0x240632208 0x24081b652 [(27,.c 1 0x24801300a 0x8220258 0x40833652),(31,.c 0 0x6003224a 0x80221408 0xc0003652),(35,.c 1 0x86002024a 0x63b008 0x6081b642)]),(22,.s 0 0x2209304a 0x842440018 0x8400c7452 [(28,.c 0 0x5001300a 0x440048 0x40057442)]),(29,.s 1 0xaa0082208 0x20249252 0x8018f45a [(23,.c 2 0x820009602 0x20842248 0x4f45a)]),(31,.c 0 0x4201224a 0x82241408 0xc0107652),(35,.s 0 0x842891008 0x224224a 0x840117642 [(15,.c 1 0x80208140a 0x4204a208 0x40bc3602)])]),(20,.s 2 0xa0801a988 0x47c080a4a 0x46411a3d2 [(18,.s 0 0x220052a08 0x40810884a 0x610142352 [(31,.c 0 0x420010a4a 0x80042908 0x480102352),(35,.c 1 0xc2000024a 0x5a108 0x42011a342)]),(31,.c 0 0x460010a4a 0x84002988 0x4c01023d2)]),(22,.s 0 0x4740a184a 0x800434998 0xc660151d2 [(13,.s 0 0x104a2888 0x46406084a 0x4604061d2 [(16,.s 0 0x432888 0x4040e084a 0x4104821d2 [(35,.s 1 0x800032188 0x4004a004a 0x4040921c2 [(18,.c 2 0xc0040000a 0x52048 0x400442142)])]),(35,.s 1 0x800062088 0x46442004a 0x4640461c2 [(19,.c 2 0xc64000048 0x482088 0x4644061c0)])]),(18,.s 0 0x822051808 0x40240004a 0xc00045952 [(28,.c 0 0x40041080a 0x10041848 0x410405142)])]),(25,.s 0 0x899898 0x440240a4a 0x4420193d2 [(31,.s 0 0x82011088 0x44224024a 0x4c00013d2 [(11,.c 1 0x44201180a 0x82240088 0xc0011992)]),(33,.s 1 0x602018088 0x22c184a 0x999d2 [(30,.c 0 0x4008184a 0x202008888 0x2420011d2)]),(35,.s 0 0x802891088 0x44200824a 0xc402113c2 [(18,.c 1 0xc0200904a 0x2050308 0x400819342)])]),(27,.s 0 0x44888104a 0x208252088 0x6400171d2 [(9,.s 0 0x44888020a 0x8253088 0x440017292 [(17,.c 0 0x44082020a 0x8033088 0x440213292)]),(17,.c 0 0x44003104a 0x208822088 0x640a031d2)]),(31,.c 0 0x460030a4a 0x84263888 0x4c00073d2),(33,.s 0 0x4700a184a 0x204272888 0x6600171d2 [(15,.c 0 0x4740a180a 0x20006a888 0x664243192)]),(35,.s 1 0xc6002024a 0x427b088 0x46001f3c2 [(19,.s 2 0x80001b088 0x464080248 0x46401f3c0 [(21,.s 0 0x820091280 0x2020a248 0x80001f0c8 [(34,.c 1 0xc00080248 0x21b088 0x40009f2c0)])]),(23,.s 2 0xc6402024a 0x83b088 0x46401f3c2 [(18,.s 2 0x820042248 0x420809202 0x40004f14a [(16,.c 1 0xc0000104a 0x52308 0x400813342)])])])]
private def r5_1 : Cert := .s 0 0x8129e1081 0x14332a002 0x945243083 [(29,.s 0 0x1201a2002 0xa00168081 0xb00ac2083 [(12,.s 0 0x820061081 0x1000a8002 0x900ac1083 [(33,.s 0 0x200a1002 0x200068081 0x2002c1083 [(32,.s 1 0x120021002 0x200068081 0x220041083 [(19,.c 1 0x220001081 0x120088000 0x100081081)])])])]),(33,.s 1 0x743322002 0x2169081 0x155243083 [(19,.s 0 0x203182081 0x441109000 0x646203081 [(32,.c 1 0x202103081 0x102188000 0x104083081)])]),(34,.s 1 0xc02161081 0x332a002 0x811a43083 [(19,.c 1 0x803102081 0x401189000 0x402283081)])]
private def r5_2 : Cert := .c 2 0xe8a021081 0x32222042 0x8882070c3
private def r5_3 : Cert := .c 1 0xe82001081 0x142000042 0x9c00010c3
private def orbs_5 : List (Nat × Nat × Cert) := [(3,0xf3c,r5_0),(15,0xd8000,r5_1),(21,0x3de00000,r5_2),(25,0x2100000,r5_3)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_5 : checkModesOk l4_5 cands_5 modes_5 badCols_5 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_5 : checkVmCompatOk cands_5 0x3f 0xfc0 0x3000 0xffffc000 0x1c041 0xe0082 0x301f0130c 0xc3e002c30 0x2127000 0x544240580 0xa88408a40 0xa90880016 0x561010029 compat_5 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_5 : checkCandsComplete l4_5 cands_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_5 : checkAutsOk l4_5 cands_5 auts_5 orbs_5 = true := by decide
private lemma nodup_5 : cands_5.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_5 : chkMode_5 2 (((1 <<< cands_5.length) - 1) - (((1 <<< cands_5.length) - 1) &&& foldOrbs orbs_5 0)) 0xd44121062 0x2a1d320a1 0x6c4c074c7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_5_0 : checkCertG chkMode_5 compat_5 0x8 0xefeffffd2 6 r5_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_5_1 : checkCertG chkMode_5 compat_5 0x8000 0xf77be3083 6 r5_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_5_2 : checkCertG chkMode_5 compat_5 0x200000 0xeba0270c3 6 r5_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_5_3 : checkCertG chkMode_5 compat_5 0x2000000 0xfc00010c3 6 r5_3 = true := by decide
private lemma orbs_ok_5 : checkOrbsG chkMode_5 compat_5 ((1 <<< cands_5.length) - 1) orbs_5 = true := by
  change checkOrbsG chkMode_5 compat_5 0xfffffffff [(3,0xf3c,r5_0),(15,0xd8000,r5_1),(21,0x3de00000,r5_2),(25,0x2100000,r5_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffff &&& (1 <<< 3)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 3) = 0x8 by decide, show ((0xfffffffff - 0x8) &&& compat_5 3) = 0xefeffffd2 by decide, orb_ok_5_0, Bool.true_and]
  rw [show (0xfffffffff - (0xfffffffff &&& 0xf3c)) = 0xffffff0c3 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffffff0c3 &&& (1 <<< 15)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 15) = 0x8000 by decide, show ((0xffffff0c3 - 0x8000) &&& compat_5 15) = 0xf77be3083 by decide, orb_ok_5_1, Bool.true_and]
  rw [show (0xffffff0c3 - (0xffffff0c3 &&& 0xd8000)) = 0xffff270c3 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xffff270c3 &&& (1 <<< 21)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 21) = 0x200000 by decide, show ((0xffff270c3 - 0x200000) &&& compat_5 21) = 0xeba0270c3 by decide, orb_ok_5_2, Bool.true_and]
  rw [show (0xffff270c3 - (0xffff270c3 &&& 0x3de00000)) = 0xfc21270c3 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xfc21270c3 &&& (1 <<< 25)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 25) = 0x2000000 by decide, show ((0xfc21270c3 - 0x2000000) &&& compat_5 25) = 0xfc00010c3 by decide, orb_ok_5_3, Bool.true_and]
  rw [show (0xfc21270c3 - (0xfc21270c3 &&& 0x2100000)) = 0xfc00270c3 by decide]
  rfl
private lemma no_targets_5 : noTargetsOrbs orbs_5 = true := by decide
private lemma close_cls_5 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 5)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_5 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_5 vm_ok_5 comp_ok_5 auts_ok_5 nodup_5 root_col_5 orbs_ok_5 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_5 Pt]; decide)

-- Class 6 (ncands=36, norbs=2, nauts=72)
private def l4_6 : List Nat := [0xf,0xf0,0x701,0x1902,0xa14,0x1418]
private def cands_6 : List Nat := [0x821,0x1021,0x841,0x1041,0x881,0x1081,0x222,0x422,0x242,0x442,0x282,0x482,0x124,0x424,0x1024,0x144,0x444,0x1044,0x184,0x484,0x1084,0x128,0x228,0x828,0x148,0x248,0x848,0x188,0x288,0x888,0x1220,0xc20,0x1240,0xc40,0x1280,0xc80]
private def compat_6 (i : Nat) : Nat := (if i < 18 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0xf7f7fffe8 else 0xfbfffbfd4) else (if i < 3 then 0xdfbffffe2 else 0xefffdffd1)) else (if i < 6 then (if i < 5 then 0x7dfffffca else 0xbffefffc5) else (if i < 7 then 0xfbfbffa3f else (if i < 8 then 0xf7fffd53f else 0xefdfff8bf)))) else (if i < 13 then (if i < 11 then (if i < 10 then 0xdfffef47f else 0xbeffff2bf) else (if i < 12 then 0x7fff7f17f else 0xfffdb0fff)) else (if i < 15 then (if i < 14 then 0xf7ff68f7f else 0xfbfed8ffd) else (if i < 16 then 0xffef86fff else (if i < 17 then 0xdfff45dff else 0xeffec3ff7))))) else (if i < 27 then (if i < 22 then (if i < 20 then (if i < 19 then 0xff7e36fff else 0x7ffe2d7ff) else (if i < 21 then 0xbffe1bfdf else 0xff61fefff)) else (if i < 24 then (if i < 23 then 0xfad1fffbf else 0xf5b1ffffe) else (if i < 25 then 0xff0df7fff else (if i < 26 then 0xee8bffeff else 0xdd87ffffb)))) else (if i < 31 then (if i < 29 then (if i < 28 then 0xfc6dbffff else 0xbc5bffbff) else (if i < 30 then 0x7c37fffef else 0xabfbfbfbd)) else (if i < 33 then (if i < 32 then 0x57f7fdf7e else 0xabdfdfef7) else (if i < 34 then 0x57bfefdfb else (if i < 35 then 0xaafeffbdf else 0x55ff7f7ef))))))
private def modes_6 : List (List Nat) := [[0,0,1,2,3,4],[1,0,0,2,3,4],[1,0,2,0,3,4],[0,1,2,3,4,5]]
private def badCols_6 : List (List Nat) := [[0xfffffffff,0xfdb6dbfff,0xfedb6dfff,0xff6dff555,0xffffb6aaa,0x0,0x0],[0xfffffffff,0x3fffffff,0xfedb6dfff,0xff6dff555,0xffffb6aaa,0x0,0x0],[0xfffffffff,0x3fffffff,0xfdb6dbfff,0xff6dff555,0xffffb6aaa,0x0,0x0],[0x3fffffff,0xfffffffff,0xfdb6dbfff,0xfedb6dfff,0xff6dff555,0xffffb6aaa,0x0]]
private def auts_6 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,1,2,3,4,6,5,7,8,9,10,11,12],[0,1,2,3,4,6,7,5,8,9,10,11,12],[0,1,2,3,4,7,5,6,8,9,10,11,12],[0,1,2,3,4,7,6,5,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,10,9,12,11],[0,1,3,2,4,5,7,6,8,10,9,12,11],[0,1,3,2,4,6,5,7,8,10,9,12,11],[0,1,3,2,4,6,7,5,8,10,9,12,11],[0,1,3,2,4,7,5,6,8,10,9,12,11],[0,1,3,2,4,7,6,5,8,10,9,12,11],[1,0,2,3,4,5,6,7,8,11,12,9,10],[1,0,2,3,4,5,7,6,8,11,12,9,10],[1,0,2,3,4,6,5,7,8,11,12,9,10],[1,0,2,3,4,6,7,5,8,11,12,9,10],[1,0,2,3,4,7,5,6,8,11,12,9,10],[1,0,2,3,4,7,6,5,8,11,12,9,10],[1,0,3,2,4,5,6,7,8,12,11,10,9],[1,0,3,2,4,5,7,6,8,12,11,10,9],[1,0,3,2,4,6,5,7,8,12,11,10,9],[1,0,3,2,4,6,7,5,8,12,11,10,9],[1,0,3,2,4,7,5,6,8,12,11,10,9],[1,0,3,2,4,7,6,5,8,12,11,10,9],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,8,9,10,4,5,7,6,1,2,3,11,12],[0,8,9,10,4,6,5,7,1,2,3,11,12],[0,8,9,10,4,6,7,5,1,2,3,11,12],[0,8,9,10,4,7,5,6,1,2,3,11,12],[0,8,9,10,4,7,6,5,1,2,3,11,12],[0,8,10,9,4,5,6,7,1,3,2,12,11],[0,8,10,9,4,5,7,6,1,3,2,12,11],[0,8,10,9,4,6,5,7,1,3,2,12,11],[0,8,10,9,4,6,7,5,1,3,2,12,11],[0,8,10,9,4,7,5,6,1,3,2,12,11],[0,8,10,9,4,7,6,5,1,3,2,12,11],[8,0,9,10,4,5,6,7,1,11,12,2,3],[8,0,9,10,4,5,7,6,1,11,12,2,3],[8,0,9,10,4,6,5,7,1,11,12,2,3],[8,0,9,10,4,6,7,5,1,11,12,2,3],[8,0,9,10,4,7,5,6,1,11,12,2,3],[8,0,9,10,4,7,6,5,1,11,12,2,3],[8,0,10,9,4,5,6,7,1,12,11,3,2],[8,0,10,9,4,5,7,6,1,12,11,3,2],[8,0,10,9,4,6,5,7,1,12,11,3,2],[8,0,10,9,4,6,7,5,1,12,11,3,2],[8,0,10,9,4,7,5,6,1,12,11,3,2],[8,0,10,9,4,7,6,5,1,12,11,3,2],[1,8,11,12,4,5,6,7,0,2,3,9,10],[1,8,11,12,4,5,7,6,0,2,3,9,10],[1,8,11,12,4,6,5,7,0,2,3,9,10],[1,8,11,12,4,6,7,5,0,2,3,9,10],[1,8,11,12,4,7,5,6,0,2,3,9,10],[1,8,11,12,4,7,6,5,0,2,3,9,10],[1,8,12,11,4,5,6,7,0,3,2,10,9],[1,8,12,11,4,5,7,6,0,3,2,10,9],[1,8,12,11,4,6,5,7,0,3,2,10,9],[1,8,12,11,4,6,7,5,0,3,2,10,9],[1,8,12,11,4,7,5,6,0,3,2,10,9],[1,8,12,11,4,7,6,5,0,3,2,10,9],[8,1,11,12,4,5,6,7,0,9,10,2,3],[8,1,11,12,4,5,7,6,0,9,10,2,3],[8,1,11,12,4,6,5,7,0,9,10,2,3],[8,1,11,12,4,6,7,5,0,9,10,2,3],[8,1,11,12,4,7,5,6,0,9,10,2,3],[8,1,11,12,4,7,6,5,0,9,10,2,3],[8,1,12,11,4,5,6,7,0,10,9,3,2],[8,1,12,11,4,5,7,6,0,10,9,3,2],[8,1,12,11,4,6,5,7,0,10,9,3,2],[8,1,12,11,4,6,7,5,0,10,9,3,2],[8,1,12,11,4,7,5,6,0,10,9,3,2],[8,1,12,11,4,7,6,5,0,10,9,3,2]]
private def chkMode_6 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0xfc0 0x1ff000 0x3fe00000 0x0 0xc0e070c3 0x30703830c 0xc381c0c30 0x9249000 0x552400540 0xa80092a80 0xaa4800015 0x54012402a badCols_6 m U b0 b1 b2
private def r6_0 : Cert := .s 0 0x102922a92 0x600691e06 0x7022435d4 [(15,.s 0 0x41c902286 0x90a680312 0xd1020a5d4 [(11,.c 0 0x1ac802902 0x612700806 0x78830a154),(29,.c 1 0x780700206 0x2208a282 0x2207085c4),(31,.c 0 0x49c108602 0x10a680302 0x590208554),(33,.c 1 0x608b80102 0x11a402092 0x100b8a5d0)]),(24,.s 0 0x481922a82 0x930411b12 0xda10035d4 [(18,.s 0 0x4a1822a82 0x910410b12 0xd810421d4 [(10,.c 1 0xba1020092 0x1c52202 0x120c60694),(33,.c 0 0x521820882 0x211442802 0x7004401d0)]),(19,.s 0 0x4a1820282 0x210481606 0x6910015d4 [(32,.s 0 0x121800092 0x211481202 0x3100016d4 [(31,.c 1 0x1a1001212 0x11480002 0x30001654)])]),(33,.c 0 0x121922882 0x611401c02 0x7200035d0)]),(26,.s 1 0x58c1402c2 0x818632212 0x8047615d0 [(11,.c 1 0x588620802 0x1c152042 0x4761950),(19,.c 1 0x5882202d0 0x1c680202 0x40a15d2)]),(27,.s 0 0x18a922282 0x608491606 0x7820035d4 [(11,.s 0 0x208930842 0x582402802 0x788013054 [(8,.c 0 0x88922902 0x600410802 0x688003114)]),(35,.c 0 0x508922282 0x80a411302 0xd020035c4)]),(28,.s 0 0x90920a82 0x900293b12 0x9902411d4 [(33,.c 0 0x100b21890 0x210082882 0x310241152)]),(29,.s 0 0x1a2022a82 0x600691e06 0x7822435c4 [(20,.s 0 0x220300a06 0x182412a82 0x382303584 [(6,.c 1 0x380300a02 0x22012a42 0x220311044)])]),(31,.c 0 0x182160b02 0x400691e02 0x582241554),(35,.s 0 0x900b21302 0x402412602 0xd00253544 [(7,.c 1 0x900a30402 0x402500086 0x400b71584)])]
private def r6_1 : Cert := .s 0 0x984124000 0x50492000 0x9c04a0000 [(34,.c 0 0x484006000 0x8004b0000 0xc80022000)]
private def orbs_6 : List (Nat × Nat × Cert) := [(1,0x9249fff,r6_0),(26,0xff6db6000,r6_1)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_6 : checkModesOk l4_6 cands_6 modes_6 badCols_6 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_6 : checkVmCompatOk cands_6 0x3f 0xfc0 0x1ff000 0x3fe00000 0x0 0xc0e070c3 0x30703830c 0xc381c0c30 0x9249000 0x552400540 0xa80092a80 0xaa4800015 0x54012402a compat_6 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_6 : checkCandsComplete l4_6 cands_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_6 : checkAutsOk l4_6 cands_6 auts_6 orbs_6 = true := by decide
private lemma nodup_6 : cands_6.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_6 : chkMode_6 0 (((1 <<< cands_6.length) - 1) - (((1 <<< cands_6.length) - 1) &&& foldOrbs orbs_6 0)) 0x4873c058 0x18aac2109 0x1c0c59555 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_6_0 : checkCertG chkMode_6 compat_6 0x2 0xfbfffbfd4 6 r6_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_6_1 : checkCertG chkMode_6 compat_6 0x4000000 0xdd05b6000 6 r6_1 = true := by decide
private lemma orbs_ok_6 : checkOrbsG chkMode_6 compat_6 ((1 <<< cands_6.length) - 1) orbs_6 = true := by
  change checkOrbsG chkMode_6 compat_6 0xfffffffff [(1,0x9249fff,r6_0),(26,0xff6db6000,r6_1)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0xfffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0xfffffffff - 0x2) &&& compat_6 1) = 0xfbfffbfd4 by decide, orb_ok_6_0, Bool.true_and]
  rw [show (0xfffffffff - (0xfffffffff &&& 0x9249fff)) = 0xff6db6000 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0xff6db6000 &&& (1 <<< 26)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 26) = 0x4000000 by decide, show ((0xff6db6000 - 0x4000000) &&& compat_6 26) = 0xdd05b6000 by decide, orb_ok_6_1, Bool.true_and]
  rw [show (0xff6db6000 - (0xff6db6000 &&& 0xff6db6000)) = 0x0 by decide]
  rfl
private lemma no_targets_6 : noTargetsOrbs orbs_6 = true := by decide
private lemma close_cls_6 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 6)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_6 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_6 vm_ok_6 comp_ok_6 auts_ok_6 nodup_6 root_col_6 orbs_ok_6 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_6 Pt]; decide)

-- Class 7 (ncands=38, norbs=6, nauts=4)
private def l4_7 : List Nat := [0xf,0xf0,0x701,0x912,0x1214,0xc28]
private def cands_7 : List Nat := [0x1021,0x841,0x1041,0x881,0x1081,0x1801,0x222,0x1022,0x242,0x442,0x1042,0x282,0x482,0x1082,0x1402,0x124,0x144,0x444,0x844,0x184,0x484,0x884,0x148,0x248,0x1048,0x188,0x288,0x1088,0x1108,0x1120,0x1140,0xa40,0x1440,0x1840,0x1180,0xa80,0x1480,0x1880]
private def compat_7 (i : Nat) : Nat := (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x3fdfffff4a else 0x3d7ffbffd1) else (if i < 3 then 0x3cbefffbc8 else 0x17ffdfffc5)) else (if i < 6 then (if i < 5 then 0xbf7ffdfc2 else 0x1dffffffc0) else (if i < 7 then 0x3ffffff63f else (if i < 8 then 0x3fdfff9b3e else 0x3f7f7ff0bf)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3efffda8ff else 0x3cbeff987b) else (if i < 12 then 0x37fbffc6bf else (if i < 13 then 0x2fffef85ff else 0xbf7ff836f))) else (if i < 16 then (if i < 15 then 0x2effff897f else 0x3fdff67fff) else (if i < 17 then 0x3fbfb07fff else (if i < 18 then 0x3effe8fdff else 0x3d7fd8fffd))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x3bfdc67fff else 0x2fffc5efff) else (if i < 22 then 0x17ffc3fff7 else 0x3fac3effff)) else (if i < 25 then (if i < 24 then 0x3f7a3ffeff else 0x3ca63ffbfb) else (if i < 26 then 0x3be1b7ffff else (if i < 27 then 0x37f17ff7ff else 0xbe0ffdfef)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x3b84bfffff else 0x3b8fff7f7e) else (if i < 31 then 0x388ebefbfb else (if i < 32 then 0x357f7bfefd else 0x2cbefdb9fb))) else (if i < 35 then (if i < 34 then 0x1c3efbfbd9 else 0xb85f7dfef) else (if i < 36 then 0x177bdff7f7 else (if i < 37 then 0xaf7ef8fef else 0x1f7dfdfc7))))))
private def modes_7 : List (List Nat) := [[0,0,2,3,1,1],[2,0,0,3,1,1],[0,0,1,2,3,4],[1,0,0,2,3,4],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_7 : List (List Nat) := [[0x3fffffffff,0x3fffffffff,0x1df6dbdb7f,0x2ef26dffea,0x0,0x0,0x0],[0x3fffffffff,0x3fffffffff,0x1fffffff,0x2ef26dffea,0x0,0x0,0x0],[0x3fffffffff,0x1df6dbdb7f,0x2ef26dffea,0x3ffdbfedf5,0x3bbff6d2eb,0x0,0x0],[0x3fffffffff,0x1fffffff,0x2ef26dffea,0x3ffdbfedf5,0x3bbff6d2eb,0x0,0x0],[0x3fffffffff,0x1fffffff,0x3fefffbfdf,0x1df6dbdb7f,0x2ef26dffea,0x0,0x0],[0x1fffffff,0x3fefffbfdf,0x1df6dbdb7f,0x2ef26dffea,0x3ffdbfedf5,0x3bbff6d2eb,0x0]]
private def auts_7 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,2,3,4,5,7,6,8,9,10,11,12],[0,8,9,10,4,5,6,7,1,2,3,11,12],[0,8,9,10,4,5,7,6,1,2,3,11,12]]
private def chkMode_7 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3f 0x7fc0 0x3f8000 0x1fc00000 0x0 0x200080c1 0x3c1c70706 0x3c0e383818 0x472498000 0x884800940 0x1100125200 0x2a8024002a 0x37790064b5 badCols_7 m U b0 b1 b2
private def r7_0 : Cert := .s 0 0xa4829001 0x2004630439 0x24bac5907a [(11,.s 0 0x149a900002 0x3000f10438 0x24ba47083b [(15,.s 0 0x49a160001 0x2000f20419 0x249ac4883a [(36,.s 0 0x1010820008 0x1082a40401 0x9206882b [(22,.c 0 0x420801 0x1080260401 0x108044882a)])]),(19,.c 2 0x2008420829 0x10b0c4001a 0xb00e0c23)]),(19,.s 3 0x28a040107a 0x1c861003 0x20184e0478 [(36,.c 3 0x8a4420029 0x1010c4004a 0x140e0463)]),(20,.c 0 0x2000d10079 0x824908401 0x2cbe45807a),(35,.s 0 0x141a840052 0x1000819430 0xc3a079063 [(22,.c 0 0x421031 0x820028411 0x1c28449062)]),(36,.s 0 0x96060003 0x24a28409 0x10b2c5804a [(5,.s 0 0x1024808000 0x1092a40400 0xb6078060 [(22,.c 0 0xa4028000 0x1004260400 0x10a0448060)])])]
private def r7_1 : Cert := .s 0 0x1301908804 0x3008960238 0x23830acabe [(0,.s 1 0x301128801 0x309a160003 0x39be4c80a [(9,.s 0 0x1000d10801 0x109bb40002 0x209a458a0b [(19,.c 2 0x2211400a08 0x108884020b 0x10994c0802),(33,.c 2 0x120a008200 0x12f00209 0x1018618808)]),(16,.s 0 0x109a900002 0x1301b04008 0x19a21480b [(37,.c 0 0x914001 0x2101900801 0x193014802)]),(19,.s 0 0x1080884002 0x3019c00008 0x914e480b [(32,.c 0 0x2100c00008 0x1880c0001 0x2090c8080b),(33,.c 0 0x1008400801 0x1208884000 0x10ca4809)])]),(16,.s 0 0x3000910038 0x109ab00082 0x239b01083e [(9,.s 0 0x201900826 0x3009b10090 0x3238010a3e [(25,.s 2 0x20320022e 0x10a0900298 0x2a21108a6 [(37,.c 2 0xa2800082 0x2003100206 0x20a0810a00)]),(31,.s 0 0x1110824 0x1089300094 0x10b8010a38 [(37,.c 0 0x1110804 0xb1100084 0x20b0010a00)])]),(14,.s 0 0x1914008 0x209bb00000 0x29a01482e [(4,.c 0 0x810810 0x231b00010 0xb2314802),(29,.s 0 0x83104006 0x2029b0000c 0xa2a1482a [(33,.c 2 0x202004008 0x28b00008 0x22b14800)])]),(29,.s 1 0x3000910038 0x10aa900002 0x230b01083e [(21,.s 0 0x10a8800010 0x130b200014 0x3a2810824 [(1,.c 0 0x1008810010 0x1103a00010 0x12a010802)])])]),(21,.s 1 0x1008e04090 0x10ba020210 0x212e2caa6 [(24,.c 0 0x1020020210 0x1083204090 0xa202caa2),(32,.c 0 0x100c00030 0x19a200080 0xbac08832)]),(22,.s 2 0x3004cc208 0xa852009a 0x1a018ca86 [(5,.s 0 0x1080ac200 0xa8160080 0x1a058ca20 [(36,.c 0 0x1020020200 0x10800c8080 0xa04a8a20)]),(36,.c 2 0x2804c808a 0x1020420208 0x2a00a8a06),(37,.c 2 0x210048c200 0xa0560082 0x1a00cca86)]),(28,.s 1 0x3000908238 0x1380984082 0x20900ecaba [(2,.c 1 0x10160804 0x3080980084 0x908eca88)]),(29,.s 1 0x1002984002 0x30a0920238 0x23030a4a3e [(18,.s 0 0x200190003c 0x10b1c4204 0x2122884a38 [(36,.c 0 0x1001800804 0x10028c0020 0x23080a2c)]),(27,.c 1 0x108024208 0xa89a0000 0x300984a2e)])]
private def r7_2 : Cert := .s 1 0x11e00059 0xaa0809037 0x2176690ee [(27,.s 0 0x1a0829000 0x908660088 0xaa0e090ee [(0,.c 0 0xe00049 0x908860001 0xb8062904a)]),(32,.s 0 0x2004c00079 0x904a48081 0x29b040907a [(25,.s 0 0x2800073 0x900a48099 0x9a200906a [(37,.c 0 0x102800041 0x2000840081 0x21a2009042)])]),(37,.s 0 0x13400044 0x2005060085 0xb64690c3 [(23,.c 0 0x29005 0x2020820081 0x328490c6)])]
private def r7_3 : Cert := .s 1 0x19220058 0x30a8820091 0x2b5a080ef [(14,.s 1 0x19020051 0xaa4028037 0x21da0c06e [(37,.c 0 0x5800045 0x2034820001 0xb102c046)]),(35,.c 0 0x1820820011 0x10198000d0 0xa39028067)]
private def r7_4 : Cert := .c 0 0x821000001 0x20012400f8 0x38a000c07b
private def r7_5 : Cert := .c 0 0x880004095 0x2210240055 0x89024c0ea
private def orbs_7 : List (Nat × Nat × Cert) := [(10,0x440002400,r7_0),(11,0x90900,r7_1),(12,0x2401200,r7_2),(17,0x4920000,r7_3),(24,0x1109000000,r7_4),(28,0x10004000,r7_5)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_7 : checkModesOk l4_7 cands_7 modes_7 badCols_7 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_7 : checkVmCompatOk cands_7 0x3f 0x7fc0 0x3f8000 0x1fc00000 0x0 0x200080c1 0x3c1c70706 0x3c0e383818 0x472498000 0x884800940 0x1100125200 0x2a8024002a 0x37790064b5 compat_7 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_7 : checkCandsComplete l4_7 cands_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_7 : checkAutsOk l4_7 cands_7 auts_7 orbs_7 = true := by decide
private lemma nodup_7 : cands_7.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_7 : chkMode_7 4 (((1 <<< cands_7.length) - 1) - (((1 <<< cands_7.length) - 1) &&& foldOrbs orbs_7 0)) 0xaa22c00e6 0x200024c398 0x220688837f = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_0 : checkCertG chkMode_7 compat_7 0x400 0x3cbeff987b 6 r7_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_1 : checkCertG chkMode_7 compat_7 0x800 0x33bbffc2bf 6 r7_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_2 : checkCertG chkMode_7 compat_7 0x1000 0x2bbfe680ff 6 r7_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_3 : checkCertG chkMode_7 compat_7 0x20000 0x3abda0c0ff 6 r7_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_4 : checkCertG chkMode_7 compat_7 0x1000000 0x38a024c0fb 6 r7_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_7_5 : checkCertG chkMode_7 compat_7 0x10000000 0x2a8024c0ff 6 r7_5 = true := by decide
private lemma orbs_ok_7 : checkOrbsG chkMode_7 compat_7 ((1 <<< cands_7.length) - 1) orbs_7 = true := by
  change checkOrbsG chkMode_7 compat_7 0x3fffffffff [(10,0x440002400,r7_0),(11,0x90900,r7_1),(12,0x2401200,r7_2),(17,0x4920000,r7_3),(24,0x1109000000,r7_4),(28,0x10004000,r7_5)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffff &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x3fffffffff - 0x400) &&& compat_7 10) = 0x3cbeff987b by decide, orb_ok_7_0, Bool.true_and]
  rw [show (0x3fffffffff - (0x3fffffffff &&& 0x440002400)) = 0x3bbfffdbff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3bbfffdbff &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0x3bbfffdbff - 0x800) &&& compat_7 11) = 0x33bbffc2bf by decide, orb_ok_7_1, Bool.true_and]
  rw [show (0x3bbfffdbff - (0x3bbfffdbff &&& 0x90900)) = 0x3bbff6d2ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3bbff6d2ff &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0x3bbff6d2ff - 0x1000) &&& compat_7 12) = 0x2bbfe680ff by decide, orb_ok_7_2, Bool.true_and]
  rw [show (0x3bbff6d2ff - (0x3bbff6d2ff &&& 0x2401200)) = 0x3bbdb6c0ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3bbdb6c0ff &&& (1 <<< 17)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 17) = 0x20000 by decide, show ((0x3bbdb6c0ff - 0x20000) &&& compat_7 17) = 0x3abda0c0ff by decide, orb_ok_7_3, Bool.true_and]
  rw [show (0x3bbdb6c0ff - (0x3bbdb6c0ff &&& 0x4920000)) = 0x3bb924c0ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3bb924c0ff &&& (1 <<< 24)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 24) = 0x1000000 by decide, show ((0x3bb924c0ff - 0x1000000) &&& compat_7 24) = 0x38a024c0fb by decide, orb_ok_7_4, Bool.true_and]
  rw [show (0x3bb924c0ff - (0x3bb924c0ff &&& 0x1109000000)) = 0x2ab024c0ff by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x2ab024c0ff &&& (1 <<< 28)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 28) = 0x10000000 by decide, show ((0x2ab024c0ff - 0x10000000) &&& compat_7 28) = 0x2a8024c0ff by decide, orb_ok_7_5, Bool.true_and]
  rw [show (0x2ab024c0ff - (0x2ab024c0ff &&& 0x10004000)) = 0x2aa02480ff by decide]
  rfl
private lemma no_targets_7 : noTargetsOrbs orbs_7 = true := by decide
private lemma close_cls_7 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 7)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_7 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_7 vm_ok_7 comp_ok_7 auts_ok_7 nodup_7 root_col_7 orbs_ok_7 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_7 Pt]; decide)

-- Class 8 (ncands=39, norbs=4, nauts=6)
private def l4_8 : List Nat := [0xf,0xf0,0x311,0xc21,0x1142,0x1484]
private def cands_8 : List Nat := [0x412,0x812,0x222,0x282,0x882,0x602,0xa02,0x814,0x124,0x224,0x244,0x844,0x904,0xa04,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x448,0x848,0x188,0x288,0x888,0x508,0x908,0x608,0xa08,0x1208,0x1808,0x1810,0x1220,0x640,0xa40,0x980,0xa80,0x1a00]
private def compat_8 (i : Nat) : Nat := (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x7fffffbfdc else 0x7effff7f2c) else (if i < 3 then 0x7dfffbfd93 else 0x5ffeffff83)) else (if i < 6 then (if i < 5 then 0x4ffdffffa5 else 0x7befffff92) else (if i < 7 then 0x17dfffdf81 else (if i < 8 then 0x7effff477d else 0x7ffffdecff)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x7dfffbd8fb else 0x73ffefd1ff) else (if i < 12 then 0x77ffbfc37f else (if i < 13 then 0x6ff7ffc67f else 0x17dfffc13f))) else (if i < 16 then (if i < 15 then 0x7febde3ffe else 0x7e55be3f7d) else (if i < 17 then 0x7e3ff63fff else (if i < 18 then 0x7ff371feff else 0x7d8ee1fdfb))))) else (if i < 29 then (if i < 24 then (if i < 21 then (if i < 20 then 0x7d3ff0ffff else 0x738e8bfbff) else (if i < 22 then 0x7beb8fbfff else (if i < 23 then 0x77558f77ff else 0x6ff07dffff))) else (if i < 26 then (if i < 25 then 0x5f8c6bfff7 else 0x4f543f7fef) else (if i < 27 then 0x7fe35dbfff else (if i < 28 then 0x6f513d6fff else 0x7b8acbbfdf)))) else (if i < 34 then (if i < 31 then (if i < 30 then 0x1704ab5fbf else 0x3d0ee2ffff) else (if i < 32 then 0x3e15b67fff else (if i < 33 then 0x3e7ffe7f7d else 0x3dbff3fdfb))) else (if i < 36 then (if i < 35 then 0x73efcffbdf else 0x13dfafd3bf) else (if i < 37 then 0x4ff57fefef else (if i < 38 then 0x7dcffdfa7 else 0x141fffdfbf))))))
private def modes_8 : List (List Nat) := [[0,0,1,2,3,1],[0,0,2,1,1,3],[2,3,0,1,1,0],[0,0,1,2,3,4],[1,2,0,3,4,0],[1,2,3,0,0,4],[0,1,2,3,4,5]]
private def badCols_8 : List (List Nat) := [[0x3fffffffff,0x7fffbfffff,0x7fbe6efbf7,0x5fccfb1d7f,0x0,0x0,0x0],[0x3fffffffff,0x7ffeffffff,0x7f7d97f7ef,0x77d7a97fb9,0x0,0x0,0x0],[0x7fffbfffff,0x7ffeffffff,0xffffffff,0x3f03ffcf9f,0x0,0x0,0x0],[0x3fffffffff,0x7f7d97f7ef,0x7fbe6efbf7,0x5fccfb1d7f,0x77d7a97fb9,0x0,0x0],[0x7fffbfffff,0xffffffff,0x3f03ffcf9f,0x7fbe6efbf7,0x5fccfb1d7f,0x0,0x0],[0x7ffeffffff,0xffffffff,0x3f03ffcf9f,0x7f7d97f7ef,0x77d7a97fb9,0x0,0x0],[0xffffffff,0x3f03ffcf9f,0x7f7d97f7ef,0x7fbe6efbf7,0x5fccfb1d7f,0x77d7a97fb9,0x0]]
private def auts_8 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,2,1,3,5,4,7,6,10,11,8,9,12],[0,8,4,9,2,10,12,7,1,3,5,11,6],[0,4,8,9,10,2,7,12,5,11,1,3,6],[0,10,5,11,1,8,12,6,2,3,4,9,7],[0,5,10,11,8,1,6,12,4,9,2,3,7]]
private def chkMode_8 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x0 0x7f 0x3f80 0xffffc000 0x10001c083 0x2000e0304 0xc00700c00 0x3003800018 0x100c821100 0x6e7114266c 0x414204021 0x79aa40b8d2 0x43c0090000 badCols_8 m U b0 b1 b2
private def r8_0 : Cert := .s 2 0x415302102 0x6804093828 0x161ab91b2e [(10,.s 0 0xb3440120 0x3587040a 0x1286a25526 [(19,.s 0 0x3023481020 0x2027a0440c 0x101428512e [(27,.c 0 0x2008004024 0x2001084408 0x18280526)]),(27,.c 0 0x1904002c 0x2011254500 0x224820412e),(30,.c 0 0x3002401024 0x2042204108 0x1004a2552e),(37,.s 0 0x2014604002 0x2080814520 0x294251126 [(17,.c 2 0x210205024 0x2090011020 0x280234406)])]),(14,.s 0 0x2004c7a00 0x104b906224 0x160a8e1926 [(3,.s 1 0xc20520102 0x1aaad80200 0x160a825b0a [(13,.s 0 0x80486008 0x124a906000 0x168a8a010a [(18,.c 0 0x140ac06000 0x80006108 0x148a840102)]),(18,.c 1 0x1408840002 0x882440802 0x1c08805908),(30,.c 2 0x40005808 0x1c4a801200 0x100a824b0a)]),(29,.c 0 0x1220004204 0x20881820 0x16000a5b26),(31,.s 1 0x1401940022 0x2880160102 0x3e00825924 [(9,.c 6 0x81820022 0x1401901800 0x1400125202),(13,.c 0 0x1200806004 0x481106120 0x1680860126)]),(35,.s 0 0x2420c0202 0x100b801224 0x1a480c5126 [(17,.c 1 0xa01024200 0x842020002 0x1240005226)]),(37,.s 0 0x2000485820 0x2248904204 0x6088a1b26 [(18,.c 0 0x2008405020 0x2000844800 0x408041922)])]),(17,.s 2 0x68e1022000 0x52e001182c 0x2c1033382e [(9,.s 0 0x2023420828 0x3473111000 0x1410321a2a [(31,.c 2 0x81020828 0x3c90101020 0x1410321a0a),(35,.c 1 0x801220202 0x1852020000 0x105021122a)]),(25,.s 0 0x802022000 0x4211182c 0xc1023382e [(33,.c 4 0x60031000a 0x810033828 0xc02322802)])]),(18,.s 1 0x804842802 0x1408641002 0x1c8c813928 [(25,.c 1 0x804042802 0x402240002 0xc06013928),(37,.c 5 0x2480610100 0xce01820 0x484850902)]),(29,.c 0 0x224800804 0x1420091028 0x1604a81b26),(30,.s 2 0x4400180c 0x3c4a801020 0x140ea00b2e [(13,.c 0 0x100ac02024 0x44002008 0x140ea0012e)]),(31,.s 2 0x491301120 0x308000082c 0x614b01b0e [(13,.c 2 0x8500202c 0x1204802000 0x490b0012e),(35,.c 1 0x1a01800204 0x894200002 0x1214a0132e)])]
private def r8_1 : Cert := .s 0 0x2624c8880 0x102a818409 0x1758bc0d81 [(13,.s 0 0x512708100 0x12420d8009 0x1754bc2101 [(27,.c 0 0x510302100 0x8012008 0x7583c0101),(31,.s 0 0x14242000 0x1210840009 0x1684a02101 [(20,.c 0 0x204802000 0x1000102008 0x1284900101)])]),(26,.s 0 0x12624c8001 0x5a2118500 0x17c40d0989 [(35,.c 1 0x104008088 0x882018100 0x1b440d0189)]),(31,.c 4 0x1a00800c09 0x480300108 0xc10b40d81),(35,.s 0 0x110240188 0x125a850081 0x1b0aa80109 [(15,.c 0 0x10208100 0x800808008 0x1a50ac0101)])]
private def r8_2 : Cert := .s 6 0x400c41a404 0xe0090511 0xf9448185 [(20,.c 1 0xc00a084 0x88098014 0x84112181)]
private def r8_3 : Cert := .c 0 0x40020c4 0x8810a080 0x208e008145
private def orbs_8 : List (Nat × Nat × Cert) := [(1,0x25222,r8_0),(3,0x300a00808,r8_1),(4,0x1400090410,r8_2),(20,0x28c2100000,r8_3)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_8 : checkModesOk l4_8 cands_8 modes_8 badCols_8 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_8 : checkVmCompatOk cands_8 0x0 0x7f 0x3f80 0xffffc000 0x10001c083 0x2000e0304 0xc00700c00 0x3003800018 0x100c821100 0x6e7114266c 0x414204021 0x79aa40b8d2 0x43c0090000 compat_8 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_8 : checkCandsComplete l4_8 cands_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_8 : checkAutsOk l4_8 cands_8 auts_8 orbs_8 = true := by decide
private lemma nodup_8 : cands_8.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_8 : chkMode_8 6 (((1 <<< cands_8.length) - 1) - (((1 <<< cands_8.length) - 1) &&& foldOrbs orbs_8 0)) 0x400c41a444 0xe0090d01 0xf9448185 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_8_0 : checkCertG chkMode_8 compat_8 0x2 0x7effff7f2c 6 r8_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_8_1 : checkCertG chkMode_8 compat_8 0x8 0x5ffefdad81 6 r8_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_8_2 : checkCertG chkMode_8 compat_8 0x10 0x4cfd5da585 6 r8_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_8_3 : checkCertG chkMode_8 compat_8 0x100000 0x608e00a1c5 6 r8_3 = true := by decide
private lemma orbs_ok_8 : checkOrbsG chkMode_8 compat_8 ((1 <<< cands_8.length) - 1) orbs_8 = true := by
  change checkOrbsG chkMode_8 compat_8 0x7fffffffff [(1,0x25222,r8_0),(3,0x300a00808,r8_1),(4,0x1400090410,r8_2),(20,0x28c2100000,r8_3)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0x7fffffffff - 0x2) &&& compat_8 1) = 0x7effff7f2c by decide, orb_ok_8_0, Bool.true_and]
  rw [show (0x7fffffffff - (0x7fffffffff &&& 0x25222)) = 0x7ffffdaddd by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffdaddd &&& (1 <<< 3)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 3) = 0x8 by decide, show ((0x7ffffdaddd - 0x8) &&& compat_8 3) = 0x5ffefdad81 by decide, orb_ok_8_1, Bool.true_and]
  rw [show (0x7ffffdaddd - (0x7ffffdaddd &&& 0x300a00808)) = 0x7cff5da5d5 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7cff5da5d5 &&& (1 <<< 4)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 4) = 0x10 by decide, show ((0x7cff5da5d5 - 0x10) &&& compat_8 4) = 0x4cfd5da585 by decide, orb_ok_8_2, Bool.true_and]
  rw [show (0x7cff5da5d5 - (0x7cff5da5d5 &&& 0x1400090410)) = 0x68ff54a1c5 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x68ff54a1c5 &&& (1 <<< 20)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 20) = 0x100000 by decide, show ((0x68ff54a1c5 - 0x100000) &&& compat_8 20) = 0x608e00a1c5 by decide, orb_ok_8_3, Bool.true_and]
  rw [show (0x68ff54a1c5 - (0x68ff54a1c5 &&& 0x28c2100000)) = 0x403d44a1c5 by decide]
  rfl
private lemma no_targets_8 : noTargetsOrbs orbs_8 = true := by decide
private lemma close_cls_8 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 8)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_8 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_8 vm_ok_8 comp_ok_8 auts_ok_8 nodup_8 root_col_8 orbs_ok_8 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_8 Pt]; decide)

-- Class 17 (ncands=51, norbs=10, nauts=4)
private def l4_17 : List Nat := [0xf,0xf0,0x311,0xc21,0x1412,0x942]
private def cands_17 : List Nat := [0x1041,0x1081,0x222,0x282,0x814,0x124,0x224,0x1024,0x244,0x444,0x1044,0x184,0x284,0x484,0x884,0x1084,0x504,0x1104,0x604,0xa04,0x1204,0x1804,0x818,0x128,0x228,0x1028,0x248,0x448,0x1048,0x188,0x288,0x488,0x888,0x1088,0x508,0x1108,0x608,0xa08,0x1208,0x1808,0x1120,0x1220,0x640,0x1240,0x580,0x1180,0x680,0xa80,0x1280,0x1880,0x1a00]
private def compat_17 (i : Nat) : Nat := (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x7f7ffeffffbfc else (if i < 2 then 0x4dffdffff7ffc else 0x7fdfffeffffb3)) else (if i < 4 then 0x63fffbfffeff3 else (if i < 5 then 0x7ffffff97bfef else 0x7feffff7cf71f))) else (if i < 9 then (if i < 7 then 0x7fdfffee3ee1b else (if i < 8 then 0x7fcfffdcd7b1f else 0x7f3fffbe3e8bf)) else (if i < 10 then 0x7fbfff7fad8ff else (if i < 11 then 0x7f7ffefcd787e else 0x7cfffdffc07df)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x63fffbfe306b7 else (if i < 14 then 0x7afff7ffa05ff else 0x57ffeffd707ef)) else (if i < 16 then 0x4dffdffcd037d else (if i < 17 then 0x7effbfff8d5df else 0x7def7ffcc735f))) else (if i < 21 then (if i < 19 then 0x7bbefffe2ccbf else (if i < 20 then 0x37fdfffc3aeaf else 0x2f5bfffc16a3f)) else (if i < 23 then (if i < 22 then 0x1ff7fffc53b6f else 0x7ff5effbfffef) else (if i < 24 then 0x7fef3dc7fffdf else 0x7fd8fb87fffbb))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 0x7fc35ec7fff7f else (if i < 27 then 0x7f38fa2fffeff else 0x7fbeb63fffdff)) else (if i < 29 then 0x7f735e1fffbfe else (if i < 30 then 0x7cff01f7ff7ff else 0x63f8c1affeff7))) else (if i < 34 then (if i < 32 then 0x7afe817ffdfff else (if i < 33 then 0x57f5c1fbfbfff else 0x4df340dff7ffd)) else (if i < 36 then (if i < 35 then 0x7efe3577effff else 0x7de31cd7dffff) else (if i < 37 then 0x7bb8b32fbffff else 0x37f0ebab7ffff)))) else (if i < 44 then (if i < 41 then (if i < 39 then 0x2f505a8efffff else (if i < 40 then 0x1ff14ed9fffff else 0x7dcf7fd7dff5f)) else (if i < 42 then 0x2f4bffcefff3b else (if i < 43 then 0x7b3eff3fbfcff else 0x2f1bfebeffafe))) else (if i < 47 then (if i < 45 then 0x78ffb5ffed7ff else (if i < 46 then 0x4cef5dffd77fd else 0x62bef3ffbcff7)) else (if i < 49 then (if i < 48 then 0x3fdebff7aff7 else 0x15bdbfef6ff5) else (if i < 50 then 0x5f7cffdf3ffd else 0x751fffc7ffff))))))
private def modes_17 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_17 : List (List Nat) := [[0x3ffffffffffff,0x5ff7c65df197f,0x6d7b58bed62f7,0x77fde9a77a69f,0x6bdad3ceb4f3d,0x0,0x0],[0xffffffffff,0x3ff03ffc0ffff,0x5ff7c65df197f,0x6d7b58bed62f7,0x77fde9a77a69f,0x6bdad3ceb4f3d,0x0]]
private def auts_17 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[0,1,3,2,4,5,6,7,8,9,10,11,12],[1,0,2,3,4,6,5,7,10,12,8,11,9],[1,0,3,2,4,6,5,7,10,12,8,11,9]]
private def chkMode_17 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0xc 0x3ffff0 0xffffc00000 0x400010 0x300038000e4 0xc001c000701 0x3f003e000f80a 0x310c20830820 0x5ce70451c114c 0x541488052200 0x680a100684010 0x72bca12328483 badCols_17 m U b0 b1 b2
private def c17_0 : Cert := .s 0 0x42118444322 0x1025a0280438 0x1644a36c2312 [(20,.s 0 0x10a5a2102220 0x4291c004038 0x1414ad104012 [(22,.s 0 0x40016406220 0x100ca4100028 0x1414a1500202 [(27,.c 0 0x8404022 0x100820100028 0x100023502002)])]),(26,.s 0 0x1084a6282230 0x20104400428 0x1205a06c0012 [(14,.s 0 0x8006404220 0x1204a4000428 0x1284a0440202 [(35,.c 0 0x120004404600 0x884004028 0x120080440022)]),(35,.c 0 0x100184280630 0x20804402028 0x1200806c2012)]),(35,.s 0 0x42988240320 0x1a2100400438 0x1e1801440312 [(13,.s 0 0xa2100402420 0x42808200038 0xe1009602012 [(8,.c 0 0x2108202038 0x22900400120 0x2100960001a),(19,.c 0 0xc0100480420 0x180808000a 0xe1009402022)]),(14,.s 0 0x42008444320 0x182880000428 0x1c1081440702 [(41,.c 1 0x1880040408 0x4000840470a 0x43080400322)]),(19,.c 1 0x180108040a 0x40088400608 0x41101400222)]),(36,.s 0 0x8112406228 0x180120280530 0x10900068021a [(41,.s 1 0x1020280502 0x8030406708 0x910040022a [(4,.c 0 0x8110002238 0x120120000520 0x12101000001a)])]),(39,.s 0 0x48008086220 0x1a04a0084418 0x1e04a9000032 [(8,.c 0 0x28408006030 0x1000a0000128 0x1204a9004112),(18,.c 0 0x1a04a8004030 0x8000040428 0x1a84a1040012)]),(43,.s 0 0x82103402220 0x1024a1280018 0x1805a06c0032 [(14,.c 0 0x2008444222 0x1824a0000028 0x1804a3440202),(27,.s 1 0x210c0002 0x2a202018 0x210920003a [(22,.c 0 0x80028680020 0x100023082008 0x180003442022)])])]
private def c17_1 : Cert := .s 0 0x1200d624888 0x1a6cb5000810 0x1b04a046009a [(10,.s 1 0xe820040002 0x109a2800418 0x1000784481a [(22,.s 0 0x3008d404800 0x100c25004c08 0x130420440402 [(23,.c 0 0x8c04408 0x124084800800 0x12008044040a),(25,.c 0 0xc404802 0x1004a4000c08 0x1004a2440002),(38,.c 0 0x10028404008 0x1044a0000c00 0x11048044040a)]),(27,.s 0 0x30128804410 0x106821800808 0x136009044812 [(25,.c 0 0x10200a004810 0x2120000c08 0x100122040012),(39,.c 0 0x38009804010 0x100021804c08 0x130028040812)]),(34,.c 0 0x3a103004010 0x6405000c08 0x3040204441a)]),(23,.s 0 0x188a24088 0x1a4014c04810 0x12000866001a [(37,.c 0 0x182018204810 0x200086080a 0x1a0090840092),(39,.c 0 0x1a0088804090 0x8004824808 0x1a800004001a)]),(25,.s 0 0x1024a6204810 0x82104420808 0x1805a0640012 [(27,.c 0 0x2108604012 0x182120020808 0x180022440812)]),(32,.s 0 0x1010d220880 0x1a0c15000818 0x1b0500060012 [(38,.c 0 0x100508200090 0x14100020808 0x11040006001a)]),(39,.c 0 0x1a84a5004810 0x1000d024888 0x1b04a8040092)]
private def c17_2 : Cert := .s 0 0x1088f804818 0x10a025516800 0x11b802c1201a [(28,.s 1 0x141110000a 0x102190412808 0x103021c12802 [(4,.s 0 0x52110802010 0x1025a0100008 0x1514a1900012 [(11,.c 0 0x2581800812 0x53011000808 0x51400900012),(16,.c 0 0x52181800010 0x2031110008 0x5101081001a)]),(14,.s 1 0x140110000a 0x102010414008 0x103021c10002 [(31,.c 0 0x2011c14002 0x50001800008 0x52080510002)])]),(32,.s 0 0x1090a800018 0x100104112800 0x11180781281a [(34,.c 0 0x407002818 0x50105100800 0x5050000001a),(42,.s 0 0x40101800012 0x100803812808 0x140002112812 [(40,.s 1 0x10000a 0x100100012008 0x100001012802 [(4,.c 0 0x10100000018 0x40000100000 0x5000000001a)])])]),(34,.s 0 0x8407106800 0x50005404818 0x50400500012 [(37,.c 0 0x2402006818 0x52000100800 0x5040000001a)]),(42,.s 0 0x52883806810 0xa021510808 0x58802c1401a [(44,.c 0 0x5a003804010 0x102801500008 0x150000d04012)])]
private def c17_3 : Cert := .s 0 0xa06b05c8 0xd4836884940 0x51803c3400a [(13,.s 0 0x500324a21c0 0x84424a80548 0x51401e2048a [(27,.c 0 0x8e800c2 0x908208a0508 0x3480342204a),(35,.c 0 0xa00006825c0 0x40804080148 0xe1005402002),(41,.s 0 0x40030c82102 0x1420aa0508 0x61400600002 [(26,.c 0 0x20e80408 0x4248a0002 0x2040040200a)])]),(27,.s 0 0x1a0028e90980 0x48228a4508 0x1a4803414842 [(40,.c 0 0x184028294940 0x10020480548 0x194001410802)]),(34,.s 0 0x500124a41c0 0x84404280d48 0x5040162048a [(41,.c 0 0x40014404d02 0x4042a4808 0x60400680102)]),(41,.s 0 0x1200a0e90d00 0x408348a0108 0x161004430802 [(14,.s 0 0x120014414100 0x40824820508 0x161820c10002 [(31,.c 0 0x10c10502 0x40804824108 0x60084414002)])]),(44,.s 0 0x180000e84500 0x518148a0088 0x1d10054205c2 [(25,.c 0 0x180000684140 0x410040a054a 0x1c1006400002),(38,.c 0 0x50000e84580 0x1040008a4008 0x154000400142)])]
private def c17_4 : Cert := .s 0 0x10e0a0a92d80 0x5182c8a4118 0x15f00d016852 [(5,c17_0),(9,.s 0 0x1a902880218 0x1a64b41808c0 0x131ca39000da [(14,.s 0 0x18003c24288 0x1a44b5904040 0x1314a05200ca [(35,.c 0 0x180005404200 0x380500400a 0x1a30805000c2),(37,.c 0 0x1a04a2904200 0x12010824088 0x1b24a01200c2)]),(17,.s 0 0xa122ca0200 0x1a04b0880018 0x1a2581420052 [(26,.s 0 0x1285a4000200 0x68a0018 0x1204a2880052 [(22,.c 0 0x22c80208 0x1204a48a0000 0x12048040004a)]),(36,.c 0 0x188032880210 0x20120ca0048 0x1a1110400052),(38,.c 0 0x120c80212 0x1004a08a0048 0x104480400052)]),(21,.s 0 0x12982a00208 0x1a6534000840 0x131c2380024a [(22,.s 0 0x1200a0600040 0x94836800a48 0x131803c0020a [(34,.c 0 0x30003400240 0x84415200848 0x3040060000a)])]),(22,.s 0 0x10022c80288 0x1a44b4980840 0x1314815000ca [(35,.c 0 0x1200805800c0 0x80804080a48 0x12180150020a)])]),(18,c17_1),(20,c17_2),(22,c17_3),(25,.s 0 0x102126016940 0x5a82a0558 0x10348c290812 [(42,.s 0 0x42102006800 0x1024a02a0c18 0x1405a0280052 [(16,.c 0 0x400a2284450 0x2120090048 0x42102014012)]),(43,.s 1 0x300003000a 0x48a286018 0x15a8280052 [(11,.c 0 0x3588280010 0x82002080808 0x140a20005a)])]),(28,.s 0 0x501a0a041d0 0x102130012948 0x153001816812 [(17,.s 0 0x42130806010 0x1025800a0148 0x1414a1880152 [(41,.s 0 0x1225b0006010 0x42100820108 0x1614a0800112 [(19,.c 0 0x1204b0882000 0x401208a0008 0x161580000002)])]),(19,.c 1 0x141101000a 0x120190002888 0x121021882802),(34,.s 0 0x2411206818 0x52101000980 0x505002000da [(41,.c 0 0x2400204812 0x42110000908 0x60500002112)]),(41,.s 1 0x301001000a 0x40090a06018 0x41120a04112 [(11,.c 0 0x43180200810 0x201080090a 0x61000a00112)])]),(32,.s 0 0x1a4100892d80 0x5180c8a0118 0x1f500d012852 [(21,.s 0 0x1a4108212940 0x50900800148 0x1f5001812802 [(26,.c 1 0xc0020004a 0x100904012808 0x100004812842),(34,.c 1 0x40120000a 0xa4000002808 0xa4101000942)]),(34,.s 0 0x505080dc2 0x50005020818 0x74400082152 [(43,.c 0 0x400082058 0x901000a08c0 0x1050102009a)])]),(34,.s 0 0x2405280dc2 0x52005024818 0x74400086152 [(39,.s 0 0x8405086812 0x50005024d08 0x704000801d2 [(43,.c 0 0x88400086050 0x100000a08c8 0x9040100409a)]),(43,.c 0 0x400286058 0x920000a08c0 0x1240122009a)]),(41,.s 0 0x410aca80512 0x10a8208b0908 0x16b00c012812 [(14,.c 1 0xb80003000a 0x4088c024408 0x4102c804102)]),(43,.s 0 0x10888a800d8 0x18a020092840 0x11b80181201a [(14,.c 1 0xb80103000a 0x10888824088 0x11021804042),(17,.c 0 0x800a8880050 0x10a0200a2048 0x18b001802012)])]
private def c17_5 : Cert := .s 0 0x210a7a0100220 0x4381c004038 0x1414af106010 [(0,.s 0 0xa102402239 0x2243b2c004020 0x204108c504019 [(24,.s 0 0x108421006211 0x2040b01004028 0x21407a0100031 [(22,.s 1 0xea0102000 0xa28400229 0x81406029 [(44,.c 0 0x100000400021 0x1000028 0x100001500001)]),(27,.s 0 0x2100109006021 0x200b20000038 0x300221102011 [(39,.c 0 0x9000029 0x8001100000 0x8000000029)]),(45,.c 0 0x8401006219 0x240101004020 0x40580100039)]),(34,.s 0 0x2406006039 0x24a304400220 0x48500500219 [(49,.c 0 0x2002404000239 0x42004500020 0x40402402019)]),(44,.c 0 0x10a302400231 0x204390c004028 0x214100c504011)]),(22,.s 0 0x224000c404220 0x100cb4100028 0x3404a3502200 [(33,.s 0 0x100204500220 0x140c004028 0x101409506000 [(42,.c 0 0x40001406020 0x100401100008 0x140600500020)]),(36,.s 0 0x100012506020 0x200820000228 0x301020500200 [(49,.c 0 0x100022502200 0x2000830000028 0x2101000500020)])]),(45,.s 0 0x24b10e002230 0x2510004028 0x24148c104010 [(24,.s 0 0x248108000230 0x490100028 0x240489102010 [(14,.c 1 0x490100008 0x8018000228 0x8081004020)])])]
private def c17_6 : Cert := .s 0 0x224000c64c320 0x1004b4080429 0x3644a34c2301 [(33,.s 0 0x18000c606021 0x40204040728 0x1c1201442301 [(19,.s 0 0x180200480201 0x4100c080428 0x1e100d402021 [(34,.c 0 0x604080221 0xc0004400428 0xe0401482001)]),(34,.s 0 0x40004644220 0x604000529 0x60401442609 [(43,.c 0 0x80001406220 0x601204008 0x80400640028)]),(41,.s 0 0x10000c604021 0x40204040728 0x160200442301 [(36,.c 1 0x1200202100 0x200400729 0x406029)])]),(35,.s 0 0x218000868c501 0x41804080128 0x1e1084402421 [(9,.s 0 0x202000460c220 0x100884080029 0x121081480201 [(43,.c 0 0x2080000484220 0x100880284008 0x181081608020)]),(18,.c 0 0x200000c64c021 0x180884000428 0x1a0081440401),(24,.c 0 0x218008828c501 0x40800480128 0x1c0081402421)]),(36,.s 0 0x220002068c300 0x1030080529 0x221002402221 [(43,.s 1 0x201020288000 0x200022406208 0x1000408228 [(49,.c 0 0x2080020480220 0x100022082008 0x181002402020)]),(44,.s 0 0x202000060c220 0x100012080528 0x121002480300 [(0,.s 0 0x2000000484229 0x120002084100 0x121002408029 [(21,.c 0 0x100000600021 0x28 0x101000400001)])])]),(43,.s 0 0x220000864c220 0x1804a0000028 0x3804a3442200 [(19,.c 0 0x2000028480228 0x3804a0088000 0x180483402028)])]
private def c17_7 : Cert := .s 0 0x21024ac28c031 0x4a314040728 0x16c7a30c2311 [(20,c17_5),(22,c17_6),(35,.s 0 0x204290824c320 0x102180080439 0x1608810c2311 [(26,.s 0 0x100004288431 0x2000904040228 0x21201800c2211 [(14,.c 0 0x4004621 0x120884000028 0x120080044001)]),(36,.s 0 0x200110020c620 0x180800000039 0x21a100020e011 [(8,.c 0 0x200010020c039 0x120900002120 0x121000002019),(19,.c 1 0x80008a408 0x2001100000609 0x100000a021)]),(43,.s 0 0x2182188000230 0x290120c028 0x18008124e010 [(19,.c 0 0x2100188080220 0x80900000028 0x18008108a000)])]),(36,.s 0 0x2009300004231 0x300030080528 0x321022086111 [(15,.c 0 0x88122080321 0x120030080118 0x1a1100008031),(21,.c 1 0x21010202008 0x80212000229 0xa0120002121),(43,.s 0 0x88302006220 0x300120080038 0x381020086010 [(49,.c 0 0x180022082210 0x2000020080028 0x2181000000030)])]),(43,.s 0 0x200a10a20c228 0x3827a0000030 0x1884a3002218 [(18,.s 0 0x21825a820c030 0x202101000028 0x3806a3040010 [(39,.c 0 0x18048900c010 0x208021000028 0x188480040038)]),(19,.c 0 0x21887a0080200 0x200028088028 0x18048b002028)]),(45,.s 0 0x242108244320 0x2590080439 0x2644830c2311 [(26,.s 0 0x2081040c0220 0x484000439 0x2204820c2011 [(14,.c 0 0x8406004221 0x200004040428 0x220480044001),(21,.c 0 0x102042221 0x200504200028 0x20480240009)]),(39,.s 0 0x248000042320 0x400084439 0x2604010c4111 [(27,.s 0 0x2080000c2120 0x8004438 0x2200090c4110 [(0,.s 0 0x8004039 0x208000040120 0x28001042019 [(19,.c 0 0x8080029 0x208000080000 0x8000000029)])]),(31,.s 0 0x248000040320 0x1004439 0x260081044111 [(19,.c 0 0x8080080221 0x240000000428 0x260081080001)])])])]
private def c17_8 : Cert := .s 0 0x2108321092b01 0x240830480118 0x340081412891 [(14,.s 0 0x180489014081 0x240811404308 0x3c0600410301 [(29,.c 0 0x19014209 0xc8021404100 0x48010410089),(39,.s 0 0x248001004300 0x180401014009 0x3c0480010181 [(27,.c 0 0x180009014081 0x208001004108 0x188000010009)])]),(27,.s 0 0x180028480191 0x2008b20090108 0x2188301412011 [(11,.s 0 0x80009400891 0x2008901000908 0x2088300400111 [(19,.c 0 0x80008480881 0x2008b00080008 0x2088301400801)]),(45,.s 0 0x200108080190 0x80100410109 0x280001492011 [(39,.c 0 0x80008080091 0x208000090108 0x88001012019)])]),(34,.s 0 0x2008701080a11 0x240011400908 0x240400480191 [(13,.s 0 0x80500080191 0x2240210080108 0x22c0601002011 [(22,.s 1 0x4000600080180 0x210402109 0x1400089 [(43,.c 0 0x80001400080 0x401000008 0x80400402000)]),(39,.c 1 0x8001002008 0x80400000099 0x80401082111)]),(43,.c 0 0x2208300480210 0x80400080888 0x200401400098)]),(43,.c 0 0x2308321080a10 0x80801412808 0x3800a0492090)]
private def c17_9 : Cert := .s 0 0x204832c884310 0x180830c92909 0x1c108c416891 [(18,.s 1 0x400ea10040008 0x180cb8000099 0x180625044811 [(22,.s 0 0x2000009c04088 0x1844b5800801 0x1006a0440089 [(35,.c 0 0x18008d404881 0x2000805004808 0x2180000440001),(45,.c 0 0x489804089 0x284015c04000 0x200400440009)]),(23,.s 0 0x200a18c040880 0x82014804819 0x208c300844011 [(44,.s 0 0x210210c004080 0x80110800019 0x182204840091 [(38,.c 0 0x2000108804019 0x104100000080 0x100000840099),(39,.c 0 0x8804099 0x188004804000 0x108000040019)]),(45,.c 1 0x408e014040000 0x8009c800099 0x100844019)]),(32,.s 0 0x180505000891 0x20081d000808 0x380408040011 [(38,.c 0 0x508000099 0x304100000800 0x300400040019)])]),(24,c17_8),(34,.s 0 0x200a700080219 0x2c6014480900 0x240400400199 [(13,.s 0 0xa410082019 0x242104480180 0x44700400099 [(43,.c 0 0x220a300480010 0x82400080088 0x200400402098),(49,.s 0 0x2000404080111 0x40014400188 0x44400482091 [(37,.c 0 0x2400000091 0x2042010000108 0x2040400002111)])]),(14,.s 0 0x8a614004001 0x242004400308 0x2c0400404381 [(38,.c 0 0x400004181 0x240000400308 0x244400404201)])]),(37,.s 0 0x2102028812b01 0xc0830804118 0x1c2080016891 [(33,.s 0 0x42208000b80 0x82000804819 0xc0200806311 [(16,.c 0 0x2008810181 0xc0000804118 0xc2200014011),(44,.s 0 0x102200800301 0x40008804118 0x142008004091 [(43,.c 0 0x208804218 0x182000804000 0x102008000098)])]),(45,.s 0 0x242088000380 0x82010804019 0x2c0000806311 [(16,.c 0 0x2098010089 0x2c2000804110 0xc0010814019)])]),(38,.s 0 0x1001a0c90981 0x2240028880308 0x2344008412a01 [(4,.s 0 0x2000108800319 0x304120012900 0x104080812099 [(42,.s 0 0x2401a0800090 0x100020810809 0x344000012811 [(49,.s 0 0x1000a0000891 0x2040020800808 0x2144000802011 [(16,.c 0 0x40000000090 0x2000000010008 0x2044000010010)])])]),(14,.c 0 0x100088c14081 0x240020804308 0x344020410301)]),(45,.s 0 0x24800c886210 0x80110c94009 0x2c118c410091 [(8,.c 0 0x118804019 0x208100412100 0x9080c12099)])]
private def c17_10 : Cert := .s 0 0x258217444300 0x100ca5024049 0x3744a0540341 [(10,.s 1 0x400ea02050008 0x120ca0000448 0x120627044040 [(22,.s 0 0x120081c14400 0x25180d804008 0x37120c450040 [(25,.s 0 0x22454040 0x24002c000448 0x24108c450000 [(34,.c 0 0x240006404000 0x404000408 0x240400440040),(44,.c 0 0x100008404040 0x41004000448 0x141006440000)]),(29,.c 0 0x20450440 0x5102c004048 0x7500d454000),(34,.c 0 0x250005444400 0x20405004048 0x274600440040),(38,.c 0 0x104008814000 0x250000c40408 0x354080450040)]),(23,.c 1 0xe200050048 0x24108c000408 0x24120c844040),(27,.s 0 0x10e008014000 0x202a20040448 0x32ca23050040 [(40,.c 0 0x10e221010040 0x10028004448 0x116009054000)]),(36,.s 0 0x18a22004040 0x120020010448 0x131800014000 [(45,.c 0 0x8002010448 0x220000004040 0x29002014008)])]),(16,.s 0 0x8213c14009 0x25182d804100 0x7108c510049 [(37,.s 0 0x2018014009 0x252a22800100 0x70082910049 [(43,.c 0 0x82008014000 0x212a22800008 0x90082810048)]),(38,.c 0 0x88410049 0x250020804140 0x54000c14009),(43,.s 0 0x8003c14008 0x291029800000 0x219288410048 [(35,.c 0 0x80009414040 0x801000048 0x81080410000)])]),(23,.s 0 0x10a200c04201 0x24101c824008 0x36308c520041 [(8,.s 1 0x20f280000100 0x200218424108 0x1080c20008 [(0,.s 1 0x207200020100 0x200288400109 0x4000c04009 [(39,.c 1 0x28080020008 0x1008024009 0x21080800101)])]),(18,.s 1 0xe280020008 0x18464009 0x280c40001 [(26,.c 0 0x8200c04009 0x320084824000 0x120080440009),(45,.s 1 0x402e080000008 0x18444009 0x20080c40001 [(43,.c 0 0x202088c04000 0x88000804008 0x20a000440008)])]),(38,.c 0 0x100088804241 0x240000c24008 0x344080400041),(43,.c 1 0x203280020040 0x208208400208 0x8080c04048)]),(27,.s 1 0x20ea20140140 0x210a28420108 0x10001564048 [(0,.s 0 0x102029004041 0x210820460148 0x316203440101 [(20,.c 0 0x10a203404001 0x210829004008 0x112008500009),(39,.c 1 0x28001060008 0x100008024009 0x120021000141),(41,.c 0 0x102028404101 0x200a20060108 0x322200440001)]),(25,.c 0 0x180028504140 0x202020020148 0x382002540000)]),(36,.s 1 0x201820120140 0x218a32400308 0x10000504248 [(0,.s 0 0x108222400341 0x11820024148 0x131000504001 [(45,.c 0 0x8002404209 0x201000104100 0x221000400049)])]),(37,.s 0 0x182432004001 0x252800060308 0x3f04a0140341 [(33,.s 0 0x42200044300 0x182400020009 0x1e0600140341 [(40,.s 0 0x52200004200 0x182400000009 0x1d0400144041 [(8,.c 0 0x100400004101 0x12000000108 0x112600000001)])])]),(43,.c 0 0x218203404200 0x180ca1024008 0x3904a0440040)]
private def c17_11 : Cert := .s 0 0x21824ad208811 0x12115420c08 0x1907a2460011 [(23,.s 0 0x2188a00409 0x3a2104428810 0x1a0200c40419 [(28,.s 0 0x2120180800010 0x202010c28808 0x322080468810 [(21,.c 0 0x20180e00000 0x302010800808 0x322100440800)]),(38,.s 0 0x2000108e48001 0x100080820418 0x104180440011 [(11,.c 0 0x2000008e00019 0x4180800c00 0x180440419),(45,.c 0 0x188a00011 0x200100440408 0x204000c40011)]),(39,.c 1 0x28080060408 0x80008828419 0xa0084800811),(49,.c 0 0x18208c400811 0x2002004860c08 0x21a0000c40011)]),(35,.c 0 0x208210d608c01 0x122885000818 0x1a0180440411),(38,.s 0 0x2010128648800 0x1004a0020c19 0x114580440011 [(45,.c 0 0x588200011 0x200100440408 0x204400440011)]),(39,.c 1 0x28080060408 0x180428028419 0x1a04a5000811),(41,.s 0 0x2002108608409 0x3225a4020810 0x1206a0440419 [(28,.c 0 0x21205a0208010 0x202130420808 0x322480460810)]),(45,.s 0 0x2489200018 0x282105400401 0x80502640419 [(28,.c 0 0x202181400010 0x2411200008 0x200400640010)])]
private def c17_12 : Cert := .s 1 0x27813002008 0x180898610809 0x1a0123412941 [(9,.s 1 0xa5490200840 0x94b12800a08 0x32887800048 [(0,.s 1 0x25c02200008 0x100ba0000249 0x1260a7000841 [(22,.s 0 0x100085600841 0x210a27800a08 0x115002c00249 [(34,.c 0 0x401200049 0x230005400a40 0x34602400209),(41,.s 0 0x100220c00a01 0x1824a00008 0x121084600801 [(45,.c 0 0x400209 0x200000200000 0x20000600009)])]),(23,.c 1 0x25084200840 0x4304800a09 0x22080800049)]),(22,.s 1 0xa5494200840 0x94216400a08 0x30081c00048 [(29,.c 0 0x10020600248 0x85034000040 0x31003400208),(35,.c 0 0x20081600240 0x180805000848 0x1a1004400a00)]),(29,.c 0 0x10020200248 0x87034000040 0x33003000208)]),(23,.s 0 0x4138ca00100 0x102010c12909 0x16300c612841 [(38,.s 0 0x40188a00140 0x100100410949 0x144000c12801 [(45,.c 0 0x188610049 0x240100800140 0x44000c12009)]),(43,.s 0 0x180088e12800 0x203000800008 0x383200412840 [(32,.c 0 0x180108212040 0x200100800848 0x181000812008)]),(45,.s 0 0x24108ca00100 0x2010c12109 0x263004412041 [(32,.s 0 0x118210049 0x240104800140 0x60010812009 [(36,.c 1 0x21000200048 0x110012009 0x20100810141)])])]),(26,.s 0 0x101a0600048 0x300524010841 0x130402412009 [(33,.c 0 0x100404210801 0x30004402808 0x130600412041),(35,.c 0 0x100084612801 0x904000808 0x120100412041)]),(33,.s 1 0x21401202008 0x102200410809 0x122001412941 [(27,.c 0 0x182009612801 0x12201000908 0x1b0000412049),(43,.c 1 0x1600200048 0x180000412008 0x182201410840)]),(34,.s 0 0x500200149 0x2d4110400940 0x270403402009 [(37,.c 1 0xa2012002800 0x80410200809 0x20402002149)])]
private def c17_13 : Cert := .s 0 0x2000028c90309 0x3804a49a8d00 0x1a4483512409 [(6,.s 0 0x2180220c12a01 0x25103c820408 0x3d108c432841 [(15,.s 0 0x180028418041 0x50832800248 0x1d1082c10201 [(26,.s 1 0xc84008040 0x6418209 0xa0c10049 [(40,.c 0 0x100420010241 0x10024408048 0x110480410009)]),(34,.c 0 0x80400008041 0x50010400248 0xd4402400201),(38,.s 0 0x100028418041 0x50020800248 0x154000c10201 [(31,.c 0 0x80410049 0x50000808240 0x54000c10209)])]),(25,.s 0 0x180022412a41 0x224102c020448 0x23c108c410801 [(34,.c 0 0x2000400000649 0x2c0004420840 0xc0402402409)]),(34,.c 0 0x2000600000649 0x2d4014420840 0x250400422409),(35,.c 0 0x180000410e41 0x204180c000048 0x21c108c412801),(38,.c 1 0x4080030448 0x2100008422e09 0x1000a0c02841)]),(28,.s 0 0x2250020c88300 0x1000308b2908 0x370090512a00 [(24,.s 0 0x2250001420a00 0x1004b1180908 0x3504a05aa100 [(16,.c 0 0x2000021098100 0x250030480108 0x250081510000)]),(34,.c 1 0x400041018a008 0x2240010420a08 0x24000042a900),(36,.c 0 0x2120020c92b00 0x2110308a0108 0x33100053a800)]),(33,.s 0 0x180200c92b01 0x5100c8a0508 0x1f100d412801 [(20,.s 0 0x100201c12a01 0x5100d800008 0x15100c512801 [(34,.c 0 0x405002a09 0x50005500800 0x50600400009)]),(34,.c 0 0x600080709 0xd00044a0900 0x70401422409)]),(35,.s 0 0x180000492f01 0x204180c088108 0x21e108c51a801 [(24,.s 0 0x180080490d01 0x2040808080308 0x21c000941aa01 [(20,.c 0 0x100001412a01 0x2040809000808 0x2140088510001)])]),(36,.s 0 0x220102288a300 0x180020cb0d09 0x23a1000518801 [(40,.c 0 0x2180020492b01 0x11020080508 0x19100051a801)]),(40,.s 0 0x205000d408b00 0x1004a5080c09 0x1544a0482301 [(16,.s 0 0x2000008498009 0xd0024180500 0x54005410009 [(31,.s 0 0x2080005418001 0x10085080508 0x94080590101 [(42,.s 0 0x2000001098001 0x50000480408 0x50081510001 [(38,.c 0 0x80410000 0x50000000008 0x54000410000)])])]),(20,.s 0 0x205000d400a00 0x425100809 0x50480402009 [(44,.c 0 0x210000d400201 0x50005000008 0x150000500001)]),(43,.c 0 0x2010028480208 0x1804a0088800 0x190481402008)]),(42,.s 1 0x40244031a0408 0x100080432c09 0x124023c10801 [(15,.c 0 0x1004a0890001 0x40020c88008 0x164403418001)])]
private def r17_0 : Cert := .s 0 0x2018b22880358 0x1800301bad41 0x195813812819 [(1,c17_4),(5,c17_7),(7,c17_9),(14,c17_10),(18,c17_11),(21,c17_12),(22,c17_13),(26,.s 0 0x2018b06800a18 0x1004241a8c41 0x130ca2882059 [(16,.s 0 0x2008320010009 0x210826888010 0x30882990059 [(10,.c 0 0x109a0880458 0x2208224090040 0x2038a02810018)]),(45,.c 0 0x8502882251 0x200104000448 0x220484980011)]),(27,.s 0 0x201092a888150 0x102121032d49 0x136803992811 [(33,.s 0 0x10208880110 0x1020018b2d09 0x132009112851 [(43,.c 0 0x12009880810 0x182001032808 0x190200892050)]),(39,.s 0 0x18028882118 0x1800209b8d01 0x1b0009010859 [(45,.c 0 0x8000892009 0x280008980510 0x220009010059)]),(43,.s 1 0x2020010a2800 0x221080a828818 0x10923802058 [(16,.c 0 0x201200a888018 0x282920090000 0x90103810058)]),(45,.s 0 0x2100800419 0x202008180140 0x2400b982059 [(16,.s 0 0x2103010141 0x200108080558 0x226009190011 [(23,.c 1 0x4026000110408 0x8880419 0x20100980151)])])]),(31,.s 0 0x2258800880310 0x2011890d09 0x272881110851 [(15,.s 1 0x402e811010048 0x80890008019 0xa0081880151 [(9,.s 1 0x400e811008008 0x80892000219 0x80081088051 [(23,.c 0 0xa000880219 0x86010088000 0xa4090800059)]),(25,.c 0 0x2000098009 0xc2002080110 0x40082010059)]),(17,.s 0 0x8a092080011 0x20420008a0308 0x20e0081800351 [(38,.c 0 0x2000080080351 0x400008a0148 0x44080800011)]),(25,.s 0 0x82002090a01 0x2242000080508 0x22c0080110941 [(4,.c 1 0x4082080110540 0x80002100719 0x80000859)]),(38,.s 0 0x2004000890b00 0x250000880518 0x254080010850 [(0,.c 0 0x2000000890309 0x254000880910 0x250080010059)]),(43,.s 0 0x208a001010a00 0x12801880818 0x90080890050 [(45,.c 0 0x82080880010 0x20a000090208 0x88001810258)])]),(34,.s 0 0x2088700180740 0x2000100a8859 0xa4413102519 [(37,.s 0 0x2412002819 0x2242200128f00 0x2260600000359 [(40,.s 0 0x2082600008811 0x52010000f08 0xd0400100351 [(13,.s 0 0x2080600000151 0x12010002548 0x92400102011 [(42,.s 0 0x2002600100040 0x52010000418 0x50400102050 [(0,.c 0 0x2400002001 0x52000000008 0x50400000001)])])]),(43,.c 0 0x82402002a10 0x2202000028808 0x2280600008050)]),(40,.s 0 0x2008700080749 0xd4010080950 0x5040100a419 [(20,.c 1 0x410102008 0x2008310000219 0x1002811)]),(42,.s 0 0x2008700080051 0x240010028c48 0x2644030aa811 [(20,.c 0 0x8413002019 0x2240301000800 0x2040700100019)])]),(37,.s 0 0x218221001a801 0x52802820f08 0x1f0812912341 [(4,.s 0 0x2050a22800310 0x102030812d09 0x172802112851 [(15,.s 0 0x182020008011 0x52812800308 0x1f0022800351 [(16,.c 0 0x2010018009 0xd2822800110 0x70812810059)]),(17,.s 0 0x182032002011 0x2042000820308 0x21e0020800351 [(33,.c 0 0x102200000341 0xc0000820158 0x1e2000802011)]),(43,.c 0 0x2012202800a18 0x382820012800 0x190002812058),(45,.c 0 0x2002812301 0x240010800518 0x262000110051)]),(29,.s 1 0x2200213a400 0x2000010108609 0x20032002149 [(43,.c 0 0x2000000018248 0x92020020040 0x12002032208)]),(45,.c 1 0x22010110408 0x80012802609 0xa0000900141)]),(41,.s 0 0x2249320880310 0x1000308b0d09 0x361010012811 [(15,.s 0 0x128120890300 0x830880119 0x121000018011 [(42,.s 0 0x48920880010 0x30898009 0x60810010019 [(44,.c 0 0x100000888011 0x48910880008 0x168100000011)])]),(35,.s 0 0x2041100080310 0x100800090909 0x161000012811 [(10,.c 0 0x2040900080010 0x120000092c08 0x161800012810)])]),(42,.s 0 0x2058b22880050 0x100031092c49 0x15080391a811 [(17,.c 0 0x2108330080051 0x400208a0048 0x144013802011),(38,.s 0 0x2100120090841 0x50020880458 0x154000812811 [(15,.s 0 0x50120808050 0x100120010049 0x154000810011 [(19,.c 0 0x100020898001 0x50120880008 0x154100010001)]),(45,.c 0 0x100090449 0x240000880050 0x44000812019)]),(45,.s 0 0x248100880010 0x11892409 0x240001112051 [(25,.c 0 0x102092041 0x240000080458 0x240100110011)])]),(45,.s 0 0x209003882310 0x80110890509 0x281101110051 [(38,.c 0 0x100880659 0x200000090140 0x4000812019)])]
private def c17_14 : Cert := .s 0 0x290256820c425 0xa46b50440320 0x7414a0440705 [(4,.s 0 0x2a4b34c000230 0x9824e0100525 0x74148e043015 [(15,.c 0 0x9025e8008035 0x8ce956000320 0x549ca2040315),(28,.c 0 0x9025f0002034 0x3a42140101320 0x27414a0040314),(35,.s 0 0x9021c0000635 0x284384c001120 0x254108c042015 [(20,.s 0 0x902140002235 0x284394c000020 0x214108c100015 [(46,.c 0 0x2002108000235 0x402904000020 0x400800100015)]),(43,.c 0 0x29021c8000234 0x882940003020 0x581080042014),(48,.s 0 0x102184000435 0x100280c000320 0x1100008042215 [(36,.c 0 0x100100002235 0x1900000520 0x1101000000415),(42,.c 0 0x102180000435 0x1042800000020 0x140800002015)])]),(38,.c 1 0x404020043500 0x1004a8000715 0xd00580043035),(48,.s 0 0x10a5a2002625 0x100210c000130 0x11014a8040415 [(42,.c 0 0x1025a0000435 0x104a000000020 0x148422002015)])]),(12,.s 0 0x224b308000220 0x1864b4000425 0x3414aa001405 [(21,.s 0 0x1025a8200025 0x2c6b14000220 0x340e22001205 [(22,.s 0 0x100088600025 0x2c4a34000220 0x340a22401205 [(34,.c 1 0x84414201000 0x84216400205 0x401025),(36,.s 0 0x100222200224 0x80810401021 0x181020600005 [(45,.c 0 0x200000600024 0x1020 0x201000400004)])]),(36,.c 1 0x201820201000 0x200a32000205 0x110001025)]),(22,.s 0 0x21004ac000625 0x240814401020 0x3446a2400405 [(36,.s 0 0x2100200400225 0x80832001420 0x101812401005 [(45,.c 0 0x2400225 0x281010000420 0x201000401005)]),(43,.c 0 0x2300008400224 0x80ca0001020 0x3806a2400004)]),(35,.c 0 0x210200c000625 0xc2904001020 0x1c1180000405)]),(13,.s 0 0x80a552002425 0x2a43b6c200120 0x304540c300405 [(19,.s 0 0x8112482405 0x2241a2c080020 0x304514c400425 [(34,.c 1 0x1084600080400 0x88112402405 0x1004344400025),(43,.c 0 0x200800a082004 0x280b20480020 0x2081148400024)]),(22,.s 0 0x800052402425 0x2a41a6c200120 0x304500c700405 [(34,.c 1 0x5084604300100 0x80016402505 0x1804240400425),(43,.c 0 0x280004a202024 0xa80a60400020 0x2081008600004)]),(43,.c 0 0x280a54a202024 0xa82b60000020 0x2081408200004)]),(19,.s 1 0x485c94080000 0x18c216400605 0x5011c0400425 [(15,.s 1 0x85c14088000 0x18c0b6000205 0x1011e0008025 [(22,.s 0 0x4c408224 0x104cf4080021 0x5004a2480205 [(36,.c 0 0x100002400225 0x80830080020 0x101820488005),(42,.s 0 0x1004b2080005 0x40020488020 0x1444c0400025 [(35,.c 0 0x488004 0x40800080020 0x40000400024)]),(43,.s 0 0x48408224 0x1804e0080020 0x500482480204 [(35,.c 0 0x408024 0x80800080020 0x800480004)])]),(27,.c 0 0x100168088021 0x8c940000024 0x508822080005)]),(27,.s 0 0x2100148400425 0x1284b60080020 0x700a22480405 [(39,.c 0 0x108040000025 0x280068080420 0x1700008080005)]),(29,.c 0 0x8022480605 0x20c5034080020 0x3441000400425),(48,.s 1 0x1c94080000 0x108016400605 0x101180400425 [(42,.c 0 0x108492080405 0x40900480020 0x1140580400425)])]),(20,.s 0 0x90a742000225 0x2a4396c004020 0x214148c104005 [(22,.s 1 0x601ea0100000 0x300a32404005 0x5010c4400025 [(9,.s 0 0x2100244400225 0x800876104020 0xd01892404005 [(34,.s 0 0x2200244400224 0x800444104021 0xe00402404005 [(28,.c 0 0x400224 0x410000020 0x400500004)]),(45,.c 0 0x800052004225 0xa00044500020 0x401090504005)]),(27,.c 0 0x2900048404025 0xa00a60100020 0x700a02400005),(42,.c 1 0xea0100000 0x100a32404005 0x9000c0400025)]),(28,.c 0 0x902550004024 0x2a42160100220 0x2741480000204),(46,.c 0 0x200a704004225 0x20282c100020 0x40040a104005)]),(25,.s 0 0x29025e820c425 0xac2144400320 0x7404a2440605 [(36,.s 0 0x900102404025 0x3a80120000720 0x3301000408205 [(21,.c 1 0x1201020200100 0x200022400305 0x1800100400025)]),(48,.c 0 0x1024ac204425 0x1042104400320 0x1405a2440705)]),(26,.s 0 0x29005a020c425 0xa08b04040220 0x1508ea0040605 [(22,.s 0 0x210048420c425 0x200a24440220 0x1500480440605 [(47,.s 0 0x900080600425 0xa00824008220 0x100a20440205 [(34,.c 0 0x800200400625 0xa00404208020 0x400640405)])])]),(39,.s 0 0x90046800c425 0x1a48040040320 0x5494a0040705 [(43,.c 0 0x808448004224 0xb800e0008020 0x5814a8044004)]),(43,.c 0 0x280214860c224 0xb82fe0000020 0x581480440204),(48,.s 0 0x1025a8204425 0x42910440320 0x11404a0440705 [(36,.c 0 0x100110204425 0x1000920400320 0x1101010400605)])]
private def c17_15 : Cert := .s 0 0x90a542002231 0x2a43b6c004020 0x214148c104011 [(22,.s 0 0x500057406001 0x2241a6d000020 0x2541088502021 [(9,.s 0 0xd00242400221 0x2a01865004020 0x2501085504001 [(28,.s 0 0x2a00040404220 0xd00070100020 0x701011400200 [(31,.c 0 0x2a00000404220 0x800090100020 0x200081500200),(34,.c 1 0x411100000 0x2200010404200 0x200041400220)]),(34,.c 0 0x400243400221 0x2a00445004000 0x2c00400504021)]),(34,.c 1 0x445102000 0x400256400021 0xc00001406021),(47,.s 0 0x900212402001 0xa4182c000020 0x14108c502021 [(24,.c 0 0x900019002021 0xa40a20400020 0x140081502001)])]),(24,.s 0 0x2808788100220 0xf00830000031 0x500499102011 [(14,.s 0 0x500098004021 0x48a20100220 0x548a81000201 [(34,.c 1 0x200401100000 0x208210004201 0x11004021),(45,.c 0 0x8011004221 0x240009104000 0x640098000021)]),(42,.c 1 0xe21100000 0x108ab0002011 0x900181000031)]),(28,.c 0 0x902550006030 0x2a42160100220 0x2741480000210),(46,.c 0 0x200a704004231 0x20282c100020 0x40040a104011)]
private def c17_16 : Cert := .s 0 0x2a4004864c320 0x9804f0080421 0x3644a34c2301 [(12,.s 0 0x224000c600220 0x180cb4001421 0x3e44a3400601 [(33,.s 0 0x180204400621 0x140c201020 0x1a1409600401 [(42,.c 0 0x100400201401 0x40200401020 0x160401400021)]),(36,.s 1 0x201822201000 0x2200820400601 0x2401421 [(28,.c 0 0x2020000600220 0x300030001020 0x321020400200)])]),(26,.s 0 0x1020084600620 0xa00e24084021 0x1c204024c6201 [(15,.s 0 0xc00002440221 0x800c24088020 0x420ca04c0001 [(44,.c 0 0x900002400221 0x8008040c8020 0x1208004c0001)]),(44,.s 0 0x2900000604421 0x800a06040220 0x1120a02440601 [(19,.c 0 0x100202480601 0x2000804080020 0x3120004400421)]),(49,.c 1 0x20ca0080400 0x400022442601 0x420084440021)]),(33,.s 0 0xd00200400221 0x880408284520 0x520409686001 [(18,.c 0 0x800008644021 0x980600000420 0x1a0401440401),(36,.c 1 0x1200202100 0x200400721 0x800000486021),(42,.c 0 0x900400284401 0x840200484020 0x160401402021)]),(35,.s 1 0x4018800c0500 0x210000860e501 0xd010c0402021 [(9,.s 0 0x29a0000484200 0xc008c0084021 0x5a10c1408021 [(21,.s 0 0x18200c0600220 0x980840000021 0x11a1001400201 [(46,.c 0 0x80000400221 0x400800200020 0x4a0001600001)]),(48,.c 0 0x100080084201 0x1000800484020 0x1101081400021)]),(24,.s 0 0x28c000868c020 0xd00880080501 0x5c0081402421 [(18,.s 0 0x280000864c021 0x980880000420 0x180081440401 [(48,.c 0 0x100089604401 0x1000801004020 0x1100000440421)]),(48,.s 0 0x40088684020 0x100801086101 0x1140001402021 [(10,.s 1 0x1000801082000 0x1100008404400 0x100001402420 [(31,.c 0 0x1000080400420 0x800000020 0x1000001400000)])])]),(42,.s 0 0x9000c0602421 0x284084000c020 0x316000040e001 [(19,.c 1 0x10208c0082000 0x1100040408401 0x120080402021)])]),(36,.s 0 0x980002402621 0x2a0102020c120 0x31a100060c401 [(19,.s 0 0x22482221 0x2281030088400 0x3221000408021 [(44,.s 0 0x2000000480221 0x1a0012080400 0x121002408021 [(48,.c 0 0x480621 0x1100012080000 0x101012400021)])]),(28,.c 0 0x382000060c220 0xb00030002120 0x1121010402200)]),(46,.s 0 0x400020480721 0x208443828c100 0x242040b60c021 [(45,.s 0 0x400008684121 0x280010080700 0x624003400221 [(34,.s 1 0x40a4400280500 0x480002400721 0x424001404021 [(28,.c 1 0x4220401280100 0x200010404300 0x20001400220)])])]),(48,.s 0 0x40018444320 0x11004a0080021 0x1404a34c2301 [(10,.s 0 0x40008444020 0x11004a0000420 0x1404a3442400 [(19,.c 0 0x400a8480020 0x1100420080400 0x140403402420)]),(21,.s 0 0x40088640320 0x1100420000021 0x140423442301 [(28,.c 0 0x40010442320 0x11004a0200020 0x1404a1640300)])])]
private def c17_17 : Cert := .s 0 0x29005a828c031 0x8c8b10040720 0x148ea10c2311 [(12,.s 0 0x21887a0000621 0x240818001030 0x3c04a9000411 [(21,.c 0 0x1805a8200021 0x240b10001220 0x3c0621000201)]),(45,.s 0 0xa40108244320 0x880590080431 0x2404810c2311 [(39,.s 1 0x480480080500 0x88001006711 0xc00081004031 [(18,.c 1 0x88001040400 0x80488004411 0x800481000031),(27,.c 0 0x808001006031 0xa80008080520 0x600009084011)]),(46,.c 0 0x80111004621 0x200409284110 0x480418280031)]),(46,.s 0 0x2408310000231 0x80428284520 0x40041928c011 [(35,.s 0 0x2400908000230 0x80100084521 0x40080108c011 [(21,.c 0 0x80108000221 0x400900200120 0x480001200001)])]),(48,.s 0 0x1005b8084031 0x1048900040320 0x148ca10c2311 [(10,.s 1 0x8821042400 0x1004a8084410 0x100581082030 [(42,.s 0 0x48980000420 0x1100420080030 0x148c21082010 [(14,.c 0 0x1004a0004420 0x1048800000020 0x148ca1000400)])]),(21,.s 0 0x409a8240320 0x1100110000021 0x140831042301 [(34,.s 0 0x500200021 0x1040100040320 0x40401042301 [(28,.c 0 0x510202020 0x1040100040320 0x40401240300)])])])]
private def r17_1 : Cert := .s 0 0x9025c0080631 0x2a43a6c20c120 0x254148e2cf011 [(2,c17_14),(20,c17_15),(22,c17_16),(24,c17_17),(28,.s 0 0x2a42150046320 0x1902560289030 0x27414a02c0310 [(41,.s 0 0x902570286030 0x2a42140049320 0x23604a02c0310 [(36,.c 1 0x20102020b100 0x2200130084310 0x80001008f030),(46,.s 0 0x2402110000230 0x20242020c120 0x42041020c010 [(19,.c 0 0x2000520080220 0x600010008020 0x420430080000)])])]),(38,.s 0 0x29005a828c031 0xa44100000320 0x7404a00c3311 [(10,.c 1 0x404020043400 0x1004a8084410 0xd005800c3030)]),(39,.s 0 0x9084c0082231 0xac106c008520 0x74148c0c9011 [(14,.s 0 0x4804c044320 0x1380464000421 0x5c94a0040701 [(41,.s 0 0x2844c004220 0x3000e4000521 0x521488044401 [(42,.c 0 0x100440004421 0x248060000020 0x168480000401)])]),(41,.s 0 0x9284c0002230 0xa4106c008520 0x76148c049010 [(0,.s 0 0x908460082231 0xa4104c009120 0x3614ac088011 [(18,.c 0 0x9084e0000031 0xa2004c008020 0x1204a8040011),(46,.c 0 0x428080311 0x608024088120 0x428400000031)]),(19,.c 1 0x4014e0080400 0x24806800a600 0x64108c008020)]),(48,.s 0 0x108484082231 0x41024040520 0x11414800c0011 [(27,.c 0 0x108000082031 0x1000028000520 0x11000080c0011)])]),(41,.s 0 0x9225c0000630 0x2a43a6c20c120 0x256148c24f010 [(0,.s 0 0x290252828c031 0xa42b44040320 0x360ea00c2311 [(12,.s 0 0x2102720000231 0x4380c201020 0x1614ac200011 [(45,.c 0 0x2508001221 0x243104200030 0x61480201011)]),(36,.c 0 0x900100082231 0x2a01b2020c120 0x212100028c011),(46,.c 0 0x200240c28c031 0x222b24000320 0x420500080211)]),(19,.c 1 0x400ee0082000 0x2241368008600 0x264108c00a020)]),(43,.s 0 0x29025c828c030 0xa82b60000220 0x700e822c3210 [(36,.c 1 0x20182020b000 0x2200b22084210 0x80000208f030)]),(48,.s 0 0x102588284031 0x42922040720 0x1140c820c0211 [(13,.s 0 0x2502082031 0x4312c200520 0x104140c280011 [(35,.s 0 0x4310c202030 0x2900000521 0x104100c200411 [(19,.c 0 0x100082401 0x4180c080020 0x104100c002021)])]),(26,.s 0 0x1005a0280431 0x906040220 0x1100c220c0211 [(14,.c 0 0x1004a4000621 0x1000804004020 0x100ca2044001)]),(36,.s 0 0x100120280431 0x1000902000320 0x101822080311 [(14,.c 0 0x100002000621 0x1820004120 0x1101000004401)])])]
private def c17_18 : Cert := .s 0 0x29025c020c041 0xac3164020c00 0x741486022841 [(4,.s 1 0x6030c4038800 0x38040600a811 0x5815e0000051 [(10,.s 0 0x41184000450 0x3a00420010840 0x3c41406012010 [(30,.c 1 0x4000440010440 0x100042002410 0x100000000850),(37,.s 1 0x402022012800 0x10004a0000c10 0x1400402002050 [(44,.c 0 0x2042002000010 0x1102000000400 0x140002000450)]),(44,.c 0 0x900102000410 0x3841004000000 0x2141006000050)]),(42,.s 1 0x5002040038800 0x10048202a811 0x11005e0000051 [(47,.c 0 0x900402012001 0xa40020028810 0x1404a0010051)])]),(16,.s 0 0x8021e0010441 0x324102420c040 0x2c43046214001 [(22,.s 0 0x800a0610441 0x324102400c040 0x24c1006414001 [(30,.c 0 0x208000061c041 0x240040000440 0x2c0002410001),(47,.s 0 0x880002410001 0xa41024208000 0xc1084618041 [(10,.c 0 0x8000a2010440 0x240024400040 0x841002410000)])]),(43,.c 0 0x280010221c040 0x282120000040 0xe030c2010000)]),(22,.s 1 0x6014c4228800 0x38000642ec01 0x5810e0400441 [(42,.s 0 0xa4008062cc00 0x1900460004041 0x34042242a841 [(49,.c 0 0x21004a0000041 0x40060420c40 0x140482402801)])]),(48,.s 0 0x100582006441 0x41124220840 0x1141484220401 [(37,.c 0 0x102422006c01 0x1042000220800 0x1404a0220441)])]
private def r17_2 : Cert := .s 0 0x285b144204010 0x98214043ac01 0x1d1284416851 [(25,c17_18),(28,.s 0 0x50130406050 0x3a00520038840 0x3c514c0410010 [(21,.s 1 0x2014a0200840 0x1200030412800 0x18021c0410040 [(44,.c 0 0x902140600040 0x853150000000 0x1151000400040)]),(37,.s 1 0x402090032800 0x300041000c810 0x14004a0002050 [(44,.c 0 0x205200000c010 0x102010020040 0x1150010000050)]),(44,.s 0 0x210010040c050 0x51110020040 0x1151040420010 [(47,.c 0 0x850010400010 0x900000028040 0x151000400050)])]),(29,.s 0 0x2059024204050 0x202043a441 0x1453004416011 [(38,.c 0 0x280002021c041 0x450020420450 0xc54000412011),(43,.s 0 0x2c1300020c010 0x88a020412000 0x419000412050 [(17,.c 1 0x40b000020000 0x80000426010 0x481020400050)]),(47,.s 0 0x808000612001 0x851024000410 0x51004412051 [(15,.c 0 0x808020010041 0x50024408050 0x851000410011),(17,.c 0 0x808000402011 0x841024020000 0x41004420051)])]),(34,.s 0 0x2088500204051 0x61010442a840 0x1494640406011 [(10,.s 0 0x800500006440 0x650104400850 0x1c54640400410 [(37,.c 0 0x52000004c10 0x3202600000840 0x2450400006050),(39,.c 0 0x58000006050 0xa00404000c40 0x1c50440004410),(49,.c 0 0x50040400410 0x2004444000840 0x2450400402050)]),(37,.s 0 0x208240020c811 0x1652200020800 0x4d0400020051 [(13,.c 1 0x1002200022000 0x3080600200011 0x80400002051)]),(42,.s 0 0x2808500204041 0x250100428850 0x1854640404011 [(13,.s 0 0x2808500200041 0x1250340400050 0xa54400402011 [(17,.s 0 0x808500002041 0x40140420050 0x1844600400011 [(49,.c 0 0x2000400000051 0x40040420040 0x44400402011)])])]),(47,.c 1 0x204604228800 0x28800442a811 0x84200400051)]),(35,.s 0 0x10210061ac41 0xc0904004050 0x5c30c4416811 [(47,.c 0 0x98000061ac01 0x841804000010 0x1c1084412851),(48,.c 0 0x102180612c41 0x41904004050 0x1143004416811),(49,.s 0 0x2182044412801 0x443844000010 0x5c1080412851 [(10,.s 0 0x2040084000440 0x102800412840 0x2543044412800 [(4,.c 0 0x2040800000050 0x102044012c40 0x543884012810)])])]),(38,.s 0 0x900180204441 0xe5010042c810 0x554000402051 [(16,.c 1 0x4080010440 0x240000060c411 0xc00180400051),(49,.c 0 0x2500080000441 0x50000420850 0x554080402411)]),(45,.s 0 0xa49104204010 0x880140416401 0x2c1084412051 [(37,.c 0 0x2080210441 0x2c0000004050 0x4c2000016011),(46,.c 0 0x80100204451 0x208104410040 0x488000414011)]),(46,.s 0 0x241200460c810 0x82104030c01 0x490300410051 [(39,.c 0 0x88000010841 0x1000402c450 0x490004014811)]),(48,.s 0 0x102180612c41 0x51104024050 0x1153000416811 [(39,.s 0 0x59000006050 0x100084020c41 0x1151080004411 [(16,.c 1 0x1008004010000 0x1084004411 0x1001000004051)])])]
private def c17_19 : Cert := .s 0 0x9004a0087015 0x8cc1044c5900 0x549560440195 [(16,.s 1 0x460f8e0010180 0x2200b20400115 0xc010c0485095 [(26,.s 0 0x2008304414005 0x1200824085010 0x6008a0490095 [(47,.c 0 0x8204400015 0xa00824010000 0x800080410095)]),(48,.s 0 0x8120490105 0x1040820084110 0x41880414095 [(37,.c 0 0x2080010085 0x42820004110 0x1040000014015)])]),(33,.s 0 0x900600085015 0x8c00044c5900 0x541400440195 [(13,.s 0 0x802400082015 0x8c2200480100 0xc1400400095 [(26,.c 0 0x800000482015 0x800404080080 0x600400095)]),(37,.c 0 0x102400000895 0xc2200004900 0x5c0400045015)]),(35,.s 0 0x2902100486805 0x8c2804081110 0x5c10c4402895 [(18,.c 1 0x884040880 0x2100104404815 0x9020c0400095),(48,.c 0 0x102180482885 0x43804084110 0x1141004406815)]),(37,.s 0 0x102420006815 0x32c2000040900 0x27404a0040195 [(12,.c 0 0x102480000095 0x22c2020000000 0x2340400001015)]),(45,.s 0 0x808400087015 0xac40044c5100 0x6414c0440195 [(32,.c 0 0x500081195 0x2c5004081100 0x641400042015)]),(48,.s 0 0x1004a4006815 0x1048104444900 0x149520440195 [(19,.s 0 0x108120482805 0x1040024080000 0x141084402885 [(34,.c 0 0x8400082005 0x40104480880 0x1040500400085)])]),(49,.s 0 0x2100420080115 0x840244c3900 0x5014c0443095 [(42,.c 1 0x4420082800 0x1000a0400895 0x104040403015)])]
private def r17_3 : Cert := .s 1 0x60ea20053100 0x300fa0080191 0x5004040c7811 [(2,c17_19),(22,.s 0 0x2900200497801 0x1ac48200c5100 0x7418e0452981 [(26,.c 1 0x600e200c3000 0x3002a0410081 0x500004457801),(34,.s 0 0x2240200445900 0x1884400085801 0xe404404c0181 [(13,.c 1 0x5004600080100 0x80200402181 0x1884040402001)])]),(30,.s 0 0x188400006811 0x2240800044900 0x21c0440040091 [(16,.c 0 0x2088000094001 0x240800084110 0xc0040010091),(19,.c 1 0x88800002800 0x180400080881 0x100440082001)]),(36,.c 0 0x2988300097801 0x1a00820085110 0x1181000012891),(42,.s 0 0x2a48b20085010 0x1906000097801 0x3428a0012891 [(34,.s 0 0x280a700085801 0x1246000000810 0xa40400085091 [(13,.c 0 0x80a500082011 0x3a46300000000 0x2240400080091)])]),(43,.s 0 0x880580084090 0xb0aa20094800 0x58a400053810 [(49,.s 0 0x2002480090080 0x82820080810 0x2400c00053010 [(44,.c 0 0x182000080090 0x2002800081000 0x2180000040010)])])]
private def r17_4 : Cert := .s 0 0x280b7c0000011 0xcd6040440800 0x1471480540011 [(2,.s 0 0x280a340400805 0x18864c0380010 0x4014806c0815 [(35,.s 0 0x8021c0600805 0x18c2940100010 0x441800440815 [(19,.c 0 0x2000100480805 0x10c0800080000 0x4418c0400805),(49,.c 0 0x2002000400815 0xc2800140800 0x4418c0440015)]),(40,.s 1 0x40854003c0800 0x208c300400815 0x803040440015 [(31,.c 0 0x280a080280015 0x8d60004c0800 0x1050080540015),(48,.c 1 0x10014002c0000 0x1008100400015 0x3000440815)]),(42,.s 0 0x280a480280015 0x1846000580800 0x406c0400815 [(32,.c 0 0x400280015 0x44100080800 0x1040500100015)])]),(19,.s 1 0x1024cc0080000 0x308c340400001 0xa0080400801 [(36,.c 0 0x2088300480801 0x11800080000 0x10b1000400801)]),(21,.s 0 0x8821c0600801 0xc57b40040000 0x14f1000440801 [(34,.c 1 0x10a4400200800 0x84300440801 0x1822040440001)]),(35,.s 0 0x2c42940040000 0x8830c0000811 0x1461880140011 [(22,.s 0 0x28c0040400800 0xc01840040001 0x4e1080540801 [(48,.c 0 0x80440801 0x41800000800 0x1041000440001)])])]
private def r17_5 : Cert := .s 1 0x407040060000 0x210c740000015 0xd004000c5015 [(22,.s 0 0x2c402004c5000 0x9004400a5005 0x1564400440005 [(36,.c 0 0x2900200485005 0x18a00000a5000 0x11a1000400005),(43,.c 0 0x2900200485004 0x8804400a5000 0x580400440004)]),(42,.c 1 0x50260400a0000 0x108740020015 0x1924400005015)]
private def r17_6 : Cert := .s 1 0x1484400201000 0x1184300410005 0xd02040411005 [(41,.c 1 0x220400200000 0x302300410001 0x922040411001)]
private def r17_7 : Cert := .c 0 0x210044001c005 0x2d0040500010 0x370400410015
private def r17_8 : Cert := .c 0 0x2900500014001 0xe40000400010 0x560400410011
private def r17_9 : Cert := .c 0 0x2000500014005 0x214000500010 0x610400410015
private def orbs_17 : List (Nat × Nat × Cert) := [(3,0xa,r17_0),(5,0x8800220,r17_1),(6,0x11000440,r17_2),(7,0x6000180,r17_3),(11,0xa0002800,r17_4),(17,0x1800060000,r17_5),(21,0xa000280000,r17_6),(30,0x240009000,r17_7),(41,0xa0000000000,r17_8),(46,0x600000000000,r17_9)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_17 : checkModesOk l4_17 cands_17 modes_17 badCols_17 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_17 : checkVmCompatOk cands_17 0x3 0xc 0x3ffff0 0xffffc00000 0x400010 0x300038000e4 0xc001c000701 0x3f003e000f80a 0x310c20830820 0x5ce70451c114c 0x541488052200 0x680a100684010 0x72bca12328483 compat_17 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_17 : checkCandsComplete l4_17 cands_17 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_17 : checkAutsOk l4_17 cands_17 auts_17 orbs_17 = true := by decide
private lemma nodup_17 : cands_17.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_17 : chkMode_17 1 (((1 <<< cands_17.length) - 1) - (((1 <<< cands_17.length) - 1) &&& foldOrbs orbs_17 0)) 0x5085401118002 0x318c300500215 0x901001c8d017 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_0 : checkCertG chkMode_17 compat_17 0x8 0x63fffbfffeff3 6 r17_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_1 : checkCertG chkMode_17 compat_17 0x20 0x7feffff7cf715 6 r17_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_2 : checkCertG chkMode_17 compat_17 0x40 0x7fdfff663ec11 6 r17_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_3 : checkCertG chkMode_17 compat_17 0x80 0x7fcffe44d7915 6 r17_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_4 : checkCertG chkMode_17 compat_17 0x800 0x7cfffc07c0015 6 r17_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_5 : checkCertG chkMode_17 compat_17 0x20000 0x7def7404c5015 6 r17_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_6 : checkCertG chkMode_17 compat_17 0x200000 0x1ff6740411005 6 r17_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_7 : checkCertG chkMode_17 compat_17 0x40000000 0x63f040051c015 6 r17_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_8 : checkCertG chkMode_17 compat_17 0x20000000000 0x2f40500414011 6 r17_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_17_9 : checkCertG chkMode_17 compat_17 0x400000000000 0x6214500514015 6 r17_9 = true := by decide
private lemma orbs_ok_17 : checkOrbsG chkMode_17 compat_17 ((1 <<< cands_17.length) - 1) orbs_17 = true := by
  change checkOrbsG chkMode_17 compat_17 0x7ffffffffffff [(3,0xa,r17_0),(5,0x8800220,r17_1),(6,0x11000440,r17_2),(7,0x6000180,r17_3),(11,0xa0002800,r17_4),(17,0x1800060000,r17_5),(21,0xa000280000,r17_6),(30,0x240009000,r17_7),(41,0xa0000000000,r17_8),(46,0x600000000000,r17_9)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffffffffff &&& (1 <<< 3)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 3) = 0x8 by decide, show ((0x7ffffffffffff - 0x8) &&& compat_17 3) = 0x63fffbfffeff3 by decide, orb_ok_17_0, Bool.true_and]
  rw [show (0x7ffffffffffff - (0x7ffffffffffff &&& 0xa)) = 0x7fffffffffff5 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffffffffff5 &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0x7fffffffffff5 - 0x20) &&& compat_17 5) = 0x7feffff7cf715 by decide, orb_ok_17_1, Bool.true_and]
  rw [show (0x7fffffffffff5 - (0x7fffffffffff5 &&& 0x8800220)) = 0x7fffff77ffdd5 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffff77ffdd5 &&& (1 <<< 6)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 6) = 0x40 by decide, show ((0x7fffff77ffdd5 - 0x40) &&& compat_17 6) = 0x7fdfff663ec11 by decide, orb_ok_17_2, Bool.true_and]
  rw [show (0x7fffff77ffdd5 - (0x7fffff77ffdd5 &&& 0x11000440)) = 0x7ffffe67ff995 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffe67ff995 &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x7ffffe67ff995 - 0x80) &&& compat_17 7) = 0x7fcffe44d7915 by decide, orb_ok_17_3, Bool.true_and]
  rw [show (0x7ffffe67ff995 - (0x7ffffe67ff995 &&& 0x6000180)) = 0x7ffffe07ff815 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffe07ff815 &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0x7ffffe07ff815 - 0x800) &&& compat_17 11) = 0x7cfffc07c0015 by decide, orb_ok_17_4, Bool.true_and]
  rw [show (0x7ffffe07ff815 - (0x7ffffe07ff815 &&& 0xa0002800)) = 0x7ffff407fd015 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffff407fd015 &&& (1 <<< 17)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 17) = 0x20000 by decide, show ((0x7ffff407fd015 - 0x20000) &&& compat_17 17) = 0x7def7404c5015 by decide, orb_ok_17_5, Bool.true_and]
  rw [show (0x7ffff407fd015 - (0x7ffff407fd015 &&& 0x1800060000)) = 0x7ffe74079d015 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffe74079d015 &&& (1 <<< 21)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 21) = 0x200000 by decide, show ((0x7ffe74079d015 - 0x200000) &&& compat_17 21) = 0x1ff6740411005 by decide, orb_ok_17_6, Bool.true_and]
  rw [show (0x7ffe74079d015 - (0x7ffe74079d015 &&& 0xa000280000)) = 0x7ff474051d015 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ff474051d015 &&& (1 <<< 30)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 30) = 0x40000000 by decide, show ((0x7ff474051d015 - 0x40000000) &&& compat_17 30) = 0x63f040051c015 by decide, orb_ok_17_7, Bool.true_and]
  rw [show (0x7ff474051d015 - (0x7ff474051d015 &&& 0x240009000)) = 0x7ff4500514015 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ff4500514015 &&& (1 <<< 41)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 41) = 0x20000000000 by decide, show ((0x7ff4500514015 - 0x20000000000) &&& compat_17 41) = 0x2f40500414011 by decide, orb_ok_17_8, Bool.true_and]
  rw [show (0x7ff4500514015 - (0x7ff4500514015 &&& 0xa0000000000)) = 0x7f54500514015 by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7f54500514015 &&& (1 <<< 46)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 46) = 0x400000000000 by decide, show ((0x7f54500514015 - 0x400000000000) &&& compat_17 46) = 0x6214500514015 by decide, orb_ok_17_9, Bool.true_and]
  rw [show (0x7f54500514015 - (0x7f54500514015 &&& 0x600000000000)) = 0x7954500514015 by decide]
  rfl
private lemma no_targets_17 : noTargetsOrbs orbs_17 = true := by decide
private lemma close_cls_17 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 17)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_17 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_17 vm_ok_17 comp_ok_17 auts_ok_17 nodup_17 root_col_17 orbs_ok_17 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_17 Pt]; decide)

-- Class 18 (ncands=51, norbs=12, nauts=2)
private def l4_18 : List Nat := [0xf,0xf0,0x311,0xc21,0x1412,0x544]
private def cands_18 : List Nat := [0x1041,0x1081,0x122,0x222,0x242,0x842,0x182,0x282,0x882,0x902,0xa02,0x814,0x224,0x1024,0x284,0x884,0x1084,0xa04,0x1204,0x1804,0x818,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x288,0x488,0x888,0x1088,0x908,0x1108,0x608,0xa08,0x1208,0x1808,0x1120,0x1220,0xa40,0x1240,0x1840,0x980,0x1180,0x680,0xa80,0x1280,0x1880,0x1900,0x1a00]
private def compat_18 (i : Nat) : Nat := (if i < 25 then (if i < 12 then (if i < 6 then (if i < 3 then (if i < 1 then 0x7f9fffbfffffc else (if i < 2 then 0x66fff7ffefffc else 0x7ffbfffdffdb3)) else (if i < 4 then 0x7ff7fffbfeb63 else (if i < 5 then 0x7fcfffefffb47 else 0x7fafffdfff8cf))) else (if i < 9 then (if i < 7 then 0x7e7fff7fffc3b else (if i < 8 then 0x71fffefffba27 else 0x6b7ffbfff781f)) else (if i < 10 then 0x5f7fefffff89b else (if i < 11 then 0x3bef7fffdf847 else 0x7ffffffe577ff)))) else (if i < 18 then (if i < 15 then (if i < 13 then 0x7ff7fffb98ff7 else (if i < 14 then 0x7ff3fff72cfff else 0x71fffeff82f7f)) else (if i < 16 then 0x6b7ffbff436ff else (if i < 17 then 0x66fff7ff21ffd else 0x3bef7fff123ff))) else (if i < 21 then (if i < 19 then 0x37d6ffff08fff else (if i < 20 then 0xfbdffff057ff else 0x7ffd6bdeff7ff)) else (if i < 23 then (if i < 22 then 0x7ffbcf71ffffb else 0x7ff63ee1feff7) else (if i < 24 then 0x7ff0d7b1fdfff else 0x7fce3e8bfffef))))) else (if i < 38 then (if i < 31 then (if i < 28 then (if i < 26 then 0x7fad6b8efffdf else (if i < 27 then 0x7f9cd787ffffe else 0x7e7fc07dfffbf)) else (if i < 29 then 0x71fe306bfbf7f else (if i < 30 then 0x7dffb07ffffff else 0x6b7d605ef7eff))) else (if i < 34 then (if i < 32 then 0x66fcd037efffd else (if i < 33 then 0x5f7d4b5cffdff else 0x5ef8c735fffff)) else (if i < 36 then (if i < 35 then 0x7dfe3cebfffff else 0x3bec2acadfbff) else (if i < 37 then 0x37d416a3bffff else 0xfbc43967ffff)))) else (if i < 44 then (if i < 41 then (if i < 39 then 0x5ef3dff5fdffb else (if i < 40 then 0x37d2fff3bcff7 else 0x3b8f7fcfdfbcf)) else (if i < 42 then 0x3786ffafbffee else (if i < 43 then 0xf8dff9f7ffde else 0x4a7feb7ff7cbf))) else (if i < 47 then (if i < 45 then 0x467bd77feffbd else (if i < 46 then 0x71ffbcfffbf7f else 0x216f7affd3a7f)) else (if i < 49 then (if i < 48 then 0x20d6f6ffabf7d else 0x23df3ff67efd) else (if i < 50 then 0xe39cfff7fdff else 0x3847fff1fbff))))))
private def modes_18 : List (List Nat) := [[0,0,1,2,3,4],[0,1,2,3,4,5]]
private def badCols_18 : List (List Nat) := [[0x1ffffffffffff,0x6fbdf19765edf,0x76ded62fabf2f,0x7b6f6a49d2fff,0x23f472f2ffa75,0x0,0x0],[0x3fffffffff,0x1ffc0fff1f9ff,0x6fbdf19765edf,0x76ded62fabf2f,0x7b6f6a49d2fff,0x23f472f2ffa75,0x0]]
private def auts_18 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[4,5,6,7,0,1,2,3,8,9,10,12,11]]
private def chkMode_18 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x3 0x7fc 0xff800 0x3ffff00000 0x100800 0xc000e0300c 0x70007000031 0x1f800f801c1c2 0x2184308200244 0x4e39c11465498 0x200420000000 0x74d29421a8f20 0x796f2848d2003 badCols_18 m U b0 b1 b2
private def c18_0 : Cert := .s 0 0x44a02626f200 0x60461822c810 0x20cc30143a02 [(19,.s 0 0x600874084200 0x400a5a101012 0x209006d05202 [(21,.s 0 0x400006205202 0x600430284010 0x208470181202 [(35,.c 0 0x8020285200 0x200004204010 0x208804001202),(36,.c 0 0x1062081200 0x600042205010 0x601000304202)]),(34,.c 1 0x608100212 0x40020c884010 0x400046905002),(38,.s 0 0x1066081200 0x60405a005010 0x605814104202 [(22,.c 0 0x600064084200 0x40404a100010 0x204006504202)])]),(22,.s 0 0x44202606e200 0x60420812c810 0x204020542a02 [(30,.s 1 0x200440212 0x200244002810 0x200004424802 [(38,.s 0 0x40044044200 0x204040000810 0x204000444a02 [(17,.c 0 0x40020200 0x4000020010 0x4000400202)])])]),(23,.s 0 0x240432025200 0x886d810 0x200c30908a12 [(30,.s 1 0x400000212 0x200040800810 0x200000825802 [(18,.c 0 0x240440000200 0x40840810 0x200400800a12)]),(46,.c 0 0x40422001202 0xa141810 0x400400900a12)]),(30,.s 1 0x1600000212 0x48244043010 0x8040267002 [(11,.s 0 0x240444003200 0x4240245810 0x204600202a12 [(36,.c 1 0x1000000212 0x4040202810 0x4000205802),(39,.c 0 0x40404204202 0x200200204810 0x208440000a02)]),(50,.c 0 0x200444003200 0x4240205010 0x204400206202)]),(36,.s 0 0x44002022d202 0x60400a32e010 0x205002103202 [(11,.s 0 0x440002205202 0x604028204810 0x205020001a02 [(13,.c 0 0x640022206200 0x401008204810 0x201020002a02)])])]
private def c18_1 : Cert := .s 0 0x50c22480202 0x35a07a04000 0xc640f0420a [(11,.s 0 0x10469602202 0x1c20ca04800 0xfc01c00a02 [(3,.s 1 0x160400420a 0x4264a06800 0x4803a0080a [(27,.s 0 0x52807804200 0x34c09000800 0x4400804a0a [(13,.c 0 0x8002200 0x8004800 0xa0a),(36,.c 0 0x1008000200 0x8004800 0x1000000a0a)]),(37,.c 1 0x22401000208 0x20021002802 0x200020480a)]),(25,.c 0 0x422006202 0x2420a204800 0xd600e00a02),(41,.c 0 0x2460206200 0x24208a04800 0x4e20c02a02),(42,.s 1 0x1e00404202 0xc260806800 0xc808e00802 [(24,.s 0 0x40069002200 0xc248804800 0xc001802a02 [(21,.c 0 0x40001200200 0x204800 0x1000a02)])])]),(13,.s 0 0x443606202 0x7122c204000 0x7242950020a [(35,.c 0 0x60028200200 0xa0c206000 0x2080000220a)]),(27,.s 0 0x52807884200 0x3c80b100000 0xc004d0420a [(34,.s 0 0x42402084202 0x3400a804000 0x1c40090020a [(26,.c 0 0x10408080200 0x1c00c004000 0xc40010020a)]),(36,.c 0 0x41002084200 0x1400a004000 0x1500010020a)]),(37,.c 0 0x3a020200200 0x14401204000 0x2c42140020a)]
private def c18_2 : Cert := .s 0 0x45a8200e3200 0x635a05a20880 0x20c220e43a8a [(4,c18_0),(14,c18_1),(15,.s 0 0x4a02740b200 0x224209e48080 0x20c220b0328a [(28,.s 0 0x4a00624b200 0x14210a08000 0x1c20094320a [(41,.c 0 0x2012803200 0x24202209000 0x421030a20a)]),(34,.s 0 0x5a00e243200 0x14608208080 0xc40014b20a [(23,.c 0 0x402809202 0x7000a041000 0x5040010028a),(41,.c 0 0x402003202 0x24208209000 0x660030828a)]),(35,.s 0 0x4802420b200 0x224208a48080 0x20ca20803282 [(3,.c 0 0x240824002200 0x24a08a48000 0x204220a0a20a)]),(36,.s 0 0x1002820b200 0x25100a200080 0x24002210328a [(38,.c 1 0x100010028a 0x50028008080 0x5002a10100a)]),(40,.s 0 0x1802ca4b200 0x212208300080 0x20a02054320a [(38,.c 0 0x10004409202 0x214028040000 0x20602050128a)])]),(20,.s 0 0x644228aa1080 0x2141d023200 0x604610b0228a [(18,.s 0 0x250435000200 0x414209a40080 0x604630b0028a [(22,.c 0 0x450024040200 0x614208100080 0x204020540282)]),(22,.c 0 0x4700240a0200 0x614208122080 0x224004502282),(39,.c 0 0x504292a0202 0x61021c220080 0x608411100202),(40,.s 0 0x10028283202 0x21561c200000 0x20441010128a [(23,.c 0 0x200428081200 0x10018801080 0x21040090020a)])]),(25,.s 0 0x1432083200 0x22420aa41880 0x205610e00a8a [(17,.s 0 0x20043a222200 0x25208a20080 0x204630c0028a [(39,.c 0 0x20043a220200 0x8208220080 0x208430000202)]),(39,.s 0 0x400402200202 0x400238280880 0x8438080a02 [(45,.c 0 0x2080202 0x20020a200800 0x208000200a02)]),(46,.c 1 0x2140844020a 0x20228ac2800 0x202e0180a)]),(27,.s 0 0x5a0080e3200 0x23500d820880 0x20c000c43a8a [(34,.s 0 0x452404022200 0x434008860880 0x4400802a8a [(12,.c 0 0x52008081202 0x3440c000800 0x404400801a82),(19,.c 0 0x10408080202 0x43400c800080 0x40c40080028a),(39,.c 0 0x452404020202 0x410008020880 0x8408000a02)]),(35,.s 0 0x48804003200 0x224808840880 0x20c000803a8a [(19,.s 0 0x804081200 0x224808800080 0x20400480128a [(39,.c 0 0x200008080200 0x800c000080 0x208800000202)])]),(46,.s 0 0x4a0080c1200 0x42500d803000 0x40c000c4220a [(11,.s 0 0x4a00c043200 0x2100940180a 0x408000c42a0a [(38,.c 1 0x2100144020a 0x62005000800 0x840180a)])])]),(28,.s 0 0x4a0100c3200 0x24214a20800 0xc200a63a0a [(40,.s 0 0x1a0002c3200 0x14214200800 0xc010043a0a [(23,.c 0 0x10000801200 0x100100c0800 0x10081a0a)])]),(30,.s 0 0x504006a0202 0x235205a20880 0x20c640c00a8a [(12,.c 1 0x1405000202 0x204205a80880 0x204240a01882),(13,.c 1 0x140540020a 0x200245002880 0x20020062088a),(18,.c 0 0x50405600202 0x214200a40880 0x204641c00a8a)]),(34,.s 0 0x45a0002e3200 0x414604220880 0xc400043a0a [(23,.c 1 0x2040004020a 0x600008c0880 0x82188a),(41,.s 0 0x4024002a2200 0x424200220880 0x4600002a8a [(12,.c 0 0x2400081202 0x24200201800 0x404600200a82)])])]
private def c18_3 : Cert := .s 0 0x1090f809006 0x25128043470 0x168231024be [(21,.s 0 0x250434208020 0x38003343050 0x24843214346a [(7,.s 0 0x53407208000 0x180202430a0 0x9c2114b022 [(41,.c 0 0x422003022 0x20002209080 0x22c00308002)]),(35,.s 0 0x4802024b060 0x220004208010 0x208804043042 [(3,.c 0 0x20082400a020 0x60800240040 0x24002020202a)]),(36,.c 0 0x240002209020 0x11022003450 0x25002030243a),(37,.s 0 0x20243020a020 0x28001249050 0x20843004346a [(40,.s 0 0x1a000208000 0x210430242040 0x20843000a00a [(12,.c 0 0x200430009000 0x10000201042 0x212430200002)])])]),(22,.s 0 0x5602640a430 0x2203084480c0 0x2143201024b2 [(2,.s 0 0x24202640a024 0x20108548090 0x242106100496 [(33,.c 1 0x200040492 0x2002221020b4 0x200002508406),(40,.c 0 0x1002400a004 0x212108140080 0x202104508086)])]),(28,.s 0 0x44212808030 0x28114143040 0xc30094b41a [(2,.s 0 0x70014808004 0x8312143010 0x78102143406 [(5,.s 0 0x2001080a024 0x8314041000 0x28100149006 [(37,.c 0 0x22000009004 0x8010043020 0x2800004a026)]),(37,.s 0 0x32000008004 0x801004b000 0x38000043406 [(4,.c 0 0x2010008004 0x8010043010 0xa000043006)])]),(37,.s 0 0x2010009000 0x34010042070 0x1600000343a [(39,.c 0 0xa010008000 0x10010000070 0x18000008432)]),(40,.c 0 0x14214808000 0x8110043040 0x1c30010300a)]),(33,.s 0 0x250c23008004 0x18a031430d0 0x24842014344e [(5,.s 0 0xc2100a024 0x2202010480c0 0x200e0010008e [(12,.c 0 0x420009024 0x2202010010c0 0x200e00108086),(39,.c 0 0x200421008024 0x82010080c0 0x208c00100046)]),(41,.s 0 0x20002109044 0x200622003080 0x22042010244e [(35,.c 0 0x2000b00c 0x2202000010c0 0x200a0000808e)])]),(34,.s 0 0x506809006 0x3410a043470 0x164001024be [(39,.c 0 0x4250e008004 0x101080004f2 0x18400108436),(42,.c 0 0x40500809004 0x41081430d0 0x4440010249e)]),(39,.s 0 0x4a10f008000 0x100210084f0 0x18928100432 [(2,.s 0 0x242007108004 0x80290080b0 0x208828100426 [(32,.s 0 0x10105008006 0x2401200000b0 0x258021000026 [(10,.c 0 0x240124008004 0x8101000000 0x248020000406)]),(40,.c 0 0x10020008006 0x20200c008080 0x21a004100086)]),(45,.c 1 0xa908100040 0xc008472 0x18003100432)]),(42,.s 0 0x240128809004 0x51091030d0 0x244820102496 [(3,.c 0 0x490980a000 0x241128040040 0x24482110200a),(18,.s 0 0x44021808490 0x200009048044 0x204800900496 [(32,.c 0 0x244021008004 0x101048052 0x204100800496)])]),(45,.s 0 0x20210e809004 0x35108043470 0x21600210243e [(24,.c 0 0x410180b024 0x202108141040 0x20600110840e),(35,.s 0 0x200004803024 0x20008049058 0x20080400801e [(38,.c 0 0x204804008020 0x20808041050 0x20400004106a)])])]
private def c18_4 : Cert := .s 0 0x4210e32001a 0x225439222060 0x20c530d0213a [(2,.s 0 0xc214e020006 0x2a0579002030 0x209430c22126 [(7,.s 1 0x23205820080 0x21027102026 0x8214a900086 [(22,.s 0 0x4202a022024 0xa034c020080 0xe2142400006 [(20,.c 0 0x60028022024 0x8020c420080 0xe0000500006)]),(34,.s 0 0x40408822024 0xa834c020080 0xe8540100006 [(25,.c 0 0x40a022006 0xa0208020080 0xa8400800006),(37,.c 0 0x408022026 0xa8008020080 0xaa400000006)]),(39,.c 0 0x4002b020026 0x8830c020080 0x8a143100006)]),(20,.s 0 0x2c0431c02124 0xa020d420010 0x240634120006 [(36,.c 0 0x240020022124 0x81008020010 0x2c1020100006),(39,.c 0 0x80005020106 0x2c0639000030 0x248430120026)]),(33,.c 1 0x201420012 0x240431002134 0x240472400006)]),(7,.s 0 0xc016a1020a0 0xa534da20000 0x4202f22082 [(34,.s 0 0x4640e222020 0xa8348220080 0xac540102022 [(23,.c 0 0xc0542000022 0xa0148820000 0x400920082)]),(37,.c 0 0xe028222020 0xa0009220080 0xac021402022),(39,.c 0 0x4816a220020 0x8020d220080 0x88143100002)]),(30,.s 0 0x4240a22030 0x261405220040 0x244600c0003a [(39,.s 1 0x2000205000042 0x240445000060 0x240400220022 [(4,.s 0 0x8040220040 0x240600220010 0x248400000042 [(26,.c 0 0x200404220000 0x220052 0x208440000012)])])]),(33,.s 0 0x240432022020 0xa8200020150 0x2a843010214a [(22,.c 0 0x240022122020 0xa0200020150 0x2a0002502142),(24,.c 0 0x240220020020 0x88001022140 0x28820010210a)]),(43,.c 0 0x246436222020 0xa9001e20010 0x28d430d0202a)]
private def c18_5 : Cert := .s 0 0x2c6437400804 0x90209e40470 0x214630b00c3e [(7,.s 0 0xc4368a008a0 0x8014f140004 0x4a02f40886 [(34,.c 0 0xc2546000806 0x94348a40020 0x14600b008a6),(37,.c 0 0x80021600826 0x94009440000 0x16000200886),(40,.s 0 0x80264c00880 0x94008640004 0x14204b00886 [(32,.c 0 0x14024800804 0x10100040080 0x4120400886)])]),(8,.s 0 0x5290710001a 0x214c39040804 0x204530d0091e [(21,.c 0 0x10807200912 0x250c33040000 0x24243030081a),(33,.s 0 0x10a03000910 0x250c33040004 0x24063010081e [(22,.c 0 0x250022100804 0x10202040110 0x200000540906)])]),(30,.s 0 0x244444000804 0x10240a40470 0x214600e00c3e [(24,.c 0 0x44041000824 0x200240a40040 0x204201a00c0e)]),(32,.s 0 0x244534000804 0x10100840470 0x214430c00c3e [(24,.c 0 0x44121000824 0x600100840040 0x604001800c0e),(46,.s 0 0x440124000024 0x4100840850 0x404004c0081e [(34,.s 0 0x44504000020 0x10004085a 0x40440080083a [(2,.c 0 0x40504000806 0x100040030 0x400400840826)])])]),(35,.s 0 0xc0024000818 0x284208a40060 0x204a20a0083a [(2,.c 0 0xc0020040024 0x28020c800810 0x200804840806)]),(46,.s 0 0x442407600800 0x404208a40070 0x4601d0083a [(2,.s 0 0x442407000806 0x400228040030 0x421c40826 [(20,.s 0 0x400024840004 0x440608400030 0x40420540026 [(24,.c 0 0x40021040024 0x400209800000 0x400000940006)])]),(29,.s 0 0x440022340020 0x404205a00850 0x4202d4081a [(37,.c 0 0x21600832 0x404001440040 0x40600020081a)])])]
private def c18_6 : Cert := .s 0 0x922184006 0x35307204470 0x1ca00f00536 [(27,.s 0 0x1400a184004 0x39009c00130 0xd802d04526 [(26,.s 1 0x400184002 0x1000c004530 0x10808500432 [(2,.s 0 0x10408080004 0x1800c404120 0x8c00500126 [(4,.c 0 0x4084004 0x8004010 0x4000006),(10,.c 0 0x8080004 0xc004000 0x406)])]),(34,.c 1 0x20408080412 0x20008904134 0x10002104406)]),(30,.s 1 0x1405480042 0x15245800470 0x14200e04432 [(2,.s 0 0x10441080004 0x19205c04020 0x9400c80426 [(4,.c 0 0x440080006 0x244004010 0x9404c04006),(41,.c 0 0x400c80024 0x20240404000 0x20440080406)])]),(34,.s 0 0x502084006 0x34306a04470 0x1c600b00436 [(8,.c 1 0x600180012 0x14206800114 0x14102304006),(43,.s 1 0x604084402 0x4206904024 0x14002300406 [(4,.c 1 0x600180012 0x4206800014 0x4002304006)])]),(43,.s 0 0x84022484004 0xb1205e00430 0x14a02b04436 [(39,.c 0 0x90823080006 0x80205204430 0x18802300436)])]
private def c18_7 : Cert := .s 0 0x8096a181006 0xb534d201470 0x1ca02f00536 [(3,.s 0 0x280578880120 0x4a534d204040 0x60463038400a [(25,.s 0 0x81422084100 0x62420aa04040 0x685600a0010a [(28,.c 0 0x84202a00100 0xa0010080040 0x4210a8010a)]),(35,.c 0 0x204a20a84020 0xa080c000140 0x284204a0412a),(40,.s 0 0x28057c880100 0x95348200040 0x21463038000a [(14,.c 0 0x81568080140 0x9434ca04000 0x15400b0014a)])]),(7,.s 0 0x8434aa010a0 0xa156d081004 0x4e20b80086 [(22,.c 0 0xa0168180004 0x9434e0000a0 0x34002500026),(39,.c 1 0xe44180080 0x102270000a6 0x1094b300006),(40,.c 0 0x81568081004 0x9434ca01080 0x15400b00006)]),(14,c18_6),(28,.s 0 0x80114881104 0xb4300201470 0x14210380436 [(25,.s 0 0xa8002081140 0x4212a01010 0xac200a00552 [(2,.c 0 0x12881104 0xa8202001010 0xa8010080406)]),(39,.s 0 0x88010080140 0x10214200430 0x98000300572 [(2,.c 0 0x80114080104 0x90300000432 0x18010180426),(32,.c 0 0x10010080032 0x8114000040 0x18100000532)])]),(34,.s 0 0x80540881164 0x4b4348201410 0x414600380446 [(25,.s 0 0x80402081044 0x4a4208a01110 0x404600a80546 [(39,.c 0 0x400402280044 0x488208200110 0x88400080546)]),(26,.s 0 0x80548081006 0x9414c201470 0x1c400300436 [(8,.c 1 0x408180012 0x1000c200114 0x10100301006),(46,.s 1 0x404180042 0x400004200064 0x400108301006 [(4,.s 0 0x400404280044 0x408108201010 0x8500181046 [(38,.c 0 0x400404080000 0x404000000010 0x4400080002)])])]),(39,.s 0 0x480440080144 0x490208200432 0x18400380466 [(32,.c 0 0x410400080164 0x418100000010 0x8500080446)])]),(45,.s 0 0x28414a181004 0xb114d201472 0x21c002f00536 [(33,.s 0 0x280040481104 0xb0201401470 0x210a00180436 [(25,.c 0 0x280002481004 0xa8200401150 0x228002000546),(39,.s 0 0x280001080124 0x90a01000412 0x218840180406 [(6,.c 0 0x200a40080020 0x10841000452 0x218200100432)])]),(35,.s 0 0x280004a81104 0xac008001030 0x20c800280026 [(6,.c 1 0x28804800040 0x20004280072 0x8000a01032)])]),(46,.s 0 0x408122381000 0x425205a00070 0xc302d01032 [(2,.s 0 0x12a181006 0x42030d001010 0x409206d00006 [(5,.s 0 0x400128081004 0x2910dc01020 0x408000d00026 [(33,.c 0 0x420021080004 0x408200401020 0x28001501026)])]),(27,.c 1 0x20001180012 0x29007c00030 0x9008d01022)])]
private def c18_8 : Cert := .s 0 0x80168402822 0x2a414e104044 0x604002504d86 [(4,.s 0 0x604060006904 0x44220e004050 0x246026400846 [(20,.s 0 0x6c0024404004 0x80208402150 0x600004106146 [(38,.c 0 0x644024004000 0x480008404150 0x284020500142)]),(32,.s 0 0x40104006144 0x204120004810 0x244024400846 [(46,.c 0 0x40124000844 0x404100002010 0x404004402846)]),(43,.c 0 0x284022402804 0xc2204404010 0x246024004806)]),(33,.s 0 0x4e0042100864 0x490260006480 0x30020502c46 [(8,.c 0 0x30002102904 0x250222004000 0x260020500806),(45,.c 1 0x200400442 0x200002102864 0x280040500806)]),(37,.s 0 0x2820004061a0 0xa4028400844 0x206020004c86 [(40,.c 0 0x216028000804 0x900080061c0 0x284020402946),(46,.c 0 0x20402826 0x424008400040 0x406000000806)]),(40,.s 0 0x214068002904 0x1010c1040c0 0x204120504806 [(43,.c 0 0x214020002804 0x90004404080 0x284000500806)]),(42,.s 0 0x4c4168002500 0x280148104884 0x604000502d06 [(6,.s 0 0x444120006400 0x200100104840 0x604000502c02 [(30,.c 0 0x204040006800 0x40000404040 0x244000400c02)])])]
private def c18_9 : Cert := .s 0 0x5280710080e 0x3c809002030 0x40c000902dae [(12,.s 0 0x24440a001824 0x42000d801590 0x604c04900d86 [(36,.c 0 0x24400a101824 0x11008001012 0x614000100d96),(37,.c 0 0x206408001804 0x30009001032 0x614400000da6),(40,.c 0 0x20440c801904 0x10008001080 0x214400100806)]),(14,.s 0 0x52807806124 0x31c0b000810 0x4340410480e [(10,.s 0 0x43407004804 0x2c008106000 0xd401102c06 [(23,.c 0 0x6000a100804 0x409004002 0x20401900c06)]),(38,.s 0 0x46406004120 0x21009004818 0x4c0810093a [(40,.c 0 0x1040c000902 0x15008004000 0x640010480a)]),(39,.c 0 0x10c03000926 0x5280f004010 0x4a404104806)]),(34,.s 0 0x452406000806 0x43c008802130 0xc4009029ae [(10,.c 0 0x42406000806 0x2c008102000 0xc400902c06)]),(36,.s 0 0x45000210082e 0x614008002090 0x20500010298e [(10,.c 0 0x20400a102804 0x41008000000 0x244000100c06)]),(45,.c 0 0x252807802124 0x3c80b100810 0x24e004100c0e)]
private def r18_0 : Cert := .s 0 0x10102a07532 0x225537005844 0x216430300c9e [(9,c18_2),(15,c18_3),(17,c18_4),(18,c18_5),(19,c18_7),(22,c18_8),(27,c18_9),(30,.s 0 0x10000a07432 0x225405005844 0x21c440200c1e [(7,.s 0 0x441803826 0x70244201080 0x79401200806 [(38,.c 0 0x40440001822 0x35045001000 0x14400000882)]),(33,.s 0 0x20041007844 0x240600005030 0x260401000c6e [(39,.s 0 0x18041000840 0x250601004004 0x248400000c46 [(4,.c 0 0x240440004004 0x8200004850 0x248400000846),(5,.c 0 0x400004826 0x200201004040 0x208640000806)]),(40,.c 0 0x200440007804 0x10200005040 0x21060000080e)]),(42,.s 0 0x240440007004 0x5001a05850 0x244400a00c1e [(39,.c 0 0x240440204004 0x8001204850 0x248400000c46)])]),(33,.s 0 0x640432004824 0x4882100071d0 0x28842010394e [(10,.s 0 0x2c0432003004 0xa8200105840 0x268430100c46 [(24,.c 0 0x2c0021100804 0x88201007040 0x208000103c46)]),(24,.s 0 0x2c0021000824 0x882010071c0 0x20800010394e [(46,.c 0 0x400021002826 0x440200001040 0x4800110184e)]),(35,.s 0 0x60020005864 0x88200007190 0xa8800002946 [(3,.s 0 0x80220002828 0x2e0000004040 0x240a0000480a [(8,.c 0 0x20820002900 0x240a00004000 0x26002000080a)]),(45,.c 0 0x2c0000003124 0xa8200001850 0x268800000846)]),(40,.c 0 0x210430002904 0x982000050c0 0x28843010184e),(41,.s 0 0xa0002003160 0x280630005884 0x22043010094e [(46,.c 0 0x422003824 0x420200001040 0x40062010080e)])]),(35,.s 0 0x244820a008a0 0xa8800003150 0x28c000a039ca [(2,.c 0 0x2c0004807124 0xa8020001890 0x268824004806),(14,.s 0 0x60820200830 0x88804806140 0xa8000a0295a [(38,.c 0 0x44820000830 0xa0804004140 0xa400000095a)]),(26,.s 0 0x284000203920 0x800240010d8 0x20482020081a [(39,.c 0 0x200024200820 0x880002001d0 0x288804000942)])]),(39,.s 0 0x52106204432 0x2005300048c4 0x218430300c36 [(8,.s 0 0x4a106204100 0x200531204814 0x208430100906 [(40,.c 0 0x212424200804 0x10110304002 0x208520100906)]),(24,.s 0 0x4c0020200826 0x6821010040c0 0x20a100304886 [(10,.c 1 0x2002101000442 0x240021100844 0x200000304c06)]),(43,.c 0 0x2c2426000804 0x900102044b2 0x218420300c36),(46,.s 0 0x440102200032 0x400424200844 0x8520100816 [(37,.c 0 0x402020200064 0x400400200812 0xa400000846)])]),(42,.s 0 0x8012010381a 0x2c1101205044 0x640000b04d9e [(28,.s 0 0xc0100803144 0x84110101810 0x44000100c5e [(21,.c 0 0x40000300810 0x80010203140 0x80000103d5a)]),(34,.s 0 0xc0500803144 0x84100205890 0x4440030085e [(10,.s 0 0xc0500803044 0x84100105800 0x44400100c46 [(21,.s 0 0xc0400206000 0x304840 0x80400102c02 [(12,.c 0 0xc0400001800 0x80000201440 0x400300c02)])]),(46,.s 0 0x40500001844 0x404100803010 0x40440090284e [(21,.c 0 0x400400202840 0x440000201010 0x4040010184a)])]),(38,.c 0 0xc012010181a 0x285101005040 0x604000104d9a)]),(43,.s 0 0x90000a03432 0x2a5435001804 0x216430300c9e [(14,.s 0 0x82022106024 0xa5005a00810 0x6002b04c1e [(34,.s 0 0x80402002826 0x94004a04410 0x16400b00c1e [(41,.s 0 0x84400802824 0xa2002104000 0x6402104c0e [(21,.c 1 0x2000104408 0x402006822 0x240030080a)])]),(40,.c 0 0x8002010280e 0x94004204000 0x17000b0080e)]),(25,.c 0 0x284432003804 0xa1000a01090 0x204430a00c9e)]),(46,.s 0 0x402102a03020 0x425425200844 0x652210180e [(4,.s 0 0x400102302012 0x405424200844 0x6520900816 [(12,.s 0 0x6126801810 0x401102201044 0x404020300816 [(34,.c 0 0x2506801844 0x404102201010 0x404400300846)])])])]
private def c18_10 : Cert := .s 0 0x1010c03498801 0x118aab043200 0xa420c43a81 [(17,.s 0 0x10024e8220201 0x10400b232080 0xd422c02281 [(33,.c 0 0x422032201 0x1000201420080 0x1008461400201)]),(21,.s 0 0x1010803298881 0x1188a3043200 0xb020243a81 [(30,.s 0 0x10000293201 0x110401200880 0x108441001a01 [(18,.c 0 0x10440200201 0x110001240800 0x100401000a81),(36,.c 0 0x10040203201 0x110000290880 0x1000081a81)]),(34,.s 0 0x1010400298201 0x118082243000 0xa402043281 [(11,.s 0 0x10402212801 0x118080241200 0xa400041a81 [(48,.c 0 0x1000400200201 0x200880 0x400000a01)])])]),(30,.s 0 0x440093201 0x104241001880 0x10d401c00a01 [(18,.c 0 0x10441400201 0x114201040800 0x104600c00a81),(40,.c 1 0x9600c00280 0x200092881 0x8040c01801)]),(36,.s 0 0x1010022099201 0x11400a000880 0x5020001a81 [(13,.c 0 0x1010002008881 0x11002a002200 0x1020002a81)]),(38,.s 0 0x1010803499201 0x14c2b040800 0x6420401a81 [(31,.s 0 0x10883401201 0x14c03048800 0x4400409a81 [(19,.c 0 0x400481201 0x14803401080 0x14c83000201)])])]
private def c18_11 : Cert := .s 0 0x8014a23b825 0x194b49001080 0x11d801e28805 [(9,c18_10),(18,.s 0 0x90ca3408021 0x14a0ba40880 0x1086640e08881 [(2,.s 1 0x2388840080 0x6e8008805 0x12c23800885 [(5,.s 0 0xde0008825 0x1180949440000 0x1182401c08885 [(33,.c 0 0xc21408825 0x80a01440080 0x1080440048805)]),(22,.s 0 0x10820e0408805 0x18030a448000 0x122040885 [(40,.c 1 0x2002308040080 0x10000e8040805 0x80020408885)])]),(32,.c 1 0x1000100040080 0x4a08008a1 0x1000421408801),(44,.c 0 0x10863608801 0x110c03040020 0x102400e088a1)]),(19,.s 0 0x80160281081 0x194bcb001004 0x1d803e00085 [(5,.s 0 0x80de8001025 0x180149281080 0x9c00e80085 [(33,.c 0 0x80c60001025 0x80241081080 0x8c01480005),(38,.c 0 0x80969481001 0x4c014000a0 0x855c8001021)]),(34,.s 0 0x80542081001 0x1143ca201004 0x94400a00085 [(39,.s 0 0x10400280005 0x11038a200080 0x8542000085 [(43,.c 0 0x90482000001 0x10202280084 0x88400280005)])])]),(29,.s 0 0x8012022b825 0x190b03011080 0x119803e38805 [(37,.s 0 0x1002022a825 0x198001631000 0x8a000409885 [(38,.c 0 0x80000439821 0x94021401000 0x16020028881)]),(38,.s 0 0x1080120039801 0x941020010a0 0x15822420821 [(24,.c 0 0x80120029821 0x84101011080 0x1004000028881)]),(48,.s 0 0x10823222825 0x1010a03001080 0x1009000e21805 [(32,.s 0 0x120023825 0x1000101001080 0x1009001c20805 [(40,.c 0 0x1000120001805 0x10100003080 0x19020c02805)])])]),(31,.s 0 0x80180229825 0x94903003080 0x1c80362a805 [(34,.s 0 0x1040222a825 0x98100221080 0x88580009805 [(38,.c 0 0x80502009821 0x94100021080 0x14480028801)])]),(34,.s 0 0x1040223a825 0x198348221000 0x8a540809885 [(38,.c 0 0x8054a019821 0x94148021080 0x1016400028801),(48,.c 0 0x10408a22825 0x1830a221080 0x1008502001805)]),(37,.s 0 0x1000823a825 0x198009621000 0x8a000409885 [(38,.c 0 0x80000439821 0x94009401000 0x16001028881)]),(48,.s 0 0x1000108221805 0x14b0b003080 0x1d803e22805 [(5,.s 0 0x908823025 0x5309201880 0x1004a00620885 [(39,.c 0 0x801220825 0x8b09000080 0x1008108220805)])])]
private def c18_12 : Cert := .s 0 0x71024228824 0x198101273200 0xab10484ba84 [(19,.s 0 0x194122081020 0xa0305001284 0x13d003800224 [(21,.s 0 0x110022281020 0xb8004200280 0x1a9802001220 [(24,.c 0 0x20281220 0x180001200080 0x188001001220)]),(35,.s 0 0xa0020081204 0x8c2048010a0 0x2c800800224 [(44,.c 0 0x20820080204 0x1008040010a0 0x128000801224)])]),(25,.s 0 0x402222b804 0x1a9002051200 0xad000a68a84 [(33,.c 0 0x8000203b804 0xa8220041280 0x1028020068a04),(48,.c 0 0x1004002221804 0x29022043200 0xc020a22a84)]),(33,.s 0 0x70821028824 0x98a00063280 0x10a800104ba04 [(16,.s 0 0x50821031024 0xa0200021280 0xb8801010204 [(11,.s 0 0x30821010824 0x90a01001280 0xa8020001a04 [(42,.c 0 0xc0021011204 0x88200001880 0x8801010a04)])])]),(35,.s 0 0xc8820043220 0x24804208804 0x8c000a4ba84 [(16,.s 0 0xc4020a018a0 0xa0004011204 0x24804a00a84 [(39,.s 0 0x408202008a0 0x80804010200 0x88004200a80 [(2,.c 0 0xc0020000824 0x80804010080 0x8800010804)])]),(44,.c 0 0x60804208804 0x108820043220 0x28020a4baa4),(48,.c 0 0x1004800200804 0x28824043220 0xc020a43aa4)]),(38,.s 1 0x3005040280 0x1004025038800 0x86120021880 [(5,.c 0 0x1084120039800 0xa1105041020 0x60200608a0)]),(48,.s 0 0x31021222824 0x18104261280 0x1029101041a04 [(23,.s 0 0x1010020020024 0x30101061200 0x1000100841284 [(11,.c 0 0x30021800824 0x10101041280 0x1020120041a04)])])]
private def r18_1 : Cert := .s 0 0x1040a2ba824 0xb910d261200 0x8a5008c9a84 [(0,c18_11),(22,.s 1 0x10023c4040280 0x42260328a4 0x10860e0428804 [(19,.s 0 0xa0168080204 0x19434e0000a0 0x134002400224 [(31,.s 0 0xa0000480204 0x940024000a0 0x34082000224 [(32,.c 0 0x14180000024 0x20100480000 0x14000480084)])]),(27,.s 0 0x5600e028804 0x100080722a0 0x100400045aa24 [(41,.c 1 0x22008000280 0x2400a032824 0x6000428884)]),(44,.s 1 0x102100040280 0x100024022824 0x2004428884 [(25,.c 0 0x2202a204 0x120000468800 0x100020400a84),(30,.s 1 0x44040280 0x1000040228a0 0x100040420800 [(2,.s 0 0x30040062024 0x110004020880 0x20044440884 [(42,.c 0 0x40000420804 0x100040442000 0x40062884)])])]),(49,.c 0 0x1002243a024 0x20004448880 0x100e4020884)]),(29,c18_12),(30,.s 0 0x31000a62224 0x114605220880 0x12d441040a04 [(12,.s 0 0x70040211024 0x104645001880 0x175401a00804 [(9,.s 1 0x101401810280 0x104201290800 0x4240a01880 [(26,.c 0 0x10000291200 0x114404200880 0x104440001a00)]),(19,.s 0 0x14040281004 0x121445001020 0x114400a000a4 [(33,.c 0 0x441081024 0x30240001080 0x30401080004)])]),(16,.c 0 0x50400230224 0x35205a20880 0xc640810a84),(19,.c 1 0x8644080080 0x212058002a4 0x29041200204),(42,.s 1 0x101200840280 0x104641002804 0x4401a20884 [(39,.c 0 0x40401220204 0x100200220880 0x108441000a04)])]),(31,.s 0 0x54403228824 0x98100263280 0x8c58104ba04 [(19,.s 1 0xc00080080 0x140802000a4 0x14902201004 [(9,.s 0 0x18802081200 0x34803200080 0xc080201280 [(34,.c 1 0x480000280 0x30080280000 0x30002201080)]),(24,.c 0 0x80180281024 0x8c101001000 0xc000280084)]),(35,.s 0 0x60800208824 0x88800043280 0xa808024ba04 [(38,.c 0 0xc0080009220 0xa4000048880 0x4880001a80)]),(41,.c 0 0x4182229824 0xa0502003200 0x8440022aa84)]),(33,.s 0 0x1050c030b8024 0x98a00063200 0x10884010db284 [(11,.s 0 0x10c03012824 0x98a01041280 0x1088400041a04 [(41,.c 1 0xe00000280 0x202020128a4 0x20800001804),(42,.s 0 0xc0401001804 0x80200053280 0xc01052a04 [(39,.c 0 0xc0401010204 0x88201000880 0x8c00010a04)])]),(41,.c 0 0x10004020bb024 0xa0200021280 0x10a0c00088204)]),(35,.s 0 0x1044800288804 0x28804043220 0xc000a4baa4 [(16,.s 0 0xe0008211024 0x8c00c801880 0x6c800a00804 [(9,.c 0 0x6800c001200 0x4008a11880 0x2c800a00a80)]),(27,.s 0 0x1040804088804 0x28808043220 0x800480baa4 [(38,.s 0 0x1004008089880 0x2000c041220 0x4800040aa0 [(42,.c 0 0x40008041200 0x4008009880 0x4800048a00)])]),(43,.s 0 0xc4000a81880 0xa8004043020 0xc800a428a0 [(2,.c 0 0x40800080824 0xa8804043000 0x880008c3884)]),(44,.s 0 0x60804208804 0x108800043220 0x28000a4baa4 [(19,.s 0 0x20800280004 0x108800001220 0x28000a012a4 [(26,.c 0 0x804280004 0x108800001220 0x80002812a4)])])]),(38,.s 1 0x30040e0080 0x44070188a0 0x87509009800 [(9,.s 1 0x1003004040280 0x4407018880 0x1006409029800 [(19,.c 0 0x408081200 0x3500f001000 0x14402000280)]),(48,.s 0 0x1014408020800 0x3100f061020 0x44020418a0 [(32,.s 0 0x1014400020020 0x31105061000 0x45000410a0 [(11,.c 1 0x1001004040080 0x44050008a0 0x1004501001800)])])]),(42,.c 0 0x41408228804 0x188109273200 0x8950084ba84),(44,.s 0 0x104022aa824 0x118101261200 0xa5008c9a84 [(26,.s 0 0x1800426b220 0x1104002a0804 0x84000c3aa4 [(32,.c 1 0x40080040e0080 0x40400a8a4 0x8500009804)]),(36,.c 1 0x1100000280 0x228a8a4 0x10002a9804),(41,.c 1 0x102400000280 0x100000aaa824 0x21022a9884)]),(48,.s 0 0x101040a222024 0x3910d261200 0x1008500841284 [(11,.s 0 0x11409a02824 0x1810c241280 0x1009501041a04 [(25,.s 0 0xaa03880 0x21408041204 0x1000400a00a84 [(39,.c 0 0x40a200204 0x8008200880 0x1008400000a04)]),(41,.c 0 0x508803224 0x20108201880 0x1020400200a04)])])]
private def c18_13 : Cert := .s 0 0x8434ea01400 0x380579081044 0xa0d630a80404 [(0,.s 0 0x280568081005 0x184349a01440 0xa05690a00405 [(14,.s 0 0x162284005 0x1817cb000040 0x81401a04445 [(38,.c 0 0x8016a084001 0x5503004040 0x844c8000401),(39,.s 0 0x122284401 0x10078b004044 0x8441200445 [(43,.c 1 0x600084400 0x2a0204005 0x3200405)])]),(25,.s 0 0x200432081005 0x10420aa01440 0xa0d610a00405 [(31,.c 1 0x480080440 0x200002200045 0x280080201405),(43,.s 0 0x80002201401 0x281630081004 0xa08430280405 [(23,.c 0 0x200422081005 0x880012001000 0x280400800405),(38,.c 0 0x80422081001 0xa05012001000 0x284400000401)])]),(39,.c 1 0x1002d1000440 0x300421080045 0x2005d8200005)]),(14,.s 0 0x8056a080004 0xa530d204040 0x46a0a84404 [(39,.c 1 0x100608080400 0x1002ef000044 0x107204444),(44,.c 0 0x562284004 0x121105204000 0x100420880404)]),(31,.c 1 0x20481080440 0x220003200044 0x280180201404),(41,.s 0 0xa0162081040 0x30475a001004 0x2a4410800444 [(21,.c 0 0x280472081000 0x1a0000201040 0x220430280400)])]
private def r18_2 : Cert := .s 0 0x24243620c805 0xa914924f040 0x2885f8843c05 [(16,.s 0 0x8434aa11400 0x2a157d001845 0x20c630a00c05 [(37,.s 0 0x82008211400 0x2a0439001845 0x208430210c05 [(38,.c 0 0x80028011401 0x2a4419001840 0x206430000c01)]),(42,.s 0 0xc0168211400 0x285559001844 0x20c410a10c04 [(33,.c 1 0x8201000440 0x431010844 0x88470001804)])]),(19,c18_13),(33,.s 0 0x12c0431008805 0x8820304f040 0x208432043c45 [(30,.s 1 0x828201000440 0x20441002845 0x808400005805 [(18,.c 0 0x240441000005 0x201040840 0x240600000c05)]),(41,.s 0 0x1020002009844 0x200632007000 0x220430002c44 [(43,.c 0 0x280432003804 0xa0200005000 0x220430000c04)]),(47,.s 0 0xc002300a400 0x80601008845 0x800420002c45 [(12,.c 1 0x800201000440 0x40421008845 0x800402009805)])]),(38,.s 0 0xc216e001401 0xa5549049840 0x18044a1008c01 [(14,.c 0 0x10c2568000801 0xa514f004040 0x44a2004c01),(28,.c 0 0x10c2106009001 0x24112041840 0x84014008c01),(45,.s 0 0x2c6007008800 0xa1149049041 0x2041c8001c01 [(48,.c 0 0x120010c001801 0x2510b041040 0x204007000c01)])]),(44,.s 0 0x24243620c805 0x10814124f000 0x208570843c05 [(36,.c 0 0x240162207005 0x10110200d800 0x241000208c05),(41,.c 0 0x2214220d804 0x300530007000 0x220430a0ac04)]),(47,.s 0 0xc214e209805 0x880549003040 0x401a0ac45 [(29,.s 0 0x8002120a805 0x8c2007009040 0x42006a01c45 [(32,.c 0 0x40124009805 0x800101003040 0x580ac45)])]),(48,.s 0 0x1200530204805 0x29107247040 0x208432843c05 [(27,.c 0 0x1200402005805 0x2900f047000 0x208408842c05)])]
private def r18_3 : Cert := .s 0 0x28057a011825 0xb534da01050 0x216630a0081d [(8,.s 0 0x24253e001805 0x14309231010 0x215630a20905 [(3,.s 0 0x1420aa30100 0x23143d220801 0x206630800909 [(32,.s 0 0x30104820101 0x214431030800 0x224530000809 [(36,.c 0 0x50120020009 0x214000030800 0x205100000909),(42,.c 0 0x4120820900 0x240511010000 0x244430020808)]),(35,.c 0 0x6082c800101 0x204a00210800 0x264228200809),(42,.c 0 0x244438220800 0x1209a30100 0x205610800908)]),(35,.c 0 0x6002c801105 0x204208211810 0x264a20200805),(41,.c 0 0x204432230804 0x22308221000 0x206730801904)]),(9,.s 0 0x20043a031201 0x2520da21810 0x206670a00a19 [(35,.s 0 0x6002c001201 0x204208a11810 0x224a20a00a01 [(3,.s 0 0x60824000201 0x204a00a10800 0x224220a00a09 [(27,.s 0 0x200804010201 0x24808800800 0x204004800a09 [(42,.c 0 0x40800010200 0x204808800800 0x204000810a08)])])]),(40,.s 0 0x10028211201 0x21561c200800 0x206470001a09 [(23,.c 0 0x10028801201 0x210418010800 0x200470001a09)]),(42,.s 0 0x244228a21800 0x1419031210 0x205650a00a08 [(46,.c 1 0x1401010218 0x40221a10810 0x208a01808)]),(46,.s 0 0x42a011201 0x2520d201810 0x404620a00a11 [(3,.s 0 0x400422210201 0x425205a00800 0x6620800a09 [(27,.c 1 0x1401010208 0x2200d810801 0x2000a000809)]),(37,.c 0 0x400020211201 0x424409200810 0x6421001a01)])]),(17,.s 0 0x24043a230025 0xa114d220058 0x2c257080001d [(33,.c 0 0x240432030025 0xa0201020050 0x2e047100004d),(38,.s 0 0x8416a030020 0x2e155d000041 0x246430020009 [(4,.c 0 0xc214e020041 0x284568010010 0x205430020041)])]),(35,.s 0 0xc002801102d 0x2a420ca01840 0x244a20a0080d [(4,.c 0 0xc002c001845 0x284208a11010 0x204a04a00845)]),(42,.s 0 0xc1568001844 0x684349a11010 0x605600a0084c [(28,.c 0 0xc0110011004 0x84300a01850 0x44210a0081c)]),(46,.s 0 0x40430aa11020 0x2152d001845 0x406620a0080d [(4,.s 0 0x404422210804 0x40020c201051 0x7424801845 [(32,.c 0 0x520011805 0x5104001050 0x404420800815)])])]
private def r18_4 : Cert := .s 0 0x240430a22125 0x1a128d220250 0x12e347500024d [(32,.s 0 0x240530802125 0x125105020040 0x13444b002000d [(4,.s 0 0x1040104020045 0x3045b0002010 0x205434822145 [(47,.s 0 0x4120822104 0x40500000051 0x844420020045 [(26,.c 0 0x104022144 0x4520000010 0x804424020044)])]),(47,.s 0 0x100822129 0x4425020044 0x80452000000d [(42,.s 0 0x100822108 0x40421020044 0x84052000000c [(38,.c 0 0x44420020100 0x800101020040 0x804500000108)])])]),(38,.s 0 0x1246438020020 0xa000d020351 0x2844f4000369 [(36,.c 1 0x1001048000218 0xc0028000171 0x1080040020149),(47,.s 0 0x44029020030 0x880408020341 0x86441000359 [(26,.c 0 0x8040c020340 0x804028020030 0x84460000278)])]),(47,.s 0 0x2064a2000d 0x80609222350 0x88046100234d [(5,.s 0 0x8000da22060 0x800428220005 0x8246500004d [(33,.c 0 0x6002202d 0x80601020040 0x88044100004d)]),(42,.s 0 0xc0429222340 0x800208a20010 0x80641802358 [(2,.c 0 0xc0461002104 0x80209820010 0x840420820004)])])]
private def r18_5 : Cert := .s 0 0x54a21a08830 0x210c19040245 0x12066d0a08a1d [(8,.s 0 0x250c35800105 0x114a09040810 0x3466b000081d [(21,.c 0 0x252c34000801 0x110801240110 0x2004b0240909),(32,.s 0 0x200534800905 0x114101040010 0x3144b100081d [(42,.c 0 0x240530800104 0x104101040810 0x3444b100081c)])]),(26,.s 0 0x490104248200 0x714438200814 0x1284570040a0c [(5,.s 0 0x944248020 0x304d78000844 0x120443024082c [(43,.c 0 0x204420200824 0x80004240008 0x284c1400080c),(46,.c 0 0x12420082c 0x104508240040 0x50440400080c)]),(6,.c 0 0x614c34008800 0x410900240050 0x1204570200818),(35,.s 0 0x824048204 0x304808200810 0x1204020240a0c [(43,.c 0 0x204024200804 0x80000240018 0x28482000081c)])]),(32,.s 1 0x1100101040048 0x3004b1800865 0x160043000880d [(4,.s 0 0x104100808810 0x240530040045 0x1744430000815 [(31,.c 0 0x240580000005 0x4100048850 0x644400008815)]),(38,.c 1 0x1000181040048 0x240431000861 0x1200490008809)]),(43,.s 0 0x2c2431000805 0x94201a40030 0x2146b0a0083d [(35,.s 0 0x2c00a0200025 0x84200840810 0x244a00a00815 [(3,.c 0 0xc0820000021 0x204a00a40800 0x284280a00809)])]),(44,.s 1 0x102041040218 0x300431800835 0x60247020880d [(35,.c 1 0x100800040210 0x10002080083d 0x82020880d)]),(46,.s 0 0x444220a00830 0x400408240245 0x6680800a1d [(24,.s 0 0x440021200025 0x4209840840 0x406280a0080d [(9,.s 0 0x440021200200 0x404208a40800 0x6281800a08 [(0,.s 0 0x4020a0a00201 0x404009240800 0x4021000a09 [(33,.c 0 0x21000201 0x201040808 0x400200000a09)])])])])]
private def r18_6 : Cert := .s 0 0x8016c081245 0xa853d8a05020 0x604204a04365 [(3,.s 0 0x480c70080301 0x605a55a04060 0x284680a04329 [(27,.s 1 0x801404084000 0xc804129 0x801809000009 [(9,.s 1 0x801400004208 0x80000c884000 0x809080008 [(0,.c 1 0x801400804200 0x800008084009 0x809800009)])]),(32,.s 1 0x901491080040 0x100021800169 0x8011b0004009 [(26,.c 0 0x204524004120 0x100100084048 0xe04430080028)]),(44,.s 1 0x1445080008 0x201035800321 0x600070204209 [(35,.c 0 0x200004a04321 0x100020284008 0x200824080209)]),(47,.s 0 0x80c21080341 0x804a01a00020 0x84640a00369 [(26,.s 0 0x80864080340 0x804840200020 0x84004200368 [(34,.c 0 0x80004280340 0x804400200020 0x84444000368)])])]),(4,.s 0 0x80964081341 0x704bc8204014 0xe85014205345 [(23,.c 0 0x80d60081045 0xb80158005210 0xe00c10804345),(34,.s 0 0x4500284004 0x18038c205351 0xc84404001345 [(30,.s 0 0x440284044 0x100204205211 0x800404081245 [(38,.c 0 0x400085201 0x4044005050 0x804440000211)])])]),(24,.s 0 0x280168085205 0x184349a01160 0xe04200a04325 [(31,.s 0 0x680100285005 0x84101001160 0x604080204125 [(9,.c 0 0x200000085201 0x404001205000 0x604080200201)])]),(34,.s 0 0x80508081245 0x984388a05020 0x404640a04365 [(26,.s 0 0x184548081020 0x88014c205044 0xd04400204124 [(9,.c 0 0xc281200 0x904408204000 0x504444001200)])]),(35,.s 0 0x84228a81120 0xb8008c005205 0x204a04a04325 [(6,.c 0 0x820085001 0x204204a05060 0xa04a80a00021)]),(44,.s 0 0x160a81120 0x300144005205 0x201014a04325 [(46,.c 0 0x120280205 0x101104201020 0x500000801225)])]
private def r18_7 : Cert := .s 0 0x12080792d 0x530520d050 0x404a2020881d [(9,.s 0 0x400824007201 0x504a01a08810 0x1006204a0da09 [(36,.c 0 0x40002020f201 0x50500020c810 0x1104000001a19),(47,.c 0 0x825003201 0x804a01a08810 0x6204a09a19)]),(37,.s 0 0x40402120e830 0xd8000020d141 0x86001001959 [(2,.c 0 0x48002000a925 0x58200100d010 0x802020005805)]),(43,.s 0 0x8002400382d 0x884200a05010 0x5a04a0081d [(24,.c 0 0x8002080382d 0x84201205000 0x80422020480d)]),(44,.c 0 0x12400f82d 0x500101a05110 0x401804a0890d),(47,.s 0 0x920803129 0x4b05208850 0x804220209819 [(2,.c 0 0x920803121 0xb05008814 0x800025009805)]),(48,.c 0 0x920007025 0x5305a05850 0x1004a00a0081d)]
private def r18_8 : Cert := .s 0 0x80548803365 0x8434c20d810 0x1006480208a5d [(44,.s 0 0x500a0e925 0x100104205210 0x2444009a0d [(46,.s 0 0x400400a02825 0x500100201210 0x2500001a0d [(26,.s 0 0x400404200804 0x500000203230 0x400003a2c [(32,.c 0 0x10400382c 0x100500001010 0x40040400080c)])])]),(46,.s 1 0x2002688000218 0x28c802875 0x210400184d [(21,.c 0 0x400004203261 0x400480200810 0x2404001a49)]),(47,.s 0 0x80548803365 0x884348209810 0x6600208a5d [(26,.s 0 0x8414820b930 0x8054c001244 0x804400208a14 [(3,.c 0 0x8010c202360 0x804508208800 0x84444008a48)])])]
private def r18_9 : Cert := .s 0 0x80804803361 0x104a88208814 0x1084004209a4d [(14,.s 0 0x804806325 0x104a08200850 0x1004284204a1d [(43,.c 0 0x80800802025 0x84204204810 0x488020081d)]),(47,.s 0 0x80804803361 0x4a08208814 0x884004209a45 [(3,.s 0 0x80808802129 0x4a04208840 0x884208208809 [(9,.s 0 0xca02201 0x800208208808 0xa04008a09 [(38,.c 1 0x800000000208 0x80000c008801 0x808000809)])])])]
private def r18_10 : Cert := .s 0 0x401010a0e924 0x50010120d211 0x3150001a0d [(26,.c 0 0x40000420e92c 0x50010020d210 0x154001a0c)]
private def r18_11 : Cert := .s 0 0x400004a03261 0x404289200814 0x6005001a4d [(36,.s 0 0x800382d 0x5008201050 0x40400020081d [(9,.c 1 0x1008000218 0x8202811 0x201809)])]
private def orbs_18 : List (Nat × Nat × Cert) := [(1,0x100002,r18_0),(7,0x400080,r18_1),(10,0x8000000400,r18_2),(16,0x2010000,r18_3),(17,0x20000020000,r18_4),(18,0x10000040000,r18_5),(19,0x40000080000,r18_6),(29,0x20000000,r18_7),(34,0x200400000000,r18_8),(35,0x800800000000,r18_9),(44,0x100100000000,r18_10),(46,0x401000000000,r18_11)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_18 : checkModesOk l4_18 cands_18 modes_18 badCols_18 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_18 : checkVmCompatOk cands_18 0x3 0x7fc 0xff800 0x3ffff00000 0x100800 0xc000e0300c 0x70007000031 0x1f800f801c1c2 0x2184308200244 0x4e39c11465498 0x200420000000 0x74d29421a8f20 0x796f2848d2003 compat_18 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_18 : checkCandsComplete l4_18 cands_18 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_18 : checkAutsOk l4_18 cands_18 auts_18 orbs_18 = true := by decide
private lemma nodup_18 : cands_18.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_18 : chkMode_18 0 (((1 <<< cands_18.length) - 1) - (((1 <<< cands_18.length) - 1) &&& foldOrbs orbs_18 0)) 0x280158807325 0xa534d209850 0x120629020ca1d = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_0 : checkCertG chkMode_18 compat_18 0x2 0x66fff7ffefffc 6 r18_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_1 : checkCertG chkMode_18 compat_18 0x80 0x71fffefefba25 6 r18_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_2 : checkCertG chkMode_18 compat_18 0x400 0x3bef7ffadf845 6 r18_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_3 : checkCertG chkMode_18 compat_18 0x10000 0x66f7f7fa21b7d 6 r18_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_4 : checkCertG chkMode_18 compat_18 0x20000 0x3be77fda0237d 6 r18_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_5 : checkCertG chkMode_18 compat_18 0x40000 0x37d6ffda08b7d 6 r18_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_6 : checkCertG chkMode_18 compat_18 0x80000 0xf85ffda0537d 6 r18_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_7 : checkCertG chkMode_18 compat_18 0x20000000 0x7d87b05a0fb7d 6 r18_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_8 : checkCertG chkMode_18 compat_18 0x400000000 0x7d863cca0fb7d 6 r18_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_9 : checkCertG chkMode_18 compat_18 0x800000000 0x398428ca0fb7d 6 r18_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_10 : checkCertG chkMode_18 compat_18 0x100000000000 0x4403155a0fb3d 6 r18_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_18_11 : checkCertG chkMode_18 compat_18 0x400000000000 0x200728da03a7d 6 r18_11 = true := by decide
private lemma orbs_ok_18 : checkOrbsG chkMode_18 compat_18 ((1 <<< cands_18.length) - 1) orbs_18 = true := by
  change checkOrbsG chkMode_18 compat_18 0x7ffffffffffff [(1,0x100002,r18_0),(7,0x400080,r18_1),(10,0x8000000400,r18_2),(16,0x2010000,r18_3),(17,0x20000020000,r18_4),(18,0x10000040000,r18_5),(19,0x40000080000,r18_6),(29,0x20000000,r18_7),(34,0x200400000000,r18_8),(35,0x800800000000,r18_9),(44,0x100100000000,r18_10),(46,0x401000000000,r18_11)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffffffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0x7ffffffffffff - 0x2) &&& compat_18 1) = 0x66fff7ffefffc by decide, orb_ok_18_0, Bool.true_and]
  rw [show (0x7ffffffffffff - (0x7ffffffffffff &&& 0x100002)) = 0x7ffffffeffffd by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffffeffffd &&& (1 <<< 7)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 7) = 0x80 by decide, show ((0x7ffffffeffffd - 0x80) &&& compat_18 7) = 0x71fffefefba25 by decide, orb_ok_18_1, Bool.true_and]
  rw [show (0x7ffffffeffffd - (0x7ffffffeffffd &&& 0x400080)) = 0x7ffffffafff7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ffffffafff7d &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x7ffffffafff7d - 0x400) &&& compat_18 10) = 0x3bef7ffadf845 by decide, orb_ok_18_2, Bool.true_and]
  rw [show (0x7ffffffafff7d - (0x7ffffffafff7d &&& 0x8000000400)) = 0x7ff7fffaffb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ff7fffaffb7d &&& (1 <<< 16)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 16) = 0x10000 by decide, show ((0x7ff7fffaffb7d - 0x10000) &&& compat_18 16) = 0x66f7f7fa21b7d by decide, orb_ok_18_3, Bool.true_and]
  rw [show (0x7ff7fffaffb7d - (0x7ff7fffaffb7d &&& 0x2010000)) = 0x7ff7ffdaefb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7ff7ffdaefb7d &&& (1 <<< 17)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 17) = 0x20000 by decide, show ((0x7ff7ffdaefb7d - 0x20000) &&& compat_18 17) = 0x3be77fda0237d by decide, orb_ok_18_4, Bool.true_and]
  rw [show (0x7ff7ffdaefb7d - (0x7ff7ffdaefb7d &&& 0x20000020000)) = 0x7fd7ffdacfb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fd7ffdacfb7d &&& (1 <<< 18)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 18) = 0x40000 by decide, show ((0x7fd7ffdacfb7d - 0x40000) &&& compat_18 18) = 0x37d6ffda08b7d by decide, orb_ok_18_5, Bool.true_and]
  rw [show (0x7fd7ffdacfb7d - (0x7fd7ffdacfb7d &&& 0x10000040000)) = 0x7fc7ffda8fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fc7ffda8fb7d &&& (1 <<< 19)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 19) = 0x80000 by decide, show ((0x7fc7ffda8fb7d - 0x80000) &&& compat_18 19) = 0xf85ffda0537d by decide, orb_ok_18_6, Bool.true_and]
  rw [show (0x7fc7ffda8fb7d - (0x7fc7ffda8fb7d &&& 0x40000080000)) = 0x7f87ffda0fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7f87ffda0fb7d &&& (1 <<< 29)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 29) = 0x20000000 by decide, show ((0x7f87ffda0fb7d - 0x20000000) &&& compat_18 29) = 0x7d87b05a0fb7d by decide, orb_ok_18_7, Bool.true_and]
  rw [show (0x7f87ffda0fb7d - (0x7f87ffda0fb7d &&& 0x20000000)) = 0x7f87fdda0fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7f87fdda0fb7d &&& (1 <<< 34)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 34) = 0x400000000 by decide, show ((0x7f87fdda0fb7d - 0x400000000) &&& compat_18 34) = 0x7d863cca0fb7d by decide, orb_ok_18_8, Bool.true_and]
  rw [show (0x7f87fdda0fb7d - (0x7f87fdda0fb7d &&& 0x200400000000)) = 0x7d87bdda0fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x7d87bdda0fb7d &&& (1 <<< 35)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 35) = 0x800000000 by decide, show ((0x7d87bdda0fb7d - 0x800000000) &&& compat_18 35) = 0x398428ca0fb7d by decide, orb_ok_18_9, Bool.true_and]
  rw [show (0x7d87bdda0fb7d - (0x7d87bdda0fb7d &&& 0x800800000000)) = 0x75873dda0fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x75873dda0fb7d &&& (1 <<< 44)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 44) = 0x100000000000 by decide, show ((0x75873dda0fb7d - 0x100000000000) &&& compat_18 44) = 0x4403155a0fb3d by decide, orb_ok_18_10, Bool.true_and]
  rw [show (0x75873dda0fb7d - (0x75873dda0fb7d &&& 0x100100000000)) = 0x74872dda0fb7d by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x74872dda0fb7d &&& (1 <<< 46)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 46) = 0x400000000000 by decide, show ((0x74872dda0fb7d - 0x400000000000) &&& compat_18 46) = 0x200728da03a7d by decide, orb_ok_18_11, Bool.true_and]
  rw [show (0x74872dda0fb7d - (0x74872dda0fb7d &&& 0x401000000000)) = 0x70862dda0fb7d by decide]
  rfl
private lemma no_targets_18 : noTargetsOrbs orbs_18 = true := by decide
private lemma close_cls_18 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 18)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_18 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_18 vm_ok_18 comp_ok_18 auts_ok_18 nodup_18 root_col_18 orbs_ok_18 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_18 Pt]; decide)

-- Class 28 (ncands=38, norbs=12, nauts=1)
private def l4_28 : List Nat := [0xf,0xf0,0x311,0xc21,0x542,0x1284]
private def cands_28 : List Nat := [0x1041,0x812,0x1012,0x222,0x1022,0x882,0xa02,0x1802,0x414,0x814,0x124,0x844,0x904,0x418,0x818,0x1018,0x128,0x228,0x1028,0x248,0x848,0x1048,0x188,0x488,0x888,0x908,0x1108,0x608,0xa08,0x1408,0x1808,0x1410,0x1810,0x1120,0xa40,0x1840,0x980,0x1900]
private def compat_28 (i : Nat) : Nat := (if i < 19 then (if i < 9 then (if i < 4 then (if i < 2 then (if i < 1 then 0x37ffdffffe else 0x3effffbd19) else (if i < 3 then 0x3e7fff7f69 else 0x3ffffdffa7)) else (if i < 6 then (if i < 5 then 0x3dfffbff63 else 0x2ffeffff1d) else (if i < 7 then 0x3befffff15 else (if i < 8 then 0x16bfffff09 else 0x3f7fffdcff)))) else (if i < 14 then (if i < 11 then (if i < 10 then 0x3effffa4fd else 0x3dfffeebff) else (if i < 12 then 0x33ffefe5ff else (if i < 13 then 0xffdffe1ff else 0x3f577f1eff))) else (if i < 16 then (if i < 15 then 0x3eacef1dfd else 0x3e1bdb1ffb) else (if i < 17 then 0x3df9b8fbff else (if i < 18 then 0x3fe7f0fff7 else 0x3d9bd87fef))))) else (if i < 28 then (if i < 23 then (if i < 21 then (if i < 20 then 0x3be7c5ffff else 0x33acc7b7ff) else (if i < 22 then 0x379bc37ffe else 0x2ff83effff)) else (if i < 25 then (if i < 24 then 0x3fd63fdfff else 0x2fac2fbfdf) else (if i < 26 then 0xfa8aeafff else (if i < 27 then 0x1d999a7fff else 0x3fc775dfff)))) else (if i < 33 then (if i < 30 then (if i < 29 then 0x3ba4e5bfbf else 0x3f135b5fff) else (if i < 31 then 0x1688cb3f7f else (if i < 32 then 0x3e5fff5efb else 0x163fff3d79))) else (if i < 35 then (if i < 34 then 0x1dfbfafbef else 0x33efe7f7bf) else (if i < 36 then 0x12bfcff77e else (if i < 37 then 0xffcbfefdf else 0x4b9ffef7f))))))
private def modes_28 : List (List Nat) := [[0,0,2,1,3,1],[0,0,2,3,1,1],[0,0,1,2,3,4],[1,2,3,0,4,0],[1,2,3,4,0,0],[0,1,2,3,4,5]]
private def badCols_28 : List (List Nat) := [[0x1fffffffff,0x3fffffffff,0x379e4bf74f,0x3eaef93dff,0x0,0x0,0x0],[0x1fffffffff,0x3fffffbfff,0x379e4bf74f,0x3ffb977ffb,0x0,0x0,0x0],[0x1fffffffff,0x379e4bf74f,0x3ffb977ffb,0x3eaef93dff,0x3ffdee9ffd,0x0,0x0],[0x3fffffffff,0x7fffffff,0x1f81ffef3f,0x379e4bf74f,0x3eaef93dff,0x0,0x0],[0x3fffffbfff,0x7fffffff,0x1f81ffef3f,0x379e4bf74f,0x3ffb977ffb,0x0,0x0],[0x7fffffff,0x1f81ffef3f,0x379e4bf74f,0x3ffb977ffb,0x3eaef93dff,0x3ffdee9ffd,0x0]]
private def auts_28 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12]]
private def chkMode_28 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x1 0xfe 0x1f00 0x7fffe000 0x18000e306 0x200070418 0xc00380801 0x1001c00020 0x3206411400 0x4180a0048 0xa8802100 0x3d53105ae2 0x2be4248095 badCols_28 m U b0 b1 b2
private def c28_0 : Cert := .s 0 0x5d018c404 0x36405c320 0x69499370d [(7,.s 0 0xa004ba08 0x6109c0680 0x16b358bd09 [(14,.s 1 0x1080484108 0x6048d0880 0x168c451d09 [(29,.c 0 0x600084400 0x20414980 0x1600491589)]),(16,.s 0 0x10b100b008 0x411900880 0x14a011bb09 [(19,.c 0 0x1081081000 0x2180a888 0x10a009bb09),(27,.c 3 0x480110b01 0x1008109888 0x1001019309)]),(26,.s 0 0x1019003001 0x491980480 0x148c183709 [(11,.c 0 0x1091080100 0x15800888 0x108c082d09)]),(27,.c 3 0x1603500909 0x88109c80 0x1083449709)]),(11,.s 0 0x34880e800 0x1f00cc424 0x129bc82d0d [(16,.c 0 0x159084004 0x10f180e808 0x118809a12d),(26,.c 0 0x191084404 0x15804908 0x118c08252d)]),(22,.s 0 0x5d018c404 0x36804e020 0x69858270d [(12,.s 0 0x5c040c004 0x3701cc120 0x69058310d [(27,.c 3 0x600440129 0x88141024 0x1c050c10d)])]),(24,.s 0 0x580088404 0x305058300 0x6840d370d [(27,.s 0 0x108008404 0x705058100 0x60c05170d [(31,.c 0 0x604050200 0x81040208 0x68c011409)]),(29,.c 0 0x100081604 0x720010200 0x60109150d)]),(25,.s 0 0x580080604 0x328842220 0x68a88250d [(15,.c 0 0x600088400 0x8808220 0x60a880709)]),(27,.s 0 0x118000d208 0x744154300 0x168c059529 [(2,.s 0 0x8004604 0x244154320 0x120c05152d [(34,.s 0 0x1048005004 0x640054420 0x160801170d [(26,.c 0 0x8005604 0x404004220 0x140c00150d)])])]),(36,.c 0 0x5d018c404 0x36485c200 0x16941d270d)]
private def c28_1 : Cert := .s 0 0x11c00ac120 0x14990f411 0x148ccb3d21 [(6,.s 0 0x11c340c100 0x1481ada10 0x108bca3741 [(16,.s 0 0x10e100f000 0x149884a10 0x11a809b341 [(20,.c 0 0x180010340 0x1120108210 0x10a881b141)]),(26,.s 0 0x104004340 0x11801a4a10 0x108c8a3541 [(24,.c 1 0x184080400 0xd021a10 0x1880a3f41)]),(29,.c 0 0x1000a5200 0x120104e50 0x10234a1541)]),(9,.s 0 0x4f000a400 0x10598a0030 0x14a84ba621 [(20,.c 0 0x4430200 0x10a0128230 0x10acc1a421),(25,.c 0 0x80a0620 0x4a082a210 0x4aa08a421),(26,.c 0 0x4900a0600 0x5820210 0x149c082421)]),(25,.c 0 0x1080a0420 0x5a082a810 0x4aa08a521),(28,.s 0 0x11a000b000 0x104818930 0x10b4013521 [(22,.c 0 0xb0009400 0x110400810 0x1a040b521)]),(29,.s 0 0x520004400 0x11001a4830 0x14204b0521 [(12,.c 0 0x401184110 0x121414020 0x5005b1111),(24,.c 0 0x401080010 0x121000c00 0x5000b0511)])]
private def r28_0 : Cert := .s 0 0x34405c160 0x116882d801 0x169c1f1565 [(1,.s 0 0x10b002b008 0x19920413 0x16ac85b50b [(11,.s 0 0x218822810 0x10f3460108 0x128bc12d1b [(15,.c 0 0x218088400 0x838812 0x121b4b050b),(19,.s 1 0x200882810 0x10e34c0108 0x1283c12d1b [(26,.c 0 0x81080400 0x5800812 0x108408250b)]),(26,.c 0 0x14020808 0x1091822110 0x108c002d0b)]),(19,.s 0 0x2400c8402 0x10e184b018 0x12a249350b [(26,.c 0 0x80081400 0x5800012 0x108408350b)]),(22,.s 1 0x610500110 0xe044b008 0x69810b51b [(17,.c 0 0xa002b400 0x640120110 0x6a040b513)]),(25,.c 0 0x4a002a400 0x208860012 0x6aa80a50b),(30,.s 0 0x10c0021008 0x640810110 0x168803150b [(13,.c 0 0x240010402 0x440002010 0x160003340b)])]),(3,c28_0),(4,c28_1),(7,.s 0 0x1003460301 0x6109e0680 0x16b358bd01 [(14,.s 1 0x4484480 0x624c50900 0x16080f1581 [(31,.c 1 0x10844a4000 0x604c50880 0x16880f1c01)]),(16,.s 0 0x4b100a800 0x1019881080 0x14a809bb01 [(20,.c 0 0x80108000 0x102880b080 0x10a8113301)]),(26,.s 1 0x1004002101 0xc821a80 0x14981a3f01 [(24,.s 0 0x405000800 0x810a0180 0x48c0a3d01 [(9,.c 1 0x484002000 0xc0a0280 0x4890a2601)])]),(27,.c 3 0x1603500901 0x88109c80 0x1083449701)]),(9,.s 1 0x2040d0204 0x4e118a444 0x16ac07a661 [(22,.c 1 0x8040a464 0x6705c0004 0x6981aa661),(23,.s 0 0x4901e0604 0x204870260 0x1696190465 [(15,.s 2 0x830661 0x6100a8200 0x612190461 [(36,.c 0 0x6101a0200 0x1000828200 0x1610198441)]),(30,.c 0 0x10800a0204 0x640820200 0x1680890465)]),(25,.c 4 0x628060221 0xa204a460 0x880aa645),(28,.c 0 0x1090008004 0x234050220 0x128401a605)]),(13,.s 0 0x1103420004 0x7101e0800 0x1613582465 [(12,.s 0 0x304070060 0x5511a0004 0x6140d3065 [(22,.s 1 0x200402064 0x4505c0004 0x6101a3061 [(32,.c 0 0x7101a0000 0x100063020 0x610583041)])]),(16,.c 0 0x151080004 0x451110840 0x1500092065),(26,.s 0 0x504020800 0x11011a0004 0x1404082c65 [(28,.c 0 0x110000404 0x14000800 0x1104002425)]),(30,.c 1 0x600082444 0x40480804 0x1600422c61)]),(22,.s 0 0x14802d804 0x7701cc420 0x6185a1d45 [(31,.s 0 0x4d0404040 0x2500c4c20 0x6884a1461 [(20,.c 0 0x80420040 0x200160020 0x288501441)])]),(24,.s 0 0x181080404 0x625050940 0x78c0b1545 [(15,.c 0 0x600088400 0x9029800 0x6080b1d41)]),(25,.s 0 0x300060060 0x5a08a0c04 0x6820c0565 [(15,.c 0 0x2080a0420 0x400828840 0x60a088561),(27,.c 0 0x182000004 0x700040940 0x68a000565)])]
private def r28_1 : Cert := .s 0 0x5d018c404 0x368a4ca30 0x69ed80f1c [(12,.s 0 0x410c04014 0x8f030f008 0x6a4c5b13c [(17,.s 0 0x304020120 0xd40f20014 0x6a4c0b134 [(14,.c 1 0x84425004 0x824e00020 0xe80821114)]),(19,.s 0 0x34405c120 0x94088c014 0x2a40d313c [(22,.c 0 0x94040c108 0x36004e030 0xa8048311c)]),(27,.s 0 0x30405c120 0x9c070c008 0x28c45113c [(34,.c 0 0x1c040c108 0x74425c020 0x68c41111c)]),(32,.c 0 0x504410100 0x330340020 0x614d13118)]),(13,.s 0 0x5100a0604 0xb44370220 0x6140d2c3c [(22,.c 0 0x900420a08 0x340262620 0xe10582c3c),(25,.c 0 0x900022a08 0x7002e0620 0xe02082c1c)]),(16,.s 0 0x16020c208 0xd5098c814 0x4b039033c [(27,.c 0 0x94010c108 0x14820c230 0xc88110b1c)]),(17,.s 2 0x9e0328620 0x704c20a10 0x6a280cc30 [(2,.s 0 0x46020300 0x220324620 0x646d04d04 [(35,.c 2 0x224820320 0x800420604 0xa06004520)]),(8,.s 2 0xf00820910 0x124628420 0x62230c530 [(30,.c 0 0x200020420 0x40820810 0x640400520)])]),(35,.s 0 0x20880c210 0xb00cc424 0xa98c8071c [(25,.c 1 0x808808404 0x2200c8234 0xa8a880718),(26,.c 0 0x4004308 0x880804620 0x9c08053c)])]
private def r28_2 : Cert := .s 0 0x1003460214 0x824a682c8 0x163778845c [(13,.s 0 0x1013420014 0x854370200 0x1607452654 [(3,.s 1 0x2040d0204 0x840382484 0x1207452688 [(28,.s 0 0x210040600 0x800650284 0x121041248c [(26,.c 0 0x1000002208 0x804000280 0x101400240c)]),(34,.s 0 0x600002600 0x40650284 0x160341248c [(26,.c 0 0x1000002208 0x404000280 0x140500240c)])]),(7,.s 2 0x6101e0680 0x1007660200 0x1613582400 [(16,.s 0 0x11010200 0x1011280080 0x1400292200 [(20,.c 0 0x10280 0x100200 0x1000012080)])]),(19,.c 1 0x40d0204 0x1843480014 0x1207452650)]),(16,.s 0 0x4d1010040 0x1859880094 0x14a829025c [(15,.s 0 0x1011008008 0x819880290 0x1408098258 [(20,.c 0 0x180c0 0x1008108010 0x10088102c8)]),(20,.c 0 0x10a0000208 0x110250 0x10a88100cc)]),(27,.s 0 0x1083440208 0xe40340640 0x168b4004dc [(15,.c 3 0x1e03500018 0x28081084c0 0x1003408658),(26,.c 3 0xc09100494 0x1085100058 0x108800068c)]),(30,.c 0 0x80420248 0x640820600 0x1680c8045c),(31,.s 0 0x6101e0600 0x4a602d0 0x1697780448 [(35,.c 0 0x900e0600 0xa04860240 0x1297480458)])]
private def r28_3 : Cert := .s 0 0x4b002a800 0x9583a0486 0x15ab48ad9e [(6,.s 0 0x11c340c004 0x94890ec10 0x188fe42544 [(17,.s 0 0x18002c804 0x194370c110 0x10a3c22d54 [(26,.c 1 0x184024004 0x1805100910 0x1181822554)]),(19,.s 0 0x1c008c404 0x1943c0c910 0x10a74c0554 [(13,.c 4 0x2900042c50 0x1047440810 0x1001482444)]),(29,.c 0 0x100004140 0x920104c00 0x1023400554)]),(14,.s 1 0x1084604108 0xc2e0894 0x1c88ca058c [(29,.c 0 0x1000404118 0x820024880 0x1c004a059c)]),(18,.s 0 0x1093400108 0xc11842800 0x1d8ac8258e [(20,.c 0 0x1080042108 0x540000 0x1188c0258e)]),(23,.s 1 0x1006208118 0x904a28882 0x15921a059e [(30,.c 0 0x10c0020108 0x440800810 0x14800a050e)]),(26,.s 0 0x414020800 0x1091122118 0x158c082d8e [(35,.c 1 0x1004002118 0x895000400 0x10990a251e)])]
private def r28_4 : Cert := .s 1 0x108740c108 0x1642e8086 0x138bca299e [(6,.s 0 0x10880e810 0x11e364c004 0x128fc12954 [(17,.s 0 0x18002c804 0x116360c110 0x1283c22954 [(26,.c 0 0x100006140 0x105804810 0x1084022944)]),(19,.s 2 0x34485c950 0x11c348c004 0x1287452140 [(29,.c 0 0x300014140 0x123404800 0x1203490154)])]),(16,.s 0 0x107120c008 0x159884896 0x11a829818e [(13,.c 0 0x1051002008 0x51280810 0x110029208e)]),(28,.c 1 0x10a420a008 0x214248910 0x13b0c0218e)]
private def r28_5 : Cert := .s 0 0x615054140 0x8f130f008 0x7ac0fb1ce [(4,.s 0 0x491414140 0x9513a4002 0x588cb3152 [(15,.s 0 0xc00418100 0x1908052 0xc08cb1142 [(28,.c 0 0x10008110 0x800809000 0x10411112)]),(26,.s 0 0x1910a4000 0xc15104140 0x58c8a3150 [(1,.s 0 0x18823010 0xc901a0100 0x48c883112 [(24,.c 1 0xc04002100 0x85001010 0xc880a3102)])]),(29,.c 3 0xc01510052 0x311a1110 0x1104b4142)]),(22,.s 1 0x600444144 0x9487a0086 0x7a80eb1ca [(28,.c 0 0xa004b008 0xa10248100 0x3b040318e)]),(23,.s 0 0x654054140 0x9508a4086 0x7840f914e [(20,.c 0 0x80069008 0x204158140 0x3848311ce),(21,.c 0 0x90025008 0x610214140 0x7808311ce)])]
private def r28_6 : Cert := .s 0 0x1000e0086 0x1843740018 0x17034a20de [(16,.c 0 0x1011002018 0xc51310040 0x15000920de),(26,.c 0 0x1011002018 0xc15100040 0x15040a20de),(28,.c 0 0x1000042018 0xa10240000 0x131040209e)]
private def r28_7 : Cert := .s 0 0x34405c042 0x94088c094 0x12874d015e [(29,.c 1 0x100348411c 0x920080084 0x1b034101da)]
private def r28_8 : Cert := .s 0 0x118002c108 0xb4435c042 0x12848701de [(25,.s 0 0x600848040 0x900268086 0x7828201ce [(4,.c 0 0x102020110 0xd80228000 0x482808152)]),(28,.s 0 0x214050002 0x1090808094 0x1a8425810e [(32,.c 0 0x214050100 0x1010a00010 0x1304250108)]),(34,.c 1 0x108400c108 0x644a48010 0x178083019e)]
private def r28_9 : Cert := .s 0 0x118340c108 0xf4435c040 0x168f4501ce [(4,.c 1 0x100740c110 0xcc4318040 0x158b410152)]
private def r28_10 : Cert := .s 1 0x614304010 0x844270082 0x169357001a [(6,.c 0 0x3064010 0x18c0760000 0x1287414050)]
private def r28_11 : Cert := .s 0 0x110340c008 0x94032c086 0x16134201ce [(29,.c 3 0xf00120086 0x1822500148 0x111342418e)]
private def orbs_28 : List (Nat × Nat × Cert) := [(0,0x1,r28_0),(5,0x20,r28_1),(9,0x200,r28_2),(10,0x400,r28_3),(11,0x800,r28_4),(12,0x1000,r28_5),(13,0x2000,r28_6),(19,0x80000,r28_7),(23,0x800000,r28_8),(27,0x8000000,r28_9),(31,0x80000000,r28_10),(33,0x200000000,r28_11)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_28 : checkModesOk l4_28 cands_28 modes_28 badCols_28 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_28 : checkVmCompatOk cands_28 0x1 0xfe 0x1f00 0x7fffe000 0x18000e306 0x200070418 0xc00380801 0x1001c00020 0x3206411400 0x4180a0048 0xa8802100 0x3d53105ae2 0x2be4248095 compat_28 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_28 : checkCandsComplete l4_28 cands_28 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_28 : checkAutsOk l4_28 cands_28 auts_28 orbs_28 = true := by decide
private lemma nodup_28 : cands_28.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_28 : chkMode_28 0 (((1 <<< cands_28.length) - 1) - (((1 <<< cands_28.length) - 1) &&& foldOrbs orbs_28 0)) 0x151034086 0xc7534c040 0x15264781de = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_0 : checkCertG chkMode_28 compat_28 0x1 0x37ffdffffe 6 r28_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_1 : checkCertG chkMode_28 compat_28 0x20 0x2ffeffff1c 6 r28_1 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_2 : checkCertG chkMode_28 compat_28 0x200 0x3effffa4dc 6 r28_2 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_3 : checkCertG chkMode_28 compat_28 0x400 0x3dfffee9de 6 r28_3 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_4 : checkCertG chkMode_28 compat_28 0x800 0x33ffefe1de 6 r28_4 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_5 : checkCertG chkMode_28 compat_28 0x1000 0xffdffe1de 6 r28_5 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_6 : checkCertG chkMode_28 compat_28 0x2000 0x3f577f00de 6 r28_6 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_7 : checkCertG chkMode_28 compat_28 0x80000 0x3be7c5c1de 6 r28_7 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_8 : checkCertG chkMode_28 compat_28 0x800000 0x3fd637c1de 6 r28_8 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_9 : checkCertG chkMode_28 compat_28 0x8000000 0x3fc775c1de 6 r28_9 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_10 : checkCertG chkMode_28 compat_28 0x80000000 0x3e577740da 6 r28_10 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_28_11 : checkCertG chkMode_28 compat_28 0x200000000 0x1d7372c1ce 6 r28_11 = true := by decide
private lemma orbs_ok_28 : checkOrbsG chkMode_28 compat_28 ((1 <<< cands_28.length) - 1) orbs_28 = true := by
  change checkOrbsG chkMode_28 compat_28 0x3fffffffff [(0,0x1,r28_0),(5,0x20,r28_1),(9,0x200,r28_2),(10,0x400,r28_3),(11,0x800,r28_4),(12,0x1000,r28_5),(13,0x2000,r28_6),(19,0x80000,r28_7),(23,0x800000,r28_8),(27,0x8000000,r28_9),(31,0x80000000,r28_10),(33,0x200000000,r28_11)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffff &&& (1 <<< 0)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 0) = 0x1 by decide, show ((0x3fffffffff - 0x1) &&& compat_28 0) = 0x37ffdffffe by decide, orb_ok_28_0, Bool.true_and]
  rw [show (0x3fffffffff - (0x3fffffffff &&& 0x1)) = 0x3ffffffffe by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffffe &&& (1 <<< 5)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 5) = 0x20 by decide, show ((0x3ffffffffe - 0x20) &&& compat_28 5) = 0x2ffeffff1c by decide, orb_ok_28_1, Bool.true_and]
  rw [show (0x3ffffffffe - (0x3ffffffffe &&& 0x20)) = 0x3fffffffde by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffffde &&& (1 <<< 9)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 9) = 0x200 by decide, show ((0x3fffffffde - 0x200) &&& compat_28 9) = 0x3effffa4dc by decide, orb_ok_28_2, Bool.true_and]
  rw [show (0x3fffffffde - (0x3fffffffde &&& 0x200)) = 0x3ffffffdde by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffffdde &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x3ffffffdde - 0x400) &&& compat_28 10) = 0x3dfffee9de by decide, orb_ok_28_3, Bool.true_and]
  rw [show (0x3ffffffdde - (0x3ffffffdde &&& 0x400)) = 0x3ffffff9de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffff9de &&& (1 <<< 11)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 11) = 0x800 by decide, show ((0x3ffffff9de - 0x800) &&& compat_28 11) = 0x33ffefe1de by decide, orb_ok_28_4, Bool.true_and]
  rw [show (0x3ffffff9de - (0x3ffffff9de &&& 0x800)) = 0x3ffffff1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffffff1de &&& (1 <<< 12)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 12) = 0x1000 by decide, show ((0x3ffffff1de - 0x1000) &&& compat_28 12) = 0xffdffe1de by decide, orb_ok_28_5, Bool.true_and]
  rw [show (0x3ffffff1de - (0x3ffffff1de &&& 0x1000)) = 0x3fffffe1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffe1de &&& (1 <<< 13)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 13) = 0x2000 by decide, show ((0x3fffffe1de - 0x2000) &&& compat_28 13) = 0x3f577f00de by decide, orb_ok_28_6, Bool.true_and]
  rw [show (0x3fffffe1de - (0x3fffffe1de &&& 0x2000)) = 0x3fffffc1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fffffc1de &&& (1 <<< 19)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 19) = 0x80000 by decide, show ((0x3fffffc1de - 0x80000) &&& compat_28 19) = 0x3be7c5c1de by decide, orb_ok_28_7, Bool.true_and]
  rw [show (0x3fffffc1de - (0x3fffffc1de &&& 0x80000)) = 0x3ffff7c1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ffff7c1de &&& (1 <<< 23)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 23) = 0x800000 by decide, show ((0x3ffff7c1de - 0x800000) &&& compat_28 23) = 0x3fd637c1de by decide, orb_ok_28_8, Bool.true_and]
  rw [show (0x3ffff7c1de - (0x3ffff7c1de &&& 0x800000)) = 0x3fff77c1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3fff77c1de &&& (1 <<< 27)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 27) = 0x8000000 by decide, show ((0x3fff77c1de - 0x8000000) &&& compat_28 27) = 0x3fc775c1de by decide, orb_ok_28_9, Bool.true_and]
  rw [show (0x3fff77c1de - (0x3fff77c1de &&& 0x8000000)) = 0x3ff777c1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3ff777c1de &&& (1 <<< 31)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 31) = 0x80000000 by decide, show ((0x3ff777c1de - 0x80000000) &&& compat_28 31) = 0x3e577740da by decide, orb_ok_28_10, Bool.true_and]
  rw [show (0x3ff777c1de - (0x3ff777c1de &&& 0x80000000)) = 0x3f7777c1de by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x3f7777c1de &&& (1 <<< 33)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 33) = 0x200000000 by decide, show ((0x3f7777c1de - 0x200000000) &&& compat_28 33) = 0x1d7372c1ce by decide, orb_ok_28_11, Bool.true_and]
  rw [show (0x3f7777c1de - (0x3f7777c1de &&& 0x200000000)) = 0x3d7777c1de by decide]
  rfl
private lemma no_targets_28 : noTargetsOrbs orbs_28 = true := by decide
private lemma close_cls_28 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 28)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_28 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_28 vm_ok_28 comp_ok_28 auts_ok_28 nodup_28 root_col_28 orbs_ok_28 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_28 Pt]; decide)

-- Class 30 (ncands=31, norbs=2, nauts=8)
private def l4_30 : List Nat := [0xf,0xf0,0x311,0x522,0x1844,0xe08]
private def cands_30 : List Nat := [0x821,0x1021,0x441,0x481,0x881,0x1081,0x1401,0x812,0x1012,0x242,0x282,0x882,0x1082,0x1202,0x414,0x224,0x184,0x284,0x484,0x1018,0x1028,0x148,0x188,0x1088,0x1108,0x1410,0x1220,0x980,0x1180,0x1280,0x1480]
private def compat_30 (i : Nat) : Nat := (if i < 15 then (if i < 7 then (if i < 3 then (if i < 1 then 0x7fffffec else (if i < 2 then 0x7befff9c else 0x7fffffb3)) else (if i < 5 then (if i < 4 then 0x3ffbff83 else 0x77fff7c6) else (if i < 6 then 0xf7fef85 else 0x3dffff91))) else (if i < 11 then (if i < 9 then (if i < 8 then 0x7ffff67f else 0x7df7ce7f) else (if i < 10 then 0x7fffd9ff else 0x5ffdc1ff)) else (if i < 13 then (if i < 12 then 0x77ffe36f else 0xf7fc2df) else (if i < 14 then 0x5bffc8ff else 0x7dfbbfff)))) else (if i < 23 then (if i < 19 then (if i < 17 then (if i < 16 then 0x7bfd7fff else 0x67b8ffff) else (if i < 18 then 0x5ff87bff else 0x3ff8bff7)) else (if i < 21 then (if i < 20 then 0x7c67feff else 0x7a67fffd) else (if i < 22 then 0x7e9fffff else 0x661effff))) else (if i < 27 then (if i < 25 then (if i < 24 then 0xe27efdf else 0x6e07ffff) else (if i < 26 then 0x3df7bebf else 0x5bef5ffd)) else (if i < 29 then (if i < 28 then 0x67bef7ef else 0x63eefdf) else (if i < 30 then 0xb7dcbdf else 0xd7bef97)))))
private def modes_30 : List (List Nat) := [[0,0,1,2,1,3],[0,0,2,1,1,3],[2,0,1,3,1,0],[2,0,3,1,1,0],[0,0,1,2,3,4],[1,0,2,3,4,0],[1,2,0,3,0,4],[1,2,3,0,0,4],[0,1,2,3,4,5]]
private def badCols_30 : List (List Nat) := [[0x7fffffff,0x7fffffff,0x5f75ffcf,0x6ffeeedd,0x0,0x0,0x0],[0x7fffffff,0x7fffffff,0x3f6be7ff,0x6ffeeedd,0x0,0x0,0x0],[0x7fffffff,0x7fffffff,0x1ffffff,0x5f75ffcf,0x0,0x0,0x0],[0x7fffffff,0x7fffffff,0x1ffffff,0x3f6be7ff,0x0,0x0,0x0],[0x7fffffff,0x3f6be7ff,0x5f75ffcf,0x7fbffbf7,0x6ffeeedd,0x0,0x0],[0x7fffffff,0x1ffffff,0x3f6be7ff,0x5f75ffcf,0x7fbffbf7,0x0,0x0],[0x7fffffff,0x1ffffff,0x7effdfbf,0x5f75ffcf,0x6ffeeedd,0x0,0x0],[0x7fffffff,0x1ffffff,0x7effdfbf,0x3f6be7ff,0x6ffeeedd,0x0,0x0],[0x1ffffff,0x7effdfbf,0x3f6be7ff,0x5f75ffcf,0x7fbffbf7,0x6ffeeedd,0x0]]
private def auts_30 : List (List Nat) := [[0,1,2,3,4,5,6,7,8,9,10,11,12],[1,0,2,3,5,4,6,7,8,10,9,11,12],[0,9,4,8,2,11,6,12,3,1,10,5,7],[9,0,4,8,11,2,6,12,3,10,1,5,7],[1,10,5,8,2,11,6,12,3,0,9,4,7],[10,1,5,8,11,2,6,12,3,9,0,4,7],[9,10,11,3,4,5,6,7,8,0,1,2,12],[10,9,11,3,5,4,6,7,8,1,0,2,12]]
private def chkMode_30 (m U b0 b1 b2 : Nat) : Bool :=
  checkColByMode 0x7f 0x3f80 0x7c000 0x1f80000 0x2084180 0x4108003 0x200204 0x78c71c38 0x19610000 0x2402a600 0x4204404c 0x8000891 0x77983162 badCols_30 m U b0 b1 b2
private def r30_0 : Cert := .s 2 0x11c88014 0x2a287410 0x31e7f486 [(3,.s 0 0x11209088 0x328b1100 0xb6bc38a [(10,.c 0 0x10014402 0x1ac90100 0xb60c58a),(11,.c 0 0x2098802 0x31c34202 0x13e8eb08),(13,.c 0 0xa414002 0x118b8082 0x1be0e088)]),(8,.s 0 0x1214812 0x70830202 0x59e0cb14 [(10,.c 1 0x8010112 0x40254402 0x19e0c514),(18,.c 0 0x40302 0x21a00910 0x19648a16)]),(9,.s 0 0x215802 0x2a0b0212 0x1be8da94 [(18,.c 3 0x1c09804 0x3a081a10 0xbec8296),(30,.c 2 0xb0094 0x41288810 0x963ca86)]),(11,.s 0 0x11c10006 0x20276002 0x13ece804 [(30,.c 0 0x616002 0x400b0002 0x4160e804)]),(30,.c 0 0x8416002 0x40298092 0x4962e484)]
private def r30_1 : Cert := .s 0 0x18190004 0x508080e8 0x4939c4cd [(22,.c 0 0x100424 0x400880e8 0x4050c4cd)]
private def orbs_30 : List (Nat × Nat × Cert) := [(1,0x6060912,r30_0),(10,0x2448,r30_1)]
set_option maxHeartbeats 2000000 in
private lemma modes_ok_30 : checkModesOk l4_30 cands_30 modes_30 badCols_30 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma vm_ok_30 : checkVmCompatOk cands_30 0x7f 0x3f80 0x7c000 0x1f80000 0x2084180 0x4108003 0x200204 0x78c71c38 0x19610000 0x2402a600 0x4204404c 0x8000891 0x77983162 compat_30 = true := by decide
set_option maxHeartbeats 2000000 in
private lemma comp_ok_30 : checkCandsComplete l4_30 cands_30 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma auts_ok_30 : checkAutsOk l4_30 cands_30 auts_30 orbs_30 = true := by decide
private lemma nodup_30 : cands_30.Nodup := by decide
set_option maxHeartbeats 2000000 in
private lemma root_col_30 : chkMode_30 0 (((1 <<< cands_30.length) - 1) - (((1 <<< cands_30.length) - 1) &&& foldOrbs orbs_30 0)) 0x11c05301 0x602291e8 0x59f9c2ed = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_30_0 : checkCertG chkMode_30 compat_30 0x2 0x7befff9c 6 r30_0 = true := by decide
set_option maxHeartbeats 8000000 in
private lemma orb_ok_30_1 : checkCertG chkMode_30 compat_30 0x400 0x59f9c0ed 6 r30_1 = true := by decide
private lemma orbs_ok_30 : checkOrbsG chkMode_30 compat_30 ((1 <<< cands_30.length) - 1) orbs_30 = true := by
  change checkOrbsG chkMode_30 compat_30 0x7fffffff [(1,0x6060912,r30_0),(10,0x2448,r30_1)] = true
  unfold checkOrbsG; dsimp only
  rw [show ((0x7fffffff &&& (1 <<< 1)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 1) = 0x2 by decide, show ((0x7fffffff - 0x2) &&& compat_30 1) = 0x7befff9c by decide, orb_ok_30_0, Bool.true_and]
  rw [show (0x7fffffff - (0x7fffffff &&& 0x6060912)) = 0x79f9f6ed by decide]
  unfold checkOrbsG; dsimp only
  rw [show ((0x79f9f6ed &&& (1 <<< 10)) == 0) = false by decide, if_neg (by decide)]
  rw [show (1 <<< 10) = 0x400 by decide, show ((0x79f9f6ed - 0x400) &&& compat_30 10) = 0x59f9c0ed by decide, orb_ok_30_1, Bool.true_and]
  rw [show (0x79f9f6ed - (0x79f9f6ed &&& 0x2448)) = 0x79f9d2a5 by decide]
  rfl
private lemma no_targets_30 : noTargetsOrbs orbs_30 = true := by decide
private lemma close_cls_30 {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hL4 : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ nk6TargetMasks 30)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) : False := by
  have hL4' : ∀ m, (∃ b ∈ L.filter (fun b => b.card = 4), blkMask b = m) ↔ m ∈ l4_30 := hL4
  obtain ⟨_, _, _, Pt, hPt, _⟩ := solve_class_of_orbs modes_ok_30 vm_ok_30 comp_ok_30 auts_ok_30 nodup_30 root_col_30 orbs_ok_30 hlin hb4 hL3_le13 hn4 hL4' hno7
  exact absurd hPt (by rw [noTargetsOrbs_imp_false no_targets_30 Pt]; decide)

private lemma solve_main {L : Finset Block13}
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hn4 : (L.filter fun b => b.card = 4).card = 6)
    (hno3 : ¬ ∃ b₁ ∈ L, ∃ b₂ ∈ L, ∃ b₃ ∈ L,
      b₁.card = 4 ∧ b₂.card = 4 ∧ b₃.card = 4 ∧
      Disjoint b₁ b₂ ∧ Disjoint b₁ b₃ ∧ Disjoint b₂ b₃)
    (hno7 : ¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hdisj : ∃ a ∈ L, ∃ b ∈ L, a.card = 4 ∧ b.card = 4 ∧ Disjoint a b)
    (hW0 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0)
    (hW1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≠ 4) :
    False := by
  have hW0_le1 : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0).card ≤ 1 := by
    have heq : (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card ≤ 0) =
        (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = 0) := by ext v; simp
    rw [heq]; omega
  obtain ⟨σ, cid, hcid, hL4_tgt⟩ := nk6_classify hlin hn4 hno3 hW0_le1 hdisj
  let L' := mapFam σ L
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne; obtain ⟨x, hx, rfl⟩ := mem_image.mp ha; obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    rw [mapBlk_inter, mapBlk_card]; exact hlin x hx y hy (fun h => hne (h ▸ rfl))
  have hL'_b4 : ∀ b ∈ L', b.card ≤ 4 := by
    intro b hb; obtain ⟨x, hx, rfl⟩ := mem_image.mp hb; rw [mapBlk_card]; exact hb4 x hx
  have hL'_13 : (L'.filter fun b => 3 ≤ b.card).card ≤ 13 := by
    dsimp only [L']; rw [mapFam_filter_card σ L (3 ≤ ·), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hL3_le13
  have hL'_n4 : (L'.filter fun b => b.card = 4).card = 6 := by
    dsimp only [L']; rw [mapFam_filter_card σ L (· = 4), Finset.card_image_of_injective _ (mapBlk_inj σ)]; exact hn4
  have hL'_no7 := mapFam_no7 σ hno7
  have hW_map : ∀ d : Nat, (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = d).card =
      (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = d).card := by
    intro d
    have heq : (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = d) =
        (Finset.univ.filter fun v : Fin 13 => (L.filter fun b => b.card = 4 ∧ v ∈ b).card = d).map σ.toEmbedding := by
      ext y; obtain ⟨x, rfl⟩ := σ.surjective y
      simp only [mem_filter, mem_univ, true_and, mem_map, Equiv.toEmbedding_apply]
      have hfc : (L'.filter fun b => b.card = 4 ∧ σ x ∈ b) =
          (L.filter fun b => b.card = 4 ∧ x ∈ b).image (mapBlk σ) := by
        ext z; simp only [mem_filter, L', mapFam, mem_image]
        exact ⟨fun ⟨⟨a, ha, h⟩, hc, hx⟩ => ⟨a, ⟨ha, by rw [← h, mapBlk_card] at hc; exact hc, by rw [← h] at hx; simpa [mapBlk] using hx⟩, h⟩,
               fun ⟨a, ⟨ha, hc, hx⟩, h⟩ => ⟨⟨a, ha, h⟩, by rw [← h, mapBlk_card]; exact hc, by rw [← h]; simpa [mapBlk] using hx⟩⟩
      rw [hfc, Finset.card_image_of_injective _ (mapBlk_inj σ)]
      exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨z, hz, hzx⟩ => (σ.injective hzx) ▸ hz⟩
    rw [heq, Finset.card_map]
  have hW0' : (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = 0).card = 0 := by
    rw [hW_map 0]; exact hW0
  have hW1' : (Finset.univ.filter fun v : Fin 13 => (L'.filter fun b => b.card = 4 ∧ v ∈ b).card = 1).card ≠ 4 := by
    rw [hW_map 1]; exact hW1
  have hmem := nk6_cid_mem_H3 hcid hL4_tgt hW0' hW1'
  simp only [nk6H3Cids, List.mem_cons, List.not_mem_nil, or_false] at hmem

  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact close_cls_0 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_1 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_2 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_3 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_4 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_5 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_6 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_7 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_8 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_17 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_18 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_28 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7
  · exact close_cls_30 hL'_lin hL'_b4 hL'_13 hL'_n4 hL4_tgt hL'_no7

end E19NonK6_H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro L _L3 _hsize hlin _hcov _hMcore _hlo hL3_le13 _hLlo _hLhi _hsupp hb4 hn4 hno3 _hWne2 hno7 hdisj hW0 hW1
  exact False.elim (E19NonK6_H3.solve_main hlin hL3_le13 hb4 hn4 hno3 hno7 hdisj hW0 hW1)
